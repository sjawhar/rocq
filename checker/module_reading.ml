(************************************************************************)
(*         *      The Rocq Prover / The Rocq Development Team           *)
(*  v      *         Copyright INRIA, CNRS and contributors             *)
(* <O___,, * (see version control and CREDITS file for authors & dates) *)
(*   \VV/  **************************************************************)
(*    //   *    This file is distributed under the terms of the         *)
(*         *     GNU Lesser General Public License Version 2.1          *)
(*         *     (see LICENSE file for the text of the license)         *)
(************************************************************************)

(** The module reading of the statement report's closure: where a module's
    implementation is read, through functor applications, aliases and
    identity applications with the walk of [Mod_impl], and whether it is
    read through an application. [View_rule] reads with it, and it calls
    nothing of [View_rule]. *)

open Util
open Names
open Declarations
open Mod_declarations
open Field_index
open Closure_types

(* The fields of a module signature. An unapplied functor has none. *)
let fields_of_signature = function
  | NoFunctor struc -> struc
  | MoreFunctor _ -> raise Not_found

(* The root of [p], a library or a functor parameter, and the labels from
   it down to [p]. *)
let split_path p =
  let rec split p labs = match p with
    | MPdot (enclosing, lab) -> split enclosing (lab :: labs)
    | MPfile _ | MPbound _ -> p, labs
  in
  split p []

(* The path the labels [labs] give below [mp]. *)
let extend_path mp labs = List.fold_left (fun mp lab -> MPdot (mp, lab)) mp labs

(* The labels from [m] down to [p], where [p] is [m] or lies below it. *)
let labels_below m p =
  let rec below p labs =
    if ModPath.equal m p then Some labs
    else match p with
      | MPdot (enclosing, lab) -> below enclosing (lab :: labs)
      | MPfile _ | MPbound _ -> None
  in
  below p []

(* [Mod_impl.resolve]'s answer for the module at [mp]. Every question of
   where a module path leads asks this resolution: [link] and
   [Field_owner.resolve_path] compose it, and the walk calls [resolve_in]
   for applications on the path of a functor it reaches.

   A path is marked while its walk runs ([resolving]). Asking it again
   answers [No_body] and taints every enclosing computation. Within one
   outermost resolution, [pass.held] reuses those tainted answers, so each
   path is walked at most once. The run-wide [st.resolutions] keeps only
   answers computed without a taint ([Module_gate.keep_unless_tainted]).
   A refused path ([Module_gate.refused]) also answers [No_body] and taints
   its readers. A stop of [Mod_impl]'s walk answers [No_body] with its
   stopped flag, so the closure keeps the public declaration.

   Each [walk_of] starts with no resolution marks. Its tainted answer can
   therefore be reused by another [walk_of] in the same statement:
   [st.statement_resolutions] keeps that answer and its first refusal.
   Nested [resolve_in] calls never consult that table. Field results have
   their own statement table, whose admission and probes exclude dependence
   on the fields-computation stack ([fields_of_mp]). Neither table feeds
   the run-wide caches: every hit taints the reader and replays its first
   refusal only where no earlier refusal is recorded.

   With [-d statement-report-walk], computations print "walk <path>:
   <answer>, <n> steps"; a held or statement-table hit prints only
   "held <path>: an answer that rests on a stop". After an outermost walk
   returns, [resolve_outermost] resolves each module it answered that an
   expression implements, once, with no resolution marks. These diagnostic
   follow-ups restore the refusal record they found. Entries made inside
   them retain their own refusals for later ordinary readers. *)

(* What one outermost resolution keeps: [held], its tainted answers,
   [follow], the modules the flag resolves once it returns, and [depth],
   how many of its resolutions are under way inside one another. *)
type pass = {
  mutable held : walked ModPath.Map.t;
  mutable follow : ModPath.t list;
  mutable depth : int;
}

let fresh_pass () = { held = ModPath.Map.empty; follow = []; depth = 0 }

(* A resolution that [resolve_in] would start inside [Mod_impl.max_depth]
   others, with the modules whose resolutions are under way. *)
exception Deeper of ModPath.t * ModPath.Set.t

(* An answer taken again that rests on a taint, from [held] or from a
   statement table: its one line under the flag, "held <mp>: <why>", a
   prefix no other line of the flag starts with; a taint, so that no
   run-wide cache keeps what rests on it; and [refusal], the answer's own
   first refusal, recorded where none is recorded yet. *)
let reuse_statement st mp refusal =
  Mod_impl.debug_line "held" mp (fun () -> "an answer that rests on a stop");
  Module_gate.taint st;
  Module_gate.replay_refusal st refusal

let clear_statement_tables st =
  st.statement_resolutions <- ModPath.Map.empty;
  st.statement_fields <- ModPath.Map.empty

let probe st p =
  match st.field_probes with
  | Some probes -> probes := ModPath.Set.add p !probes
  | None -> ()

let inherit_probes st probes =
  match st.field_probes with
  | Some outer -> outer := ModPath.Set.union probes !outer
  | None -> ()

(* Whether the fields of [p], or of a prefix of it, are being computed
   ([st.computing]). *)
let rec being_computed st p =
  ModPath.Set.mem p st.computing
  || match p with
  | MPdot (enclosing, _) -> being_computed st enclosing
  | MPfile _ | MPbound _ -> false

(* Whether the walk [w] answers a module, or answers no body without
   stopping, and took no step. A zero-step [No_body] reached without
   stopping can leave an alias that [held_chain] reads; it is also plain
   as a prefix of a deeper path. An application that a declared module's
   type writes and the kernel does not check is not (rows of
   misc/statement_report_functor.sh):
   the walk of DA.Sub in F626 and F627 reads the identity application
   DA's type writes there, which reaches a module, and answers [No_body]
   in the steps it took ([Mod_impl.manifest_copy]); DB.Sub (F628, F629) is
   an application of a functor with a body, which the walk reads as a
   copy. So the held chains of XS and XBS (F635, F636) pass through
   neither. The walks of X and XB in F637 and F638 take no step, since on
   a walk that has taken no step when the lookup starts the declared
   fallback reads no application that a declared type writes (its rule is
   stated at [Mod_impl.declared_link_at]). The chain then followed is the
   alias that the kernel's strengthening or the type holds. A stopped walk
   supplies no declaration evidence, even at zero steps. No application the
   walk reads, an identity application included, is plain:
   [Mod_impl.resolve] takes a step when it applies a functor. *)
let plain_walk w =
  match w.answer with
  | Mod_impl.Module _ -> not w.applied
  | Mod_impl.No_body -> not w.applied && not w.halted
  | Mod_impl.Functor_body _ -> false

let rec resolution st mp = (walk_of st mp).answer

(* [resolution]'s walk for [mp], with its facts (whether it applied a
   functor or stopped): from [st.resolutions], else from
   [st.statement_resolutions], replaying the entry's refusal, else computed
   with nothing marked, in a [pass] of its own; a tainted answer then enters
   [st.statement_resolutions] with its own first refusal. The precondition
   module_reading.mli states holds here: no resolution mark is active, and
   the walk's nested reads go through [resolve_in]. *)
and walk_of st mp =
  if not (ModPath.Set.is_empty st.resolving) then
    CErrors.anomaly (Pp.str "a module walk started with active resolution marks");
  match ModPath.Map.find_opt mp st.resolutions with
  | Some w -> w
  | None ->
    match ModPath.Map.find_opt mp st.statement_resolutions with
    | Some { walk; walk_refusal } ->
      reuse_statement st mp walk_refusal;
      walk
    | None ->
      let w, walk_refusal = Module_gate.capture_refusal st (fun () ->
          if CDebug.get_flag Mod_impl.walk_debug_flag then
            resolve_outermost st (ref (ModPath.Set.singleton mp)) mp
          else resolve_in st (fresh_pass ()) mp)
      in
      if not (ModPath.Map.mem mp st.resolutions) then
        st.statement_resolutions <-
          ModPath.Map.add mp { walk = w; walk_refusal } st.statement_resolutions;
      w

(* [mp] resolved with nothing marked, in a [pass] of its own; then, with the
   flag, each module that one of its resolutions answered and that an
   expression implements, unless [followed] holds it already. A refusal met
   by those follow-ups taints what they read, so that no run-wide cache
   keeps it, and the record is given back as it was, since without the flag
   they do not run; an entry of a statement table made in them keeps its
   own refusal and gives it to a later ordinary read ([reuse_statement]). *)
and resolve_outermost st followed mp =
  let pass = fresh_pass () in
  let w = resolve_in st pass mp in
  Module_gate.restoring_refusal st (fun () ->
      List.iter (fun s ->
          if not (ModPath.Set.mem s !followed) then begin
            followed := ModPath.Set.add s !followed;
            if algebraic st s then ignore (resolve_outermost st followed s : walked)
          end)
        (List.rev pass.follow));
  w

(* [mp] resolved in [pass]. A walk asks the resolution of the modules on
   the path of each functor it applies ([Mod_impl.copy_verdict]), and a
   chain of applications whose functors lie in one another's results asks
   them inside one another, as deep as the chain is long, which a library
   can make longer than the stack holds (row S63). So a resolution that
   would start inside [Mod_impl.max_depth] others is not started there:
   the outermost one gives up, resolves that module first, with the same
   resolutions under way, so that it gets the answer it would have got
   there, and starts again, finding it kept. *)
and resolve_in st pass mp =
  if pass.depth > 0 then resolve_nested st pass mp
  else
    let rec settle () =
      match resolve_nested st pass mp with
      | w -> w
      | exception Deeper (q, under_way) ->
        let outer = st.resolving in
        st.resolving <- under_way;
        Fun.protect ~finally:(fun () -> st.resolving <- outer)
          (fun () -> ignore (resolve_in st pass q : walked));
        settle ()
    in
    settle ()

and resolve_nested st pass mp =
  let walk_line mp answer steps =
    Mod_impl.debug_line "walk" mp (fun () -> Printf.sprintf "%s, %d steps" (answer ()) steps)
  in
  let halt = { answer = Mod_impl.No_body; applied = false; halted = true } in
  match ModPath.Map.find_opt mp st.resolutions with
  | Some w -> w
  | None ->
  match ModPath.Map.find_opt mp pass.held with
  | Some w -> reuse_statement st mp None; w
  | None when ModPath.Set.mem mp st.resolving ->
    walk_line mp (fun () ->
        "stop: the module " ^ ModPath.to_string mp
        ^ ", whose resolution it is already reading: the resolutions form a cycle") 0;
    Module_gate.taint st;
    halt
  | None when Module_gate.refused st mp -> halt
  | None ->
    if pass.depth >= Mod_impl.max_depth then raise (Deeper (mp, st.resolving));
    pass.depth <- pass.depth + 1;
    Fun.protect ~finally:(fun () -> pass.depth <- pass.depth - 1) @@ fun () ->
    Module_gate.keep_unless_tainted
      ~tainted:(fun w -> pass.held <- ModPath.Map.add mp w pass.held)
      st (fun () ->
          st.resolving <- ModPath.Set.add mp st.resolving;
          let r, steps, stopped, answer =
            Fun.protect ~finally:(fun () -> st.resolving <- ModPath.Set.remove mp st.resolving)
              (fun () ->
                 match Mod_impl.resolve ~route:st.reads_application
                         (fun p -> (resolve_in st pass p).answer) st.env mp with
                 | r, steps ->
                   r, steps, false, (fun () -> match r with
                       | Mod_impl.Module { path; _ } -> "module " ^ ModPath.to_string path
                       | Mod_impl.Functor_body _ -> "functor body"
                       | Mod_impl.No_body -> "no body")
                 | exception Mod_impl.Stop { at; why; steps } ->
                   Mod_impl.No_body, steps, true,
                   (fun () -> "stop: " ^ Pp.string_of_ppcmds at ^ ", " ^ Pp.string_of_ppcmds why))
          in
          walk_line mp answer steps;
          (match r with
           | Mod_impl.Module { path; _ } when CDebug.get_flag Mod_impl.walk_debug_flag ->
             pass.follow <- path :: pass.follow
           | Mod_impl.Module _ | Mod_impl.Functor_body _ | Mod_impl.No_body -> ());
          { answer = r; applied = steps > 0; halted = stopped })
      (fun w -> st.resolutions <- ModPath.Map.add mp w st.resolutions)

(* [Mod_impl.implementation] at [mp], cached for the state where no taint
   counted while it was computed ([Module_gate.keep_unless_tainted]): the
   fields of the structure the walk reads as the implementation of the
   module at [mp], where it reads it inside an application, or of the
   result type of a functor declared with no body that [mp] applies,
   substituted as [fields_of_mp] substitutes a functor body ([None]
   elsewhere); the modules the terms of the structure it reads at [mp]
   were typed inside, found where it is declared; each argument bound to a
   non-functor parameter those terms were typed against; and the origin of
   what it reads. Its walk makes the copy decisions of the applications it
   reads from this reading's resolutions, through [resolve_in] in a pass
   of its own:
   [walk_of]'s debug follow-ups read modules through
   [lookup_module_in_impl], which asks [implementation] again, so they
   would lead a module whose fields cannot be read back into its own
   implementation while that is computed. [None] and none where the walk
   stops, and, kept for no state, where [mp] is refused
   ([Module_gate.refused]). *)
and implementation st mp =
  match ModPath.Map.find_opt mp st.bodies with
  | Some found -> found
  | None when Module_gate.refused st mp -> Mod_impl.no_implementation
  | None ->
    let pass = fresh_pass () in
    let resolved p = (resolve_in st pass p).answer in
    Module_gate.keep_unless_tainted st (fun () ->
        match Mod_impl.implementation ~route:st.reads_application resolved st.env mp with
        | { Mod_impl.struc; _ } as found ->
          { found with Mod_impl.struc =
                         Option.map (fun (structure, subst) ->
                             index_fields
                               (Mod_declarations.subst_structure Mod_declarations.subst_dom_codom
                                  subst mp structure))
                           struc }
        | exception Mod_impl.Stop _ -> Mod_impl.no_implementation)
      (fun found -> st.bodies <- ModPath.Map.add mp found st.bodies)

and body_fields st mp = (implementation st mp).Mod_impl.struc

(* As vernac/assumptions.ml does with upstream Rocq's fix of #22533,
   which this tree's Print Assumptions does not carry: a module whose parent's
   implementation cannot be read is taken from the environment, which holds
   its signature, unless the walk reads that parent inside an application
   ([body_fields]): then it is the module that implementation holds. A
   parent whose fields can be read but do not declare the label does not
   go on to [body_fields], as [View_rule.in_impl] does for a field: the
   module is one the parent's type hides, such as the sibling M0 that Sub
   names in a sealed module (Sub := M0, or Sub := Id0 M0), and the
   environment holds none there, so [fields_of_mp] gives up on Sub, and
   [View_rule.in_impl] reads the field in the walk's implementation of Sub
   itself. [body_fields]'s M0 would instead be a module of its own,
   strengthened into Sub as the source of an alias, which names M0's
   objects otherwise: rows F69 and F72 would change.
   Beside the module, its origin ([Mod_impl.origin]), which [Mod_impl]
   makes and this reading takes from it: the origin [fields_at] read the
   parent's fields under ([Mod_impl.answer_origin] of the walk's answer for
   a parent implemented by an expression, [Mod_impl.entry_origin] for
   another), the origin of the implementation [body_fields] reads, or
   that of the environment's entry ([Mod_impl.environment_entry]). It
   decides whether an alias leads ([Mod_impl.leads]) and whether an
   entry is a manifest that the kernel does not check.
   Where the environment holds an entry at [mp] and it is the kernel's own
   text of a seal, the module that a declared module's own type gives
   there, where the walk reaches that declared module through an
   implementation, is taken instead, with its origin, unless the
   same-module rule refuses [mp] ([Module_gate.refused]):
   [Declare Module D : DT] written in the implementation of
   [Outer : OuterT] makes [Outer.D.Sub.In] the one [DT] gives, not
   [OuterT]'s. A module the environment does not hold, such as the
   sibling M0 above, is not found, whatever the walk reaches there. *)
and lookup_module_in_impl st mp = match mp with
  | MPfile _ | MPbound _ -> Environ.lookup_module mp st.env, Mod_impl.root_origin mp
  | MPdot (mp', lab) ->
    let found = match fields_at st mp' with
      | { index; below } -> Option.map (fun mb -> mb, below) (find_module index lab)
      | exception Not_found ->
        let impl = implementation st mp' in
        Option.bind impl.Mod_impl.struc (fun fields ->
            Option.map (fun mb -> mb, impl.Mod_impl.origin) (find_module fields lab))
    in
    let (_, origin) as found = match found with
      | Some found -> found
      | None ->
        Mod_impl.environment_entry st.env mp ~admitted:(fun () -> not (Module_gate.refused st mp))
    in
    Mod_impl.check_origin ~route:(Some st.reads_application) mp Mod_impl.Lookup_reading origin;
    found

(* The fields of the implementation of the module at [mp]. A module
   implemented by an expression is read by [Mod_impl.resolve], whose walk
   has the bounds and the stops of the -o summary's:
   - an expression that reaches a module that is not a functor, [source],
     gives [source]'s signature strengthened into [mp]
     ([Modops.strengthen_and_subst_module_body]): a field it leaves without
     a body becomes an edge to [source]'s field, and each submodule becomes
     an alias of [source]'s submodule, which this function then reads in
     turn. [source] is what [Mod_impl.resolve] answers: the target of an
     alias or of a chain of them, the argument an identity functor is
     applied to, a target that no implementation leads to, such as a module
     under a declared module, and, for such a submodule alias, the submodule
     where the walk finds it declared.
     [source] is read as [lookup_module_in_impl] reads it (in the body of
     the application [mp] lies in, if it lies in one, as
     vernac/assumptions.ml reads it), except where [mp] lies under no
     application and [source] lies below a module whose fields the current
     reading takes from a functor's body, or has none of, or below a module
     the walk answers with another, where the path that other module gives
     lies below such a module: there [source] is the module the
     environment declares at [source], or at the path that other module
     gives ([declared_under_application]), or, where the environment holds
     no module on the way, the module [lookup_module_in_impl] reads at
     [source]; a field that module leaves without a body is an edge to the
     field at the path it was found at, which the closure reads through
     [Mod_impl.resolve]. Outside that exception, where no application is
     read on the way, an alias read at [source] is followed to the end of
     its chain ([chain_source]);
   - one that applies a functor with a body gives that body, with each
     parameter bound to its argument and the functor's path renamed to
     [mp], as vernac/assumptions.ml reads it; the resolvers of the body's
     modules are renamed too, so that a module of the body can be the
     [source] of an alias in it;
   - one that reads no body, or a walk that stops, gives no fields
     ([Not_found]): the caller then keeps the public declaration; except
     where the walk answers no body in no step and this reading holds [mp]
     as an alias read under no application, whose chain gives the fields
     ([held_chain]).
   Fields asked again while they are computed ([st.computing]), which only
   a crafted library leads to, are none there ([Not_found]): [mp] repeats
   on its own path, a refusal of the same-module rule
   ([Module_gate.refuse]). Fields that cannot be read are an answer as
   fields are ([None] in both tables), so a module below one that has none
   does not read it again: fields are kept for the state where no taint
   counted while they were computed ([Module_gate.keep_unless_tainted]).
   A tainted result may enter [statement_fields] only if [stack_events]
   did not change. Its probes include this miss, each nested miss and
   [alias_end] target, and every nested computation's or hit's probes.
   A statement-table hit is valid only when none is at or below a module
   being computed. It taints the reader and replays its first refusal. *)
and fields_of_mp st mp = (fields_at st mp).index

(* The origin of the entries of [fields_of_mp]'s fields. *)
and fields_origin st mp = (fields_at st mp).below

(* [fields_of_mp]'s fields, with the origin of each module they declare,
   kept together in both tables. *)
and fields_at st mp =
  let answer = function Some read -> read | None -> raise Not_found in
  match ModPath.Map.find_opt mp st.fields with
  | Some kept -> answer kept
  | None ->
    probe st mp;
    match ModPath.Map.find_opt mp st.statement_fields with
    | Some { read; fields_refusal; probes }
      when ModPath.Set.for_all (fun p -> not (being_computed st p)) probes ->
      inherit_probes st probes;
      reuse_statement st mp fields_refusal;
      answer read
    | found ->
      (* With the flag, a kept entry not taken prints "table <mp>: the kept
         fields rest on <probe>, at or below a module whose fields are being
         computed", for the least such probe, which the guard above found. *)
      Option.iter (fun { probes; _ } ->
          Mod_impl.debug_line "table" mp (fun () ->
              "the kept fields rest on "
              ^ ModPath.to_string (ModPath.Set.min_elt (ModPath.Set.filter (being_computed st) probes))
              ^ ", at or below a module whose fields are being computed"))
        found;
      if ModPath.Set.mem mp st.computing then begin
        Module_gate.refuse st (Fields_again mp);
        raise Not_found
      end;
      let events = st.shared.stack_events in
      (* The computation has a probe collector of its own, which starts with
         [mp], and marks [mp] as being computed; on every exit, an exception
         included, the mark is removed and the collector around it is
         restored and given these probes. *)
      let outer = st.field_probes in
      let probes = ref (ModPath.Set.singleton mp) in
      st.field_probes <- Some probes;
      st.computing <- ModPath.Set.add mp st.computing;
      Fun.protect ~finally:(fun () ->
          st.computing <- ModPath.Set.remove mp st.computing;
          st.field_probes <- outer;
          inherit_probes st !probes)
      @@ fun () ->
      let admit (read, fields_refusal) =
        if Int.equal events st.shared.stack_events then
          st.statement_fields <-
            ModPath.Map.add mp { read; fields_refusal; probes = !probes } st.statement_fields
      in
      answer (fst (Module_gate.keep_unless_tainted ~tainted:admit st
                     (fun () -> Module_gate.capture_refusal st (fun () ->
                          match read_fields st mp with
                          | read -> Some read
                          | exception Not_found -> None))
                     (fun (read, _) -> st.fields <- ModPath.Map.add mp read st.fields)))

(* The fields of [mp] that [fields_at] computes where neither of its
   tables answers, read as the comment of [fields_of_mp] says, and the
   origin of a module they declare, beneath [mp]'s own origin
   ([Mod_impl.beneath]), so that an untrusted origin is never cleared: for
   a module implemented by an expression, the walk's answer's
   ([Mod_impl.answer_origin]), and where the answer is a module whose
   signature is strengthened into [mp], the origin that module's own entry
   gives its fields, as the walk reads them at the end of the chain;
   else the one [Mod_impl.entry_origin] gives below [mp]'s own entry. A
   structure ascribed a type is read in its body where [Mod_impl] gives
   that body for [mp]'s origin ([Mod_impl.sealed_body]), else in its
   type. *)
and read_fields st mp =
  let (mb, origin) as entry = lookup_module_in_impl st mp in
  let fields, below =
    match Mod_impl.read_entry mb with
    | Mod_impl.Expr _ ->
      let w = walk_of st mp in
      let answer = Mod_impl.answer_origin w.answer in
      (match w.answer with
       | Mod_impl.Module { path = source; _ } ->
         let declared =
           if under_application st mp then None else declared_under_application st source
         in
         let source, source_mb = match declared with
           | Some declared -> declared
           | None -> chain_source st mp w source
         in
         let alias = Modops.strengthen_and_subst_module_body source source_mb mp false in
         (* The entries strengthened into [mp] are [source]'s, read where the
            walk reads them, at the end of the chain: their origin is the one
            [source]'s own entry gives its fields, under the answer's where
            that is untrusted, and under [mp]'s own. *)
         let source_origin = match lookup_module_in_impl st source with
           | _, source_origin -> Mod_impl.entry_origin source_origin source_mb
           | exception Not_found -> answer
         in
         fields_of_signature (mod_type alias),
         Mod_impl.beneath origin (Mod_impl.beneath answer source_origin)
       | Mod_impl.Functor_body { structure; subst; _ } ->
         Mod_declarations.subst_structure Mod_declarations.subst_dom_codom subst mp structure,
         Mod_impl.beneath origin answer
       | Mod_impl.No_body -> held_chain st mp w entry, Mod_impl.beneath origin answer)
    | Mod_impl.Ascribed sealed ->
      let fields = match Mod_impl.read_sealed ~route:st.reads_application origin mp mb sealed with
        | Some body -> fields_of_signature (Modops.annotate_struct_body body (mod_type mb))
        | None -> fields_of_signature (mod_type mb)
      in
      fields, Mod_impl.entry_origin origin mb
    | Mod_impl.Plain _ | Mod_impl.Declared_module ->
      fields_of_signature (mod_type mb), Mod_impl.entry_origin origin mb
  in
  { index = index_fields fields; below }

(* Whether the module at [mp], as [lookup_module_in_impl] gives it, is
   implemented by an expression. *)
and algebraic st mp =
  match Mod_impl.read_entry (fst (lookup_module_in_impl st mp)) with
  | Mod_impl.Expr _ -> true
  | Mod_impl.Ascribed _ | Mod_impl.Plain _ | Mod_impl.Declared_module -> false
  | exception Not_found -> false

(* Whether the walk of the module at [p] is plain ([plain_walk]). A path
   that no walk has resolved yet is resolved here first ([walk_of]), so no
   missing entry is read as evidence; the facts come from the walk, whether
   or not its answer was kept. *)
and walked_plain st p = plain_walk (walk_of st p)

(* Whether each strict prefix of [p], from the root down, as
   [lookup_module_in_impl] gives it, is a library, a structure or a declared
   module, or is implemented by an expression whose own walk is plain
   ([walked_plain]); a functor parameter at the root is not. A prefix [A]
   whose walk answers, in no step, a module that an application implements
   ([A := App] with [App := F X]) passes here: the link that reads below it
   then leads into that module, whose walk took steps. *)
and plain_prefixes st = function
  | MPdot (enclosing, _) ->
    plain_prefixes st enclosing
    && (match Mod_impl.read_entry (fst (lookup_module_in_impl st enclosing)) with
        | Mod_impl.Expr _ -> walked_plain st enclosing
        | Mod_impl.Ascribed _ | Mod_impl.Plain _ | Mod_impl.Declared_module -> true
        | exception Not_found -> false)
  | MPfile _ -> true
  | MPbound _ -> false

(* The module that [fields_of_mp] strengthens into [mp], whose walk [w]
   answers [source], with its module, where [declared_under_application] gives
   none: [source] as [lookup_module_in_impl] reads it, except where nothing
   on the way to [mp] or to [source] is read through a functor application,
   an identity application included (the walk of [mp] and of every prefix
   of the two paths that an expression implements is plain: [plain_walk],
   [plain_prefixes]), and the module read at [source] is an
   alias: there it is the module at the end of that alias's chain
   ([alias_end]), as [Earlier] reads it. [under_application] does not serve
   for the test: it follows an identity application as an alias
   ([ends_at_application]). [Mod_impl.resolve] can stop at a module the
   environment declares, such as [M2.Sub1.Sub0] below a sealed alias
   [M2 : MT1 := M1], where this reading holds the alias that strengthening
   [M1.Sub1] into [M2.Sub1] made of [M1.Sub1.Sub0]: strengthening that alias
   names the end's objects under the alias's path ([M2.Sub1.f0], a second
   declaration of [M1.Sub1.f0]), and strengthening the end names them as
   [Earlier] does ([M1.Sub1.f0]; rows F596 and F597 of
   misc/statement_report_functor.sh). Where an application is read on the
   way, [source] is strengthened as this reading holds it (row F598); the
   rule is decided for each alias, so one closure can read both ways (row
   F599). *)
and chain_source st mp w source =
  let (source_mb, _) as entry = lookup_module_in_impl st source in
  if plain_walk w && plain_prefixes st mp && plain_prefixes st source then
    Option.default (source, source_mb)
      (alias_end st (ModPath.Set.singleton source) source entry)
  else source, source_mb

(* The fields of [mp], implemented by the expression of its [entry], whose
   walk [w] answers no body: where that walk is plain ([plain_walk]), [mp]'s
   prefixes read no application ([plain_prefixes]) and this reading holds
   [mp] as an alias, the fields of the end of that alias's chain
   ([alias_end]) strengthened into [mp], as [Earlier] reads them; else none
   ([Not_found]), and the caller keeps the public declaration. *)
and held_chain st mp w entry =
  let found =
    if plain_walk w && plain_prefixes st mp then
      alias_end st (ModPath.Set.singleton mp) mp entry
    else None
  in
  match found with
  | Some (source, source_mb) ->
    let alias = Modops.strengthen_and_subst_module_body source source_mb mp false in
    fields_of_signature (mod_type alias)
  | None -> raise Not_found

(* The end of the chain of aliases that implements the module at [p], whose
   entry and origin [lookup_module_in_impl] gives, with its module, as
   [lookup_module_in_impl] gives each module of the chain, and as [Earlier]
   follows it: the first module that no expression implements. Each link
   leads to a path met nowhere before on the chain ([seen]), whose prefixes
   read no application ([plain_prefixes]) and where a module that is not a
   functor is found. A link of a type's text is followed only where the
   alias leads ([Mod_impl.leads]). A link to a path that is, or lies below, a module
   whose fields are being computed ([being_computed]) is not followed: it
   leads back into a module being read, which only a crafted library
   holds, and its lookup would refuse that module. Leaving that link
   depends on the computation stack, so it taints the enclosing computation:
   neither the fallback fields nor anything resting on them may be cached.
   It records no refusal, since the link is left before the lookup (K7).
   [None] where the entry is no alias, or the chain leaves those links, or
   ends at an application:
   [chain_source] then strengthens the source as it holds it; [held_chain]
   raises [Not_found]. The next link is a tail call: the handler of the
   lookup covers the lookup alone. *)
and alias_end st seen p (mb, origin) =
  match Mod_impl.read_entry mb with
  | Mod_impl.Expr (MENoFunctor (MEident target))
    when not (ModPath.Set.mem target seen)
         && Mod_impl.leads ~route:st.reads_application origin p mb ->
    probe st target;
    if being_computed st target then begin
      Module_gate.stack_dependent st; None
    end
    else if not (plain_prefixes st target) then None
    else
    (match lookup_module_in_impl st target with
     | exception Not_found -> None
     | (mb, _) as entry ->
       match mod_type mb, Mod_impl.read_entry mb with
       | NoFunctor _, Mod_impl.Expr _ -> alias_end st (ModPath.Set.add target seen) target entry
       | NoFunctor _, (Mod_impl.Ascribed _ | Mod_impl.Plain _ | Mod_impl.Declared_module) ->
         Some (target, mb)
       | MoreFunctor _, _ -> None)
  | Mod_impl.Expr _ | Mod_impl.Ascribed _ | Mod_impl.Plain _ | Mod_impl.Declared_module -> None

(* Whether the module at [mp], followed through its aliases and identity
   applications, ends at a functor application, with or without a body, or
   where the walk stops: a module implemented by an expression that
   [Mod_impl.resolve] answers with a functor body, no body or a stop, or
   with another module that does so in turn. A module that no expression
   implements, such as a structure or a declared module, ends at none. A
   cycle of such answers, which only a crafted library holds, counts as an
   application. *)
and ends_at_application st mp =
  let rec follow seen mp =
    algebraic st mp
    && (ModPath.Set.mem mp seen
        || match resolution st mp with
        | Mod_impl.Module { path = s; _ } -> follow (ModPath.Set.add mp seen) s
        | Mod_impl.Functor_body _ | Mod_impl.No_body -> true)
  in
  follow ModPath.Set.empty mp

(* Whether a strict prefix of [mp] ends at an application
   ([ends_at_application]). *)
and under_application st = function
  | MPdot (enclosing, _) -> at_or_under_application st enclosing
  | MPfile _ | MPbound _ -> false

(* Whether [mp] or a strict prefix of it ends at an application. *)
and at_or_under_application st mp = ends_at_application st mp || under_application st mp

(* The module at [source] as the environment declares it, with the path it
   is declared at, where a strict prefix of [source] is a module
   implemented by an expression that [Mod_impl.resolve] answers with a
   functor body, no body or a stop: an application, or a module the walk
   finds in an application's body, from which the current reading would
   take the modules below it. The module just below the shortest such
   prefix is the environment's, and each module below that is the one its
   enclosing module's own fields declare, as [Mod_impl] reads that
   module's entry by its origin: a sealed structure's implementation
   included, but the kernel's own text of its type where that is all the
   environment holds of it ([Mod_impl.sealed_body]), such as a sealed
   submodule a functor's result type writes with a body of its own; or,
   where the enclosing module is implemented by an expression or does not
   declare it, the environment's. A prefix met before such a prefix, from
   the root down, that the walk answers with another module, such as an
   alias, an identity application or an application that reaches a module,
   is replaced by that module, and the path so given is read the same way:
   the module at [source] is the one at that path, as the walk reads that
   prefix. On the way, no module of an application's body is taken as the
   walk reads it, only as the environment holds it. [None] where no prefix
   is such a module, where the environment holds no module on the way, and
   where a path given so has been read already. *)
and declared_under_application st source =
  let environment mp = match Environ.lookup_module mp st.env with
    | mb -> Some (mb, Mod_impl.environment_origin st.env mp)
    | exception Not_found -> None
  in
  let rec below mp (mb, origin) = function
    | [] -> Some mb
    | lab :: labs ->
      let structure = match mod_type mb, Mod_impl.read_entry mb with
        | NoFunctor struc, Mod_impl.Ascribed sealed ->
          Some (Option.default struc
                  (Mod_impl.read_sealed ~route:st.reads_application origin mp mb sealed))
        | NoFunctor struc, (Mod_impl.Plain _ | Mod_impl.Declared_module) -> Some struc
        | NoFunctor _, Mod_impl.Expr _ | MoreFunctor _, _ -> None
      in
      let mp = MPdot (mp, lab) in
      let declared = Option.bind structure (List.find_map (fun (l, field) -> match field with
          | SFBmodule mb when Id.equal l lab -> Some (mb, Mod_impl.entry_origin origin mb)
          | SFBmodule _ | SFBconst _ | SFBmind _ | SFBrules _ | SFBmodtype _ -> None))
      in
      match declared with
      | Some found -> below mp found labs
      | None -> Option.bind (environment mp) (fun found -> below mp found labs)
  in
  let rec read seen source =
    let rec scope mp = function
      | [] -> None
      | lab :: labs ->
        let child = MPdot (mp, lab) in
        if not (algebraic st mp) then scope child labs
        else match resolution st mp with
          | Mod_impl.Functor_body _ | Mod_impl.No_body ->
            Option.bind (environment child) (fun found ->
                Option.map (fun mb -> source, mb) (below child found labs))
          | Mod_impl.Module { path = target; _ } ->
            let given = extend_path target (lab :: labs) in
            if ModPath.Set.mem given seen then None
            else read (ModPath.Set.add given seen) given
    in
    let root, labs = split_path source in
    scope root labs
  in
  read (ModPath.Set.singleton source) source

(* One link of the reading of the module at [p], as its expression names
   it, [p] taken as [lookup_module_in_impl] gives it, with its [origin]: an
   alias leads to the path it names, which the walk can follow further to a
   module outside every application, as [Sub := A] in a functor's body
   leads [C := R.Sub] to the argument of [R], where the alias leads
   ([Mod_impl.leads]); an application,
   and an alias of a type's text that the kernel does not link, which says
   nothing of the implementation there, to the module [Mod_impl.resolve]
   says it reaches ([Source]), or is one where [Mod_impl.resolve] answers
   it with a functor body, no body or a stop ([Application]); a module that
   no expression implements, that is not found, whose entry decides its
   module where it stands ([Mod_impl.stands_alone]: an alias or identity
   application of a copy's hidden body, whose resolver is the copied
   functor's), or whose link reaches a module below a copy, which confirms
   nothing ([Module C : MT := R.K] with [R] a copy is decided at [C], and
   [R.K]'s reach is read beside it), leads nowhere. *)
type link = Source of ModPath.t | Application | No_link

let link_of st ~route p ~origin mb =
  let below_copy t = match lookup_module_in_impl st t with
    | _, o -> Mod_impl.stands_alone o
    | exception Not_found -> false
  in
  match Mod_impl.read_entry mb with
  | Mod_impl.Expr (MENoFunctor (MEident target)) when Mod_impl.leads ~route origin p mb ->
    if below_copy target then No_link else Source target
  | Mod_impl.Expr _ when Mod_impl.stands_alone origin -> No_link
  | Mod_impl.Expr _ ->
    (match resolution st p with
     | Mod_impl.Module { origin = o; _ } when Mod_impl.stands_alone o -> No_link
     | Mod_impl.Module { path = s; _ } -> Source s
     | Mod_impl.Functor_body _ | Mod_impl.No_body -> Application)
  | Mod_impl.Ascribed _ | Mod_impl.Plain _ | Mod_impl.Declared_module -> No_link

let link st p =
  try
    let mb, origin = lookup_module_in_impl st p in
    link_of st ~route:st.reads_application p ~origin mb
  with Not_found -> No_link

(* What [through_application] still has to do with the answer of the module
   it is reading: [After_own (seen, p)], decide [p] from the answer of its own
   link, reading its enclosing module with [seen] where that answer is no;
   [Record p], record the answer for [p]. A heap list of these stands for
   the OCaml stack of a recursion that follows one link after another. *)
type through_frame =
  | After_own of ModPath.Set.t * ModPath.t
  | Record of ModPath.t

(* Whether the implementation of the module at [p] is read through a functor
   application: [p] is at or under one, or is an alias, an identity
   application or a chain of them whose source lies at or under one, or lies
   below such a module. So a module below an alias whose source lies under an
   application is read through that application too: [C.x] with [C := R.Sub],
   [R := F A] and [Sub := X] in [F]'s body, although [C]'s link and [C.x]'s,
   followed to their end, reach [A] and [A.x]. A link that leads back to a
   module the chain has already followed, a cycle that only a crafted library
   holds, counts as an application there, as [Mod_impl.resolve] stops on it.
   The answer is kept for [p] and for each module the chain reaches on the
   way: [View_rule.reference_views] asks it of the module of each reference
   it reads, and a chain of n aliases asked link by link would otherwise be
   followed again from each link, n^2/2 links in all. The answers computed
   on the way are collected privately and kept together, only from a
   computation for [p] that met no taint ([Module_gate.keep_unless_tainted]
   around the whole of it) and no link back to a module of [seen]
   ([cycled]): each answer of such a computation rests on links alone, the
   ones its module asked alone follows too. The reading of a module is its
   own link first ([own]), then, where that link is no application, its
   enclosing module, which is read with the same [seen]; a link's source is
   read with [seen] and the module itself. [eval], [own] and [apply] call
   one another only in tail position and keep what is left to do in a list
   of [through_frame]s: heap continuation storage is linear in the modules
   read, with no OCaml-stack growth from these mutual traversal calls. *)
let through_application st p =
  let passed = ref [] in
  let cycled = ref false in
  let record p found = passed := (p, found) :: !passed in
  let rec eval seen p k =
    match ModPath.Map.find_opt p st.applications with
    | Some found -> apply found k
    | None -> own seen p (After_own (seen, p) :: k)
  and own seen p k =
    if ModPath.Set.mem p seen then begin cycled := true; apply true k end
    else match link st p with
      | Source target -> eval (ModPath.Set.add p seen) target k
      | Application -> apply true k
      | No_link -> apply false k
  and apply found = function
    | [] -> found
    | After_own (seen, p) :: k ->
      if found then begin record p true; apply true k end
      else
        (match p with
         | MPdot (enclosing, _) -> eval seen enclosing (Record p :: k)
         | MPfile _ | MPbound _ -> record p false; apply false k)
    | Record p :: k -> record p found; apply found k
  in
  match ModPath.Map.find_opt p st.applications with
  | Some found -> found
  | None ->
    Module_gate.keep_unless_tainted st (fun () -> eval ModPath.Set.empty p [])
      (fun _ ->
         if not !cycled then
           List.iter (fun (q, found) -> st.applications <- ModPath.Map.add q found st.applications)
             !passed)

(* The declared type of a field that a copy's text leaves without a body,
   read in an application of that copy or below one, with the copy's
   substitution, which only [copied_field] applies. The index holds the
   type itself, so there is no second lookup. *)
let copy_leaves st kn =
  let mp, lab = KerName.repr (Constant.user kn) in
  let rec leaves labs text = match labs with
    | [] -> Id.Map.find_opt lab text.Mod_impl.bodiless
    | l :: labs -> Option.bind (Id.Map.find_opt l text.Mod_impl.below) (leaves labs)
  in
  let rec up labs = function
    | MPfile _ | MPbound _ -> None
    | MPdot (enclosing, l) as p ->
      let found =
        if not (algebraic st p) then None
        else match resolution st p with
          | Mod_impl.Functor_body { copy = Some { Mod_impl.text; text_subst }; _ } ->
            Option.map (fun typ -> text_subst, typ) (leaves labs text)
          | Mod_impl.Functor_body { copy = None; _ } | Mod_impl.Module _ | Mod_impl.No_body ->
            None
      in
      match found with Some _ -> found | None -> up (l :: labs) enclosing
  in
  up [] mp

(* Only this field's type is substituted, with the copy text's own
   parameter identities, which can differ from the hidden implementation's. *)
let copied_field st kn =
  Option.map (fun (subst, typ) -> Mod_subst.subst_mps subst typ) (copy_leaves st kn)

let leaves_copied st kn = Option.has_some (copy_leaves st kn)

(* The module whose reach a constant read below [p] adds beside itself,
   where the entry of [p], as [lookup_module_in_impl] gives it, is an
   unchecked manifest of a declared module's own type that decides no
   module but names one ([Mod_impl.manifest_module]); kept for each module
   path ([st.manifest_targets]) unless a taint counted, so that the
   constants of a module read it once. Below a copy the walk itself reads
   the hidden body for what it reaches. *)
let manifest_target st p =
  match ModPath.Map.find_opt p st.manifest_targets with
  | Some target -> target
  | None ->
    Module_gate.keep_unless_tainted st (fun () ->
        match let mb, origin = lookup_module_in_impl st p in
          Mod_impl.manifest_module ~route:st.reads_application (resolution st) st.env
            origin p mb with
        | found -> Option.bind found fst
        | exception Not_found -> None)
      (fun target -> st.manifest_targets <- ModPath.Map.add p target st.manifest_targets)

(* The constant [kn] read at what the nearest manifest on its module's path
   reaches ([manifest_target]): [Y.K.c] for [P.M.K.c] where [P.M] is the
   manifest [M : MT := Y] or [M : MT := Id Y]. *)
let nearest_field st kn =
  let mp, lab = KerName.repr (Constant.user kn) in
  let rec up rest = function
    | MPfile _ | MPbound _ -> None
    | MPdot (enclosing, l) as p ->
      match manifest_target st p with
      | Some target -> Some (Constant.make1 (KerName.make (extend_path target rest) lab))
      | None -> up (l :: rest) enclosing
  in
  up [] mp

(* The path the reading of the module path [mp] reaches through every link
   it follows, the kernel's included, and through every unchecked manifest
   of a declared module's own type that it passes on the way
   ([Mod_impl.manifest_module]), to what that manifest reaches: [R.Sub.N]
   with [Sub := D2.K] or [Sub := Id D2.K] reaches [D2.K] where [D2]'s type
   writes [K : MT := Y], and goes on to [Y.N]. It reads where a manifest's
   reach lies, so that the closure adds that reach beside the parameter
   ([manifest_fields]); it decides no module. A link to a path of [seen],
   which only a crafted library holds, is not followed, and the answer,
   with every answer resting on it, then depends on [seen], so it is kept
   for no path; any other answer is kept for each module path
   ([st.manifest_reached]) unless a taint counted, so that the constants of
   a module, and the modules along one chain of aliases, are read once.
   With the path it gives whether the reading passed such a manifest: a
   path reached through links alone names the same declaration, which
   [manifest_fields] does not add. The second value says whether [seen]
   cut the answer. *)
let rec manifest_reached st seen mp =
  match ModPath.Map.find_opt mp st.manifest_reached with
  | Some reached -> reached, false
  | None ->
    match mp with
    | MPfile _ | MPbound _ -> (mp, false), false
    | MPdot (parent, l) ->
      let cut = ref false in
      let reached = Module_gate.keep_unless_tainted st (fun () ->
          let (p, passed), parent_cut = manifest_reached st seen parent in
          cut := parent_cut;
          let q = MPdot (p, l) in
          match lookup_module_in_impl st q with
          | exception Not_found -> q, passed
          | mb, origin ->
            let target, manifest =
              match Mod_impl.manifest_module ~route:st.reads_application (resolution st) st.env
                      origin q mb with
              | Some (t, _) -> t, true
              | None ->
                match link_of st ~route:false q ~origin mb with
                | Source t -> Some t, false
                | Application | No_link ->
                  if Mod_subst.mp_is_alias (mod_delta mb) q
                  then Some (Mod_subst.mp_of_delta (mod_delta mb) q), false else None, false
            in
            let passed = passed || manifest in
            match target with
            | Some t when not (ModPath.Set.mem t seen) ->
              let (t, target_passed), target_cut = manifest_reached st (ModPath.Set.add t seen) t in
              if target_cut then cut := true;
              t, passed || target_passed
            | Some _ -> cut := true; q, passed
            | None -> q, passed)
          (fun reached ->
             if not !cut then st.manifest_reached <- ModPath.Map.add mp reached st.manifest_reached)
      in
      reached, !cut

let passes_manifest st mp = snd (fst (manifest_reached st ModPath.Set.empty mp))

(* The constant [kn] as the body of a structure ascribed a type with a body
   of its own defines it, where that structure, at [kn]'s module or above
   it, is one that a declared module's own type writes and the kernel does
   not check ([Mod_impl.manifest_sealed_body]) and the base's closure of the
   statement reads a functor application: the walk reads the structure in
   its type, whose parameter the closure names, and the body is what it
   reaches. Below it, a structure ascribed a type is read in its body too,
   as part of that body. *)
let sealed_reach st kn =
  let mp, lab = KerName.repr (Constant.user kn) in
  let rec down origin struc = function
    | [] -> find_constant (index_fields struc) lab
    | l :: labs ->
      match find_module (index_fields struc) l with
      | None -> None
      | Some mb ->
        match Mod_impl.read_entry mb, mod_type mb with
        | Mod_impl.Ascribed sealed, _ ->
          Option.bind (Mod_impl.sealed_body origin sealed) (fun struc -> down origin struc labs)
        | (Mod_impl.Plain _ | Mod_impl.Expr _ | Mod_impl.Declared_module), NoFunctor struc ->
          down origin struc labs
        | (Mod_impl.Plain _ | Mod_impl.Expr _ | Mod_impl.Declared_module), MoreFunctor _ -> None
  in
  let rec up labs = function
    | MPfile _ | MPbound _ -> None
    | MPdot (enclosing, l) as p ->
      let body = match lookup_module_in_impl st p with
        | mb, origin -> Option.map (fun body -> origin, body) (Mod_impl.manifest_sealed_body origin p mb)
        | exception Not_found -> None
      in
      match body with
      | Some (origin, body) -> down origin body labs
      | None -> up (l :: labs) enclosing
  in
  if st.reads_application then up [] mp else None

(* The constants whose reach the parameter [kn] adds beside itself: the
   one at what the nearest manifest on its module's path reaches
   ([nearest_field]), whose own parameter a further manifest names in
   turn, and the one at the path the reading of [kn]'s module reaches
   through every manifest and link it passes ([manifest_reached]), as
   Print Assumptions reads it: [Y.K.c] for [D.M.K.c] where [D.M] is
   [M : MT := Y] and [MT] writes [K : KT := Z], and [Y.N.c] for
   [R.D.Sub.N.c] where [Sub := D2.K] and [D2]'s type writes [K : MT := Y].
   None where the base's closure of the statement reads no functor
   application ([reads_application] of the state), where r-same keeps the
   base's report. *)
let manifest_fields st kn =
  if not st.reads_application then []
  else
    let mp, lab = KerName.repr (Constant.user kn) in
    let (reached, passed), _ = manifest_reached st ModPath.Set.empty mp in
    let through =
      if not passed || ModPath.equal reached mp then None
      else Some (Constant.make1 (KerName.make reached lab))
    in
    match nearest_field st kn, through with
    | Some a, Some b when Constant.UserOrd.equal a b -> [a]
    | a, b -> Option.List.cons a (Option.List.cons b [])

(* [Mod_impl.declared] at [q] for the state's r-same flag, cached for the
   state; [Absent], kept for no state, where [q] is refused
   ([Module_gate.refused]). *)
let declared st q =
  match ModPath.Map.find_opt q st.declared with
  | Some d -> d
  | None when Module_gate.refused st q -> Mod_impl.Absent
  | None ->
    let d = Mod_impl.declared ~route:st.reads_application st.env q in
    st.declared <- ModPath.Map.add q d st.declared;
    d
