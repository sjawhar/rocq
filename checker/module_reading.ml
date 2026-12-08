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

(* What [implementation] answers where the walk reads nothing. *)
let no_implementation = { Mod_impl.struc = None; inside = []; arguments = [] }

(* [Mod_impl.implementation] at [mp], cached for the state: the fields of
   the structure the walk reads as the implementation of the module at
   [mp], where it reads it inside an application, or of the result type of
   a functor declared with no body that [mp] applies, substituted as
   [fields_of_mp] substitutes a functor body ([None] elsewhere); the
   modules the terms of the structure it reads at [mp] were typed inside,
   found where it is declared; and each argument bound to a non-functor
   parameter those terms were typed against; [None] and none where the walk
   stops, and, kept for no state, where [mp] is refused ([Module_gate.refused]). *)
let implementation st mp =
  match ModPath.Map.find_opt mp st.bodies with
  | Some found -> found
  | None when Module_gate.refused st mp -> no_implementation
  | None ->
    let found = match Mod_impl.implementation st.env mp with
      | { Mod_impl.struc; inside; arguments } ->
        { Mod_impl.struc =
            Option.map (fun (structure, subst) ->
                index_fields
                  (Mod_declarations.subst_structure Mod_declarations.subst_dom_codom subst mp structure))
              struc;
          inside; arguments }
      | exception Mod_impl.Stop _ -> no_implementation
    in
    st.bodies <- ModPath.Map.add mp found st.bodies;
    found

let body_fields st mp = (implementation st mp).struc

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

(* [Mod_impl.resolve]'s answer for the module at [mp], kept for the state
   where it rests on no stop of [resolving] and no refusal (below).
   [Mod_impl]'s walk has three entry points here, each cached for the state:
   [Mod_impl.resolve] (this), [Mod_impl.implementation] ([implementation])
   and [Mod_impl.declared] ([declared]). Every question of where a module
   path leads asks this one: [link] and [Field_owner.resolve_path] compose it (an
   application's link is its answer, an alias's the path its expression
   names), and the walk asks it of an application that holds a functor the
   walk reaches ([Mod_impl.Functor_body]'s [copy]).
   Where its walk stops, the answer is [No_body]: nothing is read, and the
   closure keeps the public declaration. A path is marked while its walk
   runs ([resolving]); where that walk asks the path again, as a crafted
   resolver that makes a module another name for an application can lead
   [Mod_impl.copy_verdict] to do, the answer there is [No_body], so the walk
   fails closed and ends. That answer rests on which resolutions were
   running, and so does every answer computed while that stop was met
   inside it: of the walk that met it and of every resolution that
   encloses that walk, the outermost one included, and of every resolution
   that takes such an answer from [held]. Those answers are kept only in
   the [pass] of the outermost resolution, which the next outermost
   resolution does not see; every answer computed while the state's
   [taints] did not grow is kept for the state ([st.resolutions]), with
   whether its walk took a step and whether it stopped ([walk_of] gives
   those facts with the answer). So only an answer computed with no
   taint-producing stop or refusal is reused across outermost
   resolutions, and an outermost resolution, which starts with nothing
   marked, answers as it would in a fresh state, whatever the closure read
   before. Within
   one outermost resolution each path is read at most once, so the cost of
   a cycle of crafted resolvers stays bounded. A path that holds one module
   twice among its prefixes ([Module_gate.refused]) is answered [No_body]
   before any walk: no answer that rests on it is kept for the state, so
   each read of it meets the refusal again. Any event that taints the
   state ([Closure_types.shared]'s [taints]; [Module_gate.taint]) stops
   every cache — of resolutions, fields, nodes, applications or scopes —
   from keeping an answer computed while it counted
   ([Module_gate.keep_unless_tainted]).
   With [-d statement-report-walk] ([Mod_impl.walk_debug_flag]) it prints one
   line for each module path it resolves, "walk <path>: <answer>, <n> steps",
   the answer being "module <path>", "functor body", "no body", or "stop: "
   and where and why the walk stopped, and <n> the steps the walk took; the
   whole line is one string, so the printer cannot break it. With the flag, a
   path whose answer is a module implemented by an expression has that module
   resolved too, with a line of its own, so that the lines name the
   application an alias leads to even where the closure needs only the alias;
   without the flag, the closure resolves only the paths it needs. Those
   resolutions run after the outermost resolution returns, with nothing
   marked, each module once ([resolve_outermost]). Neither the answer of
   such a follow-up nor a field it caches ([fields_of_mp], which
   [algebraic] reads) is then computed under an outer resolution's mark, and
   the answers are the same with the flag or without it. The path asked
   again while its walk runs has a stop line of its own, and a refused path
   the line of its refusal ([Module_gate.refused]). *)

(* What one outermost resolution keeps: [held], the answers that rest on a
   stop of [resolving], and [follow], the modules the flag resolves once it
   returns. *)
type pass = {
  mutable held : walked ModPath.Map.t;
  mutable follow : ModPath.t list;
}

let fresh_pass () = { held = ModPath.Map.empty; follow = [] }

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
   as a prefix of a deeper path, including below a declared module whose
   type writes an application (rows of misc/statement_report_functor.sh):
   the walks of DA.Sub and DB.Sub in F626 to F629 answer [No_body] in zero
   steps, since [Mod_impl.resolve] reads the path it is given through
   [Mod_impl.module_at] alone, which finds nothing below the declared DA
   and DB; the walks of XS and XBS in F635 and F636, and of X and XB in
   F637 and F638, take none either, since on a walk that has taken no step
   when the lookup starts the declared fallback reads no application
   that a declared type writes (its rule is stated at
   [Mod_impl.declared_link_at]). The chain then followed is the alias that
   the kernel's strengthening or the type holds. A stopped walk
   supplies no declaration evidence, even at zero steps. No application the
   walk reads, an identity application included, is plain:
   [Mod_impl.resolve] takes a step when it applies a functor. *)
let plain_walk w =
  match w.answer with
  | Mod_impl.Module _ -> not w.applied
  | Mod_impl.No_body -> not w.applied && not w.halted
  | Mod_impl.Functor_body _ -> false

let rec resolution st mp = (walk_of st mp).answer

(* [resolution]'s walk for [mp], with its facts: taken from [st.resolutions]
   where it is kept, else from the walk itself, which gives the same facts
   whether its answer is kept or not. *)
and walk_of st mp =
  match ModPath.Map.find_opt mp st.resolutions with
  | Some w -> w
  | None ->
    if CDebug.get_flag Mod_impl.walk_debug_flag then
      resolve_outermost st (ref (ModPath.Set.singleton mp)) mp
    else resolve_in st (fresh_pass ()) mp

(* [mp] resolved with nothing marked, in a [pass] of its own; then, with the
   flag, each module that one of its resolutions answered and that an
   expression implements, unless [followed] holds it already. A refusal met
   by those follow-ups counts, so that no cache keeps what they read, but
   is not the first refusal of a -compare theorem, since without the flag
   they do not run. *)
and resolve_outermost st followed mp =
  let pass = fresh_pass () in
  let w = resolve_in st pass mp in
  let shared = st.shared in
  let first = shared.refused in
  Fun.protect ~finally:(fun () -> shared.refused <- first) (fun () ->
      List.iter (fun s ->
          if not (ModPath.Set.mem s !followed) then begin
            followed := ModPath.Set.add s !followed;
            if algebraic st s then ignore (resolve_outermost st followed s : walked)
          end)
        (List.rev pass.follow));
  w

and resolve_in st pass mp =
  let walk_line mp answer steps =
    Mod_impl.debug_line "walk" mp (fun () -> Printf.sprintf "%s, %d steps" (answer ()) steps)
  in
  let halt = { answer = Mod_impl.No_body; applied = false; halted = true } in
  match ModPath.Map.find_opt mp st.resolutions with
  | Some w -> w
  | None ->
  match ModPath.Map.find_opt mp pass.held with
  | Some w ->
    (* the one line of an answer taken from [held]: "held <mp>: <why>", a
       prefix no other line of the flag starts with *)
    Mod_impl.debug_line "held" mp (fun () -> "an answer that rests on a stop");
    Module_gate.taint st; w
  | None when ModPath.Set.mem mp st.resolving ->
    walk_line mp (fun () ->
        "stop: the module " ^ ModPath.to_string mp
        ^ ", whose resolution it is already reading: the resolutions form a cycle") 0;
    Module_gate.taint st;
    halt
  | None when Module_gate.refused st mp -> halt
  | None ->
    let taints = st.shared.taints in
    st.resolving <- ModPath.Set.add mp st.resolving;
    let r, steps, stopped, answer =
      Fun.protect ~finally:(fun () -> st.resolving <- ModPath.Set.remove mp st.resolving)
        (fun () ->
           match Mod_impl.resolve (fun p -> (resolve_in st pass p).answer) st.env mp with
           | r, steps ->
             r, steps, false, (fun () -> match r with
                 | Mod_impl.Module source -> "module " ^ ModPath.to_string source
                 | Mod_impl.Functor_body _ -> "functor body"
                 | Mod_impl.No_body -> "no body")
           | exception Mod_impl.Stop { at; why; steps } ->
             Mod_impl.No_body, steps, true,
             (fun () -> "stop: " ^ Pp.string_of_ppcmds at ^ ", " ^ Pp.string_of_ppcmds why))
    in
    walk_line mp answer steps;
    let w = { answer = r; applied = steps > 0; halted = stopped } in
    if Int.equal taints st.shared.taints then
      st.resolutions <- ModPath.Map.add mp w st.resolutions
    else pass.held <- ModPath.Map.add mp w pass.held;
    (match r with
     | Mod_impl.Module s when CDebug.get_flag Mod_impl.walk_debug_flag ->
       pass.follow <- s :: pass.follow
     | Mod_impl.Module _ | Mod_impl.Functor_body _ | Mod_impl.No_body -> ());
    w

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
   objects otherwise: rows F69 and F72 would change. *)
and lookup_module_in_impl st mp = match mp with
  | MPfile _ | MPbound _ -> Environ.lookup_module mp st.env
  | MPdot (mp', lab) ->
    let found = match fields_of_mp st mp' with
      | fields -> find_module fields lab
      | exception Not_found -> Option.bind (body_fields st mp') (fun fields -> find_module fields lab)
    in
    (match found with Some mb -> mb | None -> Environ.lookup_module mp st.env)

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
   ([Module_gate.refuse]); fields are kept for the state where no taint
   counted while they were computed ([Module_gate.keep_unless_tainted]). *)
and fields_of_mp st mp =
  match ModPath.Map.find_opt mp st.fields with
  | Some fields -> fields
  | None when ModPath.Set.mem mp st.computing ->
    Module_gate.refuse st (Fields_again mp);
    raise Not_found
  | None ->
    st.computing <- ModPath.Set.add mp st.computing;
    Fun.protect ~finally:(fun () -> st.computing <- ModPath.Set.remove mp st.computing)
    @@ fun () ->
    Module_gate.keep_unless_tainted st (fun () ->
    let mb = lookup_module_in_impl st mp in
    let fields =
      match mod_expr mb with
      | Algebraic _ ->
        (let w = walk_of st mp in
         match w.answer with
         | Mod_impl.Module source ->
           let declared =
             if under_application st mp then None else declared_under_application st source
           in
           let source, source_mb = match declared with
             | Some declared -> declared
             | None -> chain_source st mp w source
           in
           let alias = Modops.strengthen_and_subst_module_body source source_mb mp false in
           fields_of_signature (mod_type alias)
         | Mod_impl.Functor_body { structure; subst; _ } ->
           Mod_declarations.subst_structure Mod_declarations.subst_dom_codom subst mp structure
         | Mod_impl.No_body -> held_chain st mp w mb)
      | Struct (_, struc) -> fields_of_signature (Modops.annotate_struct_body struc (mod_type mb))
      | Abstract | FullStruct -> fields_of_signature (mod_type mb)
    in
    index_fields fields)
      (fun fields -> st.fields <- ModPath.Map.add mp fields st.fields)

(* Whether the module at [mp], as [lookup_module_in_impl] gives it, is
   implemented by an expression. *)
and algebraic st mp =
  match mod_expr (lookup_module_in_impl st mp) with
  | Algebraic _ -> true
  | Struct _ | FullStruct | Abstract -> false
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
    && (match mod_expr (lookup_module_in_impl st enclosing) with
        | Algebraic _ -> walked_plain st enclosing
        | Struct _ | FullStruct | Abstract -> true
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
  let source_mb = lookup_module_in_impl st source in
  if plain_walk w && plain_prefixes st mp && plain_prefixes st source then
    Option.default (source, source_mb) (alias_end st (ModPath.Set.singleton source) source_mb)
  else source, source_mb

(* The fields of [mp], implemented by the expression of [mb], whose walk [w]
   answers no body: where that walk is plain ([plain_walk]), [mp]'s
   prefixes read no application ([plain_prefixes]) and this reading holds
   [mp] as an alias, the fields of the end of that alias's chain
   ([alias_end]) strengthened into [mp], as [Earlier] reads them; else none
   ([Not_found]), and the caller keeps the public declaration. *)
and held_chain st mp w mb =
  let found =
    if plain_walk w && plain_prefixes st mp then
      alias_end st (ModPath.Set.singleton mp) mb
    else None
  in
  match found with
  | Some (source, source_mb) ->
    let alias = Modops.strengthen_and_subst_module_body source source_mb mp false in
    fields_of_signature (mod_type alias)
  | None -> raise Not_found

(* The end of the chain of aliases that implements [mb], with its module, as
   [lookup_module_in_impl] gives each module of the chain, and as [Earlier]
   follows it: the first module that no expression implements. Each link
   leads to a path met nowhere before on the chain ([seen]), whose prefixes
   read no application ([plain_prefixes]) and where a module that is not a
   functor is found. A link to a path that is, or lies below, a module
   whose fields are being computed ([being_computed]) is not followed: it
   leads back into a module being read, which only a crafted library
   holds, and its lookup would refuse that module. Leaving that link
   depends on the computation stack, so it taints the enclosing computation:
   neither the fallback fields nor anything resting on them may be cached.
   It records no refusal, since the link is left before the lookup (K7).
   [None] where [mb] is no alias, or the chain leaves those links, or ends
   at an application:
   [chain_source] then strengthens the source as it holds it; [held_chain]
   raises [Not_found]. The next link is a tail call: the handler of the
   lookup covers the lookup alone. *)
and alias_end st seen mb =
  match mod_expr mb with
  | Algebraic (MENoFunctor (MEident target)) when not (ModPath.Set.mem target seen) ->
    if being_computed st target then begin
      Module_gate.taint st; None
    end
    else if not (plain_prefixes st target) then None
    else
    (match lookup_module_in_impl st target with
     | exception Not_found -> None
     | mb ->
       match mod_type mb, mod_expr mb with
       | NoFunctor _, Algebraic _ -> alias_end st (ModPath.Set.add target seen) mb
       | NoFunctor _, (Struct _ | FullStruct | Abstract) -> Some (target, mb)
       | MoreFunctor _, _ -> None)
  | Algebraic _ | Struct _ | FullStruct | Abstract -> None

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
        | Mod_impl.Module s -> follow (ModPath.Set.add mp seen) s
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
   enclosing module's own fields declare, a sealed structure's
   implementation included, or, where the enclosing module is implemented
   by an expression or does not declare it, the environment's. A prefix
   met before such a prefix, from the root down, that the walk answers
   with another module, such as an alias, an identity application or an
   application that reaches a module, is replaced by that module, and the
   path so given is read the same way: the module at [source] is the one
   at that path, as the walk reads that prefix. On the way, no module of an
   application's body is taken as the walk reads it, only as the environment
   holds it. [None] where no prefix is such a module, where the environment
   holds no module on the way, and where a path given so has been read
   already. *)
and declared_under_application st source =
  let environment mp = match Environ.lookup_module mp st.env with
    | mb -> Some mb
    | exception Not_found -> None
  in
  let rec below mp mb = function
    | [] -> Some mb
    | lab :: labs ->
      let mp = MPdot (mp, lab) in
      let declared = match mod_type mb, mod_expr mb with
        | NoFunctor _, Struct (_, struc) | NoFunctor struc, (FullStruct | Abstract) ->
          List.find_map (fun (l, field) -> match field with
              | SFBmodule mb when Id.equal l lab -> Some mb
              | SFBmodule _ | SFBconst _ | SFBmind _ | SFBrules _ | SFBmodtype _ -> None)
            struc
        | NoFunctor _, Algebraic _ | MoreFunctor _, _ -> None
      in
      match declared with
      | Some mb -> below mp mb labs
      | None -> Option.bind (environment mp) (fun mb -> below mp mb labs)
  in
  let rec read seen source =
    let rec scope mp = function
      | [] -> None
      | lab :: labs ->
        let child = MPdot (mp, lab) in
        if not (algebraic st mp) then scope child labs
        else match resolution st mp with
          | Mod_impl.Functor_body _ | Mod_impl.No_body ->
            Option.bind (environment child) (fun mb ->
                Option.map (fun mb -> source, mb) (below child mb labs))
          | Mod_impl.Module target ->
            let given = extend_path target (lab :: labs) in
            if ModPath.Set.mem given seen then None
            else read (ModPath.Set.add given seen) given
    in
    let root, labs = split_path source in
    scope root labs
  in
  read (ModPath.Set.singleton source) source

(* One link of the reading of the module at [p], as its expression names
   it, [p] taken as [lookup_module_in_impl] gives it: an alias leads to the
   path it names, which the walk can follow further to a module outside
   every application, as [Sub := A] in a functor's body leads [C := R.Sub]
   to the argument of [R]; an application to the module [Mod_impl.resolve]
   says it reaches ([Source]), or is one where [Mod_impl.resolve] answers
   it with a functor body, no body or a stop ([Application]); a module that
   no expression implements, or that is not found, leads nowhere. *)
type link = Source of ModPath.t | Application | No_link

let link_of st p mb =
  match mod_expr mb with
  | Algebraic (MENoFunctor (MEident target)) -> Source target
  | Algebraic _ ->
    (match resolution st p with
     | Mod_impl.Module s -> Source s
     | Mod_impl.Functor_body _ | Mod_impl.No_body -> Application)
  | Struct _ | FullStruct | Abstract -> No_link

let link st p = try link_of st p (lookup_module_in_impl st p) with Not_found -> No_link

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

(* Whether the constant [kn] is a field that a copy of a sealed module's type
   leaves without a body, read in an application of that copy or a module
   below one (mod_impl.mli states the rule at [Functor_body]'s [copy]): a
   module [p] on [kn]'s path is an application the walk resolves to a copy,
   and the copied text, looked up label by label from [p] down to [kn],
   leaves [kn] without a body. A module that no expression implements is no
   application, and the module above it is asked in turn. *)
let copied_field st kn =
  let mp, lab = KerName.repr (Constant.user kn) in
  let rec leaves labs text = match labs with
    | [] -> Id.Set.mem lab text.Mod_impl.bodiless
    | l :: labs -> Option.cata (leaves labs) false (Id.Map.find_opt l text.Mod_impl.below)
  in
  let rec up labs = function
    | MPfile _ | MPbound _ -> false
    | MPdot (enclosing, l) as p ->
      (algebraic st p
       && (match resolution st p with
           | Mod_impl.Functor_body { copy = Some text; _ } -> leaves labs text
           | Mod_impl.Functor_body { copy = None; _ } | Mod_impl.Module _ | Mod_impl.No_body ->
             false))
      || up (l :: labs) enclosing
  in
  up [] mp

(* [Mod_impl.declared] at [q], cached for the state; [Absent], kept for no
   state, where [q] is refused ([Module_gate.refused]). *)
let declared st q =
  match ModPath.Map.find_opt q st.declared with
  | Some d -> d
  | None when Module_gate.refused st q -> Mod_impl.Absent
  | None ->
    let d = Mod_impl.declared st.env q in
    st.declared <- ModPath.Map.add q d st.declared;
    d
