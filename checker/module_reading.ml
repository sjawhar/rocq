(************************************************************************)
(*         *      The Rocq Prover / The Rocq Development Team           *)
(*  v      *         Copyright INRIA, CNRS and contributors             *)
(* <O___,, * (see version control and CREDITS file for authors & dates) *)
(*   \VV/  **************************************************************)
(*    //   *    This file is distributed under the terms of the         *)
(*         *     GNU Lesser General Public License Version 2.1          *)
(*         *     (see LICENSE file for the text of the license)         *)
(************************************************************************)

(** The module reading of the statement report's closure and the view rule
    of [Check_closure] (check_closure.mli states the rule): where a module's
    implementation is read, through functor applications, aliases and
    identity applications with the walk of [Mod_impl], and which view each
    reference of a declaration read in the implementation view is read in.
    [Check_closure] reaches it through [lookup_constant], [lookup_mind] and
    [reference_views] alone. *)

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

(* Whether the reading reads the module path [p], kept for the state:
   [Refused] where [p] or a prefix of it has the walk node
   ([Mod_impl.node]) of an earlier prefix, two nodes being the same where
   the stored module and each stored module of their frames are the same
   values. A node is the walk's own reading of the path, which no answer of
   this reading, no strengthening and no view enters, so the answer is a
   function of the environment and the path, and it is computed from the
   root down before any reading work at [p]. A library that coqc compiled
   holds no path with one node twice: each module the walk descends to was
   completed before the one it descends from, or is read inside one more
   application; a crafted library whose links lead a module back into
   itself, as [B.K := B] makes [B.K.K] the module [B.K] again, does. *)
let rec admission st p =
  match ModPath.Map.find_opt p st.admissions with
  | Some found -> found
  | None ->
    let above = match p with
      | MPdot (enclosing, _) -> admission st enclosing
      | MPfile _ | MPbound _ -> Admitted []
    in
    let found = match above with
      | Refused _ as refused -> refused
      | Admitted nodes ->
        match Mod_impl.node st.env p with
        | Mod_impl.Node (mb, frame) ->
          let same (_, mb', frame') = mb == mb' && List.equal (==) frame frame' in
          (match List.find_opt same nodes with
           | Some (earlier, _, _) -> Refused (p, earlier)
           | None -> Admitted ((p, mb, frame) :: nodes))
        | Mod_impl.Env | Mod_impl.Unread -> Admitted nodes
    in
    st.admissions <- ModPath.Map.add p found st.admissions;
    found

(* The gate of [Mod_impl]'s three entry points here and of [typed_inside]'s
   descent: whether [p] is refused ([admission]), each refusal recorded
   ([Earlier.refuse]). The caller answers a refused path as one the walk
   cannot read, and keeps no answer for it, so that every read of a refused
   path misses the caches and meets the refusal again. *)
let refused st p = match admission st p with
  | Admitted _ -> false
  | Refused (q, earlier) -> Earlier.refuse st q earlier; true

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
   stops, and, kept for no state, where [mp] is refused ([refused]). *)
let implementation st mp =
  match ModPath.Map.find_opt mp st.bodies with
  | Some found -> found
  | None when refused st mp -> no_implementation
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
   path leads asks this one: [link] and [resolve_path] compose it (an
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
   resolution does not see; every answer computed while neither those stops
   nor the state's [refusals] grew is kept for the state
   ([st.resolutions]). So only an answer computed with no stop is reused
   across outermost resolutions, and an outermost resolution, which starts
   with nothing marked, answers as it would in a fresh state, whatever the
   closure read before. Within one outermost resolution each path is read
   at most once, so the cost of a cycle of crafted resolvers stays bounded.
   A path that holds one module twice among its prefixes ([refused]) is
   answered [No_body] before any walk, a stop too: no answer that rests on
   it is kept for the state, so each read of it meets the refusal again.
   Every such stop, and every answer taken from [held], also counts in the
   state's [refusals], so no cache around the
   resolution, of fields, nodes, applications or scopes, keeps an answer
   that rests on it ([Earlier.keep_unless_refused]).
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
   the line of its refusal ([refused]). *)

(* What one outermost resolution keeps: [stops], the stops of [resolving]
   met so far and the answers of [held] read so far, a count that only goes
   up, so that a resolution has met one where the count grew while it ran,
   whatever exception it raised before; [held], the answers that rest on
   one; and [follow], the modules the flag resolves once it returns. *)
type pass = {
  mutable stops : int;
  mutable held : Mod_impl.resolution ModPath.Map.t;
  mutable follow : ModPath.t list;
}

let fresh_pass () = { stops = 0; held = ModPath.Map.empty; follow = [] }

(* A stop of [resolving] met, or an answer taken from [held], which rests
   on one: counted in [pass] and in the state's [refusals], so that no cache
   keeps an answer that rests on it. It is no refusal of the walk node's
   rule, so it does not fail -compare's verdict ([Earlier.refuse]). *)
let count_stop st pass =
  pass.stops <- pass.stops + 1;
  st.shared.refusals <- st.shared.refusals + 1

(* With [-d statement-report-walk], the one line of an answer taken from
   [held], which rests on a stop of [resolving]: "held <mp>: <why>", a
   prefix no other line of the flag starts with (a stop of [resolving]
   itself has its walk line, and fields asked again while they are computed
   theirs, [Earlier.refuse]). *)
let stop_line kind mp why =
  if CDebug.get_flag Mod_impl.walk_debug_flag then
    Feedback.msg_debug
      (Pp.str ("[statement-report-walk] " ^ kind ^ " " ^ ModPath.to_string mp ^ ": " ^ why))

let rec resolution st mp =
  match ModPath.Map.find_opt mp st.resolutions with
  | Some r -> r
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
  let r = resolve_in st pass mp in
  let shared = st.shared in
  let first = shared.refused in
  Fun.protect ~finally:(fun () -> shared.refused <- first) (fun () ->
      List.iter (fun s ->
          if not (ModPath.Set.mem s !followed) then begin
            followed := ModPath.Set.add s !followed;
            if algebraic st s then ignore (resolve_outermost st followed s : Mod_impl.resolution)
          end)
        (List.rev pass.follow));
  r

and resolve_in st pass mp =
  let walk_line mp answer steps =
    if CDebug.get_flag Mod_impl.walk_debug_flag then
      Feedback.msg_debug
        (Pp.str (Printf.sprintf "[statement-report-walk] walk %s: %s, %d steps"
                   (ModPath.to_string mp) (answer ()) steps))
  in
  match ModPath.Map.find_opt mp st.resolutions with
  | Some r -> r
  | None ->
  match ModPath.Map.find_opt mp pass.held with
  | Some r ->
    stop_line "held" mp "an answer that rests on a stop";
    count_stop st pass; r
  | None when ModPath.Set.mem mp st.resolving ->
    walk_line mp (fun () ->
        "stop: the module " ^ ModPath.to_string mp
        ^ ", whose resolution it is already reading: the resolutions form a cycle") 0;
    count_stop st pass;
    Mod_impl.No_body
  | None when refused st mp -> pass.stops <- pass.stops + 1; Mod_impl.No_body
  | None ->
    let stops = pass.stops and refusals = st.shared.refusals in
    st.resolving <- ModPath.Set.add mp st.resolving;
    let r, steps, answer =
      Fun.protect ~finally:(fun () -> st.resolving <- ModPath.Set.remove mp st.resolving)
        (fun () ->
           match Mod_impl.resolve (resolve_in st pass) st.env mp with
           | r, steps ->
             r, steps, (fun () -> match r with
                 | Mod_impl.Module source -> "module " ^ ModPath.to_string source
                 | Mod_impl.Functor_body _ -> "functor body"
                 | Mod_impl.No_body -> "no body")
           | exception Mod_impl.Stop { at; why; steps } ->
             Mod_impl.No_body, steps,
             (fun () -> "stop: " ^ Pp.string_of_ppcmds at ^ ", " ^ Pp.string_of_ppcmds why))
    in
    walk_line mp answer steps;
    if Int.equal pass.stops stops && Int.equal refusals st.shared.refusals then
      st.resolutions <- ModPath.Map.add mp r st.resolutions
    else pass.held <- ModPath.Map.add mp r pass.held;
    (match r with
     | Mod_impl.Module s when CDebug.get_flag Mod_impl.walk_debug_flag ->
       pass.follow <- s :: pass.follow
     | Mod_impl.Module _ | Mod_impl.Functor_body _ | Mod_impl.No_body -> ());
    r

(* As vernac/assumptions.ml does with upstream Rocq's fix of #22533,
   which this tree's Print Assumptions does not carry: a module whose parent's
   implementation cannot be read is taken from the environment, which holds
   its signature, unless the walk reads that parent inside an application
   ([body_fields]): then it is the module that implementation holds. A
   parent whose fields can be read but do not declare the label does not
   go on to [body_fields], as [in_impl] does for a field: the module is one
   the parent's type hides, such as the sibling M0 that Sub names in a
   sealed module (Sub := M0, or Sub := Id0 M0), and the environment holds
   none there, so [fields_of_mp] gives up on Sub, and [in_impl] reads the
   field in the walk's implementation of Sub itself. [body_fields]'s M0
   would instead be a module of its own, strengthened into Sub as the
   source of an alias, which names M0's objects otherwise: rows F69 and
   F72 would change. *)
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
     [Mod_impl.resolve];
   - one that applies a functor with a body gives that body, with each
     parameter bound to its argument and the functor's path renamed to
     [mp], as vernac/assumptions.ml reads it; the resolvers of the body's
     modules are renamed too, so that a module of the body can be the
     [source] of an alias in it;
   - one that reads no body, or a walk that stops, gives no fields
     ([Not_found]): the caller then keeps the public declaration.
   Fields asked again while they are computed ([st.computing]), which only
   a crafted library leads to, are none there ([Not_found]): [mp] repeats
   on its own path, a refusal of the same-module rule
   ([Earlier.refuse]); fields are kept for the state where no refusal
   counted while they were computed ([Earlier.keep_unless_refused]). *)
and fields_of_mp st mp =
  match ModPath.Map.find_opt mp st.fields with
  | Some fields -> fields
  | None when ModPath.Set.mem mp st.computing ->
    Earlier.refuse st mp mp;
    raise Not_found
  | None ->
    st.computing <- ModPath.Set.add mp st.computing;
    Fun.protect ~finally:(fun () -> st.computing <- ModPath.Set.remove mp st.computing)
    @@ fun () ->
    Earlier.keep_unless_refused st (fun () ->
    let mb = lookup_module_in_impl st mp in
    let fields =
      match mod_expr mb with
      | Algebraic _ ->
        (match resolution st mp with
         | Mod_impl.Module source ->
           let declared =
             if under_application st mp then None else declared_under_application st source
           in
           let source, source_mb = match declared with
             | Some declared -> declared
             | None -> source, lookup_module_in_impl st source
           in
           let alias = Modops.strengthen_and_subst_module_body source source_mb mp false in
           fields_of_signature (mod_type alias)
         | Mod_impl.Functor_body { structure; subst; _ } ->
           Mod_declarations.subst_structure Mod_declarations.subst_dom_codom subst mp structure
         | Mod_impl.No_body -> raise Not_found)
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

(* Whether the implementation of the module at [p] is read through a functor
   application: [p] is at or under one, or is an alias, an identity
   application or a chain of them whose source lies at or under one, or lies
   below such a module. So a module below an alias whose source lies under an
   application is read through that application too: [C.x] with [C := R.Sub],
   [R := F A] and [Sub := X] in [F]'s body, although [C]'s link and [C.x]'s,
   followed to their end, reach [A] and [A.x]. A link that leads back to a
   module the chain has already followed, a cycle that only a crafted library
   holds, counts as an application there, as [Mod_impl.resolve] stops on it.
   The answer is kept for the state where no refusal decided it
   ([Earlier.keep_unless_refused]): [reference_views] asks it of the module
   of each reference it reads. *)
let through_application st p =
  let rec through seen p =
    own seen p
    || (match p with
        | MPdot (enclosing, _) -> through seen enclosing
        | MPfile _ | MPbound _ -> false)
  and own seen p =
    if ModPath.Set.mem p seen then true
    else match link st p with
      | Source target -> through (ModPath.Set.add p seen) target
      | Application -> true
      | No_link -> false
  in
  match ModPath.Map.find_opt p st.applications with
  | Some found -> found
  | None ->
    Earlier.keep_unless_refused st (fun () -> through ModPath.Set.empty p)
      (fun found -> st.applications <- ModPath.Map.add p found st.applications)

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
   state, where [q] is refused ([refused]). *)
let declared st q =
  match ModPath.Map.find_opt q st.declared with
  | Some d -> d
  | None when refused st q -> Mod_impl.Absent
  | None ->
    let d = Mod_impl.declared st.env q in
    st.declared <- ModPath.Map.add q d st.declared;
    d

(* The module that the links ([link]) of the module at [m] lead to at
   their end, through its aliases and identity applications, or [m]; a
   link back to a module already followed, which only a crafted library
   holds, ends there. *)
let link_end st m =
  let rec last seen m =
    if ModPath.Set.mem m seen then m
    else match link st m with
      | Source s -> last (ModPath.Set.add m seen) s
      | Application | No_link -> m
  in
  last ModPath.Set.empty m

(* How the own type of the module [mb] at [p] bears on the field [lab] of
   the module [tail] below [p] (an inductive block where [block] holds),
   [t] being the module [p] links to ([link]), if it links to one. Each
   module on the way down [tail] is read with its own resolver, as the
   kernel registers its fields by it.
   - [Own]: the type gives the field a declaration of its own, which the
     kernel checked against that type: a body, transparent or opaque, or the
     inductive block, except the alias that strengthening makes of [t]'s
     field, a Const body whose target is [t]'s field and to which the
     resolver maps the field. So [B.N.loop] is [B]'s own with [B : S := A]
     or [Module B : S. Module N := A.N. End B.], where [S] defines
     [N.loop], and with a type that writes [Include Y] beside [B := A].
   - [Follow (q, target)]: the reading goes on at the path [target], [q]
     being the module whose link it follows. A submodule [q] of the type, on
     the way down [tail], that is the kernel's alias of a module [u] other
     than [t]'s module there, and whose own type declares the field, gives
     the field's path below [u], whether [p] links to a module or not: with
     [B : T with Module N := Y], [B.N.loop] is [Y.loop], not [A.N.loop],
     whether [B] is [A] so ascribed, a structure or an application whose
     body writes [Module N := A.N]. Else, where [p] links to [t] and the type
     leaves the field open, [q] is [p] and [target] the path below [t].
   - [Descend]: [p] links to no module and the type leaves the field open,
     or [p] is an unsealed structure, whose type is its implementation: the
     reading goes on at the module below [p], with that module's own link.
   The type leaves the field open in each of these cases:
   - The kernel links [p] to its target ([Mod_subst.mp_is_alias]).
   - The type, or the type of a submodule on the way, is a functor's type.
   - The type leaves the field out, declares it without a body, or gives it
     only the alias that strengthening makes of [t]'s field.
   - The type makes a submodule on the way an alias of [t]'s module there,
     or an alias whose own type does not declare the field. *)
type owner = Own | Follow of ModPath.t * ModPath.t | Descend

let owner mb p t tail lab ~block =
  let open_step = match t with
    | Some t -> Follow (p, extend_path t tail)
    | None -> Descend
  in
  let find l struc = List.find_map (fun (l', field) -> if Id.equal l l' then Some field else None) struc in
  (* whether the type [sign] declares the field [lab] of the module [rest] below it *)
  let rec declares sign rest = match sign, rest with
    | MoreFunctor _, _ -> false
    | NoFunctor struc, [] ->
      (match find lab struc with
       | Some (SFBconst _) -> not block
       | Some (SFBmind _) -> block
       | Some (SFBrules _ | SFBmodule _ | SFBmodtype _) | None -> false)
    | NoFunctor struc, l :: rest ->
      (match find l struc with
       | Some (SFBmodule sub) -> declares (mod_type sub) rest
       | Some (SFBconst _ | SFBmind _ | SFBrules _ | SFBmodtype _) | None -> false)
  in
  (* [cur], the module of the type [sign] and of the resolver [delta]; [tcur],
     [t]'s module there *)
  let rec down cur tcur delta sign tail = match sign, tail with
    | MoreFunctor _, _ -> open_step
    | NoFunctor struc, [] ->
      let kn = KerName.make cur lab in
      let strengthened target =
        Option.cata (fun tcur -> KerName.equal target (KerName.make tcur lab)) false tcur
      in
      (match find lab struc with
       | Some (SFBconst cb) when not block ->
         (match cb.const_body with
          | Undef _ -> open_step
          | Def c ->
            (match Constr.kind c with
             | Constr.Const (k, _)
               when strengthened (Constant.user k)
                 && KerName.equal (Mod_subst.kn_of_delta delta kn) (Constant.canonical k) -> open_step
             | _ -> Own)
          | OpaqueDef _ | Primitive _ | Symbol _ -> Own)
       | Some (SFBmind _) when block ->
         if strengthened (Mod_subst.kn_of_delta delta kn) then open_step else Own
       | Some (SFBconst _ | SFBmind _ | SFBrules _ | SFBmodule _ | SFBmodtype _) | None -> open_step)
    | NoFunctor struc, l :: rest ->
      match find l struc with
      | Some (SFBmodule sub) ->
        let cur = MPdot (cur, l) and tcur = Option.map (fun m -> MPdot (m, l)) tcur in
        (match mod_type sub with
         | MoreFunctor _ -> open_step
         | NoFunctor _ as sign ->
           let delta = mod_delta sub in
           if not (Mod_subst.mp_is_alias delta cur) then down cur tcur delta sign rest
           else
             let u = Mod_subst.mp_of_delta delta cur in
             if Option.cata (ModPath.equal u) false tcur || not (declares sign rest) then open_step
             else Follow (cur, extend_path u rest))
      | Some (SFBconst _ | SFBmind _ | SFBrules _ | SFBmodtype _) | None -> open_step
  in
  match mod_expr mb with
  | FullStruct -> Descend
  | Algebraic _ | Struct _ | Abstract ->
    if Mod_subst.mp_is_alias (mod_delta mb) p then open_step
    else down p t (mod_delta mb) (mod_type mb) tail

(* module_reading.mli states what this gives. [path] is the path the
   reading has reached, and [walk] reads it from its root down, with the
   [owner] of each module. [seen] holds the modules whose links the reading
   followed. *)
let resolve_path st ~block mp lab =
  let rec resolve seen path =
    let rec walk p = function
      | [] -> path
      | l :: tail ->
        let p = MPdot (p, l) in
        match lookup_module_in_impl st p with
        | exception Not_found -> walk p tail
        | mb ->
          let t = match link_of st p mb with
            | Source t -> Some t
            | Application | No_link -> None
          in
          match owner mb p t tail lab ~block with
          | Own -> path
          | Descend -> walk p tail
          | Follow (q, target) ->
            if ModPath.Set.mem q seen then mp else resolve (ModPath.Set.add q seen) target
    in
    let root, labs = split_path path in
    walk root labs
  in
  resolve ModPath.Set.empty mp

(* The modules a term of the module at [mp] was typed inside: [mp], those
   [Mod_impl.implementation] finds, and the module each one's links lead
   to at their end ([link_end]); a library or a functor parameter is none
   of them. A module above one of them encloses the term too
   ([encloses]). *)
let typing_modules st mp =
  let inside = (implementation st mp).inside in
  List.concat_map (fun m -> [m; link_end st m]) (mp :: inside)
  |> List.filter (function MPdot _ -> true | MPfile _ | MPbound _ -> false)

let encloses typing q = List.exists (ModPath.subpath q) typing

(* Whether a term typed inside the modules [typing] ([typing_modules]) was
   typed inside the module at [p], so that a reference to an object of [p]
   keeps the implementation view, by the rule check_closure.mli states. Two
   readings meet here, and the code cannot show why each is the one it is.
   [renamed], and [link_end] in [typing_modules], read the names the
   closure itself uses ([link],
   through [lookup_module_in_impl], which sees the aliases that
   strengthening creates), so that a reference the closure names through
   the route that reached the term is recognized as the object of the
   module the term was typed inside. [down] reads the implementation that
   declares each module ([Mod_impl.declared]), which sees a seal that the
   closure's names hide. [Mod_impl.declared]'s [Absent] (the walk of
   [Mod_impl.declared] finds no implementation that declares the module, or
   stops on the way) is seen: a module that only a type declares holds no
   object with a body, so it lies above no reference [reference_views] asks
   about, and a stop of that walk is a cycle that only a crafted library
   holds. What ends [down] below a module the term was typed inside is a
   seal, or an application that [Mod_impl.resolve] answers with a functor
   body or none, a stop of [Mod_impl.resolve]'s walk included, and so does,
   with [false], a module that holds one module twice among its prefixes
   ([refused]), as a link back to a module already followed does. *)
let typed_inside st typing p =
  let encloses = encloses typing in
  (* [p] read through the first module on its path, from the root down,
     whose link leads to another module, and that module *)
  let renamed seen p =
    let rec first q = function
      | [] -> None
      | lab :: labs ->
        let q = MPdot (q, lab) in
        match link st q with
        | Source s when not (ModPath.Set.mem q seen) -> Some (q, extend_path s labs)
        | Source _ | Application | No_link -> first q labs
    in
    let root, labs = split_path p in
    first root labs
  in
  let rec named_from_route seen p =
    encloses p
    || match renamed seen p with
    | Some (q, p) -> named_from_route (ModPath.Set.add q seen) p
    | None -> false
  in
  let rec typed seen p =
    let at =
      List.filter_map (fun m -> Option.map (fun labs -> m, labs) (labels_below m p)) typing in
    List.exists (fun (m, labs) -> down seen m labs) at
    || match renamed seen p with
    | Some (q, p') ->
      let seen = ModPath.Set.add q seen in
      (List.is_empty at && typed seen p') || named_from_route seen p'
    | None -> false
  and down seen q = function
    | [] -> true
    | lab :: labs ->
      let q = MPdot (q, lab) in
      let leads target =
        not (ModPath.Set.mem q seen) && typed (ModPath.Set.add q seen) (extend_path target labs)
      in
      if encloses q then down seen q labs
      else if refused st q then false
      else match declared st q with
        | Mod_impl.Structure | Mod_impl.Absent -> down seen q labs
        | Mod_impl.Alias target -> leads target
        | Mod_impl.Expression ->
          (match resolution st q with
           | Mod_impl.Module s -> leads s
           | Mod_impl.Functor_body _ | Mod_impl.No_body -> false)
        | Mod_impl.Sealed -> false
  in
  typed ModPath.Set.empty p

(* The innermost module that is [p] or lies above it and encloses a term
   typed inside the modules [typing]: one of them or a module above one.
   [None] where no module on [p]'s path encloses the term. *)
let anchor typing p =
  let rec up = function
    | MPdot (enclosing, _) as q -> if encloses typing q then Some q else up enclosing
    | MPfile _ | MPbound _ -> None
  in
  up p

(* The declaration in scope, for a term typed inside the modules [typing],
   of the module at [q], which the structure above it gives as [mb]: its
   fields, and whether they are again an implementation ([implemented]
   says it of the structure above: the implementation of a module that
   encloses the term, or a structure in one). A structure with no type of
   its own ([Module E. ... End E.], whose type is its implementation) is
   read as it is; a sealed structure, a declared module and an alias as
   their type gives them, an alias's type being its target's declaration
   in scope where the kernel typed it, strengthened; an application as its
   type, the functor's result: its body, or its declared result type. An
   identity application, or another application that [Mod_impl.resolve]
   answers with a module, is read as that module's own declaration
   ([scope_module]), strengthened as an alias's. Below a type, each module
   is read as that type gives it. [None] for a functor, and where the
   module an application reaches cannot be placed or leads back to one
   already followed ([followed]). *)
let rec scope_declaration st typing followed implemented q mb =
  match mod_type mb, mod_expr mb with
  | MoreFunctor _, _ -> None
  | NoFunctor struc, FullStruct -> Some (index_fields struc, implemented)
  | NoFunctor struc, Algebraic (MENoFunctor (MEapply _)) when implemented ->
    (match resolution st q with
     | Mod_impl.Module s ->
       if ModPath.Set.mem s followed then None
       else
         Option.bind (scope_module st typing (ModPath.Set.add s followed) s) (fun mb ->
             match mod_type (Modops.strengthen_and_subst_module_body s mb q false) with
             | NoFunctor struc -> Some (index_fields struc, false)
             | MoreFunctor _ -> None)
     | Mod_impl.Functor_body _ | Mod_impl.No_body -> Some (index_fields struc, false))
  | NoFunctor struc, (Struct _ | Abstract | Algebraic _) -> Some (index_fields struc, false)

(* The module at [s] as its own declaration gives it in scope: as the
   module above it declares it in scope ([scope_walk]), where a module on
   that path encloses the term, else as the environment holds it. *)
and scope_module st typing followed s =
  let in_scope = match s with
    | MPdot (parent, lab) ->
      Option.map (fun e ->
          Option.bind (scope_walk st typing followed e parent) (fun (fields, _) ->
              find_module fields lab))
        (anchor typing parent)
    | MPfile _ | MPbound _ -> None
  in
  match in_scope with
  | Some found -> found
  | None ->
    match Environ.lookup_module s st.env with
    | mb -> Some mb
    | exception Not_found -> None

(* The declaration in scope of the module at [p], below the module [e] on
   its path that encloses the term: [e]'s implementation, the structure the
   term was typed inside, as the walk of [Mod_impl.implementation] reads it
   under [e]'s name inside an application ([body_fields]), through the
   aliases and identity applications that lead to it, and else as
   [fields_of_mp] reads it; and below it each module as
   [scope_declaration] gives it. The fields that [fields_of_mp] gives an
   alias or an identity application are its type, which can be a seal
   that encloses the term. *)
and scope_walk st typing followed e p =
  let rec down (fields, implemented) q = function
    | [] -> Some (fields, implemented)
    | lab :: labs ->
      let q = MPdot (q, lab) in
      Option.bind (find_module fields lab) (fun mb ->
          Option.bind (scope_declaration st typing followed implemented q mb)
            (fun read -> down read q labs))
  in
  let implementation = match body_fields st e with
    | Some fields -> Some fields
    | None -> (try Some (fields_of_mp st e) with Not_found -> None)
  in
  match implementation, labels_below e p with
  | Some fields, Some labs -> down (fields, true) e labs
  | None, _ | _, None -> None

(* Where [p] is or lies below an argument that the terms of the module at
   [m] name through a parameter of a functor whose body or result type
   they were typed in ([implementation]), the fields of the module at [p]
   as the argument's own declaration gives them, read where the application
   names the argument ([scope_module]: its seal or ascription for a sealed
   module, its target's declaration for an alias or an identity
   application, its functor's result for an application, its type for a
   declared module, and its own body for a plain structure), and down each
   module's type below it: [Some None] where that declaration does not
   reach [p]. [None] where [p] lies below no such argument. The innermost
   application's arguments come first. *)
let parameter_fields st m p =
  let arguments = (implementation st m).arguments in
  let typing = lazy (typing_modules st m) in
  List.find_map (fun arg ->
      Option.map (fun labs ->
          Option.bind (scope_module st (Lazy.force typing) ModPath.Set.empty arg)
            (fun mb -> match mod_type mb with
               | MoreFunctor _ -> None
               | NoFunctor struc ->
                 let rec down fields = function
                   | [] -> Some fields
                   | lab :: labs ->
                     Option.bind (find_module fields lab) (fun mb -> match mod_type mb with
                         | NoFunctor struc -> down (index_fields struc) labs
                         | MoreFunctor _ -> None)
                 in
                 down (index_fields struc) labs))
        (labels_below arg p))
    arguments

(* The argument that [parameter_fields] places [p] at or below: the module
   bound to the parameter a term of [m] names [p] through. [None] where [p]
   lies below no such argument. A reference below the argument is read in the
   view [Scope m], where [scoped] reads the argument's own declaration; only
   whether the walk classifies the argument ([Mod_impl.Absent] or not) and
   whether the declaration in scope gives the reference a body decide which
   views it is read in. *)
let parameter_argument st m p =
  let arguments = (implementation st m).arguments in
  List.find_map (fun arg -> Option.map (fun _ -> arg) (labels_below arg p)) arguments

(* The fields of the module at [p] as they were in scope where a term of
   the module at [m] was typed, and whether that declaration is [p]'s own
   implementation (a plain structure all the way down, [scope_walk]'s
   [implemented]; [false] through a parameter, whose argument
   [reference_views] classifies for itself), cached for the state where no
   refusal decided it ([Earlier.keep_unless_refused]): as the
   own declaration of an argument the term names [p] through gives them
   ([parameter_fields]), else below the innermost module on [p]'s path
   that encloses that term ([anchor], [scope_walk]). [None] where neither
   places [p]. *)
let scoped st m p =
  let at_m = Option.default ModPath.Map.empty (ModPath.Map.find_opt m st.scopes) in
  match ModPath.Map.find_opt p at_m with
  | Some found -> found
  | None ->
    Earlier.keep_unless_refused st (fun () ->
        match parameter_fields st m p with
        | Some fields -> Option.map (fun fields -> (fields, false)) fields
        | None ->
          let typing = typing_modules st m in
          Option.bind (anchor typing p) (fun e -> scope_walk st typing ModPath.Set.empty e p))
      (fun found -> st.scopes <- ModPath.Map.add m (ModPath.Map.add p found at_m) st.scopes)

(* [get]'s answer for [kn] in the fields of its module ([fields_of_mp]), or,
   where those do not hold it, in the implementation the walk reads that
   module in, inside an application ([body_fields]): a field that the
   sealing type hides, such as a sibling of the module that names it, or a
   field of a sealed application of a functor declared with no body, with
   the type that functor gives it. *)
let in_impl st get kn =
  let mp, lab = KerName.repr kn in
  let found = match fields_of_mp st mp with
    | fields -> get fields lab
    | exception Not_found -> None
  in
  if Option.has_some found then found
  else Option.bind (body_fields st mp) (fun fields -> get fields lab)

(* Whether [c] names no constant of its own, a ground manifest: a transparent
   body that an alias or an identity application's type can give a field in
   place of the source module's implementation, which it hides. *)
let rec no_constant c = match Constr.kind c with
  | Constr.Const _ -> false
  | _ -> Constr.fold (fun named c -> named && no_constant c) true c

(* The field [kn] names in the implementation of the source module that the
   alias or the identity application [kn]'s module leads to ([resolution]),
   whose own implementation a ground manifest that link's type gives [kn]
   stands in place of. The source must lie under no functor application:
   where it does, its implementation is the functor's body, which this
   reading does not enter. [None] where [kn]'s module is no such link, where
   it leads to no module or to one under an application, or where that
   implementation does not declare [kn]. [lookup_constant] reads this behind
   the manifest only inside a reading that went through a functor
   application: where [kn]'s own module is read through one (the
   implementation view), or where [kn] is read in the scope of a module read
   through one (a view [Scope _] an application's reading made); a reference
   read under no application keeps its public manifest. *)
let manifest_source st kn =
  let mp, lab = KerName.repr kn in
  if not (algebraic st mp) then None
  else match resolution st mp with
    | Mod_impl.Module source
      when not (ModPath.equal source mp) && not (through_application st source) ->
      (match fields_of_mp st source with
       | fields -> find_constant fields lab
       | exception Not_found -> None)
    | Mod_impl.Module _ | Mod_impl.Functor_body _ | Mod_impl.No_body -> None

(* The hidden source implementation behind a ground manifest [cb] that an
   alias or an identity application's type gives [kn] ([manifest_source]),
   read only inside a reading that went through a functor application: where
   the module [through] is read through one. [cb] must be a ground manifest
   ([no_constant]) in an algebraic module; [None] otherwise. *)
let manifest_behind st kn cb through =
  match cb.const_body with
  | Def c
    when algebraic st (KerName.modpath kn) && no_constant c
         && through_application st through ->
    manifest_source st kn
  | _ -> None

(* A public term uses its final-environment declaration. When that declaration
   has no body, its proof witness is the implementation. A term already
   reached from an implementation keeps that implementation view where an
   implementation declares the object, and takes the environment's
   declaration, in the public view, elsewhere. A term read in a view
   [Scope m] takes the declaration that was in scope where the terms of [m]
   were typed ([scoped]), and, where that declaration has no body, the
   implementation's as its proof witness. Which view a reference of a
   declaration is read in is [reference_views]'s decision alone, which
   gives [Scope m] only where [scoped] places the reference: a reference
   read in that view that it does not place is read as one in the
   implementation view. The user name, not its canonical target, selects a
   transparent Include alias. A state with no [earlier] state reads as
   [Earlier] does. *)
let rec lookup_constant st view kn =
  let impl () =
    match in_impl st find_constant (Constant.user kn) with
    | Some cb as found ->
      (* A ground manifest ([no_constant]) that an alias or an identity
         application's type gives [kn] stands in place of the source module's
         implementation; where [kn]'s module is read through a functor
         application, read that implementation, which it hides, so the view
         names what it reaches (check_closure.mli, the read-implementation
         rule). The source is read where [resolution] places it. *)
      (match manifest_behind st (Constant.user kn) cb (KerName.modpath (Constant.user kn)) with
       | Some _ as src -> src
       | None -> found)
    | None -> None
  in
  match st.earlier, view with
  | None, _ -> Earlier.lookup_constant st view kn
  | Some _, Public ->
    if Environ.mem_constant kn st.env then
      let cb = Environ.lookup_constant kn st.env in
      if Declareops.constant_has_body cb then Some (Public, cb)
      else match impl () with
        | Some cb -> Some (Implementation, cb)
        | None -> Some (Public, cb)
    else Option.map (fun cb -> (Implementation, cb)) (impl ())
  | Some _, Implementation ->
    (match impl () with
     | Some cb -> Some (Implementation, cb)
     | None -> Option.map (fun cb -> (Public, cb)) (Environ.lookup_constant_opt kn st.env))
  | Some _, Scope m ->
    let mp, lab = KerName.repr (Constant.user kn) in
    match Option.bind (scoped st m mp) (fun (fields, _) -> find_constant fields lab) with
    | Some cb when Declareops.constant_has_body cb ->
      (* where [m] is read through a functor application and the scoped
         declaration is a ground manifest an alias's type gives [kn], read the
         source implementation it hides, as the implementation view does. *)
      (match manifest_behind st (Constant.user kn) cb m with
       | Some src -> Some (view, src)
       | None -> Some (view, cb))
    | Some cb ->
      (match impl () with
       | Some cb -> Some (Implementation, cb)
       | None -> Some (view, cb))
    | None -> lookup_constant st Implementation kn

(* As [lookup_constant], for an inductive block. *)
let rec lookup_mind st view mind =
  let impl () = in_impl st find_mind (MutInd.user mind) in
  match st.earlier, view with
  | None, _ -> Earlier.lookup_mind st view mind
  | Some _, Public ->
    if Environ.mem_mind mind st.env then Some (Public, Environ.lookup_mind mind st.env)
    else Option.map (fun mib -> (Implementation, mib)) (impl ())
  | Some _, Implementation ->
    (match impl () with
     | Some mib -> Some (Implementation, mib)
     | None ->
       if Environ.mem_mind mind st.env then Some (Public, Environ.lookup_mind mind st.env)
       else None)
  | Some _, Scope m ->
    let mp, lab = KerName.repr (MutInd.user mind) in
    match Option.bind (scoped st m mp) (fun (fields, _) -> find_mind fields lab) with
    | Some mib -> Some (view, mib)
    | None -> lookup_mind st Implementation mind

(* The views the references [refs] of the declaration of an object of the
   module at [mp], selected in [declaration_view], are read in, by the rule
   check_closure.mli states:
   [lookup_constant] and [lookup_mind] then read each reference in each view
   this gives it, and a reference can be given two views, so the walk names
   what each reaches. A reference of a declaration read in the implementation
   view keeps that view unless an application is read, at [mp] or at the
   reference's own module ([through_application]); then,
   where a module above it encloses the term ([anchor]) and the term was
   typed inside the reference's module ([typed_inside]) with the
   implementation reading ([in_impl]) declaring it, it reads the
   implementation view, with the public declaration where a sealing type
   gives the reference a manifest body or a constructor type. A reference the
   term makes through a parameter of a
   functor whose body or result type it was typed in ([parameter_fields])
   takes the argument's own declaration ([Scope mp]), read where the
   application names the argument ([scoped]): its own body for a plain
   structure, its seal for a sealed module, its target for an alias, its
   functor's result for an application, its type for a declared module; the
   implementation is read with it, naming what each reaches, a plain
   structure's ([declared st arg] is [Mod_impl.Structure]) included, since a
   sealed submodule of it can hide a field's implementation behind a manifest
   body. Where the walk cannot classify the
   argument's declaration ([Absent]) or the declaration in scope does not
   declare the reference ([in_scope obj] is [None]), it reads that
   declaration, the environment's and the implementation, and names each
   (fail closed). A reference of a declaration read in the public view of a
   module an application reads ([through_application]) takes that same
   argument reading where the application makes it through a parameter, and
   keeps the public view otherwise, since no application is
   read at it. Any other reference of a declaration read in the implementation
   view, below a module that encloses the term, takes the declaration in scope
   ([Scope mp]) where [scoped] places it, with the implementation, and with the
   public declaration where the declaration in scope follows an alias or an
   identity application (not the reference's own implementation, a plain
   structure all the way down, [scoped]'s flag); or the implementation view
   where that declaration has no body or the term was typed inside the module;
   and a reference below no enclosing module takes the environment's
   declaration where that has a body. A declaration read in
   a view [Scope m] is one the terms of [m] were typed against: each of its
   references is read as one of a term of [m]. *)
let reference_views st declaration_view mp refs =
  let keep view = List.map (fun obj -> view, obj) (GlobRef.Set_env.elements refs) in
  match st.earlier, declaration_view with
  | None, view -> keep view
  | Some _, ((Public | Implementation | Scope _) as view) ->
    let m, asked = match view with
      | Scope m -> m, false
      | Public | Implementation -> mp, true
    in
    (* A public declaration whose module an application reads
       ([through_application]) is analysed too, but only a reference the
       application makes through a parameter (the argument's manifest) takes
       the implementation with the declaration; every other reference keeps
       the public view, since no application is read at it. *)
    let public_decl = match view with Public -> true | Implementation | Scope _ -> false in
    let typing = lazy (typing_modules st m) in
    let declaration_read = lazy (through_application st m) in
    let public_body = function
      | GlobRef.ConstRef c ->
        (match Environ.lookup_constant_opt c st.env with
         | Some cb -> Declareops.constant_has_body cb
         | None -> false)
      | GlobRef.IndRef (mind, _) | GlobRef.ConstructRef ((mind, _), _) ->
        Environ.mem_mind mind st.env
      | GlobRef.VarRef _ -> false
    in
    (* whether the declaration in scope declares [obj]; whether it has a
       body (a bodyless one is read as its proof witness, the implementation,
       as [lookup_constant] reads it in a view [Scope _]); and whether that
       declaration is [obj]'s own implementation (a plain structure all the
       way down, [scoped]'s flag), so that reading it alone already reads the
       implementation *)
    let in_scope = function
      | GlobRef.ConstRef c ->
        let p, lab = KerName.repr (Constant.user c) in
        Option.bind (scoped st m p) (fun (fields, impl) ->
            Option.map (fun cb -> (Declareops.constant_has_body cb, impl)) (find_constant fields lab))
      | GlobRef.IndRef (mind, _) | GlobRef.ConstructRef ((mind, _), _) ->
        let p, lab = KerName.repr (MutInd.user mind) in
        Option.bind (scoped st m p) (fun (fields, impl) ->
            Option.map (fun _ -> (true, impl)) (find_mind fields lab))
      | GlobRef.VarRef _ -> None
    in
    (* whether the implementation reading declares [obj] *)
    let implemented = function
      | GlobRef.ConstRef c -> Option.has_some (in_impl st find_constant (Constant.user c))
      | GlobRef.IndRef (mind, _) | GlobRef.ConstructRef ((mind, _), _) ->
        Option.has_some (in_impl st find_mind (MutInd.user mind))
      | GlobRef.VarRef _ -> false
    in
    let module_of = function
      | GlobRef.ConstRef c -> Some (Constant.modpath c)
      | GlobRef.IndRef (mind, _) | GlobRef.ConstructRef ((mind, _), _) ->
        Some (MutInd.modpath mind)
      | GlobRef.VarRef _ -> None
    in
    let views obj = match module_of obj with
      | None -> [view]
      | Some p when asked && not (Lazy.force declaration_read || through_application st p) ->
        [view]
      | Some p ->
        let typing = Lazy.force typing in
        let inside = lazy (typed_inside st typing p) in
        let implemented = lazy (implemented obj) in
        let outside () =
          if public_body obj && not (Lazy.force inside) then [Public] else [Implementation]
        in
        (* Append the implementation view to a declaration view, where the
           report reads a declaration in place of [obj]'s implementation, so
           the walk names what each reaches; never added twice. *)
        let with_impl views =
          if List.exists (function Implementation -> true | _ -> false) views then views
          else views @ [Implementation]
        in
        let anchored = Option.has_some (anchor typing p) in
        if (not public_decl) && anchored && Lazy.force inside && Lazy.force implemented then
          (* the term was typed inside [obj]'s module, so the implementation
             is read; where a sealing type gives [obj] a manifest body or a
             constructor type (its public declaration), that declaration
             stands in place of the implementation and is read with it. *)
          (if public_body obj then [Public; Implementation] else [Implementation])
        else match parameter_argument st m p with
          | Some arg ->
            (* the argument's own declaration in scope ([Scope m]) stands in
               place of [obj]'s implementation, read where the application
               names the argument; the implementation is read with it, naming
               what each reaches. A plain structure's own body is its
               implementation for its own fields, but a sealed submodule of it
               hides one that a manifest field's body can reach, so the
               implementation is read there too. Where the walk cannot classify
               the argument's declaration ([Absent]) or the declaration in
               scope does not declare [obj] ([None]), the declaration, the
               environment's and the implementation are all read (fail
               closed). *)
            (match in_scope obj with
             | None -> Scope m :: with_impl (outside ())
             | Some (has_body, _) ->
               (match declared st arg with
                | Mod_impl.Absent -> Scope m :: with_impl (outside ())
                | Mod_impl.Structure | Mod_impl.Sealed | Mod_impl.Alias _
                | Mod_impl.Expression ->
                  if has_body then with_impl [Scope m] else with_impl (outside ())))
          | None ->
            if public_decl then [view]
            else if not anchored then outside ()
            else (match in_scope obj with
                | Some (true, is_impl) ->
                  if is_impl then [Scope m]
                  else (match link st p with
                        | Source _ -> Scope m :: with_impl (outside ())
                        | Application | No_link -> with_impl [Scope m])
                | Some (false, _) -> if Lazy.force implemented then [Implementation] else [Scope m]
                | None -> if Lazy.force inside then [Implementation] else [Public; Implementation])
    in
    let public, implementation, scope =
      GlobRef.Set_env.fold (fun obj sets ->
          List.fold_left (fun (public, implementation, scope) view ->
              match view with
              | Public -> GlobRef.Set_env.add obj public, implementation, scope
              | Implementation -> public, GlobRef.Set_env.add obj implementation, scope
              | Scope _ -> public, implementation, GlobRef.Set_env.add obj scope)
            sets (views obj))
        refs GlobRef.Set_env.(empty, empty, empty)
    in
    List.map (fun obj -> Public, obj) (GlobRef.Set_env.elements public)
    @ List.map (fun obj -> Implementation, obj) (GlobRef.Set_env.elements implementation)
    @ List.map (fun obj -> Scope m, obj) (GlobRef.Set_env.elements scope)
