(************************************************************************)
(*         *      The Rocq Prover / The Rocq Development Team           *)
(*  v      *         Copyright INRIA, CNRS and contributors             *)
(* <O___,, * (see version control and CREDITS file for authors & dates) *)
(*   \VV/  **************************************************************)
(*    //   *    This file is distributed under the terms of the         *)
(*         *     GNU Lesser General Public License Version 2.1          *)
(*         *     (see LICENSE file for the text of the license)         *)
(************************************************************************)

(** The statement report of [rocqchk -statement-report FILE]: for each
    request, whether a constant has the type of another one, and the axioms
    and relaxed typing flags the first one rests on.

    The closure follows what [Print Assumptions] walks (vernac/assumptions.ml,
    which the checker cannot link): the body and the type of a constant, the
    parameters, arities and constructor types of an inductive block, and, for
    a constant that a module signature leaves without a body, the body that the
    module's implementation gives it. The implementation is read from the
    environment, which keeps the implementation of every module it holds, so
    an object that only the implementation declares is found too, whether its
    library was checked, loaded with -norec, or admitted. A module implemented
    by a functor application is read in the functor's body, with each
    parameter bound to its argument, by the walk of rocqchk -o's summary
    ([Mod_impl.resolve]), with that walk's two bounds and its stops; where it
    stops, the closure names the sealed parameter ([fields_of_mp]). *)

open Util
open Names
open Declarations
open Mod_declarations
open Field_index
open Closure_types

(* The state types are in closure_types.mli, and the reading that does not
   enter functor applications, which -compare's stop reads with, in
   earlier.ml ([Earlier]). *)

(* The fields of a module signature. An unapplied functor has none. *)
let fields_of_signature = function
  | NoFunctor struc -> struc
  | MoreFunctor _ -> raise Not_found

(* [Mod_impl.implementation] at [mp], cached for the state: the fields of
   the structure the walk reads as the implementation of the module at
   [mp], where it reads it inside an application, or of the result type of
   a functor declared with no body that [mp] applies, substituted as
   [fields_of_mp] substitutes a functor body, with the modules the terms of
   that structure were typed inside; [None] elsewhere and where the walk
   stops. *)
let implementation st mp =
  match ModPath.Map.find_opt mp st.bodies with
  | Some found -> found
  | None ->
    let found = match Mod_impl.implementation st.env mp with
      | Some (structure, subst, inside) ->
        Some (index_fields
                (Mod_declarations.subst_structure Mod_declarations.subst_dom_codom subst mp structure),
              inside)
      | None | exception Mod_impl.Stop _ -> None
    in
    st.bodies <- ModPath.Map.add mp found st.bodies;
    found

let body_fields st mp = Option.map fst (implementation st mp)

(* The modules whose implementation the terms read at [mp] inside an
   application were typed inside, each with the modules below it; none
   where the walk reads no implementation at [mp] inside one. *)
let body_inside st mp = match implementation st mp with
  | Some (_, inside) -> inside
  | None -> []

(* With [-d statement-report-walk], one line for each module path the
   closure resolves through [Mod_impl.resolve], when it resolves it:
   "walk <path>: <answer>, <n> steps", the answer being "module <path>",
   "functor body", "no body", or "stop: " and where and why the walk
   stopped, and <n> the steps the walk took. The whole line is one string,
   so that the printer cannot break it. With the flag, a path whose answer
   is a module implemented by an expression has that module resolved
   too, with a line of its own, so that the lines name the application an
   alias leads to even where the closure needs only the alias; without
   the flag, the closure resolves only the paths it needs, and the answers
   are the same either way. *)
let walk_debug_flag, _ = CDebug.create_full ~name:"statement-report-walk" ()

(* [Mod_impl.resolve]'s answer for the module at [mp]. Where its walk
   stops, the answer is [No_body]: nothing is read, and the closure keeps
   the public declaration. Each path is resolved once for a state, and the
   answer is kept before the debug channel resolves its module, so that a
   cycle of such answers ends. *)
let rec resolution st mp =
  match ModPath.Map.find_opt mp st.resolutions with
  | Some r -> r
  | None ->
    let r, steps, answer =
      match Mod_impl.resolve st.env mp with
      | r, steps ->
        r, steps, (fun () -> match r with
            | Mod_impl.Module source -> "module " ^ ModPath.to_string source
            | Mod_impl.Functor_body _ -> "functor body"
            | Mod_impl.No_body -> "no body")
      | exception Mod_impl.Stop { at; why; steps } ->
        Mod_impl.No_body, steps,
        (fun () -> "stop: " ^ Pp.string_of_ppcmds at ^ ", " ^ Pp.string_of_ppcmds why)
    in
    if CDebug.get_flag walk_debug_flag then
      Feedback.msg_debug
        (Pp.str (Printf.sprintf "[statement-report-walk] walk %s: %s, %d steps"
                   (ModPath.to_string mp) (answer ()) steps));
    st.resolutions <- ModPath.Map.add mp r st.resolutions;
    (match r with
     | Mod_impl.Module s when CDebug.get_flag walk_debug_flag && algebraic st s ->
       ignore (resolution st s : Mod_impl.resolution)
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
     ([Not_found]): the caller then keeps the public declaration. *)
and fields_of_mp st mp =
  match ModPath.Map.find_opt mp st.fields with
  | Some fields -> fields
  | None ->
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
         | Mod_impl.Functor_body { structure; subst } ->
           Mod_declarations.subst_structure Mod_declarations.subst_dom_codom subst mp structure
         | Mod_impl.No_body -> raise Not_found)
      | Struct (_, struc) -> fields_of_signature (Modops.annotate_struct_body struc (mod_type mb))
      | Abstract | FullStruct -> fields_of_signature (mod_type mb)
    in
    let fields = index_fields fields in
    st.fields <- ModPath.Map.add mp fields st.fields;
    fields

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
  let rec split mp labs = match mp with
    | MPdot (enclosing, lab) -> split enclosing (lab :: labs)
    | MPfile _ | MPbound _ -> mp, labs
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
            let given = List.fold_left (fun mp lab -> MPdot (mp, lab)) target (lab :: labs) in
            if ModPath.Set.mem given seen then None else read (ModPath.Set.add given seen) given
    in
    let root, labs = split source [] in
    scope root labs
  in
  read (ModPath.Set.singleton source) source

(* Whether the implementation of the module at [mp] is read through a
   functor application: [mp] is at or under one ([at_or_under_application]),
   or it is an alias, an identity application or a chain of them whose
   source lies at or under one, each link as its expression names it: an
   alias by the path it names, which the walk can follow further to a
   module outside every application, as [Sub := A] in a functor's body
   leads [C := R.Sub] to the argument of [R]; an application by the module
   [Mod_impl.resolve] says it reaches. [at_or_under_application] decides
   each link that [Mod_impl.resolve] answers with a functor body, no body
   or a stop, a cycle included, which counts as an application
   ([ends_at_application]); [seen] only ends the loop over the targets the
   aliases name. *)
let through_application st mp =
  let rec follow seen mp =
    at_or_under_application st mp
    || (not (ModPath.Set.mem mp seen)
        && match mod_expr (lookup_module_in_impl st mp) with
        | Algebraic (MENoFunctor (MEident target)) -> follow (ModPath.Set.add mp seen) target
        | Algebraic _ ->
          (match resolution st mp with
           | Mod_impl.Module s -> follow (ModPath.Set.add mp seen) s
           | Mod_impl.Functor_body _ | Mod_impl.No_body ->
             (* answered above: [ends_at_application] holds for [mp] *)
             true)
        | Struct _ | FullStruct | Abstract -> false
        | exception Not_found -> false)
  in
  follow ModPath.Set.empty mp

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

(* A public term uses its final-environment declaration. When that declaration
   has no body, its proof witness is the implementation. A term already
   reached from an implementation keeps that implementation view, except
   for a constant to which the environment gives a body, in a module at or
   under a functor application ([at_or_under_application]): its
   declaration is the environment's, as vernac/assumptions.ml takes it,
   since the application's body can rest on what that definition does not.
   The user name, not its canonical target, selects a transparent Include
   alias. A state with no [earlier] state reads as [Earlier] does. *)
let lookup_constant st view kn =
  let impl () = in_impl st find_constant (Constant.user kn) in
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
    let env_cb = Environ.lookup_constant_opt kn st.env in
    match env_cb with
    | Some cb when Declareops.constant_has_body cb
                   && at_or_under_application st (Constant.modpath kn) ->
      Some (Public, cb)
    | Some _ | None ->
      match impl () with
      | Some cb -> Some (Implementation, cb)
      | None -> Option.map (fun cb -> (Public, cb)) env_cb

(* As [lookup_constant], for an inductive block, with no exception. *)
let lookup_mind st view mind =
  let impl () = in_impl st find_mind (MutInd.user mind) in
  match st.earlier, view with
  | None, _ -> Earlier.lookup_mind st view mind
  | Some _, Public ->
    if Environ.mem_mind mind st.env then Some (Public, Environ.lookup_mind mind st.env)
    else Option.map (fun mib -> (Implementation, mib)) (impl ())
  | Some _, Implementation ->
    match impl () with
    | Some mib -> Some (Implementation, mib)
    | None ->
      if Environ.mem_mind mind st.env then Some (Public, Environ.lookup_mind mind st.env)
      else None

(** {6 The objects a declaration mentions} *)

(* A term is a graph with shared nodes: [seen] skips a node already walked in
   the same declaration, as vernac/assumptions.ml does, with a cache of the
   same size. The cache is lossy and direct-mapped: a miss only walks the node
   again. *)
let cache_size = 1 lsl 18

let fresh_gen st = st.shared.gen <- st.shared.gen + 1; st.shared.gen

let seen st gen c =
  let cache = st.shared in
  let i = Constr.hash_bounded c land (cache_size - 1) in
  if Int.equal cache.gens.(i) gen && cache.keys.(i) == c then true
  else begin
    cache.gens.(i) <- gen;
    cache.keys.(i) <- c;
    false
  end

let empty_refs = GlobRef.Set_env.empty, GlobRef.Set_env.empty

let add_ref view obj (public, implementation) = match view with
  | Public -> GlobRef.Set_env.add obj public, implementation
  | Implementation -> public, GlobRef.Set_env.add obj implementation

let add_mind view mind refs = add_ref view (GlobRef.IndRef (mind, 0)) refs

(* The primitive type a literal has, which the kernel looks up to type it. *)
let add_prim view prim refs = match prim with
  | Some c -> add_ref view (GlobRef.ConstRef c) refs
  | None -> refs

let refs_to_list (public, implementation) =
  List.map (fun obj -> Public, obj) (GlobRef.Set_env.elements public)
  @ List.map (fun obj -> Implementation, obj) (GlobRef.Set_env.elements implementation)

(* The references [refs] of the declaration of an object of the module at
   [mp], selected in [declaration_view]. Where that is the implementation,
   read through a functor application ([through_application]), in a state
   with an [earlier] state, a constant or an inductive block outside the
   modules whose implementation the term was typed inside takes its public
   declaration where the environment gives the constant a body, transparent
   or opaque, or holds the block, as vernac/assumptions.ml takes them: a
   term of a functor's body was typed against the signatures of the
   functor's parameters, so it cannot rest on an argument's implementation,
   only on the public declaration the kernel checked the argument against.
   The term was typed inside [mp] and the modules [body_inside] gives for
   it, each with the modules below it: the application, the outermost
   module below the root (a library or a functor parameter) that encloses
   the functor's declaration, whose implementation the functor's body was
   typed against
   (dispatch://BET-1404/comment/acee5f77-fb23-4963-914c-b9f012fb9c13), and
   those the structure declaring the functor was typed inside, so that a
   functor declared in a functor's body, or a module that an identity
   application in that body reaches, keeps them too; each as the term's
   references name it, under the substitution it is read with.
   Wherever no application is read, a term reached from an implementation
   keeps that view
   (dispatch://BET-1404/comment/dd990b07-7daf-44ea-943c-acb07d8d0245).
   Each module [body_inside] gives lies below a library root or a functor
   parameter, so a constant
   or a block of a library's own structure, outside [mp], is outside them
   all: [outside_public] takes the walk that [body_inside] takes only for
   a reference of a module, outside [mp], that has a public declaration. *)
let outside_public st declaration_view mp refs =
  let modpath = function
    | GlobRef.ConstRef c -> Some (Constant.modpath c)
    | GlobRef.IndRef (mind, _) | GlobRef.ConstructRef ((mind, _), _) -> Some (MutInd.modpath mind)
    | GlobRef.VarRef _ -> None
  in
  let outside inside obj = match modpath obj with
    | Some p -> not (List.exists (fun m -> ModPath.subpath m p) inside)
    | None -> false
  in
  let public = function
    | GlobRef.ConstRef c ->
      (match Environ.lookup_constant_opt c st.env with
       | Some cb -> Declareops.constant_has_body cb
       | None -> false)
    | GlobRef.IndRef (mind, _) | GlobRef.ConstructRef ((mind, _), _) -> Environ.mem_mind mind st.env
    | GlobRef.VarRef _ -> false
  in
  match st.earlier, declaration_view with
  | None, _ | Some _, Public -> refs
  | Some _, Implementation ->
    let candidates =
      GlobRef.Set_env.filter (fun obj -> outside [mp] obj && public obj) (snd refs) in
    if GlobRef.Set_env.is_empty candidates || not (through_application st mp) then refs
    else
      let inside = lazy (body_inside st mp) in
      let moved = GlobRef.Set_env.filter (fun obj -> match modpath obj with
          | Some (MPdot _) -> outside (Lazy.force inside) obj
          | Some (MPfile _ | MPbound _) -> true
          | None -> false)
          candidates in
      GlobRef.Set_env.union moved (fst refs), GlobRef.Set_env.diff (snd refs) moved

(* The walk keeps its own list of terms to visit, so its depth does not depend
   on the depth of the terms. A term retains the declaration view that typed
   it. The inductive of a [match] and of a projection, and the primitive type
   of a literal or an array, are objects the term relies on even though no
   subterm names them. *)
let rec walk st gen refs = function
  | [] -> refs
  | (view, c) :: todo ->
    let open Constr in
    let retro = Environ.retroknowledge st.env in
    match kind c with
    | Rel _ | Var _ | Sort _ | Meta _ | Evar _ -> walk st gen refs todo
    | Int _ -> walk st gen (add_prim view retro.Retroknowledge.retro_int63 refs) todo
    | Float _ -> walk st gen (add_prim view retro.Retroknowledge.retro_float64 refs) todo
    | String _ -> walk st gen (add_prim view retro.Retroknowledge.retro_string refs) todo
    | Const (kn, _) -> walk st gen (add_ref view (GlobRef.ConstRef kn) refs) todo
    | Ind ((mind, _), _) | Construct (((mind, _), _), _) ->
      walk st gen (add_mind view mind refs) todo
    | Cast _ | Prod _ | Lambda _ | LetIn _ | App _ | Proj _ | Case _ | Fix _ | CoFix _ | Array _ ->
      if seen st gen c then walk st gen refs todo
      else
        let refs = match kind c with
          | Case (ci, _, _, _, _, _, _) -> add_mind view (fst ci.ci_ind) refs
          | Proj (p, _, _) -> add_mind view (Projection.mind p) refs
          | Array _ -> add_prim view retro.Retroknowledge.retro_array refs
          | _ -> refs
        in
        walk st gen refs (fold (fun todo c -> (view, c) :: todo) todo c)

let push_context view ctx todo =
  List.fold_left (fun todo d ->
      Context.Rel.Declaration.fold_constr (fun c todo -> (view, c) :: todo) d todo)
    todo ctx

let unresolved = { refs = []; axiom = true; flags = [] }

(* Test-only seam, beside [test_fault] below: a test sets this to make the
   opaque accessor fail for one constant, so the unreadable-body warning has a
   test without a damaged .vo. The real failures it stands for — a proof stored
   nowhere, and a lazy reader refusing a table whose bytes changed since intern
   — are not reachable from this test suite's own objects. *)
let test_unreadable_opaque kn =
  match Sys.getenv_opt "COQ_TEST_SUITE_STATEMENT_REPORT_UNREADABLE" with
  | Some c when String.equal c (Constant.to_string kn) ->
    CErrors.user_err Pp.(str "test unreadable opaque body")
  | None | Some _ -> ()

(* Whether this is the first node, in [st] or in the state it shares
   [shared] with, to find that the opaque body of [kn], reached in [view],
   cannot be read; records that it is. *)
let first_unreadable st view kn =
  let s = st.shared in
  let warned = match view with
    | Public -> s.warned_public
    | Implementation -> s.warned_implementation
  in
  not (Cset_env.mem kn warned)
  && begin
    (match view with
     | Public -> s.warned_public <- Cset_env.add kn warned
     | Implementation -> s.warned_implementation <- Cset_env.add kn warned);
    true
  end

(* The node of the constant [kn], reached in [view], whose declaration [cb]
   the lookup selected in [declaration_view]. With [at_stop], the node that
   the stop of [axioms_and_flags] builds for a permitted constant the
   environment does not declare, from its declaration in this closure with
   no body, keeps the references as that declaration's view gives them:
   [outside_public] does not apply to it. *)
let declaration_node ?(at_stop = false) st view kn declaration_view cb =
  (* An opaque body that cannot be read is reported as an axiom, as
     vernac/assumptions.ml's [get_constant_body] does: a constant whose body
     this process cannot see rests on something it cannot check. The read can
     fail for two unrelated reasons, though — the proof was not stored, which
     is what upstream means, or the table could not be READ (damaged bytes, or
     a lazy reader refusing a table whose bytes changed since intern) — and
     the verdict alone does not tell them apart. So the failure is named here.
     The exit status is deliberately unchanged: a stored-nowhere body is an
     ordinary answer, and failing the whole check on it would turn every
     delayed proof into a failed grade. A reader who needs certainty reads the
     warning, which names the constant. It is given once for each view and
     constant, across a state and its [earlier] state. *)
  let body, axiom = match cb.const_body with
    | Def c -> [declaration_view, c], false
    | OpaqueDef o ->
      (match (test_unreadable_opaque kn; st.access o) with
       | c, _ -> [declaration_view, c], false
       | exception e when CErrors.noncritical e ->
         if first_unreadable st view kn then
           Feedback.msg_warning
             Pp.(str "Statement report: the opaque body of " ++ str (Constant.to_string kn)
                 ++ str " could not be read, so it is reported as an axiom: " ++ CErrors.print e);
         [], true)
    | Undef _ | Primitive _ | Symbol _ -> [], true
  in
  let refs = walk st (fresh_gen st) empty_refs ((declaration_view, cb.const_type) :: body) in
  let refs =
    if at_stop then refs else outside_public st declaration_view (Constant.modpath kn) refs in
  { refs = refs_to_list refs; axiom; flags = Relaxed_flags.of_constant kn cb }

let constant_node st view kn =
  match lookup_constant st view kn with
  | None -> unresolved
  | Some (declaration_view, cb) -> declaration_node st view kn declaration_view cb

let mind_node st view mind =
  match lookup_mind st view mind with
  | None -> unresolved
  | Some (declaration_view, mib) ->
    let todo =
      Array.fold_left (fun todo mip ->
          push_context declaration_view mip.mind_arity_ctxt
            (Array.fold_left (fun todo c -> (declaration_view, c) :: todo) todo mip.mind_user_lc))
        (push_context declaration_view mib.mind_params_ctxt []) mib.mind_packets
    in
    let refs = walk st (fresh_gen st) empty_refs todo in
    let refs = outside_public st declaration_view (MutInd.modpath mind) refs in
    Array.iter (fun mip ->
        if not (CheckNames.valid_id mip.mind_typename) then
          CErrors.user_err
            Pp.(str ("The statement report reached the inductive type name " ^
                     CheckNames.quote (Id.to_string mip.mind_typename) ^
                     ", which is not an identifier.")))
      mib.mind_packets;
    { refs = refs_to_list refs; axiom = false; flags = Relaxed_flags.of_mind mind mib }

let node st view obj =
  let nodes = match view with
    | Public -> st.public_nodes
    | Implementation -> st.implementation_nodes
  in
  match GlobRef.Map_env.find_opt obj nodes with
  | Some n -> n
  | None ->
    let n = match obj with
      | GlobRef.ConstRef kn -> constant_node st view kn
      | GlobRef.IndRef (mind, _) | GlobRef.ConstructRef ((mind, _), _) -> mind_node st view mind
      | GlobRef.VarRef _ -> { refs = []; axiom = false; flags = [] }
    in
    begin match view with
    | Public -> st.public_nodes <- GlobRef.Map_env.add obj n st.public_nodes
    | Implementation -> st.implementation_nodes <- GlobRef.Map_env.add obj n st.implementation_nodes
    end;
    n

(** The axioms and flags of every object reachable from [root]. The axioms
    are the objects themselves, not their printed names: two objects can
    print the same name (a constant [Q.g] of a module [Q] of the library
    [R.P] prints as the constant [g] of the library [R.P.Q]), and the
    comparator must tell them apart. A name the report must not print stops
    the walk ([Printed_names.check_printed_name]). With [stop], the walk
    asks it of each constant it reaches, with the view that reached it:
    where it answers a node, that node stands for the constant's in this
    state, and the walk goes on from its references; the node caches do not
    hold it. A node that a guard of [Earlier] ends ([Earlier.Guarded]),
    which only the earlier state's lookups meet, is read as none: no axiom,
    flag or reference. *)
let closure ?stop st root =
  let node_of view obj = match obj, stop with
    | GlobRef.ConstRef c, Some stop ->
      (match stop view c with Some n -> n | None -> node st view obj)
    | GlobRef.ConstRef _, None
    | (GlobRef.IndRef _ | GlobRef.ConstructRef _ | GlobRef.VarRef _), _ -> node st view obj
  in
  let rec loop public_seen implementation_seen axioms flags = function
    | [] -> axioms, flags
    | (view, obj) :: todo ->
      let seen = match view with
        | Public -> GlobRef.Set_env.mem obj public_seen
        | Implementation -> GlobRef.Set_env.mem obj implementation_seen
      in
      if seen then loop public_seen implementation_seen axioms flags todo
      else
        let n =
          try node_of view obj with Earlier.Guarded -> { refs = []; axiom = false; flags = [] } in
        if n.axiom || not (List.is_empty n.flags) then Printed_names.check_printed_name obj;
        let axioms = if n.axiom then GlobRef.Set_env.add obj axioms else axioms in
        let flags =
          List.fold_left (fun flags f -> Printed_names.FlagSet.add f flags) flags n.flags in
        let public_seen, implementation_seen = match view with
          | Public -> GlobRef.Set_env.add obj public_seen, implementation_seen
          | Implementation -> public_seen, GlobRef.Set_env.add obj implementation_seen
        in
        loop public_seen implementation_seen axioms flags (List.rev_append n.refs todo)
  in
  loop GlobRef.Set_env.empty GlobRef.Set_env.empty GlobRef.Set_env.empty Printed_names.FlagSet.empty
    [Public, root]

(* The axioms and flags of [closure], each declaration named once. Two
   objects whose canonical names agree are one declaration, reached under
   the name an alias, an identity application or the strengthening of
   either gives it and under its target's, as where a field's type is read
   under the alias's name and its body leads to the target's; the report
   names it once, where Print Assumptions can name it under each name. The
   name kept is the one that is its canonical name, the target's, where
   one of them is, as on F37, and else the first by user name. -compare's
   stop asks the earlier closure as [closure] gives it
   ([axioms_and_flags]). *)
let named_once (axioms, flags) =
  let canonical_named = function
    | GlobRef.ConstRef c -> KerName.equal (Constant.user c) (Constant.canonical c)
    | GlobRef.IndRef (mind, _) | GlobRef.ConstructRef ((mind, _), _) ->
      KerName.equal (MutInd.user mind) (MutInd.canonical mind)
    | GlobRef.VarRef _ -> true
  in
  (* [kept] with [x], whose object is [obj], keyed by [obj]'s canonical name
     ([GlobRef.Map]): of the names of one declaration, the first in user
     order, unless a later one is its canonical name *)
  let keep obj x kept =
    GlobRef.Map.update obj (function
        | Some (k, kobj) when not (canonical_named obj) || canonical_named kobj -> Some (k, kobj)
        | Some _ | None -> Some (x, obj))
      kept
  in
  let kept_values add kept init = GlobRef.Map.fold (fun _ (x, _) acc -> add x acc) kept init in
  let axioms =
    List.fold_left (fun kept x -> keep x x kept) GlobRef.Map.empty
      (List.sort GlobRef.UserOrd.compare (GlobRef.Set_env.elements axioms))
  in
  (* the flags of each kind as the axioms *)
  let flags =
    List.fold_left (fun kept ((kind, obj) as x) ->
        CString.Map.update kind
          (fun m -> Some (keep obj x (Option.default GlobRef.Map.empty m))) kept)
      CString.Map.empty (Printed_names.FlagSet.elements flags)
  in
  kept_values GlobRef.Set_env.add axioms GlobRef.Set_env.empty,
  CString.Map.fold (fun _ m acc -> kept_values Printed_names.FlagSet.add m acc)
    flags Printed_names.FlagSet.empty

(** {6 The type match} *)

(* Whether the model constant can stand for the trusted constant in a module
   sealed by a signature that declares the trusted type T: whether [Definition
   f := model] ([Polymorphic] when T is) is accepted for the field [Parameter f
   : T] (kernel/subtyping.ml's [check_constant]). The model's type must be
   cumulative to T. Against a monomorphic T, a needed universe constraint is
   added when it is consistent with the environment; against a polymorphic T,
   the definition's universe context must be T's and adds no constraint.
   Elaborating the definition takes a polymorphic model at fresh universes,
   and can minimize them when the model's universe context has sort variables
   or constraints; this check does not replay that, so it answers
   [universes-differ] for such a model, which the sealing may still accept.
   A release lane's release_toolchain.py ([checker_verdicts]) reads the
   verdicts a statement line can carry from the string literals of this
   top-level definition and of [print], in this file, and from the fifth
   field of [print]'s "statement ..." format strings (dispatch://BET-1404:
   round 9 broke it by moving [type_verdict] out of this file); a test of
   that lane pins the tokens it reads. Keep both definitions here, with
   their verdicts written as literals. *)
let type_verdict env model trusted =
  let cm = Environ.lookup_constant model env and ct = Environ.lookup_constant trusted env in
  let infer env =
    let state = Environ.universes env, Universe_inference.infer_universes in
    match Conversion.generic_conv Conversion.CUMUL ~l2r:false TransparentState.full env state
            cm.const_type ct.const_type with
    | Result.Ok _ -> "match"
    | Result.Error None -> "mismatch"
    | Result.Error (Some ()) -> "universes-differ"
  in
  (* The definition's context [am] must be T's context [at]; the types are
     compared under [at]. A failure that ignoring universe levels removes needs a
     constraint that [at] does not give. *)
  let against_polymorphic am at =
    if Subtyping.check_polymorphic_universes env at am then
      let env = Environ.push_context ~strict:false (UVars.AbstractContext.repr at) env in
      match Conversion.default_conv_leq env cm.const_type ct.const_type with
      | Result.Ok () -> "match"
      | Result.Error () ->
        match Conversion.default_conv_leq (Environ.set_type_in_type true env)
                cm.const_type ct.const_type with
        | Result.Ok () -> "universes-differ"
        | Result.Error () -> "mismatch"
    else "universes-differ"
  in
  let minimizable am =
    fst (UVars.AbstractContext.size am) > 0
    || not (PConstraints.is_empty (UVars.UContext.constraints (UVars.AbstractContext.repr am)))
  in
  match cm.const_universes, ct.const_universes with
  | Monomorphic, Monomorphic -> infer env
  | Monomorphic, Polymorphic at -> against_polymorphic UVars.AbstractContext.empty at
  | Polymorphic am, _ when minimizable am -> "universes-differ"
  | Polymorphic am, Monomorphic ->
    (* The model's bound universes are fresh in [env]: they are its instance. The
       definition declares them as global universes, which [Global.push_context_set]
       does with [~strict:true], so each is above [Set] and cannot be taken as it. *)
    infer (Environ.push_context ~strict:true (UVars.AbstractContext.repr am) env)
  | Polymorphic am, Polymorphic at -> against_polymorphic am at

(** {6 The report} *)

(* One message per line, so that a long report never builds one [Pp.t]. *)
let line fmt = Printf.ksprintf (fun s -> Feedback.msg_notice (Pp.str s)) fmt

(* Test-only seam: a test sets this for one process to exercise the public
   incomplete-report contract. It has no effect unless the test variable is
   explicitly set. *)
let test_fault () =
  match Sys.getenv_opt "COQ_TEST_SUITE_STATEMENT_REPORT_FAILURE" with
  | Some "1" -> CErrors.user_err Pp.(str "test statement-report failure")
  | None | Some _ -> ()

(* A state with every cache empty, and its [earlier] state, which shares
   its environment, its opaque accessor and [shared]. *)
let closure_state env access =
  let shared = {
    gen = 0; keys = Array.make cache_size Constr.mkProp; gens = Array.make cache_size (-1);
    warned_public = Cset_env.empty; warned_implementation = Cset_env.empty;
    entry_budget = Earlier.entry_budget env;
    entry_left = 0;
  }
  in
  let empty earlier = {
    env; access; fields = ModPath.Map.empty; resolutions = ModPath.Map.empty;
    bodies = ModPath.Map.empty;
    public_nodes = GlobRef.Map_env.empty; implementation_nodes = GlobRef.Map_env.empty;
    earlier;
    reading = Earlier.no_reading;
    shared;
  }
  in
  empty (Some (empty None))

(* A release lane reads this definition's verdicts: see [type_verdict]. *)
let print env access requests =
  let index =
    Environ.fold_constants (fun c _ acc -> CString.Map.add (Constant.to_string c) c acc)
      env CString.Map.empty
  in
  let st = closure_state env access in
  line "STATEMENT REPORT";
  test_fault ();

  List.iter (fun { Statement_requests.req_name; req_model; req_trusted } ->
      let trusted = Option.default "-" req_trusted in
      match CString.Map.find_opt req_model index with
      | None -> line "statement %s %s %s model-missing 0 0" req_name req_model trusted
      | Some model ->
        let axioms, flags = named_once (closure st (GlobRef.ConstRef model)) in
        let axioms = Printed_names.axiom_names axioms and flags = Printed_names.flag_names flags in
        let verdict = match req_trusted with
          | None -> "not-requested"
          | Some t ->
            match CString.Map.find_opt t index with
            | None -> "trusted-missing"
            | Some t -> type_verdict env model t
        in
        line "statement %s %s %s %s %d %d" req_name req_model trusted verdict
          (CString.Set.cardinal axioms) (CString.Set.cardinal flags);
        CString.Set.iter (line "axiom %s %s" req_name) axioms;
        CString.Set.iter (line "flag %s %s" req_name) flags)
    requests;
  line "END STATEMENT REPORT"

(** {6 The closure, for [rocqchk -compare]} *)

(* The comparator needs the axioms and flags of a constant, not the report's
   text, and it asks for several constants in one run, so the walk's caches
   are built once and kept. *)

type closure_state = state

(* The stop with [permitted] is the one [Check_closure.axioms_and_flags]
   states (check_closure.mli). *)
let axioms_and_flags st ?permitted kn =
  let root = GlobRef.ConstRef kn in
  let stop = Option.map (fun permitted ->
      let e = Option.default st st.earlier in
      let earlier_axioms, _ = closure e root in
      fun view c ->
        let obj = GlobRef.ConstRef c in
        if not (permitted obj) then None
        else match Environ.lookup_constant_opt c st.env with
          | Some cb when Declareops.constant_has_body cb ->
            if not (GlobRef.Set_env.mem obj earlier_axioms) then None
            else (try Some (node e view obj) with Earlier.Guarded -> None)
          | Some cb ->
            (try Some (node e view obj)
             with Earlier.Guarded -> Some (declaration_node e view c Public cb))
          | None ->
            (* [c]'s declaration without its body, where the earlier reading
               reads no declaration of [c] or gives up. Where the earlier node
               raises [Earlier.Guarded]: that declaration if the earlier walk
               named [c] as an axiom (it was one there), and no stop if the
               earlier reading found [c], so that this closure reads [c]
               itself. So the stop never raises [Earlier.Guarded], which
               [closure]'s handler of each node would take for a node with no
               references. No input is known to reach either fallback: the
               earlier walk built the node of each of its axioms without a
               guard, and [lookup_constant e] has just read the fields the
               node is built from. *)
            let bodyless () = match lookup_constant st view c with
              | Some (dview, cb) ->
                declaration_node ~at_stop:true st view c dview { cb with const_body = Undef None }
              | None -> unresolved
            in
            if GlobRef.Set_env.mem obj earlier_axioms then
              Some (try node e view obj with Earlier.Guarded -> bodyless ())
            else (match lookup_constant e view c with
                | Some _ -> (try Some (node e view obj) with Earlier.Guarded -> None)
                | None | exception Earlier.Guarded -> Some (bodyless ())))
      permitted
  in
  let axioms, flags = named_once (closure ?stop st root) in
  let axioms =
    List.map (fun obj -> Printed_names.name_of obj, obj) (GlobRef.Set_env.elements axioms) in
  let flags =
    List.map (fun (kind, obj) -> kind, Printed_names.name_of obj, obj)
      (Printed_names.FlagSet.elements flags)
    |> List.stable_sort (fun (k1, n1, _) (k2, n2, _) ->
        let c = String.compare k1 k2 in if Int.equal c 0 then String.compare n1 n2 else c)
  in
  List.stable_sort (fun (a, _) (b, _) -> String.compare a b) axioms, flags
