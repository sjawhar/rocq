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
    stops, the closure names the sealed parameter ([Module_reading]). *)

open Util
open Names
open Declarations
open Closure_types

(* The state types are in closure_types.mli; the module reading in
   module_reading.ml ([Module_reading]); the view rule, which this file
   reaches through [lookup_constant], [lookup_mind] and [reference_views],
   in view_rule.ml ([View_rule]); and the reading that does not enter
   functor applications, which the union closure walks for every statement
   and every theorem, in earlier.ml ([Earlier]). *)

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

(* The primitive type a literal has, which the kernel looks up to type it. *)
let add_prim prim refs = match prim with
  | Some c -> GlobRef.Set_env.add (GlobRef.ConstRef c) refs
  | None -> refs

let add_mind mind refs = GlobRef.Set_env.add (GlobRef.IndRef (mind, 0)) refs

(* The objects the terms [todo] of one declaration mention. The walk keeps
   its own list of terms to visit, so its depth does not depend on the depth
   of the terms. The inductive of a [match] and of a projection, and the
   primitive type of a literal or an array, are objects the term relies on
   even though no subterm names them. *)
let rec walk st gen refs = function
  | [] -> refs
  | c :: todo ->
    let open Constr in
    let retro = Environ.retroknowledge st.env in
    match kind c with
    | Rel _ | Var _ | Sort _ | Meta _ | Evar _ -> walk st gen refs todo
    | Int _ -> walk st gen (add_prim retro.Retroknowledge.retro_int63 refs) todo
    | Float _ -> walk st gen (add_prim retro.Retroknowledge.retro_float64 refs) todo
    | String _ -> walk st gen (add_prim retro.Retroknowledge.retro_string refs) todo
    | Const (kn, _) -> walk st gen (GlobRef.Set_env.add (GlobRef.ConstRef kn) refs) todo
    | Ind ((mind, _), _) | Construct (((mind, _), _), _) ->
      walk st gen (add_mind mind refs) todo
    | Cast _ | Prod _ | Lambda _ | LetIn _ | App _ | Proj _ | Case _ | Fix _ | CoFix _ | Array _ ->
      if seen st gen c then walk st gen refs todo
      else
        let refs = match kind c with
          | Case (ci, _, _, _, _, _, _) -> add_mind (fst ci.ci_ind) refs
          | Proj (p, _, _) -> add_mind (Projection.mind p) refs
          | Array _ -> add_prim retro.Retroknowledge.retro_array refs
          | _ -> refs
        in
        walk st gen refs (fold (fun todo c -> c :: todo) todo c)

let push_context ctx todo =
  List.fold_left (fun todo d ->
      Context.Rel.Declaration.fold_constr (fun c todo -> c :: todo) d todo)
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
   cannot be read; records that it is. A view [Scope _] counts as the
   implementation view. *)
let first_unreadable st view kn =
  let s = st.shared in
  let warned = match view with
    | Public -> s.warned_public
    | Implementation | Scope _ -> s.warned_implementation
  in
  not (Cset_env.mem kn warned)
  && begin
    (match view with
     | Public -> s.warned_public <- Cset_env.add kn warned
     | Implementation | Scope _ -> s.warned_implementation <- Cset_env.add kn warned);
    true
  end

(* The node of the constant [kn], reached in [view], whose declaration [cb]
   the lookup selected in [declaration_view]. With [at_stop], the node that
   the stop of [axioms_and_flags] builds for a permitted constant the
   environment does not declare, from its declaration in this closure with
   no body, keeps the references as that declaration's view gives them:
   [reference_views] does not apply to it. *)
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
    | Def c -> [c], false
    | OpaqueDef o ->
      (match (test_unreadable_opaque kn; st.access o) with
       | c, _ -> [c], false
       | exception e when CErrors.noncritical e ->
         if first_unreadable st view kn then
           Feedback.msg_warning
             Pp.(str "Statement report: the opaque body of " ++ str (Constant.to_string kn)
                 ++ str " could not be read, so it is reported as an axiom: " ++ CErrors.print e);
         [], true)
    | Undef _ | Primitive _ | Symbol _ -> [], true
  in
  let refs = walk st (fresh_gen st) GlobRef.Set_env.empty (cb.const_type :: body) in
  (* [reference_views] gives the views each reference is read in. In a
     reading entered through a functor application, a reference whose
     declaration stands in place of its implementation is returned in both
     that declaration's view and the implementation view, whatever the
     declaration's body, so the walk builds a node for each and the report
     names what each reaches (check_closure.mli, the read-implementation
     rule); [Module_reading] decides it, so this node is built the same way
     either way. *)
  let refs =
    if at_stop then
      List.map (fun obj -> declaration_view, obj) (GlobRef.Set_env.elements refs)
    else View_rule.reference_views st declaration_view (Constant.modpath kn) refs in
  { refs; axiom; flags = Relaxed_flags.of_constant kn cb }

(* A copied field's declared type, under its copy's substitution
   ([Module_reading.copied_field]): its public-view dependencies are read
   beside the implementation's. Public declarations already read that type;
   the earlier reading enters no copy's implementation. *)
let copied st view kn =
  match st.earlier, view with
  | Some _, (Implementation | Scope _) -> Module_reading.copied_field st kn
  | None, _ | Some _, Public -> None

(* Whether the constant is a sealed owner's parameter that Print Assumptions
   names: its public declaration has no body, the implementation reading
   gives it only the same field of the module the owner's expression
   reaches ([cb]'s body, the strengthening of [Module C : MT := R.K]), and
   that expression reads its module from a path strictly below a functor
   application ([R.K] with [R := F B], or [Module C2 := IdK R.K]) whose
   entry there confirms no module: a link the kernel does not make, one
   found below a copy, or one whose reading passes a manifest that a
   declared module's own type writes and the kernel does not check ([B.Z]
   with [B := IdT DA.Sub.InF] and [InF : IT := P.Sub0.InF] in [DA]'s type),
   an application the application's body writes ([K := Id Y.Sb]), a
   declaration whose implementation the walk does not read ([Declare
   Module K : MT] in a declared functor's type), or a structure read from a
   type's text or below a copy. Print Assumptions
   names [C.N.c] where the walk reaches [R.K.N.c], and the report names
   both. An owner whose source lies strictly below no
   application ([P := Id2 Tm], [C : CT := E] with [E := Id Y]), a source
   that is a structure the application's body holds ([R.Sub.In] with [F]'s
   body defining [In]), or a field the implementation defines otherwise
   ([p := hax]) is read through. *)
let hidden_parameter st kn cb =
  let below_application = function
    | MPfile _ | MPbound _ -> false
    | MPdot (enclosing, l) ->
      Option.has_some (Earlier.reads_application st Implementation
                         (GlobRef.ConstRef (Constant.make1 (KerName.make enclosing l))))
  in
  let unconfirmed q = match Module_reading.lookup_module_in_impl st q with
    | exception Not_found -> true
    | mb, origin ->
      match Mod_impl.read_entry mb with
      | Mod_impl.Expr _ ->
        not (Mod_impl.kernel_alias q mb) || Mod_impl.stands_alone origin
        || Module_reading.passes_manifest st q
      | Mod_impl.Declared_module ->
        let impl = Module_reading.implementation st q in
        Option.is_empty impl.Mod_impl.struc || not (Mod_impl.trusted impl.Mod_impl.origin)
      | Mod_impl.Ascribed _ | Mod_impl.Plain _ -> not (Mod_impl.trusted origin)
  in
  let rec owner_source = function
    | MPfile _ | MPbound _ -> false
    | MPdot (enclosing, _) as p ->
      match Module_reading.lookup_module_in_impl st p with
      | exception Not_found -> owner_source enclosing
      | mb, _ ->
        match Mod_impl.expression_source p mb with
        | Some q -> below_application q && unconfirmed q
        | None -> owner_source enclosing
  in
  Option.has_some st.earlier
  && (match Environ.lookup_constant_opt kn st.env with
      | Some ecb -> not (Declareops.constant_has_body ecb)
      | None -> false)
  && (match cb.const_body with
      | Def c ->
        (match Constr.kind c with
         | Constr.Const (k, _) ->
           Id.equal (Constant.label k) (Constant.label kn)
           && not (ModPath.equal (Constant.modpath k) (Constant.modpath kn))
         | _ -> false)
      | Undef _ | OpaqueDef _ | Primitive _ | Symbol _ -> false)
  && owner_source (Constant.modpath kn)

let constant_node st view kn =
  match View_rule.lookup_constant st view kn with
  | None -> unresolved
  | Some (declaration_view, cb) ->
    let n = declaration_node st view kn declaration_view cb in
    let n = match copied st declaration_view kn with
      | None -> n
      | Some typ ->
        let refs = walk st (fresh_gen st) GlobRef.Set_env.empty [typ] in
        let refs = View_rule.reference_views st Public (Constant.modpath kn) refs in
        { n with axiom = true; refs = List.rev_append refs n.refs }
    in
    let n = if n.axiom || not (hidden_parameter st kn cb) then n else { n with axiom = true } in
    (* The walk reads an unchecked manifest of a declared module's own type
       in its type, where the base's closure of the statement reads a
       functor application (the earlier state's flag is false, so its nodes
       are the base's): a constant that type leaves without a body is the
       parameter it declares, named beside what the manifest reaches
       ([Module_reading.manifest_fields]) and what the body of a sealed one
       defines it as ([Module_reading.sealed_reach]): the base's reading
       does not reach that body where the structure lies below an
       application, such as one of a functor declared with no body. *)
    if not n.axiom then n
    else
      let n = match Module_reading.sealed_reach st kn with
        | None -> n
        | Some cb ->
          let body = declaration_node st view kn Implementation cb in
          { n with refs = List.rev_append body.refs n.refs }
      in
      List.fold_left (fun n c -> { n with refs = (Implementation, GlobRef.ConstRef c) :: n.refs })
        n (Module_reading.manifest_fields st kn)

let mind_node st view mind =
  match View_rule.lookup_mind st view mind with
  | None -> unresolved
  | Some (declaration_view, mib) ->
    let todo =
      Array.fold_left (fun todo mip ->
          push_context mip.mind_arity_ctxt
            (Array.fold_left (fun todo c -> c :: todo) todo mip.mind_user_lc))
        (push_context mib.mind_params_ctxt []) mib.mind_packets
    in
    let refs = walk st (fresh_gen st) GlobRef.Set_env.empty todo in
    let refs = View_rule.reference_views st declaration_view (MutInd.modpath mind) refs in
    Array.iter (fun mip ->
        if not (CheckNames.valid_id mip.mind_typename) then
          CErrors.user_err
            Pp.(str ("The statement report reached the inductive type name " ^
                     CheckNames.quote (Id.to_string mip.mind_typename) ^
                     ", which is not an identifier.")))
      mib.mind_packets;
    { refs; axiom = false; flags = Relaxed_flags.of_mind mind mib }

let node st view obj =
  let nodes = match view with
    | Public -> st.public_nodes
    | Implementation -> st.implementation_nodes
    | Scope m -> Option.default GlobRef.Map_env.empty (ModPath.Map.find_opt m st.scope_nodes)
  in
  match GlobRef.Map_env.find_opt obj nodes with
  | Some n -> n
  | None ->
    (* a node computed across any taint is not kept *)
    Module_gate.keep_unless_tainted st
      (fun () -> match obj with
         | GlobRef.ConstRef kn -> constant_node st view kn
         | GlobRef.IndRef (mind, _) | GlobRef.ConstructRef ((mind, _), _) -> mind_node st view mind
         | GlobRef.VarRef _ -> { refs = []; axiom = false; flags = [] })
      (fun n -> match view with
         | Public -> st.public_nodes <- GlobRef.Map_env.add obj n st.public_nodes
         | Implementation -> st.implementation_nodes <- GlobRef.Map_env.add obj n st.implementation_nodes
         | Scope m ->
           let at_m = Option.default GlobRef.Map_env.empty (ModPath.Map.find_opt m st.scope_nodes) in
           st.scope_nodes <- ModPath.Map.add m (GlobRef.Map_env.add obj n at_m) st.scope_nodes)

(* The objects a walk has seen in each view, those of a view [Scope m]
   under [m]. *)
type seen_views = {
  seen_public : GlobRef.Set_env.t;
  seen_implementation : GlobRef.Set_env.t;
  seen_scope : GlobRef.Set_env.t ModPath.Map.t;
}

let seen_in seen = function
  | Public -> seen.seen_public
  | Implementation -> seen.seen_implementation
  | Scope m -> Option.default GlobRef.Set_env.empty (ModPath.Map.find_opt m seen.seen_scope)

let add_seen seen view obj = match view with
  | Public -> { seen with seen_public = GlobRef.Set_env.add obj seen.seen_public }
  | Implementation ->
    { seen with seen_implementation = GlobRef.Set_env.add obj seen.seen_implementation }
  | Scope m ->
    let at_m = GlobRef.Set_env.add obj (seen_in seen view) in
    { seen with seen_scope = ModPath.Map.add m at_m seen.seen_scope }

(** The axioms and flags of every object reachable from [root]. The axioms
    are the objects themselves, not their printed names: two objects can
    print the same name (a constant [Q.g] of a module [Q] of the library
    [R.P] prints as the constant [g] of the library [R.P.Q]), and the
    comparator must tell them apart. A name the report must not print stops
    the walk ([Printed_names.check_printed_name]). With [stop], the walk
    asks it of each constant it reaches, with the view that reached it:
    where it answers a node, that node stands for the constant's in this
    state, and the walk goes on from its references; the node caches do not
    hold it. [reached] is told each object the walk reaches, with its view,
    once for each view, after its node is read. A node that a guard of
    [Earlier] ends ([Earlier.Guarded]),
    which only the earlier state's lookups meet, is read as none: no axiom,
    flag or reference. *)
let closure ?stop ?(reached = fun _ _ -> ()) st root =
  let node_of view obj = match obj, stop with
    | GlobRef.ConstRef c, Some stop ->
      (match stop view c with Some n -> n | None -> node st view obj)
    | GlobRef.ConstRef _, None
    | (GlobRef.IndRef _ | GlobRef.ConstructRef _ | GlobRef.VarRef _), _ -> node st view obj
  in
  let rec loop seen axioms flags = function
    | [] -> axioms, flags
    | (view, obj) :: todo ->
      if GlobRef.Set_env.mem obj (seen_in seen view) then loop seen axioms flags todo
      else
        let n =
          try node_of view obj with Earlier.Guarded -> { refs = []; axiom = false; flags = [] } in
        reached view obj;
        if n.axiom || not (List.is_empty n.flags) then Printed_names.check_printed_name obj;
        let axioms = if n.axiom then GlobRef.Set_env.add obj axioms else axioms in
        let flags =
          List.fold_left (fun flags f -> Printed_names.FlagSet.add f flags) flags n.flags in
        loop (add_seen seen view obj) axioms flags (List.rev_append n.refs todo)
  in
  let seen = {
    seen_public = GlobRef.Set_env.empty; seen_implementation = GlobRef.Set_env.empty;
    seen_scope = ModPath.Map.empty;
  } in
  loop seen GlobRef.Set_env.empty Printed_names.FlagSet.empty [Public, root]

(* The closure of [root] in the earlier state [e], the base's, with whether
   the statement's closure, as the base reads it, goes through a functor
   application: whether the lookup of an object that closure reaches goes
   through one ([Earlier.reads_application]). With
   [-d statement-report-walk], the first such object's module is printed
   with the reason, and then one line for the statement, "r-same
   <statement>: clear" or "r-same <statement>: set by <module>", that
   module. r-same keeps the base's names where it goes through
   none (check_closure.mli); elsewhere the head's reading takes that one
   answer for the statement, as its state's [reads_application]
   ([for_statement]), which each of its gates that depends on the flag
   reads. *)
let base_closure e root =
  let first = ref None in
  let reached view obj =
    if Option.is_empty !first then
      let why = Earlier.reads_application e view obj in
      Option.iter (fun why ->
          let mp = match obj with
            | GlobRef.ConstRef c -> KerName.modpath (Constant.user c)
            | GlobRef.IndRef (mind, _) | GlobRef.ConstructRef ((mind, _), _) ->
              KerName.modpath (MutInd.user mind)
            | GlobRef.VarRef _ -> ModPath.dummy
          in
          first := Some mp;
          Mod_impl.debug_line "base" mp (fun () -> "reads a functor application: " ^ why))
        why
  in
  let base = closure ~reached e root in
  if CDebug.get_flag Mod_impl.walk_debug_flag then begin
    let statement = match root with
      | GlobRef.ConstRef c -> Constant.to_string c
      | GlobRef.IndRef (mind, _) | GlobRef.ConstructRef ((mind, _), _) -> MutInd.to_string mind
      | GlobRef.VarRef id -> Id.to_string id
    in
    let flag = match !first with
      | None -> "clear"
      | Some mp -> "set by " ^ ModPath.to_string mp
    in
    Feedback.msg_debug (Pp.str ("[statement-report-walk] r-same " ^ statement ^ ": " ^ flag))
  end;
  base, Option.has_some !first

(* The union guard: the axioms and flags of [closure] together with every
   axiom, assumption and flag that the reading that does not enter functor
   applications names, except a sealed parameter whose implementation the
   head's reading resolves. That earlier closure ([st.earlier], with
   [Earlier]'s cycle and expression guards, step bound, per-computation
   budget and same-module gate) is walked once per statement and shares its
   run-wide caches across statements.
   A constant it names is dropped only when its implementation reading gives
   it a body ([lookup_constant] reads the implementation view and finds one):
   the head names what the implementation reaches in its place. One field is
   kept though its implementation reading gives it a body: a field that a
   copy of a sealed module's type leaves without a body, read in an
   application of the copy or a module below it ([Module_reading.leaves_copied],
   the test of [copied_field], which [constant_node] asks of the fields this
   closure reaches itself, by the rule mod_impl.mli states). The kernel's
   term can rest on the type's
   bodiless field, so the node reads its declared type in the copy's public
   view and the union keeps it as an assumption beside what the hidden
   implementation reaches, failing closed whichever reading the term
   rests on. The union
   re-adds every head axiom, so a dropped constant the head still names stays
   named. A real assumption the earlier reading reaches has no implementation
   body ([Undef] there), so it is kept, whether it was reached directly or
   through an implementation the head read a declaration in place of; and the
   report never names fewer real assumptions than that reading. A flag is
   never a sealed parameter, so every flag it names is kept. Where that
   reading gives up through [Not_found] ([in_impl]'s [None]) it keeps the
   public declaration and names the sealed parameter, which the union keeps
   (fail closed); where it gives up through [Earlier.Guarded], [closure]
   counts the node as none, so it names nothing there and the union keeps
   nothing from it. The cost is at most that reading's plus the head's, and,
   for each field of an application that the earlier reading names and the
   union would drop, [leaves_copied]'s: a walk ([Mod_impl.resolve]) for each
   module expression on the field's path that the state has not resolved
   yet, with any nested resolutions of applications that hold a functor
   such a walk reaches (off the field's path; a chain [S_k := S_(k-1).G Z]
   of length n costs O(n^2) steps across its cached walks), and one map
   lookup per label on the field's path below the application in the copied
   type's text, which the walk indexes once for each copy. *)
let union_closure ?stop st ~base:(base_axioms, base_flags) root =
  let head_axioms, head_flags = closure ?stop st root in
  let kept = function
    | GlobRef.ConstRef c ->
      (match View_rule.lookup_constant st Implementation c with
       | Some (Implementation, cb) ->
         not (Declareops.constant_has_body cb) || Module_reading.leaves_copied st c
       | Some ((Public | Scope _), _) | None -> true)
    | GlobRef.IndRef _ | GlobRef.ConstructRef _ | GlobRef.VarRef _ -> true
  in
  GlobRef.Set_env.union head_axioms (GlobRef.Set_env.filter kept base_axioms),
  Printed_names.FlagSet.union head_flags base_flags

(* The axioms and flags of [closure], each declaration named once, by the
   rule check_closure.mli states ([Field_owner.resolve_path] gives the
   declaration a name stands for). [base] is what the reading that does not
   enter functor applications names ([closure] of [st.earlier]); a
   declaration it names under two or more names keeps each of those, and
   the others are merged into one name, as [once] below keeps it.
   -compare's stop asks the earlier closure as [closure] gives it
   ([axioms_and_flags]). *)
let named_once st ~base:(base_axioms, base_flags) (axioms, flags) =
  let canonical_named = function
    | GlobRef.ConstRef c -> KerName.equal (Constant.user c) (Constant.canonical c)
    | GlobRef.IndRef (mind, _) | GlobRef.ConstructRef ((mind, _), _) ->
      KerName.equal (MutInd.user mind) (MutInd.canonical mind)
    | GlobRef.VarRef _ -> true
  in
  (* the declaration [obj] stands for, a [GlobRef] built from the resolved
     path, so that [GlobRef.Map] (its canonical name) keys by it; a sealed
     owner's parameter whose implementation confirms nothing
     ([hidden_parameter]) is its own declaration, named beside the one its
     owner's implementation reaches *)
  let declaration obj =
    let name ~block kn =
      let mp, lab = KerName.repr kn in
      KerName.make (Field_owner.resolve_path st ~block mp lab) lab
    in
    let own_parameter c = match View_rule.lookup_constant st Implementation c with
      | Some (_, cb) -> hidden_parameter st c cb
      | None -> false
    in
    match obj with
    | GlobRef.ConstRef c when own_parameter c -> GlobRef.ConstRef (Constant.make1 (Constant.user c))
    | GlobRef.ConstRef c ->
      GlobRef.ConstRef (Constant.make1 (name ~block:false (Constant.user c)))
    | GlobRef.IndRef (mind, i) ->
      GlobRef.IndRef (MutInd.make1 (name ~block:true (MutInd.user mind)), i)
    | GlobRef.ConstructRef ((mind, i), j) ->
      GlobRef.ConstructRef ((MutInd.make1 (name ~block:true (MutInd.user mind)), i), j)
    | GlobRef.VarRef _ as g -> g
  in
  (* the kept names of [xs], in user order, each [x] the name of [obj x],
     [based x] whether [base] names it: for each declaration, the names
     [base] gives it where it gives two or more, else the first name that
     is its canonical name, else the first *)
  let once obj based xs =
    let groups =
      List.fold_left (fun groups x ->
          GlobRef.Map.update (declaration (obj x))
            (fun g -> Some (x :: Option.default [] g)) groups)
        GlobRef.Map.empty xs
    in
    GlobRef.Map.fold (fun _ g kept ->
        let g = List.rev g in
        match List.filter based g with
        | _ :: _ :: _ as named -> named @ kept
        | [] | [_] ->
          (match List.find_opt (fun x -> canonical_named (obj x)) g with
           | Some x -> x :: kept
           | None -> List.hd g :: kept))
      groups []
  in
  let axioms =
    once Fun.id (fun x -> GlobRef.Set_env.mem x base_axioms)
      (List.sort GlobRef.UserOrd.compare (GlobRef.Set_env.elements axioms))
  in
  (* the flags of each kind as the axioms *)
  let flags =
    List.fold_left (fun kinds ((kind, _) as x) ->
        CString.Map.update kind (fun l -> Some (x :: Option.default [] l)) kinds)
      CString.Map.empty (Printed_names.FlagSet.elements flags)
  in
  List.fold_left (fun s x -> GlobRef.Set_env.add x s) GlobRef.Set_env.empty axioms,
  CString.Map.fold (fun _ l acc ->
      List.fold_left (fun s x -> Printed_names.FlagSet.add x s) acc
        (once snd (fun x -> Printed_names.FlagSet.mem x base_flags) (List.rev l)))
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
   field of [print]'s "statement ..." format strings; a test of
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

(* The states of a run: the earlier state, the base's, and a head state for
   each answer of [base_closure]'s flag, so that no cache of the head's
   reading, every one of which can rest on a gate of r-same, serves a
   statement whose flag differs from its own. All three share the
   environment, the opaque accessor and [shared]. *)
type closure_state = {
  earlier_state : state;
  without_application : state;
  with_application : state;
}

let closure_state env access =
  let shared = {
    gen = 0; keys = Array.make cache_size Constr.mkProp; gens = Array.make cache_size (-1);
    warned_public = Cset_env.empty; warned_implementation = Cset_env.empty;
    entry_budget = Earlier.entry_budget env;
    entry_left = 0;
    taints = 0;
    stack_events = 0;
    refused = None;
  }
  in
  let empty earlier reads_application = {
    env; access; fields = ModPath.Map.empty; earlier_fields = ModPath.Map.empty;
    earlier_attempts = ModPath.Map.empty; earlier_unreadable = ModPath.Set.empty;
    held_applications = ModPath.Map.empty;
    admissions = ModPath.Map.empty; computing = ModPath.Set.empty;
    resolutions = ModPath.Map.empty;
    statement_resolutions = ModPath.Map.empty; statement_fields = ModPath.Map.empty;
    field_probes = None;
    resolving = ModPath.Set.empty;
    bodies = ModPath.Map.empty; applications = ModPath.Map.empty; link_ends = ModPath.Map.empty;
    manifest_reached = ModPath.Map.empty; manifest_targets = ModPath.Map.empty;
    typed_insides = ModPath.Map.empty; declared = ModPath.Map.empty;
    scopes = ModPath.Map.empty; indexes = ModPath.Map.empty;
    public_nodes = GlobRef.Map_env.empty; implementation_nodes = GlobRef.Map_env.empty;
    scope_nodes = ModPath.Map.empty;
    earlier;
    reads_application;
    reading = Earlier.fresh_reading ();
    shared;
  }
  in
  let e = empty None false in
  { earlier_state = e; without_application = empty (Some e) false;
    with_application = empty (Some e) true }

(* The head state of a statement whose base closure reads a functor
   application where [reads] holds ([base_closure]). *)
let for_statement sts reads = if reads then sts.with_application else sts.without_application

(* A release lane reads this definition's verdicts: see [type_verdict]. *)
let print env access requests =
  let index =
    Environ.fold_constants (fun c _ acc -> CString.Map.add (Constant.to_string c) c acc)
      env CString.Map.empty
  in
  let sts = closure_state env access in
  line "STATEMENT REPORT";
  test_fault ();

  List.iter (fun { Statement_requests.req_name; req_model; req_trusted } ->
      let trusted = Option.default "-" req_trusted in
      match CString.Map.find_opt req_model index with
      | None -> line "statement %s %s %s model-missing 0 0" req_name req_model trusted
      | Some model ->
        let root = GlobRef.ConstRef model in
        let base, reads = base_closure sts.earlier_state root in
        let st = for_statement sts reads in
        Module_reading.clear_statement_tables st;
        (* Every statement reports the head's closure with the base's names
           that the union guard keeps ([union_closure]). Where the flag is
           clear, the gates of [st]'s reading that take the flag read as the
           base does, so the report is the base's but where a walk stops:
           there the head names the sealed parameter at the stop (rows S1 to
           S4), which the base's guard does not. *)
        let axioms, flags = named_once st ~base (union_closure st ~base root) in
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
   are built once and kept ([closure_state]). *)

(* The stop with [permitted] is the one [Check_closure.axioms_and_flags]
   states (check_closure.mli). The first refusal the theorem's closures
   meet, in either reading or in the stop's earlier nodes, is the one
   [st.shared.refused] holds once they are computed: it is cleared here
   first ([Module_gate.clear_refusal]); every gate records its refusal where
   it picks its fallback ([Module_gate.refuse]), before the reading's
   [Not_found] or
   [Earlier.Guarded] exit and before the union guard filters anything; no
   run-wide answer cache keeps a refused path. Statement-local tables retain
   their computation's own first refusal and replay it on a hit, so a
   diagnostic follow-up's restoration cannot remove a later ordinary
   reader's refusal. The tables are cleared for each theorem; the debug
   follow-ups themselves restore the record they found
   ([Module_reading.resolution]). *)
let axioms_and_flags sts ?permitted kn =
  let root = GlobRef.ConstRef kn in
  let e = sts.earlier_state in
  Module_gate.clear_refusal e;
  let base, reads = base_closure e root in
  let st = for_statement sts reads in
  Module_reading.clear_statement_tables st;
  let stop = Option.map (fun permitted ->
      let earlier_axioms, _ = base in
      (* The earlier state's node for [c] in [view], each of its
         implementation-view references read in the view [reference_views]
         of this closure gives it, as the declaration of [c], in [c]'s
         module, would give it in this closure: this closure reads those
         references on, where an application can be read, and the earlier
         state gives them back unchanged. *)
      let earlier_node view c obj =
        let n = node e view obj in
        let implementation = List.fold_left (fun refs (v, o) -> match v with
            | Implementation -> GlobRef.Set_env.add o refs
            | Public | Scope _ -> refs) GlobRef.Set_env.empty n.refs
        in
        if GlobRef.Set_env.is_empty implementation then n
        else
          let others = List.filter (fun (v, _) -> match v with
              | Implementation -> false
              | Public | Scope _ -> true) n.refs
          in
          { n with
            refs = others
                   @ View_rule.reference_views st Implementation (Constant.modpath c)
                     implementation }
      in
      fun view c ->
        (* A view [Scope _], which only this closure makes, is asked of the
           earlier state as the implementation view: the closure before
           this one read every reference of an implementation declaration in
           that view. *)
        let earlier_view = match view with
          | Scope _ -> Implementation
          | Public | Implementation -> view
        in
        let obj = GlobRef.ConstRef c in
        if not (permitted obj) then None
        else match Environ.lookup_constant_opt c st.env with
          | Some cb when Declareops.constant_has_body cb ->
            if not (GlobRef.Set_env.mem obj earlier_axioms) then None
            else (try Some (earlier_node earlier_view c obj) with Earlier.Guarded -> None)
          | Some cb ->
            (try Some (earlier_node earlier_view c obj)
             with Earlier.Guarded -> Some (declaration_node e earlier_view c Public cb))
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
            let bodyless () = match View_rule.lookup_constant st view c with
              | Some (dview, cb) ->
                declaration_node ~at_stop:true st view c dview { cb with const_body = Undef None }
              | None -> unresolved
            in
            if GlobRef.Set_env.mem obj earlier_axioms then
              Some (try earlier_node earlier_view c obj with Earlier.Guarded -> bodyless ())
            else (match View_rule.lookup_constant e earlier_view c with
                | Some _ ->
                  (try Some (earlier_node earlier_view c obj) with Earlier.Guarded -> None)
                | None | exception Earlier.Guarded -> Some (bodyless ())))
      permitted
  in
  (* the union that [print] reports, so that -compare names what the report
     names *)
  let axioms, flags = named_once st ~base (union_closure st ?stop ~base root) in
  let axioms =
    List.map (fun obj -> Printed_names.name_of obj, obj) (GlobRef.Set_env.elements axioms) in
  let flags =
    List.map (fun (kind, obj) -> kind, Printed_names.name_of obj, obj)
      (Printed_names.FlagSet.elements flags)
    |> List.stable_sort (fun (k1, n1, _) (k2, n2, _) ->
        let c = String.compare k1 k2 in if Int.equal c 0 then String.compare n1 n2 else c)
  in
  List.stable_sort (fun (a, _) (b, _) -> String.compare a b) axioms, flags, st.shared.refused
