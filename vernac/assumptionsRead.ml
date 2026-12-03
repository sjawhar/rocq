(************************************************************************)
(*         *      The Rocq Prover / The Rocq Development Team           *)
(*  v      *         Copyright INRIA, CNRS and contributors             *)
(* <O___,, * (see version control and CREDITS file for authors & dates) *)
(*   \VV/  **************************************************************)
(*    //   *    This file is distributed under the terms of the         *)
(*         *     GNU Lesser General Public License Version 2.1          *)
(*         *     (see LICENSE file for the text of the license)         *)
(************************************************************************)

(* How Print Assumptions reads the constants and inductives a term names: the
   records of modules, the views a name is read in and their tags, the
   declaration in scope for each reference ([walk_ref]), and the declaration
   each name reads ([with_constant], [with_mind]). [Assumptions] walks the
   terms. *)

(* Module-traversing code: Pierre Letouzey *)

open Util
open Names
open Declarations
open Mod_declarations

(** For a constant c in a module sealed by an interface (M:T and
    not M<:T), [Global.lookup_constant] may return a [constant_body]
    without body. We fix this by looking in the implementation
    of the module.

    The environment's declaration of a constant or an inductive of such a
    module can also differ in its body or its typing flags from the one in
    scope where a term that names it was typed: the module's implementation,
    or a type in scope there. [walk_ref] reads each reference of a term from
    the declaration in scope and under its public name, which the
    environment's reading reads; where the walk reads a declaration in place
    of the implementation the environment's reading reads ([replaced_impl]),
    that implementation is read too. The record of each module keeps what it
    needs: the fields of its implementation, indexed by label, the modules its
    terms were typed inside, whether a seal is on its path, how its parent's
    implementation declares it (with the module [P] of [:= P] or [:= Id P]),
    the signature that declaration gives it, and the arguments of the functor
    applications that give its fields.
    A reference read from an implementation or from a type in scope is named
    by its own names under a label no source writes ([impl_label],
    [decl_label]), so that the walk, the memo and the shared directory keep
    the views of one name apart. *)

type field_index = {
  fi_mods : module_body Id.Map.t;
  fi_csts : constant_body Id.Map.t;
  fi_minds : mutual_inductive_body Id.Map.t;
}

let index_fields (fields : structure_body) =
  List.fold_left (fun idx (l, sfb) -> match sfb with
      | SFBmodule mb -> { idx with fi_mods = Id.Map.add l mb idx.fi_mods }
      | SFBconst cb -> { idx with fi_csts = Id.Map.add l cb idx.fi_csts }
      | SFBmind mind -> { idx with fi_minds = Id.Map.add l mind idx.fi_minds }
      | SFBmodtype _ | SFBrules _ -> idx)
    { fi_mods = Id.Map.empty; fi_csts = Id.Map.empty; fi_minds = Id.Map.empty }
    fields

(** How the implementation that declares a module shows it: as a structure
    of its own ([Module M. ... End M.]); through a signature (a seal, an
    ascription, a declared module, or a functor application's result), with
    the module [P] an implementation [:= P] or [:= Id P] leads to, for an
    identity functor [Id]; as an alias [S := M], through its strengthened
    copy of [M]'s signature; or as the module an identity application leads
    to. *)
type seen_decl =
  | DeclStructure
  | DeclTyped of ModPath.t option
  | DeclAlias of ModPath.t
  | DeclIdentity of ModPath.t

type mod_record = {
  mr_fields : field_index;
  mr_inside : ModPath.t list;
  mr_sealed : bool;
  mr_seen : seen_decl;
  mr_decl : field_index option;
  (** the signature the parent's implementation gives the module, indexed by
      label, [None] for a functor *)
  mr_path : ModPath.t;
  mr_args : (ModPath.t * mod_record option) list;
  (** the arguments of the functor applications whose bodies give the fields,
      each with the record of the module whose implementation writes the
      application, [None] where the walk reads no record of that module *)
}

let modcache = ref (ModPath.Map.empty : mod_record ModPath.Map.t)

(* The signatures that a declared signature gives its submodules, indexed by
   label, by path ([declared_signature]), for one query. *)
let declcache = ref (ModPath.Map.empty : field_index ModPath.Map.t)

(* The declarations [read_outside] reads under a module's path ([as_module]),
   by the name of the field read and that module's path, for one query. *)
module OutsideMap = Stdlib.Map.Make (struct
    type t = Constant.t * ModPath.t
    let compare (c1, m1) (c2, m2) =
      let c = Constant.UserOrd.compare c1 c2 in
      if Int.equal c 0 then ModPath.compare m1 m2 else c
  end)

let outsidecache = ref (OutsideMap.empty : constant_body OutsideMap.t)

(* Forgets the indexes of declared signatures below a module and the
   declarations [as_module] substituted, which only the query that made them
   reads; called when that query has read its last declaration. *)
let release () =
  declcache := ModPath.Map.empty;
  outsidecache := OutsideMap.empty

(* Forgets the records of modules and the readings made for the previous
   query. *)
let reset () =
  modcache := ModPath.Map.empty;
  release ()

let prefixes_no_root mp =
  let rec aux acc = function
    | MPdot (p, _) as q -> aux (q :: acc) p
    | MPfile _ | MPbound _ -> List.rev acc
  in
  aux [] mp

let labels_below m p =
  let rec aux labs p =
    if ModPath.equal m p then Some labs
    else match p with
      | MPdot (p', l) -> aux (l :: labs) p'
      | MPfile _ | MPbound _ -> None
  in
  aux [] p

let extend_path mp labs =
  List.fold_left (fun mp l -> MPdot (mp, l)) mp labs

(* What the walk of a module's implementation finds: the structure that gives
   its fields, the module that structure is declared at, the substitution that
   renames it, the modules its terms were typed inside (as that structure
   names them), whether a seal is on the way, for an application that
   reaches a module that is not a functor, that module, and the arguments of
   the applications that give the structure (as [mr_args]). *)
type impl_walk = {
  w_struc : structure_body;
  w_inner : ModPath.t;
  w_subs : Mod_subst.substitution;
  w_inside : ModPath.t list;
  w_sealed : bool;
  w_source : ModPath.t option;
  w_args : (ModPath.t * mod_record option) list;
}

let walk_of_structure (w_struc, w_inner, w_subs) w_inside w_sealed w_args =
  { w_struc; w_inner; w_subs; w_inside; w_sealed; w_source = None; w_args }

(* The record of the module whose implementation names the argument [mp] of
   an application that the implementation of [writer] writes: [writer], or,
   where [mp] is below a parameter that [bound] binds, the one that names
   that parameter's argument. *)
let rec arg_writer writer bound = function
  | MPdot (mp, _) -> arg_writer writer bound mp
  | MPbound mbid ->
    (match List.find_opt (fun (id, _) -> MBId.equal id mbid) bound with
     | Some (_, w) -> w
     | None -> writer)
  | MPfile _ -> writer

(* TODO: using [empty_delta_resolver] below is probably slightly incorrect. But:
    a) I don't see currently what should be used instead
    b) this shouldn't be critical for Print Assumption. At worse some
       constants will have a canonical name which is non-canonical,
       leading to failures in [Global.lookup_constant], but our own
       [lookup_constant] should work.
*)

(* [args] holds each argument with the record of the module whose
   implementation names it ([mr_args]); [bound], each parameter bound so far
   with that record of its argument. *)
let rec fields_of_functor f subs bound mp0 args = function
  | NoFunctor a -> f subs bound mp0 args a
  | MoreFunctor (mbid,_,e) ->
    let open Mod_subst in
    match args with
    | [] -> assert false (* we should only encounter applied functors *)
    | (mpa, writer) :: args ->
      let subs = join (map_mbid mbid mpa (empty_delta_resolver mpa) (*TODO*)) subs in
      fields_of_functor f subs ((mbid, writer) :: bound) mp0 args e

let rec lookup_module_in_impl mp =
  match mp with
  | MPfile _ -> Global.lookup_module mp, None
  | MPbound _ -> Global.lookup_module mp, None
  | MPdot (mp',lab') ->
    match memoize_fields_of_mp mp' with
    | parent ->
      Id.Map.find lab' parent.mr_fields.fi_mods, Some parent
    | exception Not_found -> Global.lookup_module mp, None

and memoize_fields_of_mp mp =
  try ModPath.Map.find mp !modcache
  with Not_found ->
    let l = fields_of_mp mp in
    modcache := ModPath.Map.add mp l !modcache;
    l

and fields_of_mp mp =
  let open Mod_subst in
  let mb, parent = lookup_module_in_impl mp in
  let w = fields_of_mb empty_subst mp mb parent [] in
  let delta_mb = mod_delta mb in
  let subs =
    (* XXX this code makes little sense, adding a delta_mb to subs if the root
       does not coincide with mp used to be equivalent to a no-op and now fails
       with an assertion failure. More likely than not, this means that we have
       no idea about what we are doing. *)
    if ModPath.equal w.w_inner mp then w.w_subs
    else if has_root_delta_resolver mp delta_mb then
      add_mp w.w_inner mp delta_mb w.w_subs
    else
      add_mp w.w_inner mp (empty_delta_resolver mp) w.w_subs
  in
  let mr_seen = match Mod_declarations.mod_expr mb with
    | FullStruct -> DeclStructure
    | Algebraic expr ->
      let typed = Option.has_some (Mod_declarations.mod_type_alg mb) in
      (match expr, w.w_source with
       | MENoFunctor (MEident target), _ when not typed -> DeclAlias target
       | _, Some target -> if typed then DeclTyped (Some target) else DeclIdentity target
       | _, None -> DeclTyped None)
    | Abstract | Struct _ -> DeclTyped None
  in
  { mr_fields = index_fields (Modops.subst_structure subs mp w.w_struc);
    mr_inside = List.filter_map (fun m ->
        match Mod_subst.subst_mp subs m with
        | MPdot _ as m -> Some m
        | MPfile _ | MPbound _ -> None)
      w.w_inside;
    mr_sealed = w.w_sealed;
    mr_seen;
    mr_decl = (match mod_type mb with
        | NoFunctor struc -> Some (index_fields struc)
        | MoreFunctor _ -> None);
    mr_path = mp;
    mr_args = w.w_args }

and fields_of_mb subs mp mb parent args =
  let parent_sealed = match parent with Some p -> p.mr_sealed | None -> false in
  let inside () = match parent with
    | Some p -> mp :: p.mr_inside
    | None -> prefixes_no_root mp
  in
  (* The arguments of a structure: the ones it is applied to, and the ones of
     the structure that encloses it. *)
  let all_args () = match parent with
    | Some p -> args @ p.mr_args
    | None -> args
  in
  match Mod_declarations.mod_expr mb with
  | Algebraic expr ->
    let w = fields_of_expression subs mp parent args (mod_type mb) expr in
    let sealed =
      parent_sealed || Option.has_some (Mod_declarations.mod_type_alg mb) || w.w_sealed in
    { w with w_sealed = sealed }
  | Struct (_, sign) ->
    let sign = Modops.annotate_struct_body sign (mod_type mb) in
    walk_of_structure (fields_of_signature subs mp args sign) (inside ()) true (all_args ())
  | Abstract|FullStruct ->
    walk_of_structure (fields_of_signature subs mp args (mod_type mb)) (inside ()) parent_sealed
      (all_args ())

(** The Abstract case above corresponds to [Declare Module] *)

and fields_of_signature x =
  fields_of_functor
    (fun subs _ mp0 args struc ->
      assert (List.is_empty args);
      (struc, mp0, subs)) x []

(* The walk of a module expression that the implementation of [writer]
   writes. *)
and fields_of_expr writer subs bound mp0 args = function
  | MEident mp ->
    (* [subs] binds the parameters of the module expression being walked.
       [args] holds the arguments of this application: the ones written in
       it, and the ones the caller passed on, which the caller resolved.
       Resolve the functor and each argument under [subs] here: a functor
       entered again binds its parameters anew, and an argument left
       unresolved that names one of them would resolve through that new
       binding, not through the caller's. A resolved path names no parameter
       that [subs] binds, so resolving it again changes nothing. Then walk
       the functor under a substitution of its own: its body names only its
       own parameters and paths already resolved. Walked under [subs], a
       functor entered again would bind keys that [subs] already binds, and
       once [Mod_subst.join] flattens the composition past 64 leaves, the
       caller's binding of such a key wins (output test
       PrintAssumptionsFunctorWalk_P9). *)
    let mp = Mod_subst.subst_mp subs mp in
    let args = List.map (fun (a, w) -> (Mod_subst.subst_mp subs a, w)) args in
    let mb, parent = lookup_module_in_impl mp in
    let w = fields_of_mb Mod_subst.empty_subst mp mb parent args in
    if List.is_empty args && not (Modops.is_functor (mod_type mb)) then
      { w with w_source = Some mp }
    else w
  | MEapply (me1,mp2) ->
    fields_of_expr writer subs bound mp0 ((mp2, arg_writer writer bound mp2) :: args) me1
  | MEwith _ -> assert false (* no 'with' in [mod_expr] *)

and fields_of_expression subs mp writer args mty me =
  let me = Modops.annotate_module_expression me mty in
  fields_of_functor (fields_of_expr writer) subs [] mp args me

(** The labels that name a view, which no Rocq source can write. The name
    [P.l] in the implementation view is [P.<implementation>.l]. In the
    declared view of the module [S], read in the signature [S]'s parent's
    implementation gives [S], the name [S.r1. ... .rk.l] is
    [S.<declared>.r1. ... .rk.l]; a canonical name [M.l] outside [S] is
    [M.<declared>.l]. Removing the label gives each name back. *)
let impl_label = Id.of_string_soft "<implementation>"
let decl_label = Id.of_string_soft "<declared>"

type kn_view =
  | KnPublic
  | KnImpl of KerName.t
  | KnDecl of ModPath.t * Id.t list * KerName.t
      (** the declared view of the module, for the name, and the name's labels
          below the module *)

let tag_kn_impl kn =
  KerName.make (MPdot (KerName.modpath kn, impl_label)) (KerName.label kn)

(* The declared view of [root], followed down the modules [rest]:
   [root.<declared>.rest]. *)
let decl_path root rest = extend_path (MPdot (root, decl_label)) rest

let tag_kn_decl root kn =
  let mp = KerName.modpath kn in
  let root, rest = match labels_below root mp with
    | Some rest -> root, rest
    | None -> mp, []
  in
  KerName.make (decl_path root rest) (KerName.label kn)

let rec has_decl_label = function
  | MPdot (mp, l) -> Id.equal l decl_label || has_decl_label mp
  | MPfile _ | MPbound _ -> false

let parse_kn kn =
  let mp, lab = KerName.repr kn in
  match mp with
  | MPdot (mp0, l) when Id.equal l impl_label -> KnImpl (KerName.make mp0 lab)
  | _ when not (has_decl_label mp) -> KnPublic
  | _ ->
    let rec split rest = function
      | MPdot (root, l) when Id.equal l decl_label ->
        KnDecl (root, rest, KerName.make (extend_path root rest) lab)
      | MPdot (mp, l) -> split (l :: rest) mp
      | MPfile _ | MPbound _ -> KnPublic
    in
    split [] mp

let untag_kn kn = match parse_kn kn with
  | KnPublic -> kn
  | KnImpl kn0 | KnDecl (_, _, kn0) -> kn0

(* [self], a constant or an inductive block named [user] and [canonical],
   renamed by [f] on both names; [self] itself where [f] changes neither. *)
let map_names make f self user canonical =
  let user' = f user and canonical' = f canonical in
  if user' == user && canonical' == canonical then self else make user' canonical'

let map_con f c = map_names Constant.make f c (Constant.user c) (Constant.canonical c)
let map_mind f m = map_names MutInd.make f m (MutInd.user m) (MutInd.canonical m)

let untag_con c = map_con untag_kn c
let untag_mind m = map_mind untag_kn m
let tag_con_impl c = map_con tag_kn_impl c
let tag_mind_impl m = map_mind tag_kn_impl m
(* The names of the declared view of [root] for the field [user], named
   [root.rest.l] there: an identity application leads to its target, so the
   name is the target's, not the path the reference was written through. *)
let tag_decl_names make root rest user canonical =
  make (KerName.make (decl_path root rest) (KerName.label user))
    (tag_kn_decl root canonical)

let tag_con_decl root rest c =
  tag_decl_names Constant.make root rest (Constant.user c) (Constant.canonical c)
let tag_mind_decl root rest m =
  tag_decl_names MutInd.make root rest (MutInd.user m) (MutInd.canonical m)

(* [r] without its tag: [r] itself where it has none. *)
let untag_ref r = match r with
  | GlobRef.VarRef _ -> r
  | GlobRef.ConstRef c ->
    let c' = untag_con c in
    if c' == c then r else GlobRef.ConstRef c'
  | GlobRef.IndRef (m, i) ->
    let m' = untag_mind m in
    if m' == m then r else GlobRef.IndRef (m', i)
  | GlobRef.ConstructRef ((m, i), j) ->
    let m' = untag_mind m in
    if m' == m then r else GlobRef.ConstructRef ((m', i), j)

(* The index of the signature the implementation of [root]'s parent gives
   [root], followed down the modules [rest]: the record's, or, below [root],
   one made once per query, keyed by the declared view's own path
   ([decl_path root rest], as [tag_kn_decl] names its fields), which tells
   [(root, rest)] apart from every other split of the same modules. *)
let declared_signature root rest =
  match (memoize_fields_of_mp root).mr_decl, rest with
  | None, _ -> raise Not_found
  | Some idx, [] -> idx
  | Some idx, _ :: _ ->
    let mp = decl_path root rest in
    match ModPath.Map.find_opt mp !declcache with
    | Some idx -> idx
    | None ->
      let idx = List.fold_left (fun idx l ->
          match mod_type (Id.Map.find l idx.fi_mods) with
          | NoFunctor struc -> index_fields struc
          | MoreFunctor _ -> raise Not_found)
          idx rest
      in
      declcache := ModPath.Map.add mp idx !declcache;
      idx

(* The record of the module at [mp], or [None] where no implementation that
   the walk reads declares it. *)
let fields_record_opt mp =
  try Some (memoize_fields_of_mp mp) with Not_found -> None

(* The record of the module whose implementation declares the module at
   [mp], or [None] where the walk reads no record of it. *)
let parent_record = function
  | MPdot (parent, _) -> fields_record_opt parent
  | MPfile _ | MPbound _ -> None

(* [P] where the module of [r] is declared [:= P] or [:= Id P] (an alias or
   an identity application, with or without a type) and a seal is on the way
   down [P]'s implementation: the declaration of [P] in scope where the
   module is declared can then differ from the fields of [r], which are that
   implementation's. *)
let ident_of_sealed r =
  match r.mr_seen with
  | DeclStructure | DeclTyped None -> None
  | DeclTyped (Some p) | DeclAlias p | DeclIdentity p ->
    match fields_record_opt p with
    | Some { mr_sealed = true; _ } -> Some p
    | Some _ | None -> None

(* The outermost module at or above the module of [r], and at or below
   [root] where [root] is given, that [ident_of_sealed] gives a [P]: its
   record, [P], and the labels from it down to the module of [r]. Each
   parent is asked before the module itself. *)
let sealed_ident_above root r =
  let below_root q = match root with
    | None -> true
    | Some root -> ModPath.subpath root q
  in
  let rec up q labs = match q with
    | MPdot (q', l) when below_root q ->
      (match up q' (l :: labs) with
       | Some _ as outer -> outer
       | None ->
         match fields_record_opt q with
         | Some rq -> Option.map (fun p -> (rq, p, labs)) (ident_of_sealed rq)
         | None -> None)
    | MPdot _ | MPfile _ | MPbound _ -> None
  in
  up r.mr_path []

(* The field [lab] of the kind [fields] selects in the implementation of the
   module [mp], with that module's record, where the walk reads that
   implementation and it holds the field. *)
let impl_field fields mp lab =
  Option.bind (fields_record_opt mp) (fun r ->
      Option.map (fun x -> (x, r)) (Id.Map.find_opt lab (fields r.mr_fields)))

let impl_constant mp lab = impl_field (fun idx -> idx.fi_csts) mp lab
let impl_mind mp lab = impl_field (fun idx -> idx.fi_minds) mp lab

(* [find] through the module of the name [user], then, where that fails,
   through the module of the name [canonical]. *)
let impl_of_names find user canonical =
  let mp, lab = KerName.repr user in
  match find mp lab with
  | Some _ as found -> found
  | None when KerName.equal user canonical -> None
  | None -> let mp, lab = KerName.repr canonical in find mp lab

let unknown_constant cst =
  CErrors.anomaly
    Pp.(str "Print Assumption: unknown constant " ++ Constant.print cst ++ str ".")

let unknown_mind mind =
  CErrors.anomaly
    Pp.(str "Print Assumption: unknown inductive " ++ MutInd.print mind ++ str ".")

type reading =
  | Inside of mod_record
      (** a term of the implementation of [r.mr_path], typed inside the
          modules [r.mr_inside] *)
  | Declared of ModPath.t * mod_record
      (** [Declared (root, parent)]: a term of the signature the implementation
          of [parent] gives the module [root] *)
  | Unplaced
      (** a term read where the walk reads no record of the module whose
          implementation gives the signature it belongs to *)

type decision =
  | UsePublic
  | UseImpl
  | UseDecl of ModPath.t * Id.t list
  | UseRedirect of ModPath.t
  | UseBoth

let decision_equal d1 d2 = match d1, d2 with
  | UsePublic, UsePublic | UseImpl, UseImpl | UseBoth, UseBoth -> true
  | UseDecl (q1, l1), UseDecl (q2, l2) -> ModPath.equal q1 q2 && List.equal Id.equal l1 l2
  | UseRedirect p1, UseRedirect p2 -> ModPath.equal p1 p2
  | (UsePublic | UseImpl | UseDecl _ | UseRedirect _ | UseBoth), _ -> false

(* Which declaration was in scope, where a term of the implementation of [r]
   was typed, for a reference in the module [p]: for an argument of a functor
   application that gives [r] its fields, or a module below it, the one in
   scope where the application is written, so the answer of the record of the
   module whose implementation writes it (the public one where the walk reads
   no such record), where that argument is not also below a module of
   [r.mr_inside], and both answers where it is and they differ ([UseBoth]):
   after the substitution, a path the body wrote through its parameter and
   one it wrote itself are the same; [p]'s implementation, where the walk
   goes down to [p] from the deepest module of [r.mr_inside] above it through
   structures and modules that enclose the term; the signature of the first
   module on the way that its parent's implementation gives a type
   ([UseDecl]); the declaration in the module an identity application leads
   to, asked the same ([UseRedirect] where that one is public), except for an
   identity application at or above the argument [arg] being decided, which
   is read as its parent's implementation gives it, the identity functor's
   result type strengthened by its target ([UseDecl]); the public
   declaration, where no module of [r.mr_inside] is above [p]; both the
   public one and the implementation's, where the walk reads no record of a
   module on the way or an identity application leads back. *)
let rec decide_in r arg p =
  let inside = r.mr_inside in
  let encloses q = List.exists (ModPath.subpath q) inside in
  let deepest p =
    List.fold_left (fun best m ->
        if not (ModPath.subpath m p) then best
        else match best with
          | Some b when ModPath.subpath m b -> best
          | Some _ | None -> Some m)
      None inside
  in
  let rec typed seen p =
    let written = match deepest p with
      | None -> None
      | Some m -> Some (down seen m (Option.get (labels_below m p)))
    in
    match List.find_opt (fun (a, _) -> ModPath.subpath a p) r.mr_args with
    | Some (a, writer) ->
      let as_arg = match writer with
        | Some w -> decide_in w (Some a) p
        | None -> UsePublic
      in
      (match written with
       | None -> as_arg
       | Some d -> if decision_equal as_arg d then d else UseBoth)
    | None ->
      match written with
      | None -> UsePublic
      | Some d -> d
  and down seen q = function
    | [] -> UseImpl
    | l :: labs ->
      let q = MPdot (q, l) in
      if encloses q then down seen q labs
      else
        match fields_record_opt q with
        | None -> UseBoth
        | Some s ->
          match s.mr_seen with
          | DeclStructure -> down seen q labs
          | DeclTyped _ | DeclAlias _ -> UseDecl (q, labs)
          | DeclIdentity _ when Option.cata (fun a -> ModPath.subpath q a) false arg ->
            UseDecl (q, labs)
          | DeclIdentity target ->
            if ModPath.Set.mem q seen then UseBoth
            else
              let target_p = extend_path target labs in
              match typed (ModPath.Set.add q seen) target_p with
              | UsePublic -> UseRedirect target_p
              | other -> other
  in
  typed ModPath.Set.empty p

(* As [decide_in], for a term read in [reading]. A term of the signature of
   [root] reads its references below [root] in that signature, and the
   others as a term of the implementation that gives that signature. *)
let decide reading p =
  match reading with
  | Unplaced -> UseBoth
  | Inside r -> decide_in r None p
  | Declared (root, parent) ->
    (match labels_below root p with
     | Some rest -> UseDecl (root, rest)
     | None -> decide_in parent None p)

let module_delta env mp =
  match Environ.lookup_module mp env with
  | mb -> Mod_declarations.mod_global_delta mb
  | exception Not_found -> None

(* The name the field with the label of [r] has in the module [target_p]:
   [make1], [mem], [of_delta] and [label] are the constant's or the block's. *)
let redirect make1 mem of_delta label target_p r =
  let env = Global.env () in
  let kn = KerName.make target_p (label r) in
  let r' = make1 kn in
  if not (mem r' env) then r'
  else match module_delta env target_p with
    | Some delta -> of_delta delta kn
    | None -> r'

let redirect_con =
  redirect Constant.make1 Environ.mem_constant Mod_subst.constant_of_delta_kn Constant.label
let redirect_mind =
  redirect MutInd.make1 Environ.mem_mind Mod_subst.mind_of_delta_kn MutInd.label

let env_has_body c =
  match Environ.lookup_constant_opt c (Global.env ()) with
  | Some cb -> Declareops.constant_has_body cb
  | None -> false

(* Whether a term outside the module of the constant [c] can read another
   declaration of [c] than that module's implementation gives: the
   environment's, which has a body, or the one [read_outside] reads below a
   module declared [:= P] or [:= Id P]. *)
let held_con c =
  env_has_body c
  || match fields_record_opt (KerName.modpath (Constant.canonical c)) with
  | Some r -> Option.has_some (sealed_ident_above None r)
  | None -> false

let held_mind m = Environ.mem_mind m (Global.env ())

(** The declaration in scope for a reference [r]: the public one, under [r];
    another, under the name given; or undecided, both the public one and the
    implementation's, under the name given. *)
type 'a scope =
  | Public_decl
  | Scoped of 'a
  | Undecided of 'a

(* The declaration in scope for the reference [r] of the module [p], of a
   term read in [reading]: undecided where [decide] cannot place it, or where
   the walk reads no record of [p]; for [UseImpl] and [UseBoth], the
   implementation is read only where the public reading can differ from it
   ([held]: [held_con], or a block the environment holds). *)
let scope_in held tag_impl tag_decl in_target reading p r =
  match decide reading p with
  | UsePublic -> Public_decl
  | UseImpl when not (held r) -> Public_decl
  | UseImpl ->
    (match fields_record_opt p with
     | Some { mr_sealed = false; _ } -> Public_decl
     | Some _ -> Scoped (tag_impl r)
     | None -> Undecided (tag_impl r))
  | UseDecl (root, rest) -> Scoped (tag_decl root rest r)
  | UseRedirect target_p -> Scoped (in_target target_p r)
  | UseBoth -> if held r then Undecided (tag_impl r) else Public_decl

let scope_con reading c =
  scope_in held_con tag_con_impl tag_con_decl redirect_con reading (Constant.modpath c) c

let scope_mind reading m =
  scope_in held_mind tag_mind_impl tag_mind_decl redirect_mind reading (MutInd.modpath m) m

(* The names the walk reads the reference [r] under: the declaration in scope's
   and, besides it, [r] itself, the public name. So the walk reads everything
   the environment's reading reads (the public declaration's body, else the
   implementation), and the declaration in scope besides. *)
let walk_names r = function
  | Public_decl -> (r, None)
  | Scoped n -> (n, Some r)
  | Undecided n -> (r, Some n)

let walk_con reading c = walk_names c (scope_con reading c)
let walk_mind reading m = walk_names m (scope_mind reading m)

(* The one name the declaration in scope for [r] is read under, for a reading
   that places one declaration ([lead], [read_outside]); [None] where it is
   undecided. *)
let scoped_name r = function
  | Public_decl -> Some r
  | Scoped n -> Some n
  | Undecided _ -> None

(* Where the declaration of a walked object was read: the environment, the
   implementation of a module (with its record), or the signature the
   implementation of a module's parent gives it. *)
type decl_source =
  | FromPublic
  | FromImpl of mod_record
  | FromDecl of ModPath.t

(* The implementation's declaration of the constant [c], found through the
   user name, then through the canonical name, with that implementation's
   record. *)
let impl_constant_of c =
  impl_of_names impl_constant (Constant.user c) (Constant.canonical c)

(* As [public_constant], the implementation's declaration first
   ([impl_constant_of]). *)
let impl_constant_first k env c =
  match impl_constant_of c with
  | Some (cb, r) -> k cb (FromImpl r)
  | None ->
    match Environ.lookup_constant_opt c env with
    | Some cb -> k cb FromPublic
    | None -> unknown_constant c

(* The field of [M] that the field [cb] of the signature of [root], down the
   modules [rest], leads to where [root] is an alias [root := M]: the alias's
   copy of [M]'s signature defines each field that has no definition there as
   [M]'s field ([Modops.strengthen_const]). *)
let alias_lead root rest cb =
  match cb.const_body, fields_record_opt root with
  | Def c, Some { mr_seen = DeclAlias target; _ } ->
    (match Constr.kind c with
     | Constr.Const (c', _)
       when ModPath.equal (Constant.modpath c') (extend_path target rest) -> Some c'
     | _ -> None)
  | (Undef _ | Def _ | OpaqueDef _ | Primitive _ | Symbol _), _ -> None

(* The declaration [cb] of [P]'s field [c'], with the names of [P] it mentions
   read as those of [a], made once per query. *)
let as_module c' a p cb =
  let key = (c', a) in
  match OutsideMap.find_opt key !outsidecache with
  | Some cb -> cb
  | None ->
    let cb = Declareops.subst_const_body
        (Mod_subst.map_mp p a (Mod_subst.empty_delta_resolver a)) cb in
    outsidecache := OutsideMap.add key cb !outsidecache;
    cb

(* [k] applied to the declaration of the name [c] with no tag and to its
   source: the environment's when it has a body, else the one a term outside
   the constant's module reads for the implementation's ([read_outside]),
   found through the canonical name, else the environment's. *)
let rec public_constant k env c =
  match Environ.lookup_constant_opt c env with
  | Some cb when Declareops.constant_has_body cb -> k cb FromPublic
  | env_cb ->
    let mp, lab = KerName.repr (Constant.canonical c) in
    (* A module found this way is necessarily closed, in particular
       our constant cannot be in an opened section : *)
    match impl_constant mp lab, env_cb with
    | Some (cb, r), _ -> read_outside k None c cb r
    (* Either:
       - The module part of the constant isn't registered yet :
         we're still in it, so the [constant_body] found earlier
         (if any) was a true axiom.
       - The label has not been found in the structure. This is an error *)
    | None, Some cb -> k cb FromPublic
    | None, None -> unknown_constant c

(* [k] applied to the declaration that the name [cst] reads, in the view its
   tag gives it ([parse_kn]), and to its source. In the declared view of
   [root], a field the signature gives a body is read there, one it leaves
   bodyless is read as a term outside [root] reads the implementation's
   ([read_outside]), and one it does not hold is read as the implementation
   view reads it; a field an alias's copy leads to its target's field is read
   as that field, as a term of the implementation that declares the alias
   reads it, under the alias's name. Where the signature cannot be read, the
   name is read as a public one. *)
and with_constant k cst =
  let env = Global.env () in
  match parse_kn (Constant.user cst) with
  | KnPublic -> public_constant k env cst
  | KnImpl _ -> impl_constant_first k env (untag_con cst)
  | KnDecl (root, rest, kn0) ->
    let c0 = untag_con cst in
    match declared_signature root rest with
    | exception Not_found -> public_constant k env c0
    | idx ->
      match Id.Map.find (KerName.label kn0) idx.fi_csts with
      | exception Not_found -> impl_constant_first k env c0
      | cb when Declareops.constant_has_body cb ->
        (match alias_lead root rest cb with
         | Some target -> lead k root target cb
         | None -> k cb (FromDecl root))
      | cb ->
        match impl_constant_of c0 with
        | Some (icb, r) -> read_outside k (Some root) c0 icb r
        | None -> k cb (FromDecl root)

(* [target], read as the implementation that gives the alias [root] its
   signature reads it; [cb], the alias's own field, where that reading names
   two declarations or no record of that implementation is read. *)
and lead k root target cb =
  match parent_record root with
  | None -> k cb (FromDecl root)
  | Some parent ->
    match scoped_name target (scope_con (Declared (root, parent)) target) with
    | Some c -> with_constant k c
    | None -> k cb (FromDecl root)

(* [k] applied to the declaration a term outside the module of [r] (and
   outside [root], where given) reads for the field named [c], which the
   implementation of [r] gives as [cb]. Where a module [a] at or above the
   module of [r] (at or below [root]) is declared [:= P] or [:= Id P] and a
   seal is on the way down [P]'s implementation ([sealed_ident_above], the
   outermost such [a]), the implementation of [a] is [P] as the
   implementation that declares [a] reads it, or as a public name where the
   walk reads no record of that implementation; so the field, [a.l1...lk.l],
   is read as [P.l1...lk.l] is read there: that declaration, with its
   source, where it is the environment's or a signature's and has a body,
   under [a]'s path, as the term wrote it (its names of [P] are [a]'s, as an
   alias's copy names them). Everywhere else the field is [cb], read in the
   implementation of [r]: where [P]'s field is itself read in an
   implementation (the one [cb] was renamed from), has no body, or is read
   under two names. *)
and read_outside k root c cb r =
  match sealed_ident_above root r with
  | None -> k cb (FromImpl r)
  | Some (a, p, labs) ->
    let c' = redirect_con (extend_path p labs) c in
    let named = match parent_record a.mr_path with
      | None -> Some c'
      | Some writer -> scoped_name c' (scope_con (Inside writer) c')
    in
    match named with
    | None -> k cb (FromImpl r)
    | Some c' ->
      with_constant (fun cb' source ->
          match source with
          | (FromPublic | FromDecl _) when Declareops.constant_has_body cb' ->
            k (as_module c' a.mr_path p cb') source
          | FromPublic | FromDecl _ | FromImpl _ -> k cb (FromImpl r))
        c'

let lookup_constant cst = with_constant (fun cb _ -> cb) cst
let constant_source cst = with_constant (fun _ source -> source) cst

(* As [public_constant], for an inductive block: the environment's whenever it
   holds the block. *)
let public_mind k env mind =
  if Environ.mem_mind mind env then k (Environ.lookup_mind mind env) FromPublic
  else
    let mp, lab = KerName.repr (MutInd.canonical mind) in
    match impl_mind mp lab with
    | Some (mib, r) -> k mib (FromImpl r)
    | None -> unknown_mind mind

(* [k] applied to the block that the name [mind] reads, in the view its tag
   gives it, and to its source: in the implementation view, the
   implementation's block, else the public one ([public_mind]); in the
   declared view of [root], the signature's block, else (the signature
   cannot be read or does not hold the block) the public one. In the public
   view, the environment's block whenever the environment holds it
   ([public_mind]): a block has no alias's copy to follow and no [:= P]
   reading. *)
let with_mind k mind =
  let env = Global.env () in
  match parse_kn (MutInd.user mind) with
  | KnPublic -> public_mind k env mind
  | KnImpl _ ->
    let m0 = untag_mind mind in
    (match impl_of_names impl_mind (MutInd.user m0) (MutInd.canonical m0) with
     | Some (mib, r) -> k mib (FromImpl r)
     | None -> public_mind k env m0)
  | KnDecl (root, rest, kn0) ->
    let m0 = untag_mind mind in
    match declared_signature root rest with
    | exception Not_found -> public_mind k env m0
    | idx ->
      match Id.Map.find (KerName.label kn0) idx.fi_minds with
      | mib -> k mib (FromDecl root)
      | exception Not_found -> public_mind k env m0

let lookup_mind mind = with_mind (fun mib _ -> mib) mind
let mind_source mind = with_mind (fun _ source -> source) mind

type view =
  | Public
  | Read of reading

(* The view of the references of a declaration read from [source]. The terms
   of an implementation typed inside no module, a library's, are read as the
   public view reads them. *)
let view_of_source = function
  | FromPublic -> Public
  | FromImpl { mr_inside = []; _ } -> Public
  | FromImpl r -> Read (Inside r)
  | FromDecl root ->
    match parent_record root with
    | Some r -> Read (Declared (root, r))
    | None -> Read Unplaced

let view_of_object = function
  | GlobRef.VarRef _ -> Public
  | GlobRef.ConstRef c -> view_of_source (constant_source c)
  | GlobRef.IndRef (m, _) | GlobRef.ConstructRef ((m, _), _) ->
    view_of_source (mind_source m)

(* The implementation that the environment's reading of the constant [kn]
   reads, where the walk reads for [kn] a declaration in scope in place of
   it: [source] is a signature's or the environment's ([read_outside]'s
   replacement), not an implementation, while the environment gives [kn] no
   body. It is named in the implementation view, through the canonical name,
   where the walk reads a record that holds it. Whatever that declaration's
   body, the implementation is read with it, as a dependency of the object,
   so the walk names at least what the environment's reading names. *)
let replaced_impl kn source =
  match source with
  | FromImpl _ -> None
  | FromPublic | FromDecl _ ->
    let c = untag_con kn in
    if env_has_body c then None
    else
      let can = Constant.canonical c in
      let mp, lab = KerName.repr can in
      match impl_constant mp lab with
      | Some _ -> Some (tag_con_impl (Constant.make1 can))
      | None -> None

(* [replaced_impl] for the object [obj], read from its own source. *)
let replaced_of = function
  | GlobRef.ConstRef kn -> replaced_impl kn (constant_source kn)
  | GlobRef.VarRef _ | GlobRef.IndRef _ | GlobRef.ConstructRef _ -> None

(* [k] applied to the declaration the constant [kn] reads, the view of its
   references and the implementation [replaced_impl] gives it. *)
let with_constant_read k kn =
  with_constant (fun cb source -> k cb (view_of_source source) (replaced_impl kn source)) kn

(* The name or names under which a term read in [reading] reads [r]
   ([walk_names]). *)
let walk_ref reading r =
  match r with
  | GlobRef.VarRef _ -> (r, None)
  | GlobRef.ConstRef c ->
    let c1, c2 = walk_con reading c in
    (GlobRef.ConstRef c1, Option.map (fun c -> GlobRef.ConstRef c) c2)
  | GlobRef.IndRef (m, i) ->
    let m1, m2 = walk_mind reading m in
    (GlobRef.IndRef (m1, i), Option.map (fun m -> GlobRef.IndRef (m, i)) m2)
  | GlobRef.ConstructRef ((m, i), j) ->
    let m1, m2 = walk_mind reading m in
    (GlobRef.ConstructRef ((m1, i), j),
     Option.map (fun m -> GlobRef.ConstructRef ((m, i), j)) m2)

type view_key =
  | Public_key
  | Unplaced_key
  | Impl_key of ModPath.t
  | Decl_key of ModPath.t

let view_key = function
  | Public -> Public_key
  | Read Unplaced -> Unplaced_key
  | Read (Inside r) -> Impl_key r.mr_path
  | Read (Declared (root, _)) -> Decl_key root

let view_key_of_object obj = view_key (view_of_object obj)

let compare_view_key a b =
  let rank = function Public_key -> 0 | Unplaced_key -> 1 | Impl_key _ -> 2 | Decl_key _ -> 3 in
  match a, b with
  | Impl_key p, Impl_key q | Decl_key p, Decl_key q -> ModPath.compare p q
  | (Public_key | Unplaced_key | Impl_key _ | Decl_key _), _ -> Int.compare (rank a) (rank b)
