(************************************************************************)
(*         *      The Rocq Prover / The Rocq Development Team           *)
(*  v      *         Copyright INRIA, CNRS and contributors             *)
(* <O___,, * (see version control and CREDITS file for authors & dates) *)
(*   \VV/  **************************************************************)
(*    //   *    This file is distributed under the terms of the         *)
(*         *     GNU Lesser General Public License Version 2.1          *)
(*         *     (see LICENSE file for the text of the license)         *)
(************************************************************************)

(* The following definitions are used by the function
   [assumptions] which gives as an output the set of all
   axioms and sections variables on which a given term depends
   in a context (expectingly the Global context) *)

(* Initial author: Arnaud Spiwack
   Module-traversing code: Pierre Letouzey *)

open Util
open Names
open Declarations
open Mod_declarations

module NamedDecl = Context.Named.Declaration

(** For a constant c in a module sealed by an interface (M:T and
    not M<:T), [Global.lookup_constant] may return a [constant_body]
    without body. We fix this by looking in the implementation
    of the module.

    The environment's declaration of a constant or an inductive of such a
    module can also differ in its body or its typing flags from the one in
    scope where a term that names it was typed: the module's implementation,
    or a type in scope there. [read_as] reads each reference of a term from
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
  mr_decl : structure_body option;
  (** the signature the parent's implementation gives the module, [None] for
      a functor *)
  mr_path : ModPath.t;
  mr_args : (ModPath.t * mod_record option) list;
  (** the arguments of the functor applications whose bodies give the fields,
      each with the record of the module whose implementation writes the
      application, [None] where the walk reads no record of that module *)
}

let modcache = ref (ModPath.Map.empty : mod_record ModPath.Map.t)

let search_mod_label lab idx = Id.Map.find lab idx.fi_mods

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
      search_mod_label lab' parent.mr_fields, Some parent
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
        | NoFunctor struc -> Some struc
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

let tag_kn_decl root kn =
  let mp = KerName.modpath kn in
  let root, rest = match labels_below root mp with
    | Some rest -> root, rest
    | None -> mp, []
  in
  KerName.make (extend_path (MPdot (root, decl_label)) rest) (KerName.label kn)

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
  make (KerName.make (extend_path (MPdot (root, decl_label)) rest) (KerName.label user))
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

(* The field [lab] of the kind [get] selects in the signature [struc]. *)
let rec sig_field get lab = function
  | [] -> raise Not_found
  | (l, field) :: struc ->
    match if Id.equal l lab then get field else None with
    | Some x -> x
    | None -> sig_field get lab struc

let sig_module = function
  | SFBmodule mb -> Some mb
  | SFBconst _ | SFBmind _ | SFBmodtype _ | SFBrules _ -> None
let sig_constant = function
  | SFBconst cb -> Some cb
  | SFBmodule _ | SFBmind _ | SFBmodtype _ | SFBrules _ -> None
let sig_mind = function
  | SFBmind mib -> Some mib
  | SFBmodule _ | SFBconst _ | SFBmodtype _ | SFBrules _ -> None

(* The signature the implementation of [root]'s parent gives [root], followed
   down the modules [rest]. *)
let declared_signature root rest =
  match (memoize_fields_of_mp root).mr_decl with
  | None -> raise Not_found
  | Some struc ->
    List.fold_left (fun struc l ->
        match mod_type (sig_field sig_module l struc) with
        | NoFunctor struc -> struc
        | MoreFunctor _ -> raise Not_found)
      struc rest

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
  match memoize_fields_of_mp mp with
  | exception Not_found -> None
  | r ->
    match Id.Map.find_opt lab (fields r.mr_fields) with
    | Some x -> Some (x, r)
    | None -> None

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

(** Where the references of a term walked in a view other than the public one
    are read from. *)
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

(* The name the field with the label of [c] has in the module [target_p]. *)
let redirect_con target_p c =
  let env = Global.env () in
  let kn = KerName.make target_p (Constant.label c) in
  let c' = Constant.make1 kn in
  if not (Environ.mem_constant c' env) then c'
  else match module_delta env target_p with
    | Some delta -> Mod_subst.constant_of_delta_kn delta kn
    | None -> c'

let redirect_mind target_p m =
  let env = Global.env () in
  let kn = KerName.make target_p (MutInd.label m) in
  let m' = MutInd.make1 kn in
  if not (Environ.mem_mind m' env) then m'
  else match module_delta env target_p with
    | Some delta -> Mod_subst.mind_of_delta_kn delta kn
    | None -> m'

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

(* The implementation that the environment's reading of the constant [c]
   reads where the environment gives [c] no body ([public_constant]), named
   in the implementation view, through the canonical name: [Some] where the
   environment gives [c] no body and the walk reads a record that holds that
   implementation. *)
let impl_beside_con c =
  if env_has_body c then None
  else
    let can = Constant.canonical c in
    let mp, lab = KerName.repr can in
    match impl_constant mp lab with
    | Some _ -> Some (tag_con_impl (Constant.make1 can))
    | None -> None

(* The name or names of the declaration in scope for the reference [r] of the
   module [p], of a term read in [reading]: one, or two ([r], the public one,
   and the implementation's) where [decide] cannot place the declaration in
   scope, or where the walk reads no record of [p]; for [UseImpl] and
   [UseBoth], the implementation is read only where the public reading can
   differ from it ([held]: [held_con], or a block the environment holds). *)
let read_names held tag_impl tag_decl redirect reading p r =
  match decide reading p with
  | UsePublic -> (r, None)
  | UseImpl when not (held r) -> (r, None)
  | UseImpl ->
    (match fields_record_opt p with
     | Some { mr_sealed = false; _ } -> (r, None)
     | Some _ -> (tag_impl r, None)
     | None -> (r, Some (tag_impl r)))
  | UseDecl (root, rest) -> (tag_decl root rest r, None)
  | UseRedirect target_p -> (redirect target_p r, None)
  | UseBoth -> if held r then (r, Some (tag_impl r)) else (r, None)

let read_as_con reading c =
  read_names held_con tag_con_impl tag_con_decl redirect_con reading (Constant.modpath c) c

let read_as_mind reading m =
  read_names held_mind tag_mind_impl tag_mind_decl redirect_mind reading (MutInd.modpath m) m

(* The names the walk reads for the reference [r], from the [names] of the
   declaration in scope ([read_as_con], [read_as_mind]): those names, and also
   [r] itself, the public name, where [names] is one other name ([read_names]
   gives [r] itself where it reads the public declaration). So the walk reads
   everything the environment's reading reads (the public declaration's body,
   else the implementation), and the declaration in scope besides. *)
let with_public r names = match names with
  | (n, None) when n != r -> (n, Some r)
  | (_, (None | Some _)) -> names

(** Where the declaration of a walked object was read: the environment, the
    implementation of a module (with its record), or the signature the
    implementation of a module's parent gives it. *)
type decl_source =
  | FromPublic
  | FromImpl of mod_record
  | FromDecl of ModPath.t

(* As [public_constant], the implementation's declaration first, found
   through the user name, then through the canonical name. *)
let impl_constant_first k env c =
  match impl_of_names impl_constant (Constant.user c) (Constant.canonical c) with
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
    | struc ->
      match sig_field sig_constant (KerName.label kn0) struc with
      | exception Not_found -> impl_constant_first k env c0
      | cb when Declareops.constant_has_body cb ->
        (match alias_lead root rest cb with
         | Some target -> lead k root target cb
         | None -> k cb (FromDecl root))
      | cb ->
        match impl_of_names impl_constant (Constant.user c0) (Constant.canonical c0) with
        | Some (icb, r) -> read_outside k (Some root) c0 icb r
        | None -> k cb (FromDecl root)

(* [target], read as the implementation that gives the alias [root] its
   signature reads it; [cb], the alias's own field, where that reading names
   two declarations or no record of that implementation is read. *)
and lead k root target cb =
  match parent_record root with
  | None -> k cb (FromDecl root)
  | Some parent ->
    match read_as_con (Declared (root, parent)) target with
    | c, None -> with_constant k c
    | _, Some _ -> k cb (FromDecl root)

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
    let read = match parent_record a.mr_path with
      | Some writer -> read_as_con (Inside writer) c'
      | None -> (c', None)
    in
    match read with
    | _, Some _ -> k cb (FromImpl r)
    | c', None ->
      with_constant (fun cb' source ->
          match source with
          | (FromPublic | FromDecl _) when Declareops.constant_has_body cb' ->
            let as_a = Mod_subst.map_mp p a.mr_path (Mod_subst.empty_delta_resolver a.mr_path) in
            k (Declareops.subst_const_body as_a cb') source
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
    | struc ->
      match sig_field sig_mind (KerName.label kn0) struc with
      | mib -> k mib (FromDecl root)
      | exception Not_found -> public_mind k env m0

let lookup_mind mind = with_mind (fun mib _ -> mib) mind
let mind_source mind = with_mind (fun _ source -> source) mind

(** The view a term is walked in: [Public] for a root or a declaration the
    environment gives. *)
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
   reads ([impl_beside_con]), where the walk reads for [kn] a declaration in
   scope in place of it: [source] is a signature's or the environment's
   ([read_outside]'s replacement), not an implementation, while the
   environment gives [kn] no body. Whatever that declaration's body, the
   implementation is read with it, as a dependency of the object, so the
   walk names at least what the environment's reading names. *)
let replaced_impl kn source =
  match source with
  | FromImpl _ -> None
  | FromPublic | FromDecl _ ->
    Option.map (fun c -> GlobRef.ConstRef c) (impl_beside_con (untag_con kn))

(* The name or names under which a term read in [reading] reads [r]: those
   of the declaration in scope, and the public name ([with_public]). *)
let read_as reading r =
  match r with
  | GlobRef.VarRef _ -> (r, None)
  | GlobRef.ConstRef c ->
    let c1, c2 = with_public c (read_as_con reading c) in
    (GlobRef.ConstRef c1, Option.map (fun c -> GlobRef.ConstRef c) c2)
  | GlobRef.IndRef (m, i) ->
    let m1, m2 = with_public m (read_as_mind reading m) in
    (GlobRef.IndRef (m1, i), Option.map (fun m -> GlobRef.IndRef (m, i)) m2)
  | GlobRef.ConstructRef ((m, i), j) ->
    let m1, m2 = with_public m (read_as_mind reading m) in
    (GlobRef.ConstructRef ((m1, i), j),
     Option.map (fun m -> GlobRef.ConstructRef ((m, i), j)) m2)

(** Graph traversal of an object, collecting on the way the dependencies of
    traversed objects *)

(* The sub-terms of a match, with its branches expanded through the block [m]
   of its inductive. Not inlined, and entered by a tail call of
   [case_sub_terms] for one block, so that [fold_with_full_binders] keeps the
   frame it has without a view, on every walk of a term. *)
let[@inline never] expand_case_sub_terms f n acc m case =
  let mib = lookup_mind m in
  let (_, (p,_), iv, c, bl) = Inductive.expand_case_specif mib case in
  Array.fold_left (f n) (f n (Constr.fold_invert (f n) (f n acc p) iv) c) bl

(* The sub-terms of the match [c], expanded through the block of its inductive
   that [view] reads: through each of the two blocks [read_as] reads where
   there are two. *)
let[@inline never] case_sub_terms view f n acc c =
  match Constr.kind c with
  | Constr.Case (ci, u, pms, p, iv, c, bl) ->
    let case = (ci, u, pms, p, iv, c, bl) in
    let ind = fst ci.Constr.ci_ind in
    (match view with
     | Public -> (expand_case_sub_terms [@ocaml.tailcall]) f n acc ind case
     | Read reading ->
       match with_public ind (read_as_mind reading ind) with
       | m, None -> (expand_case_sub_terms [@ocaml.tailcall]) f n acc m case
       | m1, Some m2 ->
         let acc = expand_case_sub_terms f n acc m1 case in
         (expand_case_sub_terms [@ocaml.tailcall]) f n acc m2 case)
  | _ -> assert false

let fold_with_full_binders view g f n acc c =
  let open Context.Rel.Declaration in
  let open Constr in
  match kind c with
  | Rel _ | Meta _ | Var _   | Sort _ | Const _ | Ind _ | Construct _  | Int _ | Float _ | String _ -> acc
  | Cast (c,_, t) -> f n (f n acc c) t
  | Prod (na,t,c) -> f (g (LocalAssum (na,t)) n) (f n acc t) c
  | Lambda (na,t,c) -> f (g (LocalAssum (na,t)) n) (f n acc t) c
  | LetIn (na,b,t,c) -> f (g (LocalDef (na,b,t)) n) (f n (f n acc b) t) c
  | App (c,l) -> Array.fold_left (f n) (f n acc c) l
  | Proj (_,_,c) -> f n acc c
  | Evar _ -> assert false
  | Case _ -> (case_sub_terms [@ocaml.tailcall]) view f n acc c
  | Fix (_,(lna,tl,bl)) ->
      let n' = CArray.fold_left2_i (fun i c n t -> g (LocalAssum (n,lift i t)) c) n lna tl in
      let fd = Array.map2 (fun t b -> (t,b)) tl bl in
      Array.fold_left (fun acc (t,b) -> f n' (f n acc t) b) acc fd
  | CoFix (_,(lna,tl,bl)) ->
      let n' = CArray.fold_left2_i (fun i c n t -> g (LocalAssum (n,lift i t)) c) n lna tl in
      let fd = Array.map2 (fun t b -> (t,b)) tl bl in
      Array.fold_left (fun acc (t,b) -> f n' (f n acc t) b) acc fd
  | Array(_u,t,def,ty) -> f n (f n (Array.fold_left (f n) acc t) def) ty

(** Reuse of traversals across queries.

    A query walks the body and type of every object it reaches. A file that
    runs many queries in one environment (one per lemma, say) walks the same
    objects again and again, so the walk of an object is recorded and later
    queries replay it.

    Soundness invariant: for every object [o] and environment [E], the entry
    for [o] under [E] is the pair of the [data] value the walk gives [o] and
    the edge set of [o]:
    - for an object with a body, its direct references (its value's set, the
      very set [data] holds);
    - for a constant without a body (axiom, parameter, primitive, symbol,
      [Admitted] lemma), the references in its type, and the implementation
      [replaced_impl] gives it, which the walk visits but does not keep: the
      entry stores no set and a replay collects them again
      ([fold_refs_of_type], [replaced_impl]) from the declaration that
      [with_constant] finds, in the view the constant is read in, as the walk
      does;
    - for a member of a mutual block, the block's direct references plus
      every inductive and constructor of the block.
    An object is never recorded when its walk, including every walk nested in
    it, records an empty-match context in [ax2ty] or meets an opaque body that
    cannot be forced. An entry cannot reproduce the first: it stores no
    [ax2ty], and the empty-match branch marks the axiom visited without
    walking its type, so what the walk adds depends on the order the query
    visits objects in. The second reads the opaque table
    ([Library.access_opaque_table]); no input is known where caching such a
    walk would change the output, so excluding it is a precaution that only
    costs reuse. A member of a mutual block is recorded only together with its
    whole block. An object is also recorded only once each of its edges has an
    entry, and only while no entry has its user name ([user_name_unrecorded]).
    Entries are never replaced, so every edge of every entry keeps an entry
    until the entries are cleared, and a replay can miss only at the object it
    starts from.

    Replaying [o] writes [o]'s value into the query's [data], then replays
    each edge, stopping at objects already in [data] as the walk does. A
    replay either completes, adding exactly the keys and values the walk of
    [o] adds from the same [data] (the closure of [o] through edges, avoiding
    what [data] holds, whatever the query visited first), or reaches an
    object without an entry and is abandoned, keeping nothing, and [o] is
    walked. A recorded object's walk never touches [ax2ty]. So every query's
    final [data] and [ax2ty] equal those of the walk without reuse, by
    induction over the traversal order, and so does the output of
    {!assumptions}, a fold over them.

    An object is its name and the view it was read in. A term typed inside a
    module's implementation names a reference that [read_as] reads from the
    implementation's declaration, from the type that module gave it, or from
    the environment; the first two are named by the reference's own names under
    a label no source writes ([tag_kn_impl], [tag_kn_decl]), so [data], the
    entries and the directory keep the views of one reference apart. The
    output of {!assumptions} and the result of {!traverse} carry no such label.

    Entries hold for one environment, compared by physical equality of
    [Global.env ()], plus the current module path, the opaque-proof
    accessor, and the generation of the opaque tables of loaded libraries
    ([Library.opaque_tables_generation]); any difference clears every entry.
    Those tables are not part of the environment: a Require that fails,
    because the file it finds holds another library, replaces the opaque
    proofs of that library when it is loaded, and leaves [Global.env ()] as
    it was. The walk does not read the current module path, and no input is
    known where the path changes an answer in one environment, so keying on
    the path is a precaution that costs reuse only after a [Module] or
    [Module Type] starts, which keeps [Global.env ()].

    The entries are also cleared, at the start of a query, when they weigh
    more than [memo_factor] times the heaviest query so far in the
    environment. An entry weighs one plus the size of the set it keeps: none
    for a constant without a body, and a block's set, which all its members
    share, counts once. A query weighs the entries it records plus the
    objects it replays and the sets they push, counted the same way: about
    the size of the [data] it builds.

    What the entries keep is about as much as [data] keeps for the same
    objects: the set of an object with a body is the very set [data] holds
    for it, shared, not copied; a constant without a body keeps nothing,
    where [data] keeps [None]; a block keeps one set for all its members,
    its references plus its members, one more set than [data] holds. So the
    entries a query records weigh at most about twice the [data] it builds,
    whatever the objects are: many constants without a body whose types name
    many objects cost no more than [data] does, where a set per constant
    would have multiplied that. A replay keeps the objects it still has to
    visit in a list, and queues each reference of the types it collects once
    ([queued] in [replay_into]): two references are one element only when
    their user names and their canonical names both agree, as [data] and
    the entries are keyed by user name and [find_entry] also requires the
    canonical name to match, so that list holds
    each object at most once for those references and its length is bounded
    by the objects the replay reaches. When a query starts, the entries weigh
    at most [memo_factor] times the heaviest earlier query, and during the
    query they grow by at most its own weight. Clearing is always sound: it
    only costs reuse. *)

(* ROCQ_DEBUG_ASSUMPTIONS_MEMO=1, read once at startup, reports each completed
   replay, and each clearing of the entries by the weight bound, on standard
   error. It is not a [CDebug] flag: [Set Debug "all"] sets every one of
   those, and their messages go to the command's output, which must not
   change. *)
let debug_memo = Sys.getenv_opt "ROCQ_DEBUG_ASSUMPTIONS_MEMO" = Some "1"

(** The edges of an entry: the objects its walk reaches directly. *)
type memo_edges =
  | Direct of { refs : GlobRef.Set_env.t; size : int }
      (** a set of references and its cardinal *)
  | Type_of of Constant.t
      (** the references in the type of a constant without a body, collected
          from the type when needed: nothing is stored *)

let edges_size = function
  | Direct { size; _ } -> size
  | Type_of _ -> 0

type memo_entry = {
  memo_obj : GlobRef.t;
  memo_value : GlobRef.Set_env.t option;
  memo_edges : memo_edges;
}

let memo_key : (Environ.env * ModPath.t * Global.indirect_accessor * int) option ref = ref None

let memo_factor = 2

(* [f] over the name or names [read_as] gives the reference [r] in [view]. *)
let fold_read view f r acc =
  match view with
  | Public -> f r acc
  | Read reading ->
    match read_as reading r with
    | r, None -> f r acc
    | r1, Some r2 -> f r2 (f r1 acc)

(** Folds [f] over the references in a type, in the order [traverse] meets
    them: it must collect exactly the objects [traverse] adds to the set of
    references of a type (the [Var], [Const], [Ind] and [Construct] arms of
    [traverse], and the sub-terms [fold_with_full_binders] gives it), read in
    [view] as [traverse] reads them, for a replay of a constant without a body
    to reach what its walk reached. A walk that meets the empty-match arm of
    [traverse] is never recorded. *)
let rec fold_refs_of_type view f acc t =
  let open GlobRef in
  match Constr.kind t with
  | Constr.Var id -> f (VarRef id) acc
  | Constr.Const (kn, _) -> fold_read view f (ConstRef kn) acc
  | Constr.Ind (ind, _) -> fold_read view f (IndRef ind) acc
  | Constr.Construct (cst, _) -> fold_read view f (ConstructRef cst) acc
  | _ -> fold_with_full_binders view (fun _ () -> ()) (fun () acc t -> fold_refs_of_type view f acc t) () acc t

(** The view a type's references are read in, as [memo.verified] keys it: a
    declaration in the declared view of [root] reads them as the record of
    [root]'s parent says, so the root alone stands for the view. *)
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

module ViewKeyMap = Stdlib.Map.Make (struct
    type t = view_key
    let rank = function Public_key -> 0 | Unplaced_key -> 1 | Impl_key _ -> 2 | Decl_key _ -> 3
    let compare a b = match a, b with
      | Impl_key p, Impl_key q | Decl_key p, Decl_key q -> ModPath.compare p q
      | _ -> Int.compare (rank a) (rank b)
  end)

(** The entries and their weight (see the invariant), in one immutable value
    that is assigned once per update: an interrupted update leaves the entries
    and the weight as they were. [verified] is not part of that atomicity: it
    holds, for each view ([view_key]), a table of the types of constants
    without a body read in that view whose references all have an entry, one
    key being what {!WalkedTerm.Tbl} says (the same references in the same
    structure). Entries are never replaced, so that stays true until the value
    is replaced by a fresh one ([fresh_memo]), which leaves the tables of the
    old value behind. A type is entered once in each view, however many equal
    copies there are, so the tables do not grow with the copies a sealed
    functor makes anew in each query. *)
type memo = {
  entries : memo_entry GlobRef.Map_env.t;
  weight : int;
  verified : unit WalkedTerm.Tbl.t ViewKeyMap.t ref;
}

let fresh_memo () = { entries = GlobRef.Map_env.empty; weight = 0; verified = ref ViewKeyMap.empty }

let memo = ref (fresh_memo ())

(* The table of [memo.verified] for the view [obj] is read in, made when there
   is none. *)
let verified_table_of obj =
  let tables = !memo.verified and key = view_key (view_of_object obj) in
  match ViewKeyMap.find_opt key !tables with
  | Some tbl -> tbl
  | None ->
    let tbl = WalkedTerm.Tbl.create 16 in
    tables := ViewKeyMap.add key tbl !tables;
    tbl

(** The weight of the heaviest query in the environment before the current
    one, and of the current query. They only decide when the entries are
    cleared, so an interrupted update that leaves them stale costs reuse or
    memory, never output. *)
let memo_heaviest = ref 0
let query_weight = ref 0

(** Counts the traversal steps an entry cannot reproduce: an empty-match
    context recorded in [ax2ty], and an opaque body that cannot be forced (see
    the invariant above for why). A walk during which it changes is not
    recorded. *)
let unreplayable_steps = ref 0

(** [!unreplayable_steps] at the start of each [walk_inductive] in progress,
    innermost first. It lives here rather than in a local of
    [walk_inductive]: a local that is live across the recursive traversal
    takes a slot in the frame, and each inductive on the walk path holds one
    such frame, so stack use per level would grow. *)
let inductive_marks = ref ([] : int list)

(** A fresh set of entries, here and in what the processes share
    ({!AssumptionsShared.forget}), so that sharing does not raise what a
    process holds past the bound these entries keep. *)
let fresh_entries () =
  memo := fresh_memo ();
  AssumptionsShared.forget ()

let sync_memo access =
  let env = Global.env () in
  let mp = Global.current_modpath () in
  let opaques = Library.opaque_tables_generation () in
  match !memo_key with
  | Some (env', mp', access', opaques') when
      env' == env && ModPath.equal mp' mp && access' == access && Int.equal opaques' opaques ->
    memo_heaviest := max !memo_heaviest !query_weight;
    query_weight := 0;
    if !memo.weight > memo_factor * !memo_heaviest then begin
      fresh_entries ();
      if debug_memo then Printf.eprintf "[assumptions-memo] cleared\n%!"
    end
  | _ ->
    fresh_entries ();
    memo_heaviest := 0;
    query_weight := 0;
    memo_key := Some (env, mp, access, opaques)

(* [Map_env] compares user names only: the entry is [obj]'s when the
   canonical names agree too, since the value the walk gives a constant with
   no body in the environment is looked up through its canonical name
   ([public_constant]). Module aliases, functor applications and
   [Include] do reach objects whose canonical names differ under one user
   name, but no input is known where an entry under the other canonical name
   would change the output, so the check is a precaution. It only costs
   reuse: the other canonical name is walked, and is not recorded
   ([user_name_unrecorded]). *)
let find_entry obj =
  match GlobRef.Map_env.find_opt obj !memo.entries with
  | Some e when GlobRef.CanOrd.equal e.memo_obj obj -> Some e
  | _ -> None

let has_entry obj = Option.has_some (find_entry obj)

(* An object whose user name already has an entry, under another canonical
   name, is not recorded: entries are never replaced until the environment
   changes (see the invariant). Replacing the entry would leave the entries
   that reach it without an entry for that edge; each replay through them
   would go down to it and miss, and the walk that follows would replay every
   level below again, quadratic in the depth of a chain. Unlike [has_entry],
   this compares user names only. *)
let user_name_unrecorded obj = not (GlobRef.Map_env.mem obj !memo.entries)

(* The entry for [obj] recording [edges], the set the walk found: it keeps the
   set itself, unless [obj] is a constant without a body, where [data] keeps
   nothing and the entry keeps the constant instead (see the invariant). *)
let[@inline never] make_entry value edges obj =
  let memo_edges = match value, obj with
    | None, GlobRef.ConstRef kn -> Type_of kn
    | _ -> Direct { refs = edges; size = GlobRef.Set_env.cardinal edges }
  in
  { memo_obj = obj; memo_value = value; memo_edges }

(* Inlined into [walk_object]: the call would add a frame at the bottom of the
   deepest walk, under [Map_env.add], and so shorten the longest chain that
   fits in the stack. *)
let[@inline always] entry_weight e = 1 + edges_size e.memo_edges

let[@inline always] add_entry value edges obj =
  let e = make_entry value edges obj in
  let weight = entry_weight e in
  query_weight := !query_weight + weight;
  let m = !memo in
  memo := { m with entries = GlobRef.Map_env.add obj e m.entries; weight = m.weight + weight }

(** The inductives and constructors of a mutual block. *)
let block_members mind mib =
  Array.fold_left_i (fun n members oib ->
      let ind = (mind, n) in
      Array.fold_left_i (fun k members _ ->
          GlobRef.Set_env.add (GlobRef.ConstructRef (ind, k+1)) members)
        (GlobRef.Set_env.add (GlobRef.IndRef ind) members) oib.mind_consnames)
    GlobRef.Set_env.empty mib.mind_packets

(** [entries] plus an entry for each member of a block whose walk found
    [contents], with the weight of those entries. *)
let block_entries members contents entries =
  let edges = GlobRef.Set_env.union contents members in
  let size = GlobRef.Set_env.cardinal edges in
  let weight = GlobRef.Set_env.cardinal members + size in
  let memo_edges = Direct { refs = edges; size } in
  let entries = GlobRef.Set_env.fold (fun obj entries ->
      let e = { memo_obj = obj; memo_value = Some contents; memo_edges } in
      GlobRef.Map_env.add obj e entries) members entries
  in
  entries, weight

(* The members are added to a new map, which is assigned once, with the
   weight: a block recorded in part (a [Timeout] or an interrupt during the
   loop) would keep its other members from ever being recorded
   ([user_name_unrecorded]), and every replay that reaches one of them would
   miss deep in the graph. *)
let record_block mind mib contents =
  let members = block_members mind mib in
  let cached r = GlobRef.Set_env.mem r members || has_entry r in
  if GlobRef.Set_env.for_all user_name_unrecorded members
     && GlobRef.Set_env.for_all cached contents then
    let m = !memo in
    let entries, weight = block_entries members contents m.entries in
    query_weight := !query_weight + weight;
    memo := { m with entries; weight = m.weight + weight }

exception Miss

(** The weight of the replay in progress, counted as in [record_block]. A
    global rather than an argument of [loop], so that the replay at the bottom
    of the deepest walk takes no more stack. *)
let replay_weight = ref 0

(** Sets of references in which two references are one element only when both
    their user names and their canonical names agree: [data] and the walk's
    set of references are keyed by user name, so a reference with the same
    canonical name and another user name (a module alias, [Include], a
    functor application) must be queued too, and one with the same user name
    and another canonical name must still reach [find_entry] and miss. *)
module Queued = Stdlib.Set.Make (AssumptionsShared.Exact)

(* [data0] is the query's [data] before the replay. An object in it is
   skipped, as the walk skips it. Every other object reached needs an entry
   for that very object, canonical name included, even when this replay
   already added an object with the same user name: so the objects a
   completed replay reaches outside [data0] have one canonical name per user
   name, and the order in which it reaches them cannot matter. The objects
   still to visit are kept in a list rather than on the stack: edges are
   followed in hash order, so a recursive replay could go much deeper than
   the walk of the same objects.

   The members of a mutual block share one edge set ([record_block]), which
   holds every member. It is pushed once per replay: pushing it again would
   only revisit objects already visited, and for a block of n members it
   would push n^2 objects. [pushed] holds the blocks whose edges were pushed.
   All the entries of a block come from one [record_block] and are never
   replaced, so every member of a block that a replay reaches has that same
   edge set. *)
let replay_into data0 obj data =
  (* The weight counts the references of a [Direct] set, but not those of the
     type of a constant without a body, which are collected here: [queued]
     holds the references that were queued from types, and one is not queued
     again, so the list holds at most the distinct references of the types
     reached, besides the counted sets. *)
  let queued = ref Queued.empty in
  let push r todo =
    let q = Queued.add r !queued in
    if q == !queued then todo else (queued := q; r :: todo)
  in
  let rec loop pushed data = function
    | [] -> data
    | obj :: todo ->
      if GlobRef.Map_env.mem obj data0 then loop pushed data todo
      else match find_entry obj with
      | None -> raise Miss
      | Some e ->
        if GlobRef.Map_env.mem obj data then loop pushed data todo
        else
          let () = incr replay_weight in
          let data = GlobRef.Map_env.add obj e.memo_value data in
          let block = match obj with
            | GlobRef.IndRef (mind, _) | GlobRef.ConstructRef ((mind, _), _) -> Some mind
            | GlobRef.VarRef _ | GlobRef.ConstRef _ -> None
          in
          match block with
          | Some mind when Mindmap_env.Set.mem mind pushed -> loop pushed data todo
          | _ ->
            let pushed = match block with
              | Some mind -> Mindmap_env.Set.add mind pushed
              | None -> pushed
            in
            match e.memo_edges with
            | Direct { refs; size } ->
              let () = replay_weight := !replay_weight + size in
              loop pushed data (GlobRef.Set_env.fold (fun r todo -> r :: todo) refs todo)
            | Type_of kn ->
              let todo = with_constant (fun cb source ->
                  let todo =
                    fold_refs_of_type (view_of_source source) push todo cb.Declarations.const_type in
                  match replaced_impl kn source with
                  | Some r -> push r todo
                  | None -> todo)
                  kn
              in
              loop pushed data todo
  in
  loop Mindmap_env.Set.empty data [obj]

(** [Some data'] when every object the replay reaches outside [data] has an
    entry, where [data'] is [data] plus the closure of [obj], stopping at
    objects already in [data], with the values the walk would add; [None]
    otherwise. *)
let replay obj data =
  let () = replay_weight := 0 in
  match replay_into data obj data with
  | data ->
    query_weight := !query_weight + !replay_weight;
    if debug_memo then
      Printf.eprintf "[assumptions-memo] replayed %s\n%!"
        (Pp.string_of_ppcmds (Pp.h (GlobRef.print (untag_ref obj))));
    Some data
  | exception Miss -> None

(** A body to walk: a term, plus what the section discharge would have done to
    it if we had paid for it (nothing, for a body that comes out of the
    environment already discharged). *)

(** The identity: used wherever a term being walked came straight off the
    environment (an axiom's or a global's own type, an inductive's arity or
    constructors) rather than off an opaque's possibly-uncooked proof body,
    so there is no discharge to skip cooking for in the first place. *)
let id_expand t = t

let no_discharge c =
  { Global.uncooked_body = c;
    Global.uncooked_bound = Id.Set.empty;
    Global.uncooked_context = [];
    Global.uncooked_expand = id_expand }

(** [cook_at_ctx expand depth t] runs [expand] -- a discharge's reference
    rewrite with no final abstraction, see [Global.uncooked_expand] -- on
    [t], a subterm [depth] binders below the root of the uncooked body
    [expand] belongs to. [expand] needs to see those binders to place a Rel
    reference to a newly generalized variable at the right depth, so [t] is
    wrapped in [depth] binders first (only their number matters) and unwrapped
    after; the result still has those binders at the same indices (cooking
    leaves a real local [Rel] alone) and anything newly generalized sits just
    past them, in the discharge's own context (see [body_prelude]). *)
let cook_at_ctx expand depth t =
  let rec wrap n t =
    if n <= 0 then t else wrap (n - 1) (Constr.mkLambda (Context.anonR, Constr.mkProp, t)) in
  let rec strip n t =
    if n <= 0 then t
    else match Constr.kind t with
      | Constr.Lambda (_, _, t') -> strip (n - 1) t'
      | _ ->
        CErrors.anomaly
          Pp.(str "cook_at_ctx: expand did not preserve the wrapper binders.")
  in
  strip depth (expand (wrap depth t))

(** The traversal threads one of these next to [bound]: given the local
    context [ctx] it has accumulated so far and a subterm [t] found there, it
    returns the context to print [t] against together with [t] cooked for
    printing (see the "used in ... to prove" diagnostic, the only place a
    node's actual shape, not just the set of [GlobRef]s it mentions, is
    printed verbatim). The identity pair where there is no discharge to skip
    cooking for in the first place; [walk_body] builds the real one, from an
    opaque's [Global.uncooked_proofterm]. *)
type cooking = {
  cook_oty : Constr.rel_context -> Constr.t -> Constr.rel_context * Constr.t;
  (** [t] cooked for printing, with the context to print it against *)
  stays_const : Constr.t -> bool;
  (** whether a constant of the walked term is still a bare constant once the
      discharge has been applied (a constant the discharge applies to section
      variables is an application there). The shape of the result does not
      depend on the depth the constant sits at. *)
  view : view;
  (** the view in which references of the term being walked are resolved *)
}

let no_cooking = {
  cook_oty = (fun ctx t -> (ctx, t));
  stays_const = (fun _ -> true);
  view = Public;
}

let cooking_with_view view =
  match view with
  | Public -> no_cooking
  | Read _ -> { no_cooking with view }

let[@inline never] cooking_of obj = cooking_with_view (view_of_object obj)

let get_constant_body access kn =
  let cb = lookup_constant kn in
  match cb.const_body with
  | Undef _ | Primitive _ | Symbol _ -> None
  | Def c -> Some (no_discharge c)
  | OpaqueDef o ->
    (* A failure to read the table is what [Global.force_proof] below would
       meet and report as a missing body, so it is treated as one here too. *)
    match (try access.Global.access_uncooked_proof o
           with e when CErrors.noncritical e -> None) with
    | Some _ as ans -> ans
    | None ->
      (* either the body could not be read -- [force_proof] then fails too --
         or the discharge cannot be left undone, and we pay for it *)
      match Global.force_proof access o with
      | c, _ -> Some (no_discharge c)
      | exception e when CErrors.noncritical e ->
        (* missing delayed body, e.g. in vok mode *)
        incr unreplayable_steps;
        None

(* The types of the constants without a body whose walk is in progress,
   innermost first, kept on the heap like [inductive_marks]: the walk would
   otherwise keep its type live across the walk of that type, which adds a slot
   to the frame of [walk_object]. [pop_type] moves the innermost to
   [last_type], where [edges_have_entries] reads it. The environment is not
   consulted again for it. *)
let type_stack = ref ([] : Constr.t list)
let last_type = ref (GlobRef.VarRef (Id.of_string "_"), Constr.mkProp)

let[@inline never] pop_type obj =
  match !type_stack with
  | t :: l -> last_type := (obj, t); type_stack := l
  | [] -> assert false

(* Whether each reference in [edges] of [obj] has an entry. When [obj] is the
   constant without a body whose type was popped last ([last_type], tagged
   with the object itself, compared physically), [edges] are the references of
   that type in [obj]'s view, since a walk that reaches this check met no empty
   match. The types of many such constants in the same view are one key of
   [WalkedTerm.Tbl] (equal for the walk), and the references of a type depend
   only on the view: entries are never replaced, so a type whose references all
   had an entry keeps them until the entries are cleared. Such a type is
   entered in the table of [memo] for that view ([verified_table_of]), keyed by
   the comparison of [WalkedTerm.Tbl], which does not depend on how many types
   there are, and the check is skipped for the constants of that view that
   share it. [verified_table_of] reads the view of [obj] from the declaration
   [lookup_constant] finds for it, and a constant with a body is never in
   [last_type]. The object is passed rather than the
   value, so that the walk's frame is as it would be without this function; the
   three functions are small and not inlined for the same reason (a single
   larger function adds a slot to the frame of [walk_object]). *)
let[@inline never] type_verified obj =
  let (o, typ) = !last_type in
  o == obj && WalkedTerm.Tbl.mem (verified_table_of obj) typ

let[@inline never] note_verified obj =
  let (o, typ) = !last_type in
  if o == obj then WalkedTerm.Tbl.replace (verified_table_of obj) typ ()

let[@inline never] edges_have_entries obj edges =
  type_verified obj
  || (GlobRef.Set_env.for_all has_entry edges && (note_verified obj; true))

(** The nodes already walked in the term being traversed.

    A proof term as stored in a .vo file is hash-consed, so the same subterm
    can be reachable along many paths, and walking it once per path costs
    the size of the term's TREE unfolding rather than of its DAG.

    Skipping a node already walked IN THIS TERM leaves the answer alone:
    [traverse] only ever adds to [data] and [ax2ty]; everything the node
    contains was added to [data] when it was first walked, and to the set of
    references the walk collects (the walk's [curr], which a recorded entry
    keeps as its edges) when it was first walked in the same term. What a
    second walk of a node would still add is [ax2ty] (a match on an empty type
    that the walk cannot record, which prints the context it is found in) and
    [unreplayable_steps] (what keeps the walk of an object from being
    recorded). Only a step that increments [unreplayable_steps] does either,
    so a node is skipped only if no such step has happened since it was
    marked: the cache stores [!unreplayable_steps] with a mark and a hit needs
    it to be unchanged. That is conservative (a step after the node was walked,
    elsewhere, makes it walked again, which is the walk that would have
    happened anyway) and needs nothing after the walk of a node, so that
    [traverse] makes every call in tail position, as it does without the
    cache, and a chain of objects holds no frame of it.

    A fixed-size, direct-mapped, LOSSY cache rather than a hash table: the key
    would have to be physical identity, and a hash of a term that is itself
    O(1) can only look at the term's top few layers -- of which a proof term
    has very many that agree, so they would all land in one bucket.  This
    cache has no buckets and cannot degenerate: one array read and one pointer
    comparison.  Being lossy costs nothing but time, since a miss only leads
    to the walk that would have happened anyway. *)

let cache_bits = 18
let cache_size = 1 lsl cache_bits
let cache_key = ref [||]
let cache_gen = ref [||]
let cache_steps = ref [||]
let gen_count = ref 0

(* The arrays are allocated once, at the first query, and kept: allocating
   them in every query makes 6 MB of major-heap garbage per query, which a
   file with many queries pays in peak memory. A number is never reused ([gen_count]
   only grows), so an entry of an earlier query never hits and nothing needs
   resetting. What a query must not leave behind is the terms in [cache_key],
   which would keep alive terms read from the library only for it: they are
   overwritten when it ends, also by an exception. *)
let cache_init () =
  if Int.equal (Array.length !cache_key) 0 then begin
    cache_key := Array.make cache_size Constr.mkProp;
    cache_gen := Array.make cache_size (-1);
    cache_steps := Array.make cache_size (-1)
  end

let cache_clear () = Array.fill !cache_key 0 (Array.length !cache_key) Constr.mkProp

let fresh_gen () = incr gen_count; !gen_count

let seen gen c =
  let i = Constr.hash_bounded c land (cache_size - 1) in
  let keys = !cache_key and gens = !cache_gen and steps = !cache_steps in
  let now = !unreplayable_steps in
  if Int.equal (Array.unsafe_get gens i) gen && Array.unsafe_get keys i == c
     && Int.equal (Array.unsafe_get steps i) now
  then true
  else begin
    Array.unsafe_set gens i gen;
    Array.unsafe_set keys i c;
    Array.unsafe_set steps i now;
    false
  end

(** The first phase of a shared query ([Shared] below) walks one object at a
    time: while [shallow] is set, a walk stops at every reference it meets,
    once it has added it to the walked object's set, as a walk does for an
    object already in [data]; and its end leaves in [shallow_result] what it
    would have recorded, with whether the walk took no unreplayable step,
    instead of recording it. The set a walk collects does not depend on which
    references it goes down into ([traverse_object] adds a reference to it
    before deciding), so it is the set the full walk collects. *)
let shallow = ref false

(** What a walk of one object found: the kind of object it is, the references
    it reached, and whether every step it took can be replayed. The value an
    entry gives [data] follows from the kind: the set itself for an object
    with a body, nothing for one without ([finish_body], [walk_axiom]). This
    is the shape the directory keeps too ({!AssumptionsShared.found}). *)
type walk_result =
  { wr_kind : AssumptionsShared.kind;
    wr_refs : GlobRef.Set_env.t;
    wr_replayable : bool }

(** The result of the walk in progress, [None] before it ends. *)
let shallow_result = ref (None : walk_result option)

(* The end of a walk of [obj]: its entry is recorded when no step the walk took
   is one that cannot be replayed, and every edge has an entry. Not inlined, so
   that the frames of the walks that call it are as they would be without it. *)
let[@inline never] record mark value edges obj =
  if !shallow then
    let wr_kind = match value with
      | None -> AssumptionsShared.No_body
      | Some _ -> AssumptionsShared.Body
    in
    shallow_result :=
      Some { wr_kind; wr_refs = edges; wr_replayable = Int.equal mark !unreplayable_steps }
  else if Int.equal mark !unreplayable_steps && user_name_unrecorded obj
     && edges_have_entries obj edges
  then add_entry value edges obj

(* The part of the walk of a match on an empty type of the axiom read under
   the name [kn] that does not recurse: a node that is never walked again,
   and counts as an unreplayable step. It is a function of its own, not
   inlined, to keep the frame of [traverse_node] as it would be without it.
   [ax2ty] is keyed by the axiom's name with no tag; the context keeps
   [current] as it is walked, tag included, so that [merge_views] can tell
   the contexts the views of one object record. *)
let[@inline never] empty_match cooking current ctx (curr, data, ax2ty) oty kn =
  let () = incr unreplayable_steps in
  let obj = GlobRef.ConstRef kn in
  let already_in = GlobRef.Map_env.mem obj data in
  let data = if not already_in then GlobRef.Map_env.add obj None data else data in
  (* The goal's type here comes straight off the (possibly uncooked) term:
     everywhere else, a node's shape doesn't matter, only the set of
     [GlobRef]s it mentions, but this one gets printed verbatim ("used in ...
     to prove"), so a section-discharged reference inside it (e.g. [k] where
     the discharge would print [k u]) has to be cooked -- cheaply, since
     [cooking] only walks this one type, never the proof body the
     uncooked walk was built to let us skip cooking. *)
  let (full_ctx, cooked_oty) = cooking.cook_oty ctx (Vars.subst1 Constr.mkProp oty) in
  let key = GlobRef.ConstRef (untag_con kn) in
  let ty = (current, full_ctx, cooked_oty) in
  let ax2ty =
    try let l = GlobRef.Map_env.find key ax2ty in GlobRef.Map_env.add key (ty::l) ax2ty
    with Not_found -> GlobRef.Map_env.add key [ty] ax2ty in
  (GlobRef.Set_env.add obj curr, data, ax2ty)

(* The matches on an axiom that a match on an empty type of the constant [kn],
   in a term walked in [cooking.view], is: one under each name the walk reads
   [kn] under ([read_as]) whose declaration has no body, or, where that
   declaration has one, under the implementation a declaration read in its
   place leaves out ([replaced_impl]) where that implementation has none (the
   environment's reading reads it), which [empty_match] records, with one
   context for one axiom. Also whether each name is such an axiom, so that
   the match is not walked as any other; where one is not, the walk of the
   match reads its body. *)
let[@inline never] empty_matches cooking current ctx accu oty kn =
  let n1, n2 = match cooking.view with
    | Public -> (kn, None)
    | Read reading -> with_public kn (read_as_con reading kn)
  in
  let axiom n = not (Declareops.constant_has_body (lookup_constant n)) in
  let record seen n is_axiom accu =
    let target =
      if is_axiom then Some n
      else match replaced_impl n (constant_source n) with
        | Some (GlobRef.ConstRef r) when axiom r -> Some r
        | Some _ | None -> None
    in
    match target with
    | Some t when not (List.exists (Constant.UserOrd.equal (untag_con t)) seen) ->
      (untag_con t :: seen, empty_match cooking current ctx accu oty t)
    | Some _ | None -> (seen, accu)
  in
  let a1 = axiom n1 in
  let seen, accu = record [] n1 a1 accu in
  match n2 with
  | None -> (accu, a1)
  | Some n2 ->
    let a2 = axiom n2 in
    let _, accu = record seen n2 a2 accu in
    (accu, a1 && a2)

(* The [Var], [Const], [Ind] and [Construct] arms below and the empty-match
   arm are mirrored by [fold_refs_of_type], which a replay of a constant
   without a body uses in place of this walk of its type (walked with no
   bound variable, so the first arm below does not apply to it): a change to
   what these arms collect must be made there too. *)
let rec traverse access gen bound cooking (current:GlobRef.t) ctx accu t =
  match Constr.kind t with
  | Constr.Rel _ | Constr.Sort _ | Constr.Int _ | Constr.Float _ | Constr.String _ ->
    (* nothing to save: no subterms and no dependencies *)
    accu
  | Constr.Meta _ | Constr.Evar _ -> assert false
  | _ ->
    if seen gen t then accu
    else (traverse_node [@ocaml.tailcall]) access gen bound cooking current ctx accu t

and traverse_node access gen bound cooking (current:GlobRef.t) ctx accu t =
  let open GlobRef in
  let open Constr in
  match Constr.kind t with
| Var id when Id.Set.mem id bound ->
  (* a section variable the discharge binds: not an assumption *)
  accu
| Var id ->
  let body () =
    Option.map no_discharge (id |> Global.lookup_named |> NamedDecl.get_value) in
  traverse_object access accu body (VarRef id)
| Const (kn, _) -> (traverse_in_view [@ocaml.tailcall]) access cooking.view accu (ConstRef kn)
| Ind (ind, _) -> (traverse_in_view [@ocaml.tailcall]) access cooking.view accu (IndRef ind)
| Construct (cst, _) ->
  (traverse_in_view [@ocaml.tailcall]) access cooking.view accu (ConstructRef cst)
| Meta _ | Evar _ -> assert false
| Case (_, _, _, (([|_|], oty),_), _, c, [||]) when Vars.noccurn 1 oty ->
    (* non dependent match on an inductive with no constructors *)
    (empty_match_or_walk [@ocaml.tailcall]) access gen bound cooking current ctx accu t oty c
| _ -> fold_with_full_binders cooking.view
          Context.Rel.add (traverse access gen bound cooking current) ctx accu t

(* The match [t] on an empty type of the term [c]: matches on an axiom, which
   [empty_matches] records, and a match walked as any other unless each name
   of [c] is an axiom. Not inlined, and entered by a tail call, so that
   [traverse_node] keeps the frame it has without views. *)
and[@inline never] empty_match_or_walk access gen bound cooking current ctx accu t oty c =
  let accu, recorded = match Constr.kind c with
    | Constr.Const (kn, _) when cooking.stays_const c ->
      (* the walked term is [c] after the discharge: a constant the discharge
         applies to the section variables is an application there, and the
         match on it is walked as any other *)
      empty_matches cooking current ctx accu oty kn
    | _ -> (accu, false)
  in
  if recorded then accu
  else
    (fold_with_full_binders [@ocaml.tailcall]) cooking.view
      Context.Rel.add (traverse access gen bound cooking current) ctx accu t

(* A reference of a term walked in [view]: under its own name in the public
   view, else under the name or names [read_as] gives it. Not inlined, so
   that [traverse_node] keeps the frame it has without views. Where there are
   two names, the walk of the first is not a tail call. *)
and[@inline never] traverse_in_view access view accu r =
  match view with
  | Public -> (traverse_ref [@ocaml.tailcall]) access accu r
  | Read reading ->
    match read_as reading r with
    | r, None -> (traverse_ref [@ocaml.tailcall]) access accu r
    | r1, Some r2 ->
      let accu = traverse_ref access accu r1 in
      (traverse_ref [@ocaml.tailcall]) access accu r2

and traverse_ref access accu = function
  | GlobRef.ConstRef kn as obj ->
    let body () = get_constant_body access kn in
    (traverse_object [@ocaml.tailcall]) access accu body obj
  | (GlobRef.IndRef (mind, _) | GlobRef.ConstructRef ((mind, _), _)) as obj ->
    (traverse_inductive [@ocaml.tailcall]) access accu mind obj
  | GlobRef.VarRef _ -> assert false (* [traverse_node] walks variables itself *)

(* [walk_object] and [walk_inductive] are entered by tail calls, which the
   compiler checks ([@ocaml.tailcall]): a walk holds one frame per object, as
   it would without reuse, and [walk_inductive] keeps its mark in
   [inductive_marks] rather than in that frame. An object is in [data], with
   no value, while it is walked, so that a walk that reaches it again under
   another view's names (an implementation that names the public declaration
   its walk started from) ends there, as the walk of a block does at its own
   name. *)
and traverse_object access (curr, data, ax2ty) body obj =
  let curr = GlobRef.Set_env.add obj curr in
  if !shallow || GlobRef.Map_env.mem obj data then (curr, data, ax2ty)
  else match replay obj data with
  | Some data -> (curr, data, ax2ty)
  | None ->
    (walk_object [@ocaml.tailcall]) access curr (GlobRef.Map_env.add obj None data) ax2ty body obj

and walk_object access curr data ax2ty body obj =
  let mark = !unreplayable_steps in
  match body () (* Beware: this can be very costly *) with
  | None -> (walk_axiom [@ocaml.tailcall]) access curr data ax2ty obj mark
  | Some body -> (walk_body [@ocaml.tailcall]) access curr data ax2ty body obj mark

and walk_axiom access curr data ax2ty obj mark =
  (* This is an axiom. Always traverse its type to find dependencies. It is
     in [data], with no value, from [traverse_object]. *)
  match obj with
  | GlobRef.ConstRef kn ->
    let typ = (lookup_constant kn).Declarations.const_type in
    type_stack := typ :: !type_stack;
    let type_refs, data, ax2ty =
      traverse_own access (fresh_gen ()) obj Context.Rel.empty
               (GlobRef.Set_env.empty, data, ax2ty) typ in
    pop_type obj;
    (axiom_replaced [@ocaml.tailcall]) access curr obj mark (type_refs, data, ax2ty)
  (* VarRef, IndRef and ConstructRef don't need recursive type traversal.
     For VarRef (section variables), the dependencies are already tracked.
     For IndRef and ConstructRef, dependencies are handled by traverse_inductive *)
  | GlobRef.VarRef _ | GlobRef.IndRef _ | GlobRef.ConstructRef _ ->
    let () = record mark None GlobRef.Set_env.empty obj in
    (curr, data, ax2ty)

(* The end of the walk of a constant without a body: the implementation a
   declaration read in its place leaves out ([replaced_impl]), also where
   that declaration's body cannot be read (vok mode), then the entry. That
   implementation is an edge the type does not give, so the entry is made
   only once the implementation has one (a replay pushes it, [replay_into]).
   Not inlined, so that [walk_axiom] holds across the walk of the type only
   what it holds without it. *)
and[@inline never] axiom_replaced access curr obj mark (type_refs, data, ax2ty) =
  let replaced = match obj with
    | GlobRef.ConstRef kn -> replaced_impl kn (constant_source kn)
    | GlobRef.VarRef _ | GlobRef.IndRef _ | GlobRef.ConstructRef _ -> None
  in
  match replaced with
  | None ->
    let () = record mark None type_refs obj in
    (curr, data, ax2ty)
  | Some r ->
    let edges, data, ax2ty = traverse_ref access (type_refs, data, ax2ty) r in
    let () = if !shallow || has_entry r then record mark None edges obj in
    (curr, data, ax2ty)

(* The walk of an object's body, with the section discharge left undone: the
   section variables it binds are not assumptions, the context it abstracts
   over is walked as binders, and a node that is printed verbatim is cooked
   when it is met. Entered by a tail call, like the walks of the other kinds of
   object, so a walk holds one frame per object. *)
and walk_body access curr data ax2ty body obj mark =
  let gen, bound, cooking, ctx, accu = body_prelude access body obj data ax2ty in
  let accu =
    traverse access gen bound cooking obj ctx accu body.Global.uncooked_body in
  (finish_body [@ocaml.tailcall]) access curr obj mark accu

(* What the walk of a body starts from: a fresh number for this term, so that a
   node is only ever skipped under the [bound] it was walked with; the
   variables the discharge binds; [cooking], which cooks the one node that
   is printed verbatim; and the accumulator after the context the discharge
   abstracts over, whose declarations are dependencies too (it becomes the
   binders of the cooked term). It is a function of its own, and not inlined,
   so that the frame [walk_body] holds across the walk of the term is only what
   it needs after it. *)
and[@inline never] body_prelude access body obj data ax2ty =
  let bound = body.Global.uncooked_bound in
  let gen = fresh_gen () in
  (* The walk of the body starts at [ctx = uncooked_context], the binders the
     discharge would have put around it, so that the contexts [empty_match]
     stores share their tail with the walk's own, as stock's do. A node cooked
     at [ctx] has [Context.Rel.length ctx - length uncooked_context] real
     binders above it; what the discharge newly generalizes sits past them, in
     [uncooked_context] (see [cook_at_ctx]). When there is no discharge to
     cook for, nothing is cooked. *)
  let context = body.Global.uncooked_context in
  let view = view_of_object obj in
  let cooking =
    let expand = body.Global.uncooked_expand in
    if expand == id_expand then cooking_with_view view
    else
      let m = Context.Rel.length context in
      let cook_oty =
        (* with no context to abstract over, the discharge generalizes no
           reference to a variable: it does not depend on the depth *)
        if Int.equal m 0 then (fun ctx t -> (ctx, expand t))
        else (fun ctx t -> (ctx, cook_at_ctx expand (Context.Rel.length ctx - m) t)) in
      { cook_oty; stays_const = (fun c -> Constr.isConst (expand c)); view } in
  let accu =
    traverse_discharged_context access gen bound view obj
      (GlobRef.Set_env.empty, data, ax2ty) context in
  (gen, bound, cooking, context, accu)

(* The end of the walk of a body: the type of a constant too (it may mention
   unrelated references that depend on axioms even if they convert to
   something else), then [body_replaced]. *)
and[@inline never] finish_body access curr obj mark accu =
  let accu = match obj with
    | GlobRef.ConstRef kn ->
      traverse_own access (fresh_gen ()) obj Context.Rel.empty accu
        (lookup_constant kn).Declarations.const_type
    | GlobRef.VarRef _ | GlobRef.IndRef _ | GlobRef.ConstructRef _ -> accu
  in
  (body_replaced [@ocaml.tailcall]) access curr obj mark accu

(* The end of the walk of an object with a body: the implementation a
   declaration read in its place leaves out ([replaced_impl]), as a
   dependency of the object, then the entry. Not inlined, and entered by a
   tail call, so that [finish_body] holds across the walk of the type only
   what it holds without it, and its frame is not live across the walk of
   the implementation. *)
and[@inline never] body_replaced access curr obj mark (contents, data, ax2ty) =
  let replaced = match obj with
    | GlobRef.ConstRef kn -> replaced_impl kn (constant_source kn)
    | GlobRef.VarRef _ | GlobRef.IndRef _ | GlobRef.ConstructRef _ -> None
  in
  let contents, data, ax2ty = match replaced with
    | Some r -> traverse_ref access (contents, data, ax2ty) r
    | None -> (contents, data, ax2ty)
  in
  let () = record mark (Some contents) contents obj in
  (curr, GlobRef.Map_env.add obj (Some contents) data, ax2ty)

(** Collects the references occurring in the declaration of mutual inductive
    definitions. All the constructors and names of a mutual inductive
    definition share exactly the same dependencies. Also, there is no explicit
    dependency between mutually defined inductives and constructors. *)
and traverse_inductive access (curr, data, ax2ty) mind obj =
  let firstind_ref = (GlobRef.IndRef (mind, 0)) in
  (* Invariant : I_0 \in data iff I_i \in data iff c_ij \in data
     where I_0, I_1, ... are in the same mutual definition and c_ij
     are all their constructors, except while the block is walked, when
     I_0 alone is in data, with no value (see [traverse_object]). *)
  let recursive = GlobRef.Set_env.mem firstind_ref curr in
  let curr = GlobRef.Set_env.add obj curr in
  if
    (* first phase of a shared query: *) !shallow ||
    (* recursive call: *) recursive ||
    (* already in, or being walked: *) GlobRef.Map_env.mem firstind_ref data
  then (curr, data, ax2ty)
  else match replay obj data with
  | Some data -> (curr, data, ax2ty)
  | None ->
    (walk_inductive [@ocaml.tailcall]) access curr
      (GlobRef.Map_env.add firstind_ref None data) ax2ty mind obj

and walk_inductive access curr data ax2ty mind obj =
  let firstind_ref = (GlobRef.IndRef (mind, 0)) in
  let () = inductive_marks := !unreplayable_steps :: !inductive_marks in
  (* Take into account potential recursivity of ind in itself *)
  let accu = (GlobRef.Set_env.add firstind_ref GlobRef.Set_env.empty, data, ax2ty) in
  let mib = lookup_mind mind in
  (* Collects references of parameters *)
  let param_ctx = mib.mind_params_ctxt in
  let nparam = List.length param_ctx in
  let accu =
    traverse_context_own access (fresh_gen ()) obj
      Context.Rel.empty accu param_ctx in
  (* For each inductive, collects references in their arity and in the type
     of constructors*)
  let (contents, data, ax2ty) = Array.fold_left (fun accu oib ->
      let arity_wo_param =
        List.rev (List.skipn nparam (List.rev oib.mind_arity_ctxt))
      in
      let accu =
        traverse_context_own
          access (fresh_gen ()) obj param_ctx accu arity_wo_param
      in
      Array.fold_left (fun accu cst_typ ->
         let param_ctx, cst_typ_wo_param = Term.decompose_prod_n_decls nparam cst_typ in
         traverse_own access (fresh_gen ()) obj param_ctx accu cst_typ_wo_param)
        accu oib.mind_user_lc)
    accu mib.mind_packets
  in
  (* Maps all these dependencies to inductives and constructors*)
  let contents = GlobRef.Set_env.remove firstind_ref contents in
  let data =
    Array.fold_left_i (fun n data oib ->
    let ind = (mind, n) in
    let data = GlobRef.Map_env.add (GlobRef.IndRef ind) (Some contents) data in
    Array.fold_left_i (fun k data _ ->
      GlobRef.Map_env.add (GlobRef.ConstructRef (ind, k+1)) (Some contents) data
    ) data oib.mind_consnames) data mib.mind_packets
  in
  let mark = match !inductive_marks with
    | mark :: marks -> inductive_marks := marks; mark
    | [] -> assert false
  in
  let () =
    if !shallow then
      shallow_result :=
        Some { wr_kind = AssumptionsShared.Block; wr_refs = contents;
               wr_replayable = Int.equal mark !unreplayable_steps }
    else if Int.equal mark !unreplayable_steps then record_block mind mib contents
  in
  (curr, data, ax2ty)

(** The walks of the type of an object, and of its arity and constructors,
    read in the object's own view. The view is computed here and the walk is
    entered by a tail call, so that the callers (the walks of an object) hold
    no slot for it. *)
and[@inline never] traverse_own access gen obj ctx accu t =
  (traverse [@ocaml.tailcall]) access gen Id.Set.empty (cooking_of obj) obj ctx accu t

and[@inline never] traverse_context_own access gen obj ctx accu ctxt =
  (traverse_context [@ocaml.tailcall]) access gen Id.Set.empty (cooking_of obj) obj ctx accu ctxt

(** The context a discharge abstracts over, walked as the binders of the
    discharged term, in the order [fold_with_full_binders] walks them (a [let]'s
    body, then its type), its references read in [view]. Its declarations are
    already cooked, so nothing in them is cooked again. *)
and traverse_discharged_context access gen bound view current accu ctxt =
  let cooking = cooking_with_view view in
  snd (Context.Rel.fold_outside (fun decl (ctx, accu) ->
    let traverse = traverse access gen bound cooking current ctx in
    let accu = match decl with
     | Context.Rel.Declaration.LocalDef (_,c,t) -> traverse (traverse accu c) t
     | Context.Rel.Declaration.LocalAssum (_,t) -> traverse accu t in
    (Context.Rel.add decl ctx, accu)) ctxt ~init:(Context.Rel.empty, accu))

(** Collects references in a rel_context. *)
and traverse_context access gen bound cooking current ctx accu ctxt =
  snd (Context.Rel.fold_outside (fun decl (ctx, accu) ->
    match decl with
     | Context.Rel.Declaration.LocalDef (_,c,t) ->
          let accu = traverse access gen bound cooking current ctx
              (traverse access gen bound cooking current ctx accu t) c in
          let ctx = Context.Rel.add decl ctx in
          ctx, accu
     | Context.Rel.Declaration.LocalAssum (_,t) ->
          let accu = traverse access gen bound cooking current ctx accu t in
          let ctx = Context.Rel.add decl ctx in
           ctx, accu) ctxt ~init:(ctx, accu))

(** {6 Entries shared by several processes}

    When [ROCQ_ASSUMPTIONS_SHARED_DIR] names a directory, the queries of this
    process share entries with every other process that names the same
    directory, such as the files of one build that print the assumptions of
    statements proved from one library. A query then has two phases.

    The first ([phase1]) collects the entry of every object the query can
    reach, and prints nothing. It takes objects one at a time from a stack
    that starts with the query's roots, gets the entry of each, and pushes
    the references the entry holds. An entry comes from this process's
    entries, from the directory, or from a walk of that object alone
    ([shallow_walk]), after which the process writes it to the directory.
    Before such a walk the process claims the object in the directory, and
    holds a lock on the claim while it walks; a process that finds an object
    claimed puts it aside until the claimant has written its entry, and goes
    on with the rest of its stack. The system releases the lock of a
    claimant that ends, so a process takes over at once the claim of one
    that died. So the processes that need an object walk it once between
    them, and processes that need the same closure at the same time divide
    its walks.

    The second phase is the query as without sharing, once the entries of
    the first phase are among this process's entries ([install]). Its output
    is the output without reuse, by the invariant above, if each entry
    [install] adds is the entry the invariant defines, and if every edge of
    every entry has an entry. Both hold:
    - An entry the first phase computes is what the walk of the object
      records ([shallow]: the set a walk collects does not depend on which
      references it goes down into), except that it does not wait until its
      edges have entries. [install] adds an entry only when the entries reach
      no object without one, and the walk of an object that a walk nested in
      it makes unrecordable reaches that object, which has no entry: what
      [install] adds is what recording each object once its edges have
      entries would have recorded.
    - An entry read from the directory was written by a process that walked
      an object with the same user and canonical names, of libraries to which
      both processes give the same [Library.content_digests] (see [key]): the
      same declarations and opaque proofs for those libraries and every
      library they depend on. That is all the walk of an object of a library
      reads: its body and type, its opaque proof and that proof's section
      discharge, the inductives it matches on, and the module structures
      [lookup_constant] searches. Only objects of loaded libraries are
      shared; those of the library being compiled, and section variables,
      are walked by each process.
    - The key carries over the rule that clears the entries above when an
      opaque table changes: a Require that replaces the opaque table of a
      loaded library changes that library's [Library.content_digests], which
      covers the segment the table now comes from, so no entry walked from
      the old table matches.

    The first phase can walk objects the second does not reach: [traverse]
    does not go down into the axiom of a match on an empty type
    ([empty_match]), while the first phase pushes the references of the
    objects it walks. So the walk of an object that met such a match is not
    replayable, and the phase follows the references of no such object
    ([phase1]); and the phase gives up on an object whose walk raises
    anything but an interruption ([shallow_walk]), which the second phase
    walks again, raising what it would have raised without sharing. Any
    failure to use the directory turns sharing off for the rest of the
    process, which only costs reuse.

    The directory itself -- its files, their claims and the key of an object
    -- is {!AssumptionsShared}; it must hold only what the processes of one
    build over one set of library files wrote: the key rests on the digests
    the files record, and entries are read back with [Marshal]. The digest
    each entry file carries is checked before that, so a damaged file counts
    as absent; it does not protect against a file crafted to match it, so
    nothing the build does not trust may write to the directory. *)
module Shared = AssumptionsShared

(** The object that stands for its inductive block in the first phase. *)
let node_of = function
  | GlobRef.IndRef (mind, _) | GlobRef.ConstructRef ((mind, _), _) -> GlobRef.IndRef (mind, 0)
  | GlobRef.ConstRef _ | GlobRef.VarRef _ as obj -> obj

(* [CErrors.is_async] without [Out_of_memory] and [Stack_overflow]: a walk of
   one object can run out of either where the query would not, since the
   phase walks objects the query may never reach, and then the query must
   walk the object itself rather than fail. *)
let interruption e =
  CErrors.is_async e && not (match e with Out_of_memory | Stack_overflow -> true | _ -> false)

(** The walk of [obj] alone (of its block, for an inductive or constructor),
    with [shallow] set. [None] when the walk raised anything but an
    interruption: see why in the comment of [Shared]. *)
let shallow_walk access obj =
  let types = !type_stack and marks = !inductive_marks in
  let walk () =
    let curr = GlobRef.Set_env.empty and data = GlobRef.Map_env.empty in
    match obj with
    | GlobRef.ConstRef kn ->
      ignore (walk_object access curr data data (fun () -> get_constant_body access kn) obj)
    | GlobRef.VarRef id ->
      let body () = Option.map no_discharge (id |> Global.lookup_named |> NamedDecl.get_value) in
      ignore (walk_object access curr data data body obj)
    | GlobRef.IndRef (mind, _) | GlobRef.ConstructRef ((mind, _), _) ->
      ignore (walk_inductive access curr data data mind obj)
  in
  let reset () =
    shallow := false;
    let r = !shallow_result in
    shallow_result := None;
    r
  in
  shallow := true;
  shallow_result := None;
  match walk () with
  | () -> reset ()
  | exception e ->
    let e = Exninfo.capture e in
    ignore (reset () : walk_result option);
    type_stack := types;
    inductive_marks := marks;
    if interruption (fst e) then Exninfo.iraise e else None

(** What is written to the directory for a result. *)
let to_shared = function
  | Some r ->
    { Shared.f_kind = r.wr_kind; f_replayable = r.wr_replayable;
      f_refs = GlobRef.Set_env.elements r.wr_refs }
  | None -> { Shared.f_kind = Shared.Failed; f_replayable = false; f_refs = [] }

(* The elements of a set, added back in their order, give the same set: a set
   holds one reference per user name. The kind must be the kind of [node],
   whose key the entry was found under: an entry of another kind would give a
   block's member an entry of its own and break the invariant that a block's
   members are entered together. A file of the wrong kind under a key needs a
   write to the directory, which the build does not allow, so this only costs
   a walk. *)
let of_shared access node (f : Shared.found) =
  let kept () =
    Some { wr_kind = f.Shared.f_kind; wr_replayable = f.Shared.f_replayable;
           wr_refs = List.fold_left (fun s r -> GlobRef.Set_env.add r s)
               GlobRef.Set_env.empty f.Shared.f_refs }
  in
  match f.Shared.f_kind, node with
  | (Shared.No_body | Shared.Body), (GlobRef.ConstRef _ | GlobRef.VarRef _) -> kept ()
  | Shared.Block, (GlobRef.IndRef _ | GlobRef.ConstructRef _) -> kept ()
  | (Shared.Failed | Shared.No_body | Shared.Body | Shared.Block), _ -> shallow_walk access node

(** How long the first phase waits for the entries of objects other processes
    claimed before it walks them itself. A claimant that ends frees its lock,
    so this bounds only the wait for one that lives and does not publish: a
    walk much longer than this one's, a stopped process, or a filesystem whose
    locks do not work. Two processes then walk the object, which the design
    allows anyway (see [Shared.take_over]). *)
let wait_limit = 30.

type phase1_stats = {
  mutable walked : int;
  mutable read : int;  (** entries read from the directory *)
  mutable known : int;  (** entries this process had already *)
  mutable put_aside : int;
  mutable taken_over : int;
  mutable waited : float;
}

(** The first phase of a shared query: the result of each object the query
    can reach that has no entry yet, by the object that stands for it
    ([node_of]). *)
let phase1 access grs stats =
  let digests = Library.content_digests () in
  let results = ref Shared.EMap.empty in
  (* the objects another process claimed, with their keys *)
  let waiting = ref Shared.EMap.empty in
  let stack = ref grs in
  (* The references of an object whose walk cannot be replayed are not
     followed. [install] refuses such an object, and so refuses every object
     that reaches it, so an entry reached only through it serves nothing.
     This also keeps the phase from walking what the query never walks: the
     walk of a match on an empty type marks its axiom without walking its
     type, and makes the object unreplayable, so the axiom's own closure is
     reached here only where the query reaches it another way, where it is
     pushed from that object. *)
  let finish node r =
    results := Shared.EMap.add node r !results;
    let push s = stack := GlobRef.Set_env.fold (fun r l -> r :: l) s !stack in
    match r with
    | Some { wr_refs; wr_replayable = true; _ } -> push wr_refs
    | Some _ | None -> ()
  in
  let walk node =
    stats.walked <- stats.walked + 1;
    shallow_walk access node
  in
  let find key = match Shared.find key with
    | None -> None
    | Some (source, f) ->
      (match source with
       | Shared.From_directory -> stats.read <- stats.read + 1
       | Shared.From_index -> stats.known <- stats.known + 1);
      Some f
  in
  let walk_and_publish claim node key =
    let r = match walk node with
      | r -> r
      | exception e ->
        let e = Exninfo.capture e in
        Shared.abandon claim;
        Exninfo.iraise e
    in
    Shared.publish claim key (to_shared r);
    r
  in
  let process obj =
    let node = node_of obj in
    if Shared.EMap.mem node !results || Shared.EMap.mem node !waiting || has_entry node then ()
    else match Shared.key digests node with
      | None -> finish node (walk node)
      | Some key ->
        match find key with
        | Some f -> finish node (of_shared access node f)
        | None ->
          match Shared.claim key with
          | Shared.Mine _ | Shared.Off as claim -> finish node (walk_and_publish claim node key)
          | Shared.Taken ->
            stats.put_aside <- stats.put_aside + 1;
            waiting := Shared.EMap.add node key !waiting
  in
  (* A claimed object is taken from [waiting] when its entry arrives, or when
     its claimant ends without writing it (the system frees the lock), or
     after [wait_limit] without either, where it is walked here. *)
  let resume node key claim =
    waiting := Shared.EMap.remove node !waiting;
    match if claim == Shared.Taken then None else find key with
    | Some f -> Shared.abandon claim; finish node (of_shared access node f)
    | None -> finish node (walk_and_publish claim node key)
  in
  let rec loop () =
    match !stack with
    | obj :: rest -> stack := rest; process obj; loop ()
    | [] when Shared.EMap.is_empty !waiting -> ()
    | [] ->
      let now = Unix.gettimeofday () in
      let progress = ref false in
      Shared.EMap.iter (fun node key ->
          match find key with
          | Some f ->
            progress := true;
            waiting := Shared.EMap.remove node !waiting;
            finish node (of_shared access node f)
          | None ->
            match Shared.take_over key with
            | Shared.Taken -> ()
            | claim ->
              stats.taken_over <- stats.taken_over + 1;
              progress := true;
              resume node key claim)
        !waiting;
      if not !progress then begin
        Unix.sleepf 0.0005;
        stats.waited <- stats.waited +. (Unix.gettimeofday () -. now);
        if stats.waited > wait_limit then
          (* the claimants live and do not publish: walk the rest here *)
          Shared.EMap.iter (fun node key -> resume node key Shared.Taken) !waiting
      end;
      loop ()
  in
  loop ();
  !results

(** Adds the entries of the first phase whose edges, transitively, all have
    entries, in one assignment. An object is added only when no entry has its
    user name, and a block only when none has the user name of a member, as
    [record] and [record_block] require; among results with one user name,
    the first in [Shared.Exact] order is the one considered. *)
let install results =
  let module M = Shared.EMap in
  let taken = ref GlobRef.Map_env.empty in
  let free obj = user_name_unrecorded obj && not (GlobRef.Map_env.mem obj !taken) in
  let take obj = taken := GlobRef.Map_env.add obj () !taken in
  (* the results considered, with the members of each block *)
  let chosen = ref M.empty in
  M.iter (fun node r -> match r, node with
      | Some { wr_kind = (Shared.No_body | Shared.Body); wr_replayable = true; _ }, _ ->
        if free node then begin take node; chosen := M.add node None !chosen end
      | Some { wr_kind = Shared.Block; wr_replayable = true; _ }, GlobRef.IndRef (mind, _) ->
        let members = block_members mind (lookup_mind mind) in
        if GlobRef.Set_env.for_all free members then begin
          GlobRef.Set_env.iter take members;
          chosen := M.add node (Some members) !chosen
        end
      | _ -> ())
    results;
  let edges_of node = match M.find node results with
    | Some { wr_refs; _ } -> GlobRef.Set_env.elements wr_refs
    | None -> []
  in
  (* [true] once a node is known complete, [false] once known incomplete or
     while its edges are being checked. The members of one block are one
     node, whose edges to itself are skipped; any other node met again while
     its edges are being checked (a cycle through the views of one name, see
     [traverse_object]) counts as incomplete, which costs reuse only. *)
  let complete = ref M.empty in
  let check root =
    if not (M.mem root !complete) then begin
      let frame node = (node, ref (edges_of node), ref (M.mem node !chosen)) in
      complete := M.add root false !complete;
      let frames = ref [frame root] in
      while not (List.is_empty !frames) do
        match !frames with
        | [] -> ()
        | (node, todo, ok) :: parents ->
          match !todo with
          | [] ->
            complete := M.add node !ok !complete;
            frames := parents;
            begin match parents with
              | (_, _, parent_ok) :: _ -> if not !ok then parent_ok := false
              | [] -> ()
            end
          | edge :: rest ->
            todo := rest;
            if !ok && not (has_entry edge) then begin
              let n = node_of edge in
              if Shared.Exact.compare n node = 0 then ()
              else match M.find_opt n !complete with
                | Some true -> ()
                | Some false -> ok := false
                | None ->
                  if M.mem n results then begin
                    complete := M.add n false !complete;
                    frames := frame n :: !frames
                  end
                  else ok := false
            end
      done
    end
  in
  M.iter (fun node _ -> check node) !chosen;
  let m = !memo in
  let entries, weight = M.fold (fun node members (entries, weight) ->
      if not (M.find node !complete) then (entries, weight)
      else match M.find node results, members with
        | Some { wr_kind; wr_refs; _ }, None ->
          let value = match wr_kind with Shared.Body -> Some wr_refs | _ -> None in
          let e = make_entry value wr_refs node in
          (GlobRef.Map_env.add node e entries, weight + entry_weight e)
        | Some { wr_refs = contents; _ }, Some members ->
          let entries, w = block_entries members contents entries in
          (entries, weight + w)
        | _ -> (entries, weight))
      !chosen (m.entries, 0)
  in
  query_weight := !query_weight + weight;
  memo := { m with entries; weight = m.weight + weight };
  M.fold (fun _ ok n -> if ok then n + 1 else n) !complete 0

let share access grs =
  let stats = { walked = 0; read = 0; known = 0; put_aside = 0; taken_over = 0; waited = 0. } in
  Shared.start ();
  let results = phase1 access grs stats in
  let added = install results in
  if Shared.debug then
    Printf.eprintf "[assumptions-shared] objects %d: walked %d, read %d, known %d, \
                    put-aside %d, taken-over %d, waited %.3f s, added %d%s\n%!"
      (Shared.EMap.cardinal results) stats.walked stats.read stats.known
      stats.put_aside stats.taken_over stats.waited added
      (if !Shared.usable then "" else ", sharing off")

let traverse_raw access grs =
  let () = modcache := ModPath.Map.empty in
  let () = inductive_marks := [] in
  let () = type_stack := [] in
  let () = shallow := false in
  let () = sync_memo access in
  let () = cache_init () in
  let env = Global.env () in
  match
    if !Shared.usable then share access grs;
    List.fold_left (fun accu gr ->
      let t, _ = UnivGen.fresh_global_instance env gr in
      traverse access (fresh_gen ()) Id.Set.empty no_cooking gr Context.Rel.empty accu t
    ) (GlobRef.Set_env.empty, GlobRef.Map_env.empty, GlobRef.Map_env.empty) grs
  with
  | ans -> cache_clear (); ans
  | exception e ->
    let e = Exninfo.capture e in
    cache_clear ();
    Exninfo.iraise e

let untag_set s =
  GlobRef.Set_env.fold (fun r acc -> GlobRef.Set_env.add (untag_ref r) acc) s GlobRef.Set_env.empty

(* The contexts [ax2ty] records for one axiom, each [current] name without its
   tag, less each context that equals one the walk of another view of the same
   object recorded: both views of an object walk the same matches on an empty
   type. Two views of one object are two names that differ, and are equal as
   user names ([data]'s keys) without their tags. Two equal contexts of one
   view, or of two objects, are both kept, as without views. *)
let merge_views l =
  if List.for_all (fun (current, _, _) -> untag_ref current == current) l then l
  else
    let other_view (c1, ctx1, t1) (c2, ctx2, t2) =
      not (GlobRef.UserOrd.equal c1 c2)
      && GlobRef.UserOrd.equal (untag_ref c1) (untag_ref c2)
      && Constr.equal t1 t2
      && Context.Rel.equal Sorts.relevance_equal Constr.equal ctx1 ctx2
    in
    let kept = List.fold_left (fun kept e ->
        if List.exists (other_view e) kept then kept else e :: kept) [] l in
    List.rev_map (fun (current, ctx, t) -> (untag_ref current, ctx, t)) kept

(* The result of [traverse_raw] without tags: the views of one name are one
   object, with the references of each, and with no body where one view has
   none, so that each assumption of a view is reported. *)
let untag_traverse_result (curr, data, ax2ty) =
  let curr = untag_set curr in
  let data =
    GlobRef.Map_env.fold (fun obj contents acc ->
        let obj = untag_ref obj in
        let contents = Option.map untag_set contents in
        let merged = match GlobRef.Map_env.find_opt obj acc, contents with
          | None, v -> v
          | Some None, _ | Some (Some _), None -> None
          | Some (Some s1), Some s2 -> Some (GlobRef.Set_env.union s1 s2)
        in
        GlobRef.Map_env.add obj merged acc)
      data GlobRef.Map_env.empty
  in
  (curr, data, GlobRef.Map_env.map merge_views ax2ty)

let traverse access grs =
  untag_traverse_result (traverse_raw access grs)

(** Hopefully bullet-proof function to recover the type of a constant. It just
    ignores all the universe stuff. There are many issues that can arise when
    considering terms out of any valid environment, so use with caution. *)
let type_of_constant cb = cb.Declarations.const_type

let uses_uip mib =
  Array.exists (fun mip ->
      Option.is_empty mip.mind_squashed
      && mip.mind_relevance == Sorts.Irrelevant
      && Array.length mip.mind_nf_lc = 1
      && List.length (fst mip.mind_nf_lc.(0)) = List.length mib.mind_params_ctxt)
    mib.mind_packets

let assumptions ?(add_opaque=false) ?(add_transparent=false) access st grs =
  let open Printer in
  (* Only keep the transitive dependencies *)
  let (_, graph, ax2ty) = traverse_raw access grs in
  let ax2ty = GlobRef.Map_env.map merge_views ax2ty in
  let open GlobRef in
  let has_impredicative_set = ref false in
  let has_rewrite_rules = ref false in
  let has_type_in_type = ref false in
  let has_unchecked_eliminations = ref false in
  let collect_theory_flags (tf : Declarations.typing_flags) =
    if tf.impredicative_set then has_impredicative_set := true;
    if not tf.check_universes then has_type_in_type := true;
    if not tf.check_eliminations then has_unchecked_eliminations := true
  in
  let fold obj contents accu = match obj with
  | VarRef id ->
    let decl = Global.lookup_named id in
    if Context.Named.Declaration.is_local_assum decl then
      let t = Context.Named.Declaration.get_type decl in
      ContextObjectMap.add (Variable id) t accu
    else accu
  | ConstRef kn ->
      let cb = lookup_constant kn in
      let kn = untag_con kn in
      let obj = ConstRef kn in
      collect_theory_flags cb.const_typing_flags;
      begin match cb.const_body with
        | Symbol _ -> has_rewrite_rules := true
        | _ -> ()
      end;
      let accu =
        if cb.const_typing_flags.check_guarded then accu
        else
          let l = try GlobRef.Map_env.find obj ax2ty with Not_found -> [] in
          ContextObjectMap.add (Axiom (Guarded obj, l)) Constr.mkProp accu
      in
      let accu =
        if cb.const_typing_flags.check_universes then accu
        else
          let l = try GlobRef.Map_env.find obj ax2ty with Not_found -> [] in
          ContextObjectMap.add (Axiom (TypeInType obj, l)) Constr.mkProp accu
      in
      let accu =
        if cb.const_typing_flags.check_eliminations then accu
        else
          let l = try GlobRef.Map_env.find obj ax2ty with Not_found -> [] in
          ContextObjectMap.add (Axiom (UncheckedEliminations obj, l)) Constr.mkProp accu
      in
    if not (Option.has_some contents) then
      let t = type_of_constant cb in
      let l = try GlobRef.Map_env.find obj ax2ty with Not_found -> [] in
      ContextObjectMap.add (Axiom (Constant kn,l)) t accu
    else if add_opaque && (Declareops.is_opaque cb || not (Structures.PrimitiveProjections.is_transparent_constant st kn)) then
      let t = type_of_constant cb in
      ContextObjectMap.add (Opaque kn) t accu
    else if add_transparent then
      let t = type_of_constant cb in
      ContextObjectMap.add (Transparent kn) t accu
    else
      accu
  | IndRef (m,_) | ConstructRef ((m,_),_) ->
      let mind = lookup_mind m in
      let m = untag_mind m in
      let obj = untag_ref obj in
      collect_theory_flags mind.mind_typing_flags;
      let accu =
        if mind.mind_typing_flags.check_positive then accu
        else
          let l = try GlobRef.Map_env.find obj ax2ty with Not_found -> [] in
          ContextObjectMap.add (Axiom (Positive m, l)) Constr.mkProp accu
      in
      let accu =
        if mind.mind_typing_flags.check_guarded then accu
        else
          let l = try GlobRef.Map_env.find obj ax2ty with Not_found -> [] in
          ContextObjectMap.add (Axiom (Guarded obj, l)) Constr.mkProp accu
      in
      let accu =
        if mind.mind_typing_flags.check_universes then accu
        else
          let l = try GlobRef.Map_env.find obj ax2ty with Not_found -> [] in
          ContextObjectMap.add (Axiom (TypeInType obj, l)) Constr.mkProp accu
      in
      let accu =
        if mind.mind_typing_flags.check_eliminations then accu
        else
          let l = try GlobRef.Map_env.find obj ax2ty with Not_found -> [] in
          ContextObjectMap.add (Axiom (UncheckedEliminations obj, l)) Constr.mkProp accu
      in
      let accu =
        if not (uses_uip mind) then accu
        else
          let l = try GlobRef.Map_env.find obj ax2ty with Not_found -> [] in
          ContextObjectMap.add (Axiom (UIP m, l)) Constr.mkProp accu
      in
      let accu =
        if not (Array.exists (fun mip -> mip.mind_relies_on_indices_not_mattering) mind.mind_packets) then accu
        else
          let l = try GlobRef.Map_env.find obj ax2ty with Not_found -> [] in
          ContextObjectMap.add (Axiom (IndicesNotMattering m, l)) Constr.mkProp accu
      in
      accu
  in
  let map = GlobRef.Map_env.fold fold graph ContextObjectMap.empty in
  let theory = {
    has_impredicative_set = !has_impredicative_set;
    has_rewrite_rules = !has_rewrite_rules;
    has_type_in_type = !has_type_in_type;
    has_unchecked_eliminations = !has_unchecked_eliminations;
  } in
  (theory, map)
