(************************************************************************)
(*         *      The Rocq Prover / The Rocq Development Team           *)
(*  v      *         Copyright INRIA, CNRS and contributors             *)
(* <O___,, * (see version control and CREDITS file for authors & dates) *)
(*   \VV/  **************************************************************)
(*    //   *    This file is distributed under the terms of the         *)
(*         *     GNU Lesser General Public License Version 2.1          *)
(*         *     (see LICENSE file for the text of the license)         *)
(************************************************************************)

(** The path at which a field's declaration is declared, the key by which
    [Check_closure.named_once] names a declaration once (field_owner.mli
    states it). *)

open Util
open Names
open Declarations
open Mod_declarations

(* How the own type of the module [mb] at [p] bears on the field [lab] of
   the module [tail] below [p] (an inductive block where [block] holds),
   [t] being the module [p] links to ([Module_reading.link_of]), if it
   links to one. Each module on the way down [tail] is read with its own
   resolver, as the kernel registers its fields by it.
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
     than [t]'s module there, where the link test lets the reading follow
     it ([leads]), and whose own type declares the field, gives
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

(* Each signature's fields by kind and label ([Field_index]), kept for the
   module path at which [owner] reads that signature, with the structure
   body it was built from: an entry serves only the body it was built from,
   compared by identity, and a body read at that path that is none of those
   kept builds the index and is kept beside them. [resolve_path] can meet
   one path in several bodies, in turn for each constant: keeping one alone
   built 12002 indexes of 8 million fields in all for the wide table's 2000
   constants of one module, about six for each constant. The index is a pure
   function of the body, so it depends on no taint. Keying the table on the
   environment by identity bounds its lifetime to one environment, as
   [Mod_impl.kept_for] bounds its maps. The key is the path, not the body:
   a library can hold many physically distinct bodies that are equal as
   values (each [Qi : S := Q(i-1)] sealed by one signature [S]), which a
   hash of the body puts in one bucket. Modules and objects are indexed
   apart, as the kernel registers them (kernel/safe_typing.ml's
   [add_field]), so a module step finds only a module field and an object
   step only an object field (rows F645 and F646 of
   misc/statement_report_functor.sh). Without the index, a signature with
   n fields cost n at each step of [resolve_path], so a statement report
   read a library that exports n fields in time quadratic in n. A path
   keeps at most [kept_bodies] bodies, the latest first: a reading whose
   answers are not kept (a tainted one) can build a new body at one path
   each time it asks, and the table would otherwise grow with each. *)
module Paths = Hashtbl.Make (ModPath)

let kept_bodies = 8

let labels_memo :
  (Environ.env * (structure_body * Field_index.field_index) list Paths.t) option ref = ref None

let labels env path struc =
  let table = match !labels_memo with
    | Some (env', table) when env' == env -> table
    | Some _ | None ->
      let table = Paths.create 17 in
      labels_memo := Some (env, table);
      table
  in
  let kept = Option.default [] (Paths.find_opt table path) in
  match List.assq_opt struc kept with
  | Some index -> index
  | None ->
    let index = Field_index.index_fields struc in
    Paths.replace table path
      ((struc, index) :: List.filteri (fun i _ -> i < kept_bodies - 1) kept);
    index

let owner env mb p t tail lab ~block ~leads =
  let open_step = match t with
    | Some t -> Follow (p, Module_reading.extend_path t tail)
    | None -> Descend
  in
  (* the module, constant or inductive block [l] of the structure [struc]
     of the type read at [path] *)
  let find_module path l struc = Field_index.find_module (labels env path struc) l in
  let find_constant path l struc = Field_index.find_constant (labels env path struc) l in
  let find_mind path l struc = Field_index.find_mind (labels env path struc) l in
  (* whether the type [sign], read at [path], declares the field [lab] of
     the module [rest] below it *)
  let rec declares path sign rest = match sign, rest with
    | MoreFunctor _, _ -> false
    | NoFunctor struc, [] ->
      if block then Option.has_some (find_mind path lab struc)
      else Option.has_some (find_constant path lab struc)
    | NoFunctor struc, l :: rest ->
      (match find_module path l struc with
       | Some sub -> declares (MPdot (path, l)) (mod_type sub) rest
       | None -> false)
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
      if not block then
        (match find_constant cur lab struc with
         | Some cb ->
           (match cb.const_body with
            | Undef _ -> open_step
            | Def c ->
              (match Constr.kind c with
               | Constr.Const (k, _)
                 when strengthened (Constant.user k)
                   && KerName.equal (Mod_subst.kn_of_delta delta kn) (Constant.canonical k) ->
                 open_step
               | _ -> Own)
            | OpaqueDef _ | Primitive _ | Symbol _ -> Own)
         | None -> open_step)
      else
        (match find_mind cur lab struc with
         | Some _ -> if strengthened (Mod_subst.kn_of_delta delta kn) then open_step else Own
         | None -> open_step)
    | NoFunctor struc, l :: rest ->
      match find_module cur l struc with
      | Some sub ->
        let cur = MPdot (cur, l) and tcur = Option.map (fun m -> MPdot (m, l)) tcur in
        (match mod_type sub with
         | MoreFunctor _ -> open_step
         | NoFunctor _ as sign ->
           let delta = mod_delta sub in
           if not (Mod_subst.mp_is_alias delta cur && leads cur sub) then
             down cur tcur delta sign rest
           else
             let u = Mod_subst.mp_of_delta delta cur in
             if Option.cata (ModPath.equal u) false tcur || not (declares cur sign rest) then
               open_step
             else Follow (cur, Module_reading.extend_path u rest))
      | None -> open_step
  in
  match Mod_impl.read_entry mb with
  | Mod_impl.Plain _ -> Descend
  | Mod_impl.Expr _ | Mod_impl.Ascribed _ | Mod_impl.Declared_module ->
    if Mod_subst.mp_is_alias (mod_delta mb) p then open_step
    else down p t (mod_delta mb) (mod_type mb) tail

(* field_owner.mli states what this gives. [path] is the path the reading
   has reached, and [walk] reads it from its root down, with the [owner] of
   each module. [seen] holds the modules whose links the reading
   followed. Each link is read with the statement's flag, whether its base
   closure reads a functor application ([reads_application] of the state),
   as the other gates that depend on the flag read it. *)
let resolve_path st ~block mp lab =
  let route = st.Closure_types.reads_application in
  let rec resolve seen path =
    let rec walk p = function
      | [] -> path
      | l :: tail ->
        let p = MPdot (p, l) in
        match Module_reading.lookup_module_in_impl st p with
        | exception Not_found -> walk p tail
        | mb, origin ->
          let t = match Module_reading.link_of st ~route p ~origin mb with
            | Module_reading.Source t -> Some t
            | Module_reading.Application | Module_reading.No_link -> None
          in
          let leads q sub = Mod_impl.leads ~route origin q sub in
          match owner st.Closure_types.env mb p t tail lab ~block ~leads with
          | Own -> path
          | Descend -> walk p tail
          | Follow (q, target) ->
            if ModPath.Set.mem q seen then mp else resolve (ModPath.Set.add q seen) target
    in
    let root, labs = Module_reading.split_path path in
    walk root labs
  in
  resolve ModPath.Set.empty mp
