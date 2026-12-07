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
    | Some t -> Follow (p, Module_reading.extend_path t tail)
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
             else Follow (cur, Module_reading.extend_path u rest))
      | Some (SFBconst _ | SFBmind _ | SFBrules _ | SFBmodtype _) | None -> open_step
  in
  match mod_expr mb with
  | FullStruct -> Descend
  | Algebraic _ | Struct _ | Abstract ->
    if Mod_subst.mp_is_alias (mod_delta mb) p then open_step
    else down p t (mod_delta mb) (mod_type mb) tail

(* field_owner.mli states what this gives. [path] is the path the reading
   has reached, and [walk] reads it from its root down, with the [owner] of
   each module. [seen] holds the modules whose links the reading
   followed. *)
let resolve_path st ~block mp lab =
  let rec resolve seen path =
    let rec walk p = function
      | [] -> path
      | l :: tail ->
        let p = MPdot (p, l) in
        match Module_reading.lookup_module_in_impl st p with
        | exception Not_found -> walk p tail
        | mb ->
          let t = match Module_reading.link_of st p mb with
            | Module_reading.Source t -> Some t
            | Module_reading.Application | Module_reading.No_link -> None
          in
          match owner mb p t tail lab ~block with
          | Own -> path
          | Descend -> walk p tail
          | Follow (q, target) ->
            if ModPath.Set.mem q seen then mp else resolve (ModPath.Set.add q seen) target
    in
    let root, labs = Module_reading.split_path path in
    walk root labs
  in
  resolve ModPath.Set.empty mp
