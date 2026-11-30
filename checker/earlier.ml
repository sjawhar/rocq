(************************************************************************)
(*         *      The Rocq Prover / The Rocq Development Team           *)
(*  v      *         Copyright INRIA, CNRS and contributors             *)
(* <O___,, * (see version control and CREDITS file for authors & dates) *)
(*   \VV/  **************************************************************)
(*    //   *    This file is distributed under the terms of the         *)
(*         *     GNU Lesser General Public License Version 2.1          *)
(*         *     (see LICENSE file for the text of the license)         *)
(************************************************************************)

(** {6 The reading that does not enter functor applications}

    [Earlier] is the module reading the closure had before it read functor
    applications, its code kept word for word but for three changes, and two
    of its comments corrected. The third change is the arm that
    [lookup_constant] and [lookup_mind] give the view [Scope], which the
    type of views now has: the earlier reading never meets that view, since
    only the later state makes one, and the stop of [axioms_and_flags] asks
    the earlier state in the implementation view where the later closure
    reached a constant in it. Its guards
    ([reading_fields], [reading_expression]) end it with [Guarded]: at a
    cycle of modules or of expressions and at an expression that binds more
    parameters than its module's type, shapes that only a crafted library
    holds, past [Mod_impl.max_steps] steps of nested reads that take
    arguments, where the -o walk stops too, and past its budget. And its
    [fields_of_expr] binds each functor argument where the application
    writes it, as Print Assumptions does with the fix of
    dispatch://BET-1707: the reading walked a functor under the
    substitution in scope, onto which [fields_of_functor] joins each
    argument's binding ([Mod_subst.join]), and that captures an argument
    when a functor is entered again with its arguments in another order,
    so that the stop of [rocqchk -compare] at a permitted constant could
    take a node that hides an axiom the proof rests on (row P59 of
    misc/statement_report_functor.sh). It reads an application of a
    functor that an expression defines, such as an identity functor,
    through to the module that expression reaches; at an application of a
    functor that a structure or a declaration implements, it raises
    [Not_found], and a module under the application is taken from the
    environment ([lookup_module_in_impl]). Only the closure of a state with
    no [earlier] state, which [rocqchk -compare] alone walks, for its stop
    ([axioms_and_flags]), reads with it, through its [lookup_constant] and
    [lookup_mind]. The statement report reads applications through
    [Mod_impl.resolve] and [Mod_impl.implementation] instead, and never
    with [Earlier]. This tree's Print
    Assumptions still walks a functor under the substitution in scope, and
    names nothing at rows F53 and F59 for that reason. *)

open Util
open Names
open Declarations
open Mod_declarations
open Field_index
open Closure_types

(* [f ()] while [st.reading] is [reading]. *)
let while_reading st reading f =
  let saved = st.reading in
  st.reading <- reading;
  Fun.protect ~finally:(fun () -> st.reading <- saved) f

(* [Earlier]'s guards end its reading with [Guarded], which no handler of
   [Earlier] catches and no cache keeps; the earlier closure then reads as
   [closure] and [axioms_and_flags] say. *)
exception Guarded

(* One frame or read that takes no arguments of the current entry into
   [Earlier]: [Guarded] where its budget is spent. *)
let spend st =
  let s = st.shared in
  if s.entry_left <= 0 then raise Guarded;
  s.entry_left <- s.entry_left - 1

(* The budget of one entry ([reading_fields]): [Mod_impl.max_steps] for each
   module [env] holds, and one more. *)
let entry_budget env =
  let modules = (Environ.Internal.View.view env).Environ.Internal.View.env_modules in
  Mod_impl.max_steps * (1 + ModPath.Map.cardinal modules)

(* The reading before any entry: no fields computed, no expression read. *)
let no_reading =
  { fields_computed = ModPath.Set.empty; expressions_read = ModPath.Map.empty; run_steps = 0 }

(* [f ()] while the fields of the module at [mp] are being computed, and
   [Guarded] where they already are, a cycle of modules, which only a
   crafted library holds. A frame with no other below it begins an entry
   into [Earlier], whose frames and reads that take no arguments spend its
   budget. So the reading ends: each read lies in a frame, and the reads
   that take arguments since the innermost one that takes none cost at most
   [Mod_impl.max_steps] steps ([reading_expression]). The budget does not
   bound the depth of the stack below what the stack holds: a nesting of
   frames and reads that take no arguments, through distinct modules,
   deeper than the stack holds ends with [Stack_overflow], and rocqchk with
   no verdict. Each nested read here adds this guard's frames
   ([reading_expression], [while_reading], [Fun.protect]) to those of the
   reading the closure had before it read functor applications, which
   [Earlier] keeps: a flat chain of aliases deep enough to exhaust the
   stack here but not there gets no verdict where that reading gave one,
   in [rocqchk -compare] with a permitted list. *)
let reading_fields st mp f =
  let r = st.reading in
  if ModPath.Set.mem mp r.fields_computed then raise Guarded;
  if ModPath.Set.is_empty r.fields_computed then st.shared.entry_left <- st.shared.entry_budget;
  spend st;
  while_reading st { r with fields_computed = ModPath.Set.add mp r.fields_computed } f

(* Whether an expression binds no more parameters than the module type
   [mty] declares: where it binds more, [Modops.annotate_module_expression]
   fails. *)
let rec binders_fit me mty = match me, mty with
  | MENoFunctor _, (NoFunctor _ | MoreFunctor _) -> true
  | MEMoreFunctor me, MoreFunctor (_, _, mty) -> binders_fit me mty
  | MEMoreFunctor _, NoFunctor _ -> false

(* The guard of the expression [me] of the module at [mp], whose type is
   [mty], read with the arguments [args], which arrive resolved where their
   application writes them ([fields_of_expr]'s MEident arm): [f ()] while
   it is read, and [Guarded] where [me] binds more parameters than [mty]
   declares; where the innermost read of it under way took the very
   modules that [args] or a tail of them stand for (compared by identity:
   this is what ends a cycle of reads that take no arguments, such as a
   cycle of aliases or [R := Id R], at its second round, and it ends at
   once the cycles of expressions a crafted library holds whose arguments
   are the same objects each time round, such as [G := G A]); and where
   the reads that take arguments since the innermost one that takes none
   cost more than [Mod_impl.max_steps], each [Mod_impl.step_cost mp]. In
   an implementation that count gives up no sooner than the -o walk: those
   reads begin at the expression of a module read with no arguments, whose
   walk ([Mod_impl.resolve]) resolves the same functors at the same cost,
   and one step more for the module they reach. A module type can hold
   [Module P := E], which this reading takes from the environment below a
   sealed application and the walk never reads: there, past the bound in a
   type the task wrote, it can give up where the walk does not stop. *)
let reading_expression st mp me mty args f =
  if not (binders_fit me mty) then raise Guarded;
  let r = st.reading in
  let run_steps =
    if List.is_empty args then (spend st; 0) else r.run_steps + Mod_impl.step_cost mp
  in
  if run_steps > Mod_impl.max_steps then raise Guarded;
  let is_tail read =
    let k = List.length read in
    k <= List.length args && List.equal (==) read (List.lastn k args)
  in
  (match ModPath.Map.find_opt mp r.expressions_read with
   | Some read when is_tail read -> raise Guarded
   | Some _ | None -> ());
  let expressions_read = ModPath.Map.add mp args r.expressions_read in
  while_reading st { r with expressions_read; run_steps } f

let rec fields_of_functor f subs mp0 args = function
  | NoFunctor a -> f subs mp0 args a
  | MoreFunctor (mbid, _, e) ->
    match args with
    | [] -> raise Not_found (* an unapplied functor has no fields *)
    | mpa :: args ->
      let subs =
        Mod_subst.join (Mod_subst.map_mbid mbid mpa (Mod_subst.empty_delta_resolver mpa)) subs in
      fields_of_functor f subs mp0 args e

(* As vernac/assumptions.ml does with upstream Rocq's fix of #22533,
   which this tree's Print Assumptions does not carry: a module whose
   parent's implementation cannot be read is taken from the environment,
   which holds its signature. *)
let rec lookup_module_in_impl st mp = match mp with
  | MPfile _ | MPbound _ -> Environ.lookup_module mp st.env
  | MPdot (mp', lab) ->
    match fields_of_mp st mp' with
    | fields ->
      (match find_module fields lab with
       | Some mb -> mb
       | None -> Environ.lookup_module mp st.env)
    | exception Not_found -> Environ.lookup_module mp st.env

and fields_of_mp st mp =
  match ModPath.Map.find_opt mp st.fields with
  | Some fields -> fields
  | None ->
    reading_fields st mp @@ fun () ->
    let mb = lookup_module_in_impl st mp in
    let raw_fields, inner_mp, subs = fields_of_mb st Mod_subst.empty_subst mp mb [] in
    let fields =
      match mod_expr mb, ModPath.equal inner_mp mp with
      | (Algebraic _, false) ->
        let mp_from = inner_mp in
        let source = lookup_module_in_impl st mp_from in
        let alias = Modops.strengthen_and_subst_module_body mp_from source mp false in
        let fields, inner_mp, subs =
          fields_of_signature Mod_subst.empty_subst mp [] (mod_type alias) in
        let subs =
          if ModPath.equal inner_mp mp then subs
          else Mod_subst.add_mp inner_mp mp (Mod_subst.empty_delta_resolver mp) subs
        in
        Modops.subst_structure subs mp fields
      | _ ->
        let subs =
          if ModPath.equal inner_mp mp then subs
          else if Mod_subst.has_root_delta_resolver mp (mod_delta mb) then
            Mod_subst.add_mp inner_mp mp (mod_delta mb) subs
          else Mod_subst.add_mp inner_mp mp (Mod_subst.empty_delta_resolver mp) subs
        in
        Modops.subst_structure subs mp raw_fields
    in
    let fields = index_fields fields in
    st.fields <- ModPath.Map.add mp fields st.fields;
    fields

and fields_of_mb st subs mp mb args = match mod_expr mb with
  | Algebraic me ->
    reading_expression st mp me (mod_type mb) args @@ fun () ->
    fields_of_functor (fields_of_expr st) subs mp args
      (Modops.annotate_module_expression me (mod_type mb))
  | Struct (_, struc) ->
    fields_of_signature subs mp args (Modops.annotate_struct_body struc (mod_type mb))
  | Abstract | FullStruct -> fields_of_signature subs mp args (mod_type mb)

and fields_of_signature subs mp args sign =
  fields_of_functor (fun subs mp0 args struc ->
      if not (List.is_empty args) then raise Not_found;
      (struc, mp0, subs))
    subs mp args sign

and fields_of_expr st subs mp0 args = function
  | MEident mp ->
    (* [subs] binds the parameters of the module expression being walked.
       [args] holds the arguments of this application: the ones written in
       it, and the ones the caller passed on, which the caller resolved.
       Resolve the functor and each argument under [subs], then walk the
       functor under a substitution of its own: its body names only its own
       parameters and paths already resolved. Under [subs], a functor
       entered again would bind its parameters anew, and an argument that
       names one of them would resolve through that new binding, not through
       the caller's (dispatch://BET-1707). A resolved path names no
       parameter that [subs] binds, so resolving it again changes nothing. *)
    let mp = Mod_subst.subst_mp subs mp in
    let args = List.map (Mod_subst.subst_mp subs) args in
    fields_of_mb st Mod_subst.empty_subst mp (lookup_module_in_impl st mp) args
  | MEapply (me, mp) -> fields_of_expr st subs mp0 (mp :: args) me
  | MEwith _ -> raise Not_found (* no 'with' in an implementation *)

let in_impl st get kn =
  let mp, lab = KerName.repr kn in
  match fields_of_mp st mp with
  | fields -> get fields lab
  | exception Not_found -> None

(* A public term uses its final-environment declaration. When that declaration
   has no body, its proof witness is the implementation. A term already
   reached from an implementation keeps that view where an implementation
   declares the object, and takes the environment's declaration, in the
   public view, elsewhere. The user
   name, not its canonical target, selects a transparent Include alias. *)
let lookup_constant st view kn =
  let impl () = in_impl st find_constant (Constant.user kn) in
  match view with
  | Public ->
    if Environ.mem_constant kn st.env then
      let cb = Environ.lookup_constant kn st.env in
      if Declareops.constant_has_body cb then Some (Public, cb)
      else match impl () with
        | Some cb -> Some (Implementation, cb)
        | None -> Some (Public, cb)
    else Option.map (fun cb -> (Implementation, cb)) (impl ())
  (* The earlier reading never meets [Scope], which only the later state
     makes; the arm is there because the type of views has it. *)
  | Implementation | Scope _ ->
    match impl () with
    | Some cb -> Some (Implementation, cb)
    | None ->
      if Environ.mem_constant kn st.env then Some (Public, Environ.lookup_constant kn st.env)
      else None

let lookup_mind st view mind =
  let impl () = in_impl st find_mind (MutInd.user mind) in
  match view with
  | Public ->
    if Environ.mem_mind mind st.env then Some (Public, Environ.lookup_mind mind st.env)
    else Option.map (fun mib -> (Implementation, mib)) (impl ())
  (* As in [lookup_constant]: the earlier reading never meets [Scope]. *)
  | Implementation | Scope _ ->
    match impl () with
    | Some mib -> Some (Implementation, mib)
    | None ->
      if Environ.mem_mind mind st.env then Some (Public, Environ.lookup_mind mind st.env)
      else None
