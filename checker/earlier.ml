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

    [Earlier] is a module reading that does not enter functor applications.
    Its [lookup_constant] and [lookup_mind] give an arm to the view [Scope]
    that the reading never meets, since only the later state makes that view,
    and the stop of [axioms_and_flags] asks the earlier state in the
    implementation view where the later closure reached a constant in it. Its
    guards ([reading_fields], [reading_expression]) end it with [Guarded]: at
    a cycle of modules or of expressions and at an expression that binds more
    parameters than its module's type, shapes that only a crafted library
    holds, past [Mod_impl.max_steps] steps of nested reads that take
    arguments, where the -o walk stops too, and past the budget of one
    computation of fields. It reads no module path whose reading reaches,
    at the end of its aliases and identity applications, the stored module
    that the reading of a prefix in its run reached ([fields_of_mp]), a
    module that holds itself, which only a crafted library holds: that
    path is read as one that cannot be read (the same-module rule,
    [Module_gate]). And its
    [fields_of_expr] binds each functor argument where the application writes
    it. That is this reading's own rule: a reading that joined each
    argument's binding onto the substitution in scope captures an argument
    when a functor is entered again with its arguments in another order, so
    that the stop of [rocqchk -compare] at a permitted constant could take a
    node that hides an axiom the proof rests on (row P59 of
    misc/statement_report_functor.sh). It
    reads an application of a functor that an expression defines, such as an
    identity functor, through to the module that expression reaches; at an
    application of a functor that a structure or a declaration implements, it
    raises [Not_found], and a module under the application is taken from the
    environment ([lookup_module_in_impl]). The union closure walks it for
    every statement of [rocqchk -statement-report] and for every
    [rocqchk -compare] theorem, through its [lookup_constant] and
    [lookup_mind]; with a permitted list the comparator reads its stop
    ([axioms_and_flags]) with it too. This tree's Print Assumptions still
    walks a functor under the substitution in scope, and names nothing at
    rows F53 and F59 for that reason. *)

open Util
open Names
open Declarations
open Mod_declarations
open Field_index
open Closure_types

(* The table of expression reads in [Closure_types.reading].
   [fields_of_mb] states its update and lifetime invariant. *)
module Expressions = Hashtbl.Make (ModPath)

(* [Earlier]'s guards end its reading with [Guarded], which no handler of
   [Earlier] catches and no cache keeps; the earlier closure then reads as
   [closure] and [axioms_and_flags] say. *)
exception Guarded

(* One frame or read that takes no arguments of the current computation of
   fields ([reading_fields]): [Guarded] where its budget is spent. *)
let spend st =
  let s = st.shared in
  if s.entry_left <= 0 then raise Guarded;
  s.entry_left <- s.entry_left - 1

(* The budget of one computation of fields ([reading_fields]):
   [Mod_impl.max_steps] for each module [env] holds, and one more. *)
let entry_budget env =
  let modules = (Environ.Internal.View.view env).Environ.Internal.View.env_modules in
  Mod_impl.max_steps * (1 + ModPath.Map.cardinal modules)

(* The reading before any entry, a fresh one for each state, since a
   reading is changed in place: no fields computed, no expression read. *)
let fresh_reading () =
  { fields_computed = ModPath.Set.empty; expressions_read = Expressions.create 17; run_steps = 0;
    applied = None }

(* [f ()] while the fields of the module at [mp] are being computed, and
   [Guarded] where they already are, a cycle of modules, which only a
   crafted library holds. The computation has a budget of its own for its
   frames and reads that take no arguments ([spend]), reads each
   expression anew ([expressions_read]) and notes, starting from no, whether
   it applies a functor ([applied]): these are set for it, and given back to
   the computation around it once it ends, however it ends, with the step
   count of the reads that take arguments ([run_steps]), so that what it
   reads does not depend on the computation it lies in. A computation that
   applied a functor, whether it ends with fields or gives up, puts [mp] in
   [st.earlier_attempts] and hands its [applied] on to the computation
   around it, as a kept answer does ([fields_of_mp]). So each
   computation ends: each read lies in a frame, and the reads that take
   arguments since the innermost one that takes none cost at most
   [Mod_impl.max_steps] steps ([reading_expression]); a computation runs
   others only for strict prefixes of the paths it reads ([fields_of_mp]
   through [lookup_module_in_impl]), none twice at once; and the paths whose
   fields are read hold no stored module twice in one run, each run but the
   first starting at a path the environment holds ([fields_of_mp]), so on a
   library whose stored values hold no cycle they are finitely many. A cycle
   of names, whose stored values hold only paths that name each other, such
   as an alias in a declared module's type that names a module aliased to
   it, is no cycle of values: there a guard ends the reading at the cycle's
   second round, with [Guarded] ([reading_fields]'s cycle of modules, or
   [reading_expression]'s cycle of expressions), and [Check_closure] reads
   what that gives. The reads of one computation keep no frame of their
   own ([fields_of_mb] states why), so a flat chain of aliases or identity
   applications takes no stack for each link: a read that kept a frame for
   each link would make a long enough chain of aliases end with
   [Stack_overflow], and rocqchk with no verdict. The budget does not bound
   the depth of the computations nested in one another, one for each strict
   prefix of a path read: a nesting of them through distinct modules,
   deeper than the stack holds, ends with [Stack_overflow], and rocqchk
   with no verdict. The reading is changed in place, and this function
   gives it back, with the budget, on every exit, an exception included
   ([Fun.protect]): a computation the exception passes through finds the
   reading as it was when the computation began. *)
let reading_fields st mp f =
  let r = st.reading in
  if ModPath.Set.mem mp r.fields_computed then raise Guarded;
  let s = st.shared in
  let left = s.entry_left and computed = r.fields_computed and read = r.expressions_read
  and steps = r.run_steps and applied = r.applied in
  s.entry_left <- s.entry_budget;
  Fun.protect
    ~finally:(fun () ->
        let nested = r.applied in
        Option.iter (fun f ->
            if not (ModPath.Map.mem mp st.earlier_attempts) then
              st.earlier_attempts <- ModPath.Map.add mp f st.earlier_attempts)
          nested;
        r.fields_computed <- computed; r.expressions_read <- read; r.run_steps <- steps;
        r.applied <- (match applied with
            | Some _ -> applied
            | None when ModPath.Set.is_empty computed -> None
            | None -> nested);
        s.entry_left <- left)
  @@ fun () ->
  spend st;
  r.applied <- None;
  r.fields_computed <- ModPath.Set.add mp computed;
  r.expressions_read <- Expressions.create 17;
  f ()

(* Whether an expression binds no more parameters than the module type
   [mty] declares: where it binds more, [Modops.annotate_module_expression]
   fails. *)
let rec binders_fit me mty = match me, mty with
  | MENoFunctor _, (NoFunctor _ | MoreFunctor _) -> true
  | MEMoreFunctor me, MoreFunctor (_, _, mty) -> binders_fit me mty
  | MEMoreFunctor _, NoFunctor _ -> false

(* The guard of the expression [me] of the module at [mp], whose type is
   [mty], read with the arguments [args], which arrive resolved where their
   application writes them ([fields_of_expr]'s MEident arm): it records the
   arguments and step count under [fields_of_mb]'s update and lifetime
   invariant. It raises [Guarded] where [me] binds more parameters than [mty]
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
let reading_expression st mp me mty args =
  if not (binders_fit me mty) then raise Guarded;
  let r = st.reading in
  let run_steps =
    match args with
    | [] -> spend st; 0
    | _ :: _ -> r.run_steps + Mod_impl.step_cost mp
  in
  if run_steps > Mod_impl.max_steps then raise Guarded;
  let read = r.expressions_read in
  (match Expressions.find_opt read mp with
   | Some found ->
     (* whether [found] is a tail of [args], including the empty tail *)
     let k = List.length found in
     let tail = k <= List.length args && List.equal (==) found (List.lastn k args) in
     if tail then raise Guarded
   | None -> ());
  Expressions.replace read mp args;
  r.run_steps <- run_steps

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
   which holds its signature. Beside the module, its origin ([provenance]):
   the environment's module for a root and for a module taken from the
   environment, else the stored module at its label that the parent's
   [origins] give; and its run: the [reached] modules of the prefixes that
   the parent's run holds, the parent's own first, where the module comes
   from the parent's fields, and none where it comes from the environment,
   which starts a run. *)
let rec lookup_module_in_impl st mp =
  let environment () =
    let origin = Mod_impl.stored_in_env st.env mp in
    (origin :> module_body), origin, []
  in
  match mp with
  | MPfile _ | MPbound _ -> environment ()
  | MPdot (mp', lab) ->
    match fields_of_mp st mp' with
    | fields, provenance ->
      (match find_module fields lab, Id.Map.find_opt lab provenance.origins with
       | Some mb, Some origin -> mb, origin, provenance.reached
       | Some _, None ->
         CErrors.anomaly (Pp.str "an earlier-reading module field has no stored origin")
       | None, _ -> environment ())
    | exception Not_found -> environment ()

(* The fields of the implementation of the module at [mp], with their
   [provenance], kept in [st.earlier_fields] where no taint counted while
   they were computed ([Module_gate.keep_unless_tainted]); where they cannot
   be read ([Not_found]) and no taint counted, [mp] is kept in
   [st.earlier_unreadable], so that each path below an application this
   reading does not enter reads that application once. Where the
   stored module that the reading of [mp] reaches, at the end of its aliases
   and identity applications ([fields_of_mb]), is the one that the reading
   of a prefix of [mp] in its run reached, [mp] is refused
   ([Module_gate.refuse]) and
   has no fields ([Not_found]): the module holds itself, which only a
   crafted library writes, such as [B.K := B], where [B.K]'s reading
   reaches [B]'s. A run is the stretch of prefixes each taken from the
   fields of the one above it ([lookup_module_in_impl]): a module taken
   from the environment starts one, the root included, so a reading that
   comes back, through the type that the environment gives a module, to a
   module that an implementation above it reached is not refused, as a
   module ascribed a type whose submodule's type writes an alias of that
   module, [C : T := A] with [T] holding [N] whose type writes
   [K : S := A], has [C.N.K] lead to [A] again where [C.N]'s fields cannot
   be read. Each origin is a module a loaded library stores, never one this
   reading built, so the modules compared are finitely many wherever the
   stored values hold no cycle; and each run but the first starts at a
   path the environment holds, so the paths read are finitely many too.
   Where the reading reaches
   another module, its fields are that module's type strengthened into
   [mp], and their origins are the modules of the type of that module's
   own origin; else they are the structure read, and their origins its
   stored modules. *)
and fields_of_mp st mp =
  (* handed on only to a computation around this read: outside every one
     ([fields_computed] empty) nothing would give the reading back *)
  let hand_on () =
    match ModPath.Map.find_opt mp st.earlier_attempts, st.reading.applied with
    | Some f, None when not (ModPath.Set.is_empty st.reading.fields_computed) ->
      st.reading.applied <- Some f
    | (Some _ | None), _ -> ()
  in
  match ModPath.Map.find_opt mp st.earlier_fields with
  | Some found -> hand_on (); found
  | None when ModPath.Set.mem mp st.earlier_unreadable -> hand_on (); raise Not_found
  | None ->
    let taints = st.shared.taints in
    try Module_gate.keep_unless_tainted st (fun () ->
        reading_fields st mp @@ fun () ->
        let mb, origin, run = lookup_module_in_impl st mp in
        let raw_fields, inner_mp, subs, reached =
          fields_of_mb st Mod_subst.empty_subst mp mb origin [] in
        (match List.find_opt (fun (_, r) -> r == reached) run with
         | Some (prefix, _) -> Module_gate.refuse st (Same_module { path = mp; prefix }); raise Not_found
         | None -> ());
        let fields, origins =
          match mod_expr mb, ModPath.equal inner_mp mp with
          | (Algebraic _, false) ->
            let mp_from = inner_mp in
            let source, source_origin, _ = lookup_module_in_impl st mp_from in
            let alias = Modops.strengthen_and_subst_module_body mp_from source mp false in
            let fields, inner_mp, subs =
              fields_of_signature Mod_subst.empty_subst mp [] (mod_type alias) in
            let subs =
              if ModPath.equal inner_mp mp then subs
              else Mod_subst.add_mp inner_mp mp (Mod_subst.empty_delta_resolver mp) subs
            in
            Modops.subst_structure subs mp fields,
            Mod_impl.stored_type_modules source_origin
          | _ ->
            let subs =
              if ModPath.equal inner_mp mp then subs
              else if Mod_subst.has_root_delta_resolver mp (mod_delta mb) then
                Mod_subst.add_mp inner_mp mp (mod_delta mb) subs
              else Mod_subst.add_mp inner_mp mp (Mod_subst.empty_delta_resolver mp) subs
            in
            Modops.subst_structure subs mp raw_fields, Mod_impl.stored_modules reached
        in
        index_fields fields,
        { reached = (mp, reached) :: run; origins })
      (fun found -> st.earlier_fields <- ModPath.Map.add mp found st.earlier_fields)
    with Not_found when Int.equal taints st.shared.taints ->
      st.earlier_unreadable <- ModPath.Set.add mp st.earlier_unreadable;
      raise Not_found

(* The fields that the module [mb] at [mp], read from the stored module
   [origin], gives with the arguments [args], with the stored module whose
   structure they are, at the end of its aliases and identity applications
   ([reached]).
   Each read of an expression ([reading_expression]) puts its arguments in
   the table of its computation of fields, in place of those of an earlier
   read of the same module, and its count in the computation's; both are
   kept until a later read replaces them or that computation ends
   ([reading_fields]), and no read keeps a frame. Two things make that hold,
   and each edit here must keep them:
   - every call from a read to the next read of the same computation is a
     tail call: this function's call of [fields_of_functor] after the guard,
     [fields_of_functor]'s calls, and [fields_of_expr]'s calls of itself and
     of this function; the one call of this function that is not, the first
     one of a computation ([fields_of_mp]), is followed by work that reads
     neither the table nor the count, and each computation nested in a read
     ([lookup_module_in_impl]) gets a table of its own, sets the count at
     its first read, which takes no arguments, and gives both back;
   - no handler lies between a read and the [reading_fields] of its
     computation, so that an exception out of a read leaves its entry and
     count only to a computation that drops them; the handlers of
     [Not_found] in [lookup_module_in_impl] and [in_impl] catch it only
     out of a whole [fields_of_mp]. *)
and fields_of_mb st subs mp mb origin args =
  (match args, st.reading.applied with
   | _ :: _, None -> st.reading.applied <- Some mp
   | _, _ -> ());
  match mod_expr mb with
  | Algebraic me ->
    reading_expression st mp me (mod_type mb) args;
    fields_of_functor (fields_of_expr st) subs mp args
      (Modops.annotate_module_expression me (mod_type mb))
  | Struct (_, struc) ->
    let struc, mp0, subs =
      fields_of_signature subs mp args (Modops.annotate_struct_body struc (mod_type mb)) in
    struc, mp0, subs, origin
  | Abstract | FullStruct ->
    let struc, mp0, subs = fields_of_signature subs mp args (mod_type mb) in
    struc, mp0, subs, origin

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
       the caller's. A resolved path names no
       parameter that [subs] binds, so resolving it again changes nothing. *)
    let mp = Mod_subst.subst_mp subs mp in
    let args = List.map (Mod_subst.subst_mp subs) args in
    let mb, origin, _ = lookup_module_in_impl st mp in
    fields_of_mb st Mod_subst.empty_subst mp mb origin args
  | MEapply (me, mp) -> fields_of_expr st subs mp0 (mp :: args) me
  | MEwith _ -> raise Not_found (* no 'with' in an implementation *)

let in_impl st get kn =
  let mp, lab = KerName.repr kn in
  match fields_of_mp st mp with
  | fields, _ -> get fields lab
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

(* Where the statement's closure, as this reading reads it, goes through a
   functor application at the lookup of the object [obj] in the view
   [view], an identity application included, and how. Where the lookup
   reads the fields of the object's module ([lookup_constant],
   [lookup_mind]: in the public view only where the environment gives the
   object no body), it goes through one where that reading applied a
   functor, whether it ended with fields or gave up and took the module
   from the environment ([st.earlier_attempts]): through [Id Q], an alias
   it follows to [R.Sub] with [R := F A], or [Q := Hq B] below
   [Sub : MT := Q], where it then names [Sub]'s parameter. Whatever the
   lookup reads, it goes through one where it reads an object of a module
   that the environment holds as implemented by one, the object's module
   or one enclosing it ([st.held_applications]), at the path that names the
   object or at the one of its kernel name, whatever chain of aliases
   leads there: [R := F A] for [R.k], [Q0 := Hq B] for [O.D.Sub.c] whose
   kernel name is [Q0.c], [Sub := Q], [Q := Q0] in a declared module's
   type, or [Sub : MT := Id Y], and [Sub := Id Y], linked by the kernel or
   not. [None] where it goes through none. *)
let reads_application st view obj =
  let reads_fields, names = match obj with
    | GlobRef.ConstRef c ->
      (match view with
       | Public ->
         not (Environ.mem_constant c st.env
              && Declareops.constant_has_body (Environ.lookup_constant c st.env))
       | Implementation | Scope _ -> true),
      Some (KerName.modpath (Constant.user c), KerName.modpath (Constant.canonical c))
    | GlobRef.IndRef (mind, _) | GlobRef.ConstructRef ((mind, _), _) ->
      (match view with
       | Public -> not (Environ.mem_mind mind st.env)
       | Implementation | Scope _ -> true),
      Some (KerName.modpath (MutInd.user mind), KerName.modpath (MutInd.canonical mind))
    | GlobRef.VarRef _ -> false, None
  in
  let rec on_path p = match p with
    | MPfile _ | MPbound _ -> None
    | MPdot (enclosing, _) ->
      match ModPath.Map.find_opt p st.held_applications with
      | Some held -> held
      | None ->
        let implemented = match Environ.lookup_module p st.env with
          | mb ->
            (match mod_expr mb with
             | Algebraic (MENoFunctor (MEapply _)) -> true
             | Algebraic _ | Struct _ | FullStruct | Abstract -> false)
          | exception Not_found -> false
        in
        let held =
          if implemented then
            Some ("the environment holds the module " ^ ModPath.to_string p ^ " as one")
          else on_path enclosing
        in
        st.held_applications <- ModPath.Map.add p held st.held_applications;
        held
  in
  match names with
  | None -> None
  | Some (mp, _) when reads_fields && ModPath.Map.mem mp st.earlier_attempts ->
    Some ("its reading of the fields of " ^ ModPath.to_string mp ^ " applied the functor "
          ^ ModPath.to_string (ModPath.Map.find mp st.earlier_attempts))
  | Some (mp, canonical) ->
    match on_path mp with
    | Some _ as held -> held
    | None -> if ModPath.equal mp canonical then None else on_path canonical
