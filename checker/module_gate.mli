(************************************************************************)
(*         *      The Rocq Prover / The Rocq Development Team           *)
(*  v      *         Copyright INRIA, CNRS and contributors             *)
(* <O___,, * (see version control and CREDITS file for authors & dates) *)
(*   \VV/  **************************************************************)
(*    //   *    This file is distributed under the terms of the         *)
(*         *     GNU Lesser General Public License Version 2.1          *)
(*         *     (see LICENSE file for the text of the license)         *)
(************************************************************************)

(** The same-module rule of the statement report's readings (module_gate.ml
    states it): its gate on walk nodes, the record of each refusal, and the
    taint count ([Closure_types.shared]'s [taints]) that keeps tainted
    answers out of the run-wide caches. *)

val taint : Closure_types.state -> unit
(** One more event whose answer no run-wide cache may keep. *)

val stack_dependent : Closure_types.state -> unit
(** A taint that depends on the fields-computation stack: increment both
    [stack_events] and [taints]. *)

val keep_unless_tainted :
  ?tainted:('a -> unit) -> Closure_types.state -> (unit -> 'a) -> ('a -> unit) -> 'a
(** [keep_unless_tainted st compute keep]: [compute ()], given to [keep]
    unless the state's [taints] count grew while it ran. In that case it
    is given to [tainted], if supplied, instead. The run-wide caches use
    only [keep]; statement-local tables also check their own admission rules. *)

val refuse : Closure_types.state -> Closure_types.refusal -> unit
(** A reading does not read a module path: the refusal taints the state
    ([taint]), is kept as the state's [refused] where none is kept yet, so
    that [rocqchk -compare] fails the theorem whose closure met it
    ([Check_closure.axioms_and_flags]), and with
    [-d statement-report-walk] it prints the line "same module <path>:
    <prefix>", or "fields again <path>: they are being computed". A
    [Fields_again] refusal also counts as a stack-dependent event. Every
    gate and guard of the rule calls this where it picks its fallback. *)

val clear_refusal : Closure_types.state -> unit
(** Forget the state's [refused], before the closures of one [-compare]
    theorem are computed. *)

val replay_refusal : Closure_types.state -> Closure_types.refusal option -> unit
(** The first refusal of an answer taken again from a statement table,
    kept as the state's [refused] where none is kept yet. *)

val capture_refusal : Closure_types.state -> (unit -> 'a) -> 'a * Closure_types.refusal option
(** [capture_refusal st compute]: [compute ()] with its own first refusal,
    the state's [refused] being cleared while it runs and given back after
    it, an exception included, where one was kept before. *)

val restoring_refusal : Closure_types.state -> (unit -> 'a) -> 'a
(** [restoring_refusal st compute]: [compute ()], after which the state's
    [refused] is given back as it was, an exception included: for the
    diagnostic follow-ups of [-d statement-report-walk], which do not run
    without the flag. *)

val refused : Closure_types.state -> Names.ModPath.t -> bool
(** The gate of [Mod_impl]'s three entry points in [Module_reading] and of
    [View_rule.typed_inside]'s descent: whether the path is refused
    from the walk nodes of the path and its prefixes ([Mod_impl.node]),
    compared by physical equality. The answer is a function of the environment
    and the path, kept for the state. Each refusal is recorded ([refuse]).
    The caller answers a refused path as one the walk cannot read. No
    run-wide cache keeps it; a statement-table hit replays the refusal. *)
