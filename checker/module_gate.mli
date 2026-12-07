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
    count that keeps out of the caches every answer that a refusal, or a
    stop of a resolution met again, decided. *)

val taint : Closure_types.state -> unit
(** One more answer that no cache may keep: the state's [taints] count goes
    up. *)

val keep_unless_tainted : Closure_types.state -> (unit -> 'a) -> ('a -> unit) -> 'a
(** [keep_unless_tainted st compute keep]: [compute ()], given to [keep]
    unless the state's [taints] count grew while it ran, so that no cache
    keeps an answer a refusal, or a stop of a resolution met again, decided. *)

val refuse : Closure_types.state -> Closure_types.refusal -> unit
(** A reading does not read a module path: the refusal taints the state
    ([taint]), is kept as the state's [refused] where none is kept yet, so
    that [rocqchk -compare] fails the theorem whose closure met it
    ([Check_closure.axioms_and_flags]), and with
    [-d statement-report-walk] it prints the line "same module <path>:
    <prefix>", or "fields again <path>: they are being computed". Every gate
    and guard of the rule calls it where it picks its fallback. *)

val admission : Closure_types.state -> Names.ModPath.t -> Closure_types.admission
(** Whether [Module_reading] reads the module path, from the walk nodes of
    the path and of its prefixes ([Mod_impl.node]), compared by physical
    equality, kept for the state: a function of the environment and the
    path. *)

val refused : Closure_types.state -> Names.ModPath.t -> bool
(** The gate of [Mod_impl]'s three entry points in [Module_reading] and of
    [View_rule.typed_inside]'s descent: whether the path is refused
    ([admission]), each refusal recorded ([refuse]). The caller answers a
    refused path as one the walk cannot read, and keeps no answer for it,
    so that every read of a refused path misses the caches and meets the
    refusal again. *)
