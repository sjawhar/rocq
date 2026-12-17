(************************************************************************)
(*         *      The Rocq Prover / The Rocq Development Team           *)
(*  v      *         Copyright INRIA, CNRS and contributors             *)
(* <O___,, * (see version control and CREDITS file for authors & dates) *)
(*   \VV/  **************************************************************)
(*    //   *    This file is distributed under the terms of the         *)
(*         *     GNU Lesser General Public License Version 2.1          *)
(*         *     (see LICENSE file for the text of the license)         *)
(************************************************************************)

(** The universe comparison of the type match of [rocqchk
    -statement-report] (checker/check_closure.ml's [type_verdict]). *)

val infer_universes : (UGraph.t, unit) Conversion.universe_compare
(** The comparison that checking [Definition f := model] against a
    monomorphic [Parameter f : <type>] of a sealing module type makes: one
    that does not hold yet adds the constraints it needs to the universe
    graph, its state, if they are consistent with it; the error marks a
    needed constraint that is inconsistent. *)
