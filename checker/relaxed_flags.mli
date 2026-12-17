(************************************************************************)
(*         *      The Rocq Prover / The Rocq Development Team           *)
(*  v      *         Copyright INRIA, CNRS and contributors             *)
(* <O___,, * (see version control and CREDITS file for authors & dates) *)
(*   \VV/  **************************************************************)
(*    //   *    This file is distributed under the terms of the         *)
(*         *     GNU Lesser General Public License Version 2.1          *)
(*         *     (see LICENSE file for the text of the license)         *)
(************************************************************************)

(** The relaxed typing conditions a declaration rests on, each as
    [(kind, object)], as the closure of [rocqchk -statement-report]
    ([Check_closure]) lists them. *)

val of_constant : Names.Constant.t -> Declarations.constant_body -> (string * Names.GlobRef.t) list
(** [type-in-type], [unsafe-fixpoint] and [unchecked-eliminations], from the
    constant's typing flags; the object is the constant. *)

val of_mind : Names.MutInd.t -> Declarations.mutual_inductive_body -> (string * Names.GlobRef.t) list
(** The same from the block's typing flags, and [assumed-positive],
    [uip], as vernac/assumptions.ml tests it, and [indices-not-mattering];
    the object is the block's first inductive. *)
