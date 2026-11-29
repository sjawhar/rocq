(************************************************************************)
(*         *      The Rocq Prover / The Rocq Development Team           *)
(*  v      *         Copyright INRIA, CNRS and contributors             *)
(* <O___,, * (see version control and CREDITS file for authors & dates) *)
(*   \VV/  **************************************************************)
(*    //   *    This file is distributed under the terms of the         *)
(*         *     GNU Lesser General Public License Version 2.1          *)
(*         *     (see LICENSE file for the text of the license)         *)
(************************************************************************)

(** The type match of [rocqchk -statement-report]. *)

val type_verdict : Environ.env -> Names.Constant.t -> Names.Constant.t -> string
(** [type_verdict env model trusted] is [match] when [Definition f := model]
    is accepted for the field [Parameter f : T] of a sealing module type, T
    being the trusted constant's type and universes, [universes-differ] when
    the universes stand in the way, and [mismatch] otherwise
    ([Check_closure.print] documents the verdicts). *)
