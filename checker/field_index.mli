(************************************************************************)
(*         *      The Rocq Prover / The Rocq Development Team           *)
(*  v      *         Copyright INRIA, CNRS and contributors             *)
(* <O___,, * (see version control and CREDITS file for authors & dates) *)
(*   \VV/  **************************************************************)
(*    //   *    This file is distributed under the terms of the         *)
(*         *     GNU Lesser General Public License Version 2.1          *)
(*         *     (see LICENSE file for the text of the license)         *)
(************************************************************************)

(** The fields of a module structure, indexed by label, as the closure of
    [rocqchk -statement-report] ([Check_closure]) looks them up. *)

type field_index

val index_fields : Mod_declarations.structure_body -> field_index
(** The constants, inductive blocks and modules of a structure, each under
    its label, the first of a label where the structure repeats one; an
    inductive block also under the name of each of its inductives. *)

val find_module : field_index -> Names.Id.t -> Mod_declarations.module_body option
val find_constant : field_index -> Names.Id.t -> Declarations.constant_body option
val find_mind : field_index -> Names.Id.t -> Declarations.mutual_inductive_body option
