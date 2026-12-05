(************************************************************************)
(*         *      The Rocq Prover / The Rocq Development Team           *)
(*  v      *         Copyright INRIA, CNRS and contributors             *)
(* <O___,, * (see version control and CREDITS file for authors & dates) *)
(*   \VV/  **************************************************************)
(*    //   *    This file is distributed under the terms of the         *)
(*         *     GNU Lesser General Public License Version 2.1          *)
(*         *     (see LICENSE file for the text of the license)         *)
(************************************************************************)

(** The names that [rocqchk -statement-report] prints, and that
    [rocqchk -compare] judges permitted names by, for the objects a closure
    ([Check_closure]) reaches. *)

val name_of : Names.GlobRef.t -> string
(** The name an axiom or a flag's object prints, which is not an identity:
    two objects can print the same name. *)

val check_printed_name : Names.GlobRef.t -> unit
(** Place 2 of the name check (checkNames.mli), for a name that the check at
    load cannot see: a constant or an inductive that a term of an admitted
    library names and that no library declares, which the report prints as an
    axiom. Each object whose name an [axiom] or [flag] line would print is
    tested when the closure reaches it, as are the type names of each
    inductive block it resolves ([Check_closure]'s [mind_node]). This is
    before the type verdict, whose conversion can reach an anomaly that
    prints an unresolved inductive's name, and before the statement's line,
    so a refusal leaves no END STATEMENT REPORT line.
    @raise CErrors.UserError where the name is not made of identifiers. *)

(** The relaxed typing flags of a closure, [(kind, object)], ordered by kind
    and then by the object's user name. *)
module FlagSet : Set.S with type elt = string * Names.GlobRef.t

val axiom_names : Names.GlobRef.Set_env.t -> CString.Set.t
(** The printed names of the axioms, for the report's lines. They are not
    identities: two objects can print the same name and then make one line,
    so no grader may check these lines against a permitted list by name
    ([Check_closure.print]'s documentation). *)

val flag_names : FlagSet.t -> CString.Set.t
(** The printed lines of the flags, "<kind> <name>", the same way. *)
