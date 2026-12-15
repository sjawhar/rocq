(************************************************************************)
(*         *      The Rocq Prover / The Rocq Development Team           *)
(*  v      *         Copyright INRIA, CNRS and contributors             *)
(* <O___,, * (see version control and CREDITS file for authors & dates) *)
(*   \VV/  **************************************************************)
(*    //   *    This file is distributed under the terms of the         *)
(*         *     GNU Lesser General Public License Version 2.1          *)
(*         *     (see LICENSE file for the text of the license)         *)
(************************************************************************)

(** A module reading that does not enter functor applications, with its
    guards (earlier.ml says what it keeps and what it adds). [Check_closure]
    reads with it in the state that has no [earlier] state: the union closure
    walks it for every statement and every theorem, and [axioms_and_flags]
    reads its stop with it too. By the same-module rule ([Module_gate]),
    this reading refuses a path whose reading reaches, at the end of its
    aliases and identity applications, the stored module that the reading
    of a prefix in its run reached, a run being the stretch of prefixes
    each read from the fields of the one above it, which a module taken
    from the environment starts; the path then has no fields, as one that
    cannot be read. *)

exception Guarded
(** A guard of this reading ended it: a cycle of modules or of expressions,
    an expression that binds more parameters than its module's type, a run
    of nested reads that take arguments past [Mod_impl.max_steps] steps, or
    the budget of one computation of fields spent. No handler here catches
    it, and no cache keeps a reading it ends. *)

val entry_budget : Environ.env -> int
(** The budget of one computation of the fields of a module in this
    reading, frames and reads that take no arguments: [Mod_impl.max_steps]
    for each module the environment holds, and one more (earlier.ml's
    [reading_fields] says why the reading ends). *)

val fresh_reading : unit -> Closure_types.reading
(** A reading before any entry: nothing read. A reading is changed in
    place, so each state has its own. *)

val lookup_constant :
  Closure_types.state -> Closure_types.view -> Names.Constant.t ->
  (Closure_types.view * Declarations.constant_body) option
(** The declaration of the constant that a term typed in that view uses, and
    the view it is read in: in the public view, the environment's where it
    has a body, else the implementation's where one declares it, else the
    environment's; in the implementation view, the implementation's where
    one declares it, else the environment's. [None] where neither declares
    it. Raises [Guarded]. *)

val lookup_mind :
  Closure_types.state -> Closure_types.view -> Names.MutInd.t ->
  (Closure_types.view * Declarations.mutual_inductive_body) option
(** As [lookup_constant], for an inductive block: in the public view, the
    environment's where it holds the block. Raises [Guarded]. *)

val reads_application :
  Closure_types.state -> Closure_types.view -> Names.GlobRef.t -> string option
(** Where the statement's closure, as this reading reads it, goes through
    a functor application at the lookup of the object in the view, an
    identity application included, and how: where the lookup reads the
    fields of the object's module, that reading applied a functor, whether
    it ended with fields or gave up; or the object's module or one
    enclosing it is one that the environment holds as implemented by an
    application. [None] where it goes through none. Read after the
    object's node, so that its lookup has run. *)
