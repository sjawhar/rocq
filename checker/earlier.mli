(************************************************************************)
(*         *      The Rocq Prover / The Rocq Development Team           *)
(*  v      *         Copyright INRIA, CNRS and contributors             *)
(* <O___,, * (see version control and CREDITS file for authors & dates) *)
(*   \VV/  **************************************************************)
(*    //   *    This file is distributed under the terms of the         *)
(*         *     GNU Lesser General Public License Version 2.1          *)
(*         *     (see LICENSE file for the text of the license)         *)
(************************************************************************)

(** The module reading the closure of [rocqchk -compare] had before it read
    functor applications, with its guards (earlier.ml says what it keeps and
    what it adds). [Check_closure] reads with it in the state that has no
    [earlier] state, for the stop of its [axioms_and_flags]. *)

exception Guarded
(** A guard of this reading ended it: a cycle of modules or of expressions,
    an expression that binds more parameters than its module's type, a run
    of nested reads that take arguments past [Mod_impl.max_steps] steps, or
    the budget of one entry spent. No handler here catches it, and no cache
    keeps a reading it ends. *)

val entry_budget : Environ.env -> int
(** The budget of one entry into this reading, frames and reads that take no
    arguments: [Mod_impl.max_steps] for each module the environment holds,
    and one more (earlier.ml's [reading_fields] says why the reading ends). *)

val no_reading : Closure_types.reading
(** The reading before any entry: nothing read. *)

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
