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
    reads its stop with it too. *)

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

val keep_unless_refused : Closure_types.state -> (unit -> 'a) -> ('a -> unit) -> 'a
(** [keep_unless_refused st compute keep]: [compute ()], given to [keep]
    unless the state's [refusals] grew while it ran, so that no cache keeps
    an answer a refusal decided. *)

val refuse : Closure_types.state -> Names.ModPath.t -> Names.ModPath.t -> unit
(** [refuse st mp earlier]: a reading does not read the module path [mp],
    whose prefix [earlier] holds the same module, or, with [earlier] = [mp],
    whose fields it asks for while computing them. Every gate and guard of
    that rule calls it. The refusal counts in the state's [refusals],
    [(mp, earlier)] is kept as the state's [refused] where none is kept yet,
    and with [-d statement-report-walk] it prints the line
    "same module <mp>: <earlier>", or "fields again <mp>: they are being
    computed". This reading refuses a path whose
    reading reaches, at the end of its aliases and identity applications,
    the stored module that the reading of a prefix in its run reached, a run
    being the stretch of prefixes each read from the fields of the one above
    it, which a module taken from the environment starts; the path then has
    no fields, as one that cannot be read. *)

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
