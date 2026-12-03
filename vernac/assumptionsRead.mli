(************************************************************************)
(*         *      The Rocq Prover / The Rocq Development Team           *)
(*  v      *         Copyright INRIA, CNRS and contributors             *)
(* <O___,, * (see version control and CREDITS file for authors & dates) *)
(*   \VV/  **************************************************************)
(*    //   *    This file is distributed under the terms of the         *)
(*         *     GNU Lesser General Public License Version 2.1          *)
(*         *     (see LICENSE file for the text of the license)         *)
(************************************************************************)

(** How Print Assumptions reads the constants and inductives a term names,
    for {!Assumptions}, which walks the terms. A name is read in the view of
    the term that names it: the public one, or a view other than the public
    one ([reading]), in which each reference is read from the declaration in
    scope where the term was typed and under its public name ([walk_ref]). A
    name read in a view other than the public one carries a tag no source
    writes ([untag_ref] removes it), so that the walk keeps the views of one
    name apart. *)

open Names
open Declarations

(** Where the references of a term walked in a view other than the public one
    are read from. *)
type reading

(** The view a term is walked in: [Public] for a root or a declaration the
    environment gives. *)
type view =
  | Public
  | Read of reading

(** Forgets the records of modules and the readings made for the previous
    query; called at the start of each query. *)
val reset : unit -> unit

(** Forgets the indexes of declared signatures and the declarations read
    under a module's path, which only the query that made them reads; called
    when that query has read its last declaration. The records of modules
    stay until the next [reset]. *)
val release : unit -> unit

(** The declaration that the name of a constant reads, in the view its tag
    gives it. *)
val lookup_constant : Constant.t -> constant_body

(** [k] applied to the declaration that the name [kn] of a constant reads, the
    view its references are read in, and the implementation [replaced_of]
    gives it. *)
val with_constant_read :
  (constant_body -> view -> Constant.t option -> 'a) -> Constant.t -> 'a

(** The block that the name of an inductive reads, in the view its tag gives
    it. *)
val lookup_mind : MutInd.t -> mutual_inductive_body

(** The view of the references of the declaration of an object. *)
val view_of_object : GlobRef.t -> view

(** The implementation that the environment's reading of a constant object
    reads, where the walk reads for it a declaration in scope in place of it,
    as a name in the implementation view. *)
val replaced_of : GlobRef.t -> Constant.t option

(** The name or names the walk reads a reference under, in a view other than
    the public one: the declaration in scope's, and the public name besides
    (or, where the declaration in scope cannot be placed, the public name and
    the implementation's). *)
val walk_ref : reading -> GlobRef.t -> GlobRef.t * GlobRef.t option
val walk_con : reading -> Constant.t -> Constant.t * Constant.t option
val walk_mind : reading -> MutInd.t -> MutInd.t * MutInd.t option

(** A name without its tag: the name itself where it has none. *)
val untag_ref : GlobRef.t -> GlobRef.t
val untag_con : Constant.t -> Constant.t
val untag_mind : MutInd.t -> MutInd.t

(** The view an object's type references are read in, as the memo keys it: a
    declaration in the declared view of a module reads them as the record of
    that module's parent says, so the module alone stands for the view. *)
type view_key

val view_key_of_object : GlobRef.t -> view_key
val compare_view_key : view_key -> view_key -> int
