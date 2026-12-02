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
    scope where the term was typed and under its public name ([read_as]). A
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

(** Where the declaration of a walked object was read. *)
type decl_source

(** Forgets the records of modules and the readings made for the previous
    query; called at the start of each query. *)
val reset : unit -> unit

(** [k] applied to the declaration that the name [cst] reads, in the view its
    tag gives it, and to its source. *)
val with_constant : (constant_body -> decl_source -> 'a) -> Constant.t -> 'a

val lookup_constant : Constant.t -> constant_body
val constant_source : Constant.t -> decl_source

(** The block that the name [mind] reads, in the view its tag gives it. *)
val lookup_mind : MutInd.t -> mutual_inductive_body

(** The view of the references of a declaration read from a source, and of
    the declaration of an object. *)
val view_of_source : decl_source -> view
val view_of_object : GlobRef.t -> view

(** The implementation that the environment's reading of the constant reads,
    where the walk reads for it a declaration in scope in place of it, as a
    name in the implementation view; [replaced_of] reads the object's own
    source. *)
val replaced_impl : Constant.t -> decl_source -> GlobRef.t option
val replaced_of : GlobRef.t -> GlobRef.t option

(** The name or names the walk reads a reference under, in a view other than
    the public one: the declaration in scope's, and the public name besides
    (or, where the declaration in scope cannot be placed, the public name and
    the implementation's). *)
val read_as : reading -> GlobRef.t -> GlobRef.t * GlobRef.t option
val walk_con : reading -> Constant.t -> Constant.t * Constant.t option
val walk_mind : reading -> MutInd.t -> MutInd.t * MutInd.t option

(** A name without its tag: the name itself where it has none. *)
val untag_ref : GlobRef.t -> GlobRef.t
val untag_con : Constant.t -> Constant.t
val untag_mind : MutInd.t -> MutInd.t

(** The view a type's references are read in, as the memo keys it: a
    declaration in the declared view of a module reads them as the record of
    that module's parent says, so the module alone stands for the view. *)
type view_key =
  | Public_key
  | Unplaced_key
  | Impl_key of ModPath.t
  | Decl_key of ModPath.t

val view_key : view -> view_key
