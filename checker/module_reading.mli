(************************************************************************)
(*         *      The Rocq Prover / The Rocq Development Team           *)
(*  v      *         Copyright INRIA, CNRS and contributors             *)
(* <O___,, * (see version control and CREDITS file for authors & dates) *)
(*   \VV/  **************************************************************)
(*    //   *    This file is distributed under the terms of the         *)
(*         *     GNU Lesser General Public License Version 2.1          *)
(*         *     (see LICENSE file for the text of the license)         *)
(************************************************************************)

(** The module reading of the statement report's closure, through functor
    applications, aliases and identity applications ([Mod_impl]'s walk), and
    the view rule that check_closure.mli states. [Check_closure] reads with
    it in the state that has an [earlier] state; a state with none reads as
    [Earlier] does. *)

val lookup_constant :
  Closure_types.state -> Closure_types.view -> Names.Constant.t ->
  (Closure_types.view * Declarations.constant_body) option
(** The declaration of the constant that a term typed in that view uses, and
    the view it is read in: in the public view, the environment's where it
    has a body, else the implementation's where one declares it, else the
    environment's; in the implementation view, the implementation's where
    one declares it, else the environment's. [None] where neither declares
    it. A state with no [earlier] state reads as [Earlier] does, and raises
    [Earlier.Guarded] where that reading does. *)

val lookup_mind :
  Closure_types.state -> Closure_types.view -> Names.MutInd.t ->
  (Closure_types.view * Declarations.mutual_inductive_body) option
(** As [lookup_constant], for an inductive block: in the public view, the
    environment's where it holds the block. *)

val reference_views :
  Closure_types.state -> Closure_types.view -> Names.ModPath.t ->
  Names.GlobRef.Set_env.t * Names.GlobRef.Set_env.t ->
  Names.GlobRef.Set_env.t * Names.GlobRef.Set_env.t
(** [reference_views st declaration_view mp (public, implementation)]: the
    references of the declaration of an object of the module at [mp],
    selected in [declaration_view], split by the view each is read in, as
    the rule of check_closure.mli gives it. Only a reference in the
    implementation view of a declaration read in that view, in a state with
    an [earlier] state, can move to the public view; the pair given is
    returned itself where none moves. *)
