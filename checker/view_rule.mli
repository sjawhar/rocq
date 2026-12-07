(************************************************************************)
(*         *      The Rocq Prover / The Rocq Development Team           *)
(*  v      *         Copyright INRIA, CNRS and contributors             *)
(* <O___,, * (see version control and CREDITS file for authors & dates) *)
(*   \VV/  **************************************************************)
(*    //   *    This file is distributed under the terms of the         *)
(*         *     GNU Lesser General Public License Version 2.1          *)
(*         *     (see LICENSE file for the text of the license)         *)
(************************************************************************)

(** The view rule of the statement report's closure, which
    check_closure.mli states: which view each reference of a declaration
    is read in, and the declaration a term read in a view uses. It reads
    where each module is read with [Module_reading]. [Check_closure] reads
    with it in the state that has an [earlier] state; a state with none
    reads as [Earlier] does. *)

val lookup_constant :
  Closure_types.state -> Closure_types.view -> Names.Constant.t ->
  (Closure_types.view * Declarations.constant_body) option
(** The declaration of the constant that a term typed in that view uses, and
    the view it is read in: in the public view, the environment's where it
    has a body, else the implementation's where one declares it, else the
    environment's; in the implementation view, the implementation's where
    one declares it, else the environment's; in a view [Scope m], the
    declaration that was in scope where the terms of [m] were typed, or the
    implementation's where that has no body. [None] where none declares
    it. A state with no [earlier] state reads as [Earlier] does, and raises
    [Earlier.Guarded] where that reading does. *)

val lookup_mind :
  Closure_types.state -> Closure_types.view -> Names.MutInd.t ->
  (Closure_types.view * Declarations.mutual_inductive_body) option
(** As [lookup_constant], for an inductive block: in the public view, the
    environment's where it holds the block. *)

val reference_views :
  Closure_types.state -> Closure_types.view -> Names.ModPath.t ->
  Names.GlobRef.Set_env.t -> Closure_types.vref list
(** [reference_views st declaration_view mp refs]: the references of the
    declaration of an object of the module at [mp], selected in
    [declaration_view], each with the view it is read in, as the rule of
    check_closure.mli gives it: the public ones first, then those in the
    implementation view, then those in a view [Scope _], each part in the
    order of [GlobRef.Set_env]. A reference read in two views, where the
    rule cannot place the declaration in scope, is in both parts. Only a
    reference of a declaration in the implementation view or in a view
    [Scope _], in a state with an [earlier] state, can take a view other
    than the declaration's. *)
