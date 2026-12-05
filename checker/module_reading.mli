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
    [Earlier] does.

    [Mod_impl]'s walk has three entry points here, each cached for the
    state: [Mod_impl.resolve] ([resolution] in module_reading.ml),
    [Mod_impl.implementation] and [Mod_impl.declared]. A module path has
    one resolution, [Mod_impl.resolve]'s, and every question of where it
    leads asks it: [resolve_path], and the links that the test of whether a
    module is read through a functor application follows, compose it (an
    application's link is what the walk answers for it, an alias's the path
    its expression names). *)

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

val resolve_path : Closure_types.state -> Names.ModPath.t -> Names.ModPath.t
(** [mp] with each alias and identity application on its path replaced by the
    module it names, repeatedly to the end, for a chain of any length: the
    fully resolved path two names of one declaration share where aliases and
    identity applications link them, a seal on the way seen through as the
    kernel's own strengthening aliases are. It is a dedup key, never a name
    the report prints; [Check_closure.named_once] dedups the report's
    declarations by it. *)

val copied_field : Closure_types.state -> Names.Constant.t -> bool
(** Whether the constant is a field that a copy of a sealed module's type
    leaves without a body (mod_impl.mli states the rule at
    [Mod_impl.Functor_body]'s [copy]), read in an application of that copy
    or a module below one: such a field is an assumption wherever the
    closure reads it, beside what the hidden implementation reaches.
    [Check_closure]'s node of the constant and [Check_closure.union_closure]
    ask this, the one place where the closure applies that rule. *)
