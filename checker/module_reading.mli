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

val resolve_path :
  Closure_types.state -> block:bool -> Names.ModPath.t -> Names.Id.t -> Names.ModPath.t
(** [resolve_path st ~block mp lab]: [mp] with each alias and identity
    application on its path replaced by the module it names, repeatedly, to
    the end of a chain, for the field [lab] below [mp] (an
    inductive block where [block] holds). The path is read from its root
    down, each module's own type before its implementation: a module whose
    own type gives the field a body of its own, or holds its inductive block,
    ends the reading, so [B.loop] with [B : S := A], where [S] defines
    [loop], is [S]'s own declaration, and so is [B.N.loop] where [S] defines
    [N.loop], though [B.N] reads as [A.N]. A link is followed where the
    kernel links the module to its target, or the module's own type leaves
    the field out, declares it without a body, or gives it an alias whose
    body and kernel-name delta both link to the target's field. A
    user-written same-label Const body alone gives no such link. A submodule
    that a module's type makes the alias of another module ([with Module N
    := Y]) is read as that module, whether the module links to a target, is
    a structure or is an application. An unsealed structure, whose type is
    its implementation, is read through to the module below it. The result
    is the path at which the field's declaration is declared. A seal that
    leaves the field without a body is seen through as the kernel's own
    strengthening aliases are. A link from a module already followed, which
    only a crafted library holds, ends the reading, and the result is then
    [mp] itself. A module below a path the reading refuses for holding one
    module twice among its prefixes ([Earlier.refuse]) is read as the
    environment declares it, as one below an implementation that cannot be
    read. The
    result is a dedup key, never a name the report prints.
    [Check_closure.named_once] keys each name by it. *)

val copied_field : Closure_types.state -> Names.Constant.t -> bool
(** Whether the constant is a field that a copy of a sealed module's type
    leaves without a body (mod_impl.mli states the rule at
    [Mod_impl.Functor_body]'s [copy]), read in an application of that copy
    or a module below one: such a field is an assumption wherever the
    closure reads it, beside what the hidden implementation reaches.
    [Check_closure]'s node of the constant and [Check_closure.union_closure]
    ask this, the one place where the closure applies that rule. *)
