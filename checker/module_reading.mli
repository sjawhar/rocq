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
    applications, aliases and identity applications ([Mod_impl]'s walk):
    where a module's implementation is read, and whether it is read through
    an application. [View_rule] reads with it in the state that has an
    [earlier] state; a state with none reads as [Earlier] does.

    [Mod_impl]'s walk has three entry points here, each cached for the
    state: [Mod_impl.resolve] ([resolution]), [Mod_impl.implementation]
    ([implementation]) and [Mod_impl.declared] ([declared]). A module path
    has one resolution, [Mod_impl.resolve]'s, and every question of where it
    leads asks it: [Field_owner.resolve_path], and the links that the test
    of whether a module is read through a functor application follows,
    compose it (an application's link is what the walk answers for it, an
    alias's the path its expression names). A path that holds one module
    twice among its prefixes ([Module_gate.refused]) is answered as one the
    walk cannot read. No run-wide cache keeps an answer that rests on a
    taint. The two statement-local tables reuse tainted outermost resolutions
    and fields independent of the computation stack, replaying their first
    refusal and tainting every reader. They are cleared at each statement.

    Every function here runs with no resolution mark active ([resolving]
    of [Closure_types.state] empty): only the nested reads of
    [Mod_impl.resolve]'s walk run under a mark, and they go through this
    module's internal [resolve_in], never through these functions. A call
    that reaches a resolution while a mark is active is an anomaly. *)

val implementation :
  Closure_types.state -> Names.ModPath.t -> Field_index.field_index option Mod_impl.implementation
(** [Mod_impl.implementation] at the path, its structure indexed and
    substituted as the fields of a functor body are; nothing where the walk
    stops or the path is refused. *)

val body_fields : Closure_types.state -> Names.ModPath.t -> Field_index.field_index option
(** The structure of [implementation]: the fields the walk reads at the path
    inside an application. *)

val resolution : Closure_types.state -> Names.ModPath.t -> Mod_impl.resolution
(** [Mod_impl.resolve]'s answer for the module at the path, [No_body] where
    its walk stops or where the path is refused. Within the walk, a nested
    resolution of a path whose resolution is already running answers
    [No_body], and the answer that rests on it is reused within the
    statement only. *)

val fields_of_mp : Closure_types.state -> Names.ModPath.t -> Field_index.field_index
(** The fields of the implementation of the module at the path, as this
    reading reads them. Raises [Not_found] where it cannot read them: an
    unapplied functor, a path no module holds, a path whose resolution or
    implementation is refused, or fields asked for again while they are
    computed. *)

val algebraic : Closure_types.state -> Names.ModPath.t -> bool
(** Whether the module at the path, as [lookup_module_in_impl] gives it, is
    implemented by an expression. *)

val declared : Closure_types.state -> Names.ModPath.t -> Mod_impl.declared
(** [Mod_impl.declared] at the path; [Absent] where the path is refused. *)

val split_path : Names.ModPath.t -> Names.ModPath.t * Names.Id.t list
(** The root of a module path, a library or a functor parameter, and the
    labels from it down to the path. *)

val extend_path : Names.ModPath.t -> Names.Id.t list -> Names.ModPath.t
(** The path the labels give below a module path. *)

val labels_below : Names.ModPath.t -> Names.ModPath.t -> Names.Id.t list option
(** [labels_below m p]: the labels from [m] down to [p], where [p] is [m] or
    lies below it. *)

val lookup_module_in_impl :
  Closure_types.state -> Names.ModPath.t -> Mod_declarations.module_body * Mod_impl.origin Lazy.t
(** The module at the path as this reading reads it: the module the fields
    of its parent declare, else, where those cannot be read, the one the
    walk reads inside an application, else the environment's; beside it,
    where that entry came from ([Mod_impl.origin]): the environment's entry
    has [Mod_impl.environment_origin]'s, a type's text ([Text]) below a
    seal. Raises [Not_found] where none holds it. *)

(** One link of the reading of a module, as its expression names it: an
    alias leads to the path it names, where its entry is the module's own
    or the kernel links it ([Mod_impl.alias_leads]); an application, and an
    alias of a type's text that the kernel does not link, to the module
    [Mod_impl.resolve] says it reaches ([Source]), or is one where
    [Mod_impl.resolve] answers it with a functor body, no body or a stop
    ([Application]); a module that no expression implements leads nowhere. *)
type link = Source of Names.ModPath.t | Application | No_link

val link_of :
  Closure_types.state -> Names.ModPath.t -> origin:Mod_impl.origin ->
  Mod_declarations.module_body -> link
(** [link_of st p ~origin mb]: the link of the module [mb] at [p], an entry
    of that origin. *)

val link : Closure_types.state -> Names.ModPath.t -> link
(** The link of the module at the path, as [lookup_module_in_impl] gives it;
    [No_link] where none holds it. *)

val through_application : Closure_types.state -> Names.ModPath.t -> bool
(** Whether the implementation of the module at the path is read through a
    functor application: the path is at or under one, or its links lead to
    a module that is, or it lies below such a module. A link back to a
    module already followed counts as an application. *)

val copied_field : Closure_types.state -> Names.Constant.t -> Constr.types option
(** The declared type, under its copy's substitution, where the constant
    is a field that a copy of a sealed module's type leaves without a body
    (mod_impl.mli states the rule at [Mod_impl.Functor_body]'s [copy]), read
    in an application of that copy or below one. The substitution binds the
    copy text's own parameters and maps its functor path to the
    application's. Such a field is an assumption: [Check_closure]'s node
    reads the type's dependencies in the copy's public view, beside what the
    hidden implementation reaches, and its union guard keeps the field. *)
