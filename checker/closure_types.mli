(************************************************************************)
(*         *      The Rocq Prover / The Rocq Development Team           *)
(*  v      *         Copyright INRIA, CNRS and contributors             *)
(* <O___,, * (see version control and CREDITS file for authors & dates) *)
(*   \VV/  **************************************************************)
(*    //   *    This file is distributed under the terms of the         *)
(*         *     GNU Lesser General Public License Version 2.1          *)
(*         *     (see LICENSE file for the text of the license)         *)
(************************************************************************)

(** The state of the closure that [Check_closure] walks, which the reading
    that does not enter functor applications ([Earlier]) reads and fills as
    well. *)

open Names
open Field_index

(** {6 Implementations hidden by module signatures}

    The report resolves a term in the declaration view that typed it. A public
    declaration uses its environment view; a bodyless public declaration falls
    back to its implementation and then follows that implementation's fields.
    This prevents an independent signature proof from replacing a proof
    witness that depends on a relaxed kernel check. *)

type view =
  | Public
  | Implementation
  | Scope of ModPath.t
  (** [Scope m]: the declaration that was in scope where a term of the
      module at [m] was typed, for a reference into a module that encloses
      that term, read below the innermost such module
      ([Module_reading.reference_views] gives it; check_closure.mli states
      the rule) *)

type vref = view * GlobRef.t

type state = {
  env : Environ.env;
  access : Opaqueproof.opaque -> Opaqueproof.opaque_proofterm;
  mutable fields : field_index ModPath.Map.t;
  (* the indexed fields of the implementation of each module looked up so far *)
  mutable resolutions : Mod_impl.resolution ModPath.Map.t;
  (* [Mod_impl.resolve]'s answer for each module path resolved so far, a
     stop of its walk kept as [No_body] ([resolution]); only the state that
     has an [earlier] state fills it, since the earlier state reads with
     [Earlier] alone *)
  mutable resolving : ModPath.Set.t;
  (* the module paths whose resolution is running ([resolution]): one asked
     again while it runs is answered [No_body] there *)
  mutable bodies :
    field_index option Mod_impl.implementation ModPath.Map.t;
  (* [Mod_impl.implementation]'s answer for each module path it was asked
     about so far: the structure it reads there inside an application,
     indexed ([body_fields]), the modules the terms read there were typed
     inside ([typed_inside]), and each argument bound to a non-functor
     parameter they were typed against ([arguments]), which only the state
     that has an [earlier] state fills, as [resolutions] *)
  mutable applications : bool ModPath.Map.t;
  (* whether the implementation of each module path asked about so far is
     read through a functor application ([through_application]), which only
     the state that has an [earlier] state fills, as [resolutions] *)
  mutable declared : Mod_impl.declared ModPath.Map.t;
  (* [Mod_impl.declared]'s answer for each module path [typed_inside] asked
     about so far, which only the state that has an [earlier] state fills,
     as [resolutions] *)
  mutable scopes : (field_index * bool) option ModPath.Map.t ModPath.Map.t;
  (* for each module [m] and each module path [p] asked about so far, the
     fields of [p] as they were in scope where a term of [m] was typed and
     whether that declaration is [p]'s own implementation (a plain structure
     all the way down), or [None] where they cannot be placed
     ([Module_reading.scoped]), which only the state that has an [earlier]
     state fills, as [resolutions] *)
  mutable public_nodes : node GlobRef.Map_env.t;
  mutable implementation_nodes : node GlobRef.Map_env.t;
  mutable scope_nodes : node GlobRef.Map_env.t ModPath.Map.t;
  (* each object reached so far, keyed by its constant or by the first
     inductive of its block, in the declaration view that typed its use;
     those of a view [Scope m] under [m] *)
  earlier : state option;
  (* the state of the reading that does not enter functor applications
     ([Earlier]), whose fields and nodes are those that reading gives; [None]
     for that state itself *)
  mutable reading : reading;
  (* what [Earlier] is reading, for its guards; it changes only in the
     earlier state, the one [Earlier] reads with *)
  shared : shared;
  (* what a state shares with its [earlier] state *)
}

and node = {
  refs : vref list;
  (* the objects the selected declaration mentions, with the view that
     typed each reference *)
  axiom : bool;
  (* no body: a constant without one, an opaque constant whose body cannot be
     read, or an object neither the environment nor an implementation
     resolves, which is reported rather than left out *)
  flags : (string * GlobRef.t) list;
  (* the relaxed typing conditions the selected object relies on,
     (kind, object); an inductive block's object is its first inductive *)
}

and reading = {
  fields_computed : ModPath.Set.t;
  (* the modules whose fields [Earlier.fields_of_mp] is computing *)
  expressions_read : ModPath.t list ModPath.Map.t;
  (* the modules whose expression [Earlier.fields_of_mb] is reading, each
     with the arguments of its innermost read, resolved where their
     application writes them *)
  run_steps : int;
  (* the steps ([Mod_impl.step_cost]) of those reads that take arguments,
     one inside the other, since the innermost read that takes none *)
}

and shared = {
  mutable gen : int;
  keys : Constr.t array;
  gens : int array;
  (* the cache of [seen] *)
  mutable warned_public : Cset_env.t;
  mutable warned_implementation : Cset_env.t;
  (* the constants whose node, in the public and in the implementation
     view, has warned that their opaque body cannot be read
     ([declaration_node]); a node in a view [Scope _] counts as one in the
     implementation view *)
  entry_budget : int;
  mutable entry_left : int;
  (* the frames and reads that take no arguments one entry into [Earlier]
     may make ([Earlier.entry_budget]), and those the current entry has left
     ([reading_fields]) *)
}
