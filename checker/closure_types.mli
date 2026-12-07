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
      ([View_rule.reference_views] gives it; check_closure.mli states
      the rule) *)

type vref = view * GlobRef.t

(** What [Earlier] keeps beside the fields of a module it read
    ([Earlier.fields_of_mp]), each a module that a loaded library stores
    ([Mod_impl.stored]): [reached], for the module and for each prefix in
    its run, innermost first, the path and the stored module whose
    structure that reading reached, at the end of its aliases and identity
    applications, a run being the stretch of prefixes each read from the
    fields of the one above it, which a module taken from the environment
    starts; [origins], the stored module that each module of the fields was
    read from, by label: the one at that label in the structure of the
    module's own [reached] module (its implementation for a sealed
    structure, its type otherwise), or, where the fields are those of a
    source strengthened into the module, in the type of the source's
    stored module. *)
type provenance = {
  reached : (ModPath.t * Mod_impl.stored) list;
  origins : Mod_impl.stored Id.Map.t;
}

(** A refusal of the same-module rule ([Module_gate]): [Same_module], the
    path [path] holds the module that its prefix [prefix] holds;
    [Fields_again p], the fields of [p] are asked for while they are being
    computed, so [p] repeats on its own path. *)
type refusal =
  | Same_module of { path : ModPath.t; prefix : ModPath.t }
  | Fields_again of ModPath.t

(** Whether [Module_reading] reads a module path, from the walk node of the
    path and of each of its prefixes ([Mod_impl.node]): [Admitted nodes],
    no node twice, [nodes] being those of the path and its prefixes that
    have one, innermost first, each with its path, as the stored module and
    the stored modules of the applications it is read inside; or
    [Refused r], where a prefix of the path, or the path, has the node of
    an earlier prefix ([r] is a [Same_module] refusal). *)
type admission =
  | Admitted of (ModPath.t * Mod_impl.stored * Mod_impl.stored list) list
  | Refused of refusal

type state = {
  env : Environ.env;
  access : Opaqueproof.opaque -> Opaqueproof.opaque_proofterm;
  mutable fields : field_index ModPath.Map.t;
  (* the indexed fields of the implementation of each module
     [Module_reading.fields_of_mp] looked up so far, each kept only where no
     taint counted while it was computed ([Module_gate.keep_unless_tainted]) *)
  mutable earlier_fields : (field_index * provenance) ModPath.Map.t;
  (* for the state [Earlier] reads with, the indexed fields of each module
     it read and what it keeps beside them ([Earlier.fields_of_mp]), each
     kept only where no taint counted while they were computed *)
  mutable admissions : admission ModPath.Map.t;
  (* whether each module path asked so far is read ([Module_gate.admission]),
     a function of the environment and the path, which only the state that
     has an [earlier] state fills *)
  mutable computing : ModPath.Set.t;
  (* the module paths whose fields [Module_reading.fields_of_mp] is
     computing: one asked again while it runs has none there *)
  mutable resolutions : Mod_impl.resolution ModPath.Map.t;
  (* [Mod_impl.resolve]'s answer for each module path resolved so far whose
     answer rests on no stop of [resolving], a stop of its own walk kept as
     [No_body] ([Module_reading.resolution]; an answer that rests on such a
     stop is kept only until the outermost resolution returns), and was
     computed while no taint counted; only the state that has an
     [earlier] state fills it, since the earlier state reads with [Earlier]
     alone *)
  mutable resolving : ModPath.Set.t;
  (* the module paths whose resolution is running ([resolution]): one asked
     again while it runs is answered [No_body] there *)
  mutable bodies :
    field_index option Mod_impl.implementation ModPath.Map.t;
  (* [Mod_impl.implementation]'s answer for each module path it was asked
     about so far: the structure it reads there inside an application,
     indexed ([body_fields]), the modules the terms read there were typed
     inside ([View_rule.typed_inside]), and each argument bound to a
     non-functor parameter they were typed against ([arguments]), which
     only the state that has an [earlier] state fills, as [resolutions]; a
     function of the environment and the path, asked after the gate, so a
     refused path has no entry *)
  mutable applications : bool ModPath.Map.t;
  (* whether the implementation of each module path asked about so far is
     read through a functor application, kept only from a computation for
     the path asked that met no taint and no link back to a module it
     followed ([Module_reading.through_application]), which only the state
     that has an [earlier] state fills, as [resolutions] *)
  mutable declared : Mod_impl.declared ModPath.Map.t;
  (* [Mod_impl.declared]'s answer for each module path that
     [View_rule.typed_inside] asked about so far, a function of the
     environment and the path, asked after the gate, which only the state
     that has an [earlier] state fills, as [resolutions] *)
  mutable scopes : (field_index * bool) option ModPath.Map.t ModPath.Map.t;
  (* for each module [m] and each module path [p] asked about so far, the
     fields of [p] as they were in scope where a term of [m] was typed and
     whether that declaration is [p]'s own implementation (a plain structure
     all the way down), or [None] where they cannot be placed
     ([View_rule.scoped]), kept only where no taint counted while
     they were computed, which only the state that has an [earlier] state
     fills, as [resolutions] *)
  mutable public_nodes : node GlobRef.Map_env.t;
  mutable implementation_nodes : node GlobRef.Map_env.t;
  mutable scope_nodes : node GlobRef.Map_env.t ModPath.Map.t;
  (* each object reached so far, keyed by its constant or by the first
     inductive of its block, in the declaration view that typed its use;
     those of a view [Scope m] under [m]; each kept only where no taint
     counted while it was computed ([Module_gate.keep_unless_tainted]) *)
  earlier : state option;
  (* the state of the reading that does not enter functor applications
     ([Earlier]), whose fields and nodes are those that reading gives; [None]
     for that state itself *)
  reading : reading;
  (* what [Earlier] is reading, for its guards: [Earlier] changes its
     fields in place, only in the earlier state, the one it reads with *)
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
  mutable fields_computed : ModPath.Set.t;
  (* the modules whose fields [Earlier.fields_of_mp] is computing *)
  mutable expressions_read : ModPath.t list Hashtbl.Make(ModPath).t;
  (* the modules whose expression [Earlier.fields_of_mb] is reading, each
     with the arguments of its innermost read, resolved where their
     application writes them; a table changed in place, each read added on
     entry and removed on exit, so that a lookup sees exactly the reads
     under way, and one table for each computation of fields *)
  mutable run_steps : int;
  (* the steps ([Mod_impl.step_cost]) of those reads that take arguments,
     one inside the other, since the innermost read that takes none *)
}
(* A reading is changed in place by [Earlier]'s guards, each of which gives
   back what it changed on every exit, an exception included. *)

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
  (* the frames and reads that take no arguments one computation of the
     fields of a module in [Earlier] may make ([Earlier.entry_budget]), and
     those the current computation has left ([Earlier.reading_fields]) *)
  mutable taints : int;
  (* the answers no cache may keep: how many refusals of the same-module
     rule a reading met, stops of a resolution met again while it ran, and
     answers taken that rest on such a stop ([Module_reading.resolution]); a
     cache keeps only an answer computed while this count did not change
     ([Module_gate.keep_unless_tainted]) *)
  mutable refused : refusal option;
  (* the first refusal of the same-module rule since
     [Check_closure.axioms_and_flags] last cleared it ([Module_gate.refuse]):
     -compare fails a theorem whose closure met one *)
}
