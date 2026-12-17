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
    [Refused { path; prefix }], where [path], the path asked or one of its
    prefixes, has the node of its earlier prefix [prefix]. *)
type admission =
  | Admitted of (ModPath.t * Mod_impl.stored * Mod_impl.stored list) list
  | Refused of { path : ModPath.t; prefix : ModPath.t }

(* A walk's answer, with whether it took a step ([applied]), which it does
   only where it applies a functor, an identity functor included, and
   whether it stopped ([halted]): a stop of the walk ([Mod_impl.Stop]), of
   [resolving] or of a refusal, each answered [No_body]. *)
type walked = { answer : Mod_impl.resolution; applied : bool; halted : bool }

(* Statement-local answers that a taint excluded from the run-wide caches.
   Every hit taints the reading and replays its first refusal, if any. *)
type resolution_entry = { walk : walked; walk_refusal : refusal option }

(* The fields of a module as [Module_reading.fields_of_mp] reads them, and
   the origin of each module they declare ([below]), which [Mod_impl]
   gives: one answer, kept whole. *)
type fields_read = { index : field_index; below : Mod_impl.origin }

type fields_entry = {
  read : fields_read option;
  fields_refusal : refusal option;
  probes : ModPath.Set.t;
}
(* A fields entry met no stack-dependent event. Its probes include every
   fields-cache miss and alias target whose computing membership it tested,
   including probes inherited from nested computations and table hits. It
   is reusable only when no probe is at or below a module being computed. *)

type state = {
  env : Environ.env;
  access : Opaqueproof.opaque -> Opaqueproof.opaque_proofterm;
  mutable fields : fields_read option ModPath.Map.t;
  (* the indexed fields of the implementation of each module
     [Module_reading.fields_of_mp] looked up so far, with the origin of the
     modules they declare, [None] where they cannot be read, each kept only
     where no taint counted while it was computed
     ([Module_gate.keep_unless_tainted]) *)
  mutable earlier_attempts : ModPath.t ModPath.Map.t;
  (* for the state [Earlier] reads with, each module path whose fields it
     computed, or tried to and gave up on, where that computation applied a
     functor, an identity functor included, itself or in a computation
     nested in it ([Earlier.reading_fields]), with the first functor it
     applied: a function of the environment and the path, since a
     computation that gives up again computes the same answer *)
  mutable held_applications : string option ModPath.Map.t;
  (* for the state [Earlier] reads with, each module path that
     [Earlier.reads_application] asked about, with the first module on it,
     itself or an enclosing one, that the environment holds as implemented
     by a functor application, printed as the reason ([None] where there
     is none): a function of the environment and the path, kept so that
     each path is looked up once for all statements *)
  mutable earlier_fields : (field_index * provenance) ModPath.Map.t;
  (* for the state [Earlier] reads with, the indexed fields of each module
     it read and what it keeps beside them ([Earlier.fields_of_mp]), each
     kept only where no taint counted while they were computed *)
  mutable earlier_unreadable : ModPath.Set.t;
  (* for the state [Earlier] reads with, each module path whose fields it
     could not read ([Not_found] from [Earlier.fields_of_mp]), kept only
     where no taint counted while they were computed *)
  mutable admissions : admission ModPath.Map.t;
  (* whether each module path asked so far is read ([Module_gate.refused]),
     a function of the environment and the path, which only the state that
     has an [earlier] state fills *)
  mutable computing : ModPath.Set.t;
  (* the module paths whose fields [Module_reading.fields_of_mp] is
     computing: one asked again while it runs has none there *)
  mutable resolutions : walked ModPath.Map.t;
  (* [Mod_impl.resolve]'s answer for each module path resolved so far, with
     whether its walk applied a functor or stopped, computed while no taint
     counted ([Module_reading.resolution]). Tainted nested answers stay in
     that resolution's [held]; only its outermost answer may enter
     [statement_resolutions]. Only the state that has an [earlier] state
     fills these tables, since the earlier state reads with [Earlier] alone. *)
  mutable statement_resolutions : resolution_entry ModPath.Map.t;
  (* only [Module_reading.walk_of]'s own answers, computed and reused with
     no resolution marks; cleared at each statement, never promoted *)
  mutable statement_fields : fields_entry ModPath.Map.t;
  (* tainted fields, or none where they cannot be read, that met no
     stack-dependent event; cleared at each statement, never promoted to
     [fields] *)
  mutable field_probes : ModPath.Set.t ref option;
  (* the current fields computation's collector; nested computations merge
     their probes into it on every exit *)
  mutable resolving : ModPath.Set.t;
  (* the module paths whose resolution is running
     ([Module_reading.resolve_in]): one asked again while it runs is
     answered [No_body] there *)
  mutable bodies :
    field_index option Mod_impl.implementation ModPath.Map.t;
  (* [Mod_impl.implementation]'s answer for each module path it was asked
     about so far: the structure it reads there inside an application,
     indexed ([body_fields]), the modules the terms read there were typed
     inside ([View_rule.typed_inside]), each argument bound to a
     non-functor parameter they were typed against ([arguments]), and the
     origin of what it reads, which only the state that has an [earlier]
     state fills, as [resolutions]; a function of the environment, the path
     and this state's resolutions, kept only where no taint counted while it
     was computed, asked after the gate, so a refused path has no entry *)
  mutable applications : bool ModPath.Map.t;
  (* whether the implementation of each module path asked about so far is
     read through a functor application, kept only from a computation for
     the path asked that met no taint and no link back to a module it
     followed ([Module_reading.through_application]), which only the state
     that has an [earlier] state fills, as [resolutions] *)
  mutable link_ends : (ModPath.t * ModPath.Set.t) ModPath.Map.t;
  (* [View_rule.link_end]'s answer for each module path it was asked about
     so far and each module its links led through on the way, with the
     modules whose links were followed from there, kept only where no taint
     counted while it was computed and its links met no module twice, which
     only the state that has an [earlier] state fills, as [resolutions] *)
  mutable manifest_reached : (ModPath.t * bool) ModPath.Map.t;
  (* [Module_reading.manifest_reached]'s reading of each module path asked
     about so far: the path its links and the unchecked manifests of
     declared modules' own types it passes lead to, and whether it passed
     such a manifest, kept only where no taint counted while it was
     computed *)
  mutable manifest_targets : ModPath.t option ModPath.Map.t;
  (* [Module_reading.manifest_target]'s answer for each module path asked
     about so far, kept only where no taint counted while it was computed *)
  mutable typed_insides : (bool * ModPath.Set.t) Map.Make(ModPath.Set).t ModPath.Map.t;
  (* [View_rule.typed_inside]'s answer for each module path its reading
     asked about so far, beside the modules the term was typed inside and
     the modules whose links that reading tested from there, kept only where
     no taint counted while it was computed and its links met no module
     twice, which only the state that has an [earlier] state fills, as
     [resolutions] *)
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
  mutable indexes : (Mod_declarations.structure_body * field_index) ModPath.Map.t;
  (* for each module path [View_rule] read a structure at so far, the last
     structure it read there and that structure's index, so that a reading
     that asks again for the structure of a module whose field it read
     before, once for each field and for each module a term of which it
     reads, indexes it once *)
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
  reads_application : bool;
  (* whether the reading that does not enter functor applications reads a
     functor application, an identity application included, in the closure
     of the statements this state serves ([Earlier.reads_application]), the
     one flag the gates that depend on it take; [false] in the earlier
     state, whose nodes are that reading's own *)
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
  (* the arguments of each module expression's latest read in the current
     computation of fields, resolved where their application writes them;
     [Earlier.fields_of_mb] states the update and lifetime invariant *)
  mutable run_steps : int;
  (* the steps ([Mod_impl.step_cost]) of those reads that take arguments,
     one inside the other, since the innermost read that takes none *)
  mutable applied : ModPath.t option;
  (* the first functor the current computation of fields applied, whether
     that read ended with fields or not, itself or in a computation nested
     in it *)
}
(* A reading is changed in place by [Earlier]'s guards, and
   [Earlier.reading_fields] gives back the whole of it on every exit of a
   computation of fields, an exception included. *)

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
  (* the events that exclude answers from run-wide caches: refusals of the
     same-module rule, resolution stops met again while running, answers
     taken that rest on a stop, and links left because their target or a prefix
     is being computed. Statement-table hits also taint the reading, so no run-wide
     cache keeps an answer that rests on one ([Module_gate.keep_unless_tainted]). *)
  mutable stack_events : int;
  (* the stack-dependent taints alone: [Fields_again] refusals and alias
     links left because their target or a prefix is being computed. A
     fields result computed across one never enters a statement table. *)
  mutable refused : refusal option;
  (* the first refusal of the same-module rule since
     [Check_closure.axioms_and_flags] last cleared it ([Module_gate.refuse]):
     -compare fails a theorem whose closure met one *)
}
