(************************************************************************)
(*         *      The Rocq Prover / The Rocq Development Team           *)
(*  v      *         Copyright INRIA, CNRS and contributors             *)
(* <O___,, * (see version control and CREDITS file for authors & dates) *)
(*   \VV/  **************************************************************)
(*    //   *    This file is distributed under the terms of the         *)
(*         *     GNU Lesser General Public License Version 2.1          *)
(*         *     (see LICENSE file for the text of the license)         *)
(************************************************************************)

(** The statement report of [rocqchk -statement-report FILE]. *)

type request = {
  req_name : string;  (** a label, printed back as given *)
  req_model : string;  (** the constant whose closure is reported *)
  req_trusted : string option;  (** the constant whose type it must have *)
}

val read_requests : string -> request list
(** One request per line, [<name> <model> [<trusted>|-]], the tokens
    separated by single spaces; a constant is named by the string
    [Names.Constant.to_string] prints. Blank lines and lines starting with [#]
    are skipped. A tab or carriage return on any line is an error.
    @raise CErrors.UserError on any other line. *)

val print : Environ.env -> (Opaqueproof.opaque -> Opaqueproof.opaque_proofterm) ->
  request list -> unit
(** Print the report, one line per message on the feedback channel:

    {v
STATEMENT REPORT
statement <name> <model> <trusted|-> <verdict> <axiom-count> <flag-count>
axiom <name> <constant>
flag <name> <kind> <object>
END STATEMENT REPORT
    v}

    The verdict is [match] when [Definition f := model] ([Polymorphic] when
    the trusted constant is) is accepted for the field [Parameter f : T] of a
    sealing module type, T being the trusted constant's type and universes:
    the model's type is cumulative to T, a needed universe constraint being
    added when it is consistent with the environment (a polymorphic model at
    a monomorphic T is taken at fresh universes; a polymorphic T requires the
    model's universe context to be T's, and adds no constraint). It is
    [universes-differ] when the types need universe constraints the
    environment or T's context refuses, when the universe contexts differ,
    and for every polymorphic model whose universe context has sort variables
    or constraints: elaborating the definition can minimize those, and the
    check does not replay it, so the sealing may still accept such a model.
    It is [mismatch] when the types are not convertible, and otherwise
    [model-missing], [trusted-missing], or
    [not-requested] (no trusted constant).

    The verdict is about the two constants as the kernel stores them.
    Implicit arguments are elaboration data that the kernel never sees, so a
    model declared with maximal implicit arguments reads [match] when its
    type is the statement's. Whether a bare alias [Definition f := model]
    then elaborates depends on the context it is written in, which this
    checker does not see.

    The axioms are the constants
    without a body that the selected proof witness of the model constant's
    body and type reaches. A public term uses a body-bearing declaration in
    the final environment; a bodyless public declaration uses its module
    implementation, and its dependencies continue in that implementation
    view. This keeps an implementation proof's typing conditions from being
    replaced by an independent signature proof. The implementation of a
    functor application, [Module R := F A] or [Module R : T := F A], is
    F's body with F's parameter bound to A, so an axiom of that body is
    named [R.a], as [Print Assumptions] names it; an alias, or an identity
    functor applied to a module, is read through that module, its
    submodules included. A module so reached whose path lies under an
    application is read, where the alias or the identity application lies
    outside that application's body, as the environment holds it, the
    interface that code outside every sealed scope sees, whose fields
    without a body lead to the module's implementation in turn; where the
    environment holds no module at that path, and inside that body, from
    the module's implementation. This
    uses the walk of the [-o] summary ([Mod_impl.resolve]), started anew
    for each module path: where it stops, at an application read inside
    [Mod_impl.max_depth] nested applications, past [Mod_impl.max_steps]
    steps, or at a shape that only a crafted library holds, the statement
    names the sealed parameter, as it does for an application of a functor
    declared with no body, and the other statements are not affected. With
    [-d statement-report-walk], each module path resolved this way prints
    one debug line,
    [[statement-report-walk] walk <path>: <answer>, <n> steps], and a path
    whose answer is a module implemented by an expression has that module
    resolved too, with a line of its own; the report is the same with or
    without the flag. Literal and array terms also reach their registered
    primitive type. The flags are the relaxed typing conditions of what
    they reach: [type-in-type], [unsafe-fixpoint], [unchecked-eliminations],
    [assumed-positive], [uip] and [indices-not-mattering]. Statements keep
    request order; axioms and flags are sorted.

    The names on [axiom] and [flag] lines are printed names, not identities:
    the constant [g] of a module [Q] of the library [R.P] and the constant
    [g] of the library [R.P.Q] both print [R.P.Q.g]. No grader may check
    these lines against a permitted list by name; [rocqchk -compare] judges
    each axiom and flag by the object itself ([axioms_and_flags]). *)

(** {6 The closure, for [rocqchk -compare]} *)

val name_of : Names.GlobRef.t -> string
(** The name an axiom or a flag's object prints, which is not an identity:
    two objects can print the same name. *)

type closure_state

val closure_state :
  Environ.env -> (Opaqueproof.opaque -> Opaqueproof.opaque_proofterm) -> closure_state
(** A state the walk's caches live in; share one across the constants of a
    run. *)

val axioms_and_flags :
  closure_state -> ?permitted:(Names.GlobRef.t -> bool) -> Names.Constant.t ->
  (string * Names.GlobRef.t) list * (string * string * Names.GlobRef.t) list
(** The axioms the constant's proof reaches, each with the name it prints,
    sorted by that name, and the relaxed typing flags [(kind, printed
    object, object)] it rests on, sorted by kind and printed name. An axiom
    or a flag's object is the object itself: two objects that print the
    same name are two entries ([R.P.Q.g] can be the constant [g] of the
    library [R.P.Q] or the constant [g] of a module [Q] of the library
    [R.P]). A flag of an inductive block names its first inductive. The
    closure is the one the statement report walks: through a sealed
    module's implementation, with a bodyless constant, a primitive and a
    symbol each counting as an axiom. With [permitted], it takes one stop
    more, at a sealed parameter of a functor application that [permitted]
    accepts: a constant reached in either view, through an alias as any
    constant is, that has no body in the environment or that the
    environment does not hold, and whose implementation only the body of
    an application gives, is an axiom, and the closure does not read its
    implementation: it walks the environment's declaration of it, as the
    closure does where it cannot read an implementation, and a constant
    that the environment does not hold is an axiom that reaches nothing.
    The stop holds exactly where (1) the module that declares the
    constant, followed through its aliases and identity applications
    ([Mod_impl.resolve]), ends at a functor application (with or without a
    body, or at a bound or a stop of the walk); where (2) a strict prefix
    of that module's path, followed the same way, ends at one and the
    environment's own module at the path gives the constant no body: it is
    a declared module, a module implemented by an application, or no
    module, or its field is missing or has no body; or where (3) that
    module is implemented by an alias or an identity application whose
    module lies under an application whose body does not hold the alias,
    and the environment holds no module at that module's path. An
    environment module that an alias or an identity application implements
    does not meet (2): the closure follows it to the target's constant and
    decides there. These are the places where the closure could not read
    the constant's implementation before it read applications. [permitted]
    is asked only of constants that have no body in the environment or
    that it does not hold. Without [permitted], the closure is the
    statement report's. *)
