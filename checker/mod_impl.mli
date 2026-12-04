(************************************************************************)
(*         *      The Rocq Prover / The Rocq Development Team           *)
(*  v      *         Copyright INRIA, CNRS and contributors             *)
(* <O___,, * (see version control and CREDITS file for authors & dates) *)
(*   \VV/  **************************************************************)
(*    //   *    This file is distributed under the terms of the         *)
(*         *     GNU Lesser General Public License Version 2.1          *)
(*         *     (see LICENSE file for the text of the license)         *)
(************************************************************************)

(** What a module's implementation declares, where the environment holds an
    interface instead. See mod_impl.ml. *)

val max_depth : int
(** An application the walk of the module implementations would read
    inside this many nested applications is a stop (mod_impl.ml says
    where): the walk reads applications nested one level less deep at
    most. *)

val max_steps : int
(** The most steps one walk takes (mod_impl.ml says what a step is): a step
    that would go past it is not taken, and is a stop. *)

val step_cost : Names.ModPath.t -> int
(** The steps the walk takes to resolve the functor at this path: one, and
    one for each name in the path after the library or functor parameter it
    starts from. *)

exception Stop of { at : Pp.t; why : Pp.t; steps : int }
(** Raised by [resolve] where its walk stops before it has read an
    implementation it needs: at one of the two bounds above, or at a shape
    that only a crafted library holds (mod_impl.ml lists them). [at] names
    where the walk stopped, [why] says why, and [steps] is how many steps
    the walk had taken. The -o summary's functions below turn it into a user
    error whose text holds [at] and [why]. *)

val defines_constant : Environ.env -> Names.Constant.t -> bool
(** Does the implementation give this constant a body? [false] where it
    declares it as a parameter or an axiom, and where no implementation
    leads to it, so that a caller that reports assumed constants keeps every
    name it is unsure of. A field of a functor application is read in the
    functor's body. Raises a user error where the walk stops before it has
    read an implementation it needs (mod_impl.ml says where). *)

val application_axioms :
  Environ.env -> Names.ModPath.t -> Mod_declarations.module_body -> Names.Constant.t list
(** The constants of the implementation of the module at this path, whose
    body is the one given, and of the modules it implements under it, that
    have no body, named under the path: for [Module R := F A] or
    [Module R : T := F A], those F's body declares without one, which are R's
    axioms under the names Print Assumptions prints for them. For an
    application of a functor that has no body, the constants without a body
    in the application's type and in the result type of each functor it
    followed to it, which can be more names than Print Assumptions prints.
    Raises a user error where the walk stops before it has read a body it
    needs (mod_impl.ml says where). *)

(** What the expression that implements a module reaches ([resolve]). *)
type resolution =
  | Module of Names.ModPath.t
  (** A module that is not a functor, whose fields the answer does not
      give: the target of an alias, followed through a chain of aliases to
      the first module that is not an alias or to the first target that no
      implementation leads to; the first module that is not a functor that
      an application reaches with no argument left for it, such as the
      argument of an identity functor, whether an implementation leads to it
      or not (the walk reads that module's own expression too, an alias or
      an application, so that a cycle through it is a stop); or, for a
      module that is not implemented by an expression and that the walk
      finds declared at another path than the one [resolve] was given, such
      as a submodule of an alias's target or of the module an identity
      functor is applied to, that path. Its path is the one the expression
      or the declaration denotes where it is read, not renamed to an
      application that reaches it. *)
  | Functor_body of {
      structure : Mod_declarations.structure_body;
      subst : Mod_subst.substitution;
      copy : Mod_declarations.structure_body option;
    }
  (** The body of the functor an application reaches, followed through
      functor aliases, partial applications and functors an expression
      defines: [structure] is the body as the functor declares it, and
      [subst] holds the substitution of the structure that declares the
      functor, each parameter of the functor bound to its argument, and the
      path the functor is declared at mapped to the path [resolve] was
      given. A functor that the type of a declared module defines,
      [Module G (X : T). ... End G.] in that type, has its type for a body,
      which is read so: there [structure] is that type's structure. Or,
      for a module that is not implemented by an expression and that the
      walk finds declared at the path [resolve] was given, inside the body
      of an application it read on the way, such as a submodule of a
      sealed identity application of an application: [structure] is that
      module's implementation as the body declares it, and [subst] the
      substitution of that body.

      [copy] is the type's text, the result type the environment holds for
      the functor, where the functor this body reaches is a copy of a sealed
      module's type: the environment holds it without a body under a
      module only a type declares, that is, a submodule a sealed owner's
      type declares, whether that type gives the submodule a type of its
      own ([Declare Module Sub : US]) or writes it as a structure
      ([Module Sub. ... End Sub.]), as the environment's entries along the
      functor's path show. Each field that text leaves without a body is
      then named as an assumption wherever the closure reads it in this
      application or a module below it, beside what the implementation
      reaches. It is decided at the functor the walk resolves, so every
      route to that functor gives the same answer. [None] for a functor the
      environment holds with a body (its owner is not sealed), one declared
      directly in a sealed module whose implementation the environment
      holds, one the environment holds nothing at, and for a module that is
      not implemented by an expression. Where the environment holds the
      applied functor only by a type, with no link to an implementation, as
      after an [Include] of a bare functor, the walk reads no body, and the
      field is named in every variant, as Print Assumptions names it. *)
  | No_body
  (** Nothing is read: no implementation leads to the module; it is a
      functor; it is not implemented by an expression and the walk finds it
      declared at the path [resolve] was given, outside every application's
      body; its alias chain ends at a functor; or its application reaches a
      functor declared without a body, with [Declare Module] or in the type
      of a module declared so, or one that no implementation and no such
      type leads to. *)

val resolve : Environ.env -> Names.ModPath.t -> resolution * int
(** What the expression that implements the module at this path reaches,
    and how many steps the walk took. Each call reads with a walk of its
    own, which starts with no step taken and nothing read but the fields of
    the libraries, which every walk of the environment shares since they
    depend on it alone: so its answer depends on the environment and the
    path alone, it takes no step of the -o summary's walk, and a run that
    resolves many paths reads each library's fields once. The modules that
    enclose the path are read as the -o summary reads them. Raises [Stop]
    where the walk stops. *)

(** What [implementation] reads at a module path, as its documentation
    below describes: the structure it reads as the implementation there
    ([struc]), the modules the terms read there were typed inside
    ([inside]), and each argument bound to a non-functor parameter they
    were typed against ([arguments]). *)
type 'a implementation = {
  struc : 'a;
  inside : Names.ModPath.t list;
  arguments : Names.ModPath.t list;
}

val implementation :
  Environ.env -> Names.ModPath.t ->
  (Mod_declarations.structure_body * Mod_subst.substitution) option implementation
(** The structure the walk reads as the implementation of the module at
    this path, with the substitution it reads it under, as [Functor_body]
    gives them, where the walk reads that structure inside an application:
    in the body of the functor an application reaches, or in the
    implementation of the module that is not a functor that an application
    reaches, such as the argument of an identity functor, or in a module of
    either. For an application of a functor declared with no body, with
    [Declare Module] or in the type of a module declared so, applied as it
    is or through a parameter bound to it, the result type of that functor,
    as the walk finds it declared, or as the type of a declared module the
    walk finds declares it, even where a sealing type hides that module, and
    below a module that type defines as an unsealed structure ([Module E.
    ... End E.]), as an alias ([Module E := X]), or as an application of a
    functor with a body or an expression ([Module E := Mk X]; a sealed
    structure, an application of a functor declared with no body, directly
    or through an expression, or one reaching a module the walk finds in no
    implementation, such as a declared module or one below it, is not
    followed there), or else as the environment holds
    it, with each of its parameters bound
    to its argument and its path mapped to the application's; a functor
    such a type declares with a body or an expression, such as an alias of
    a functor, is read as one the walk finds is. [None] elsewhere.
    Beside it, at every depth, the modules whose implementation the terms
    of the structure the walk reads at this path were typed inside, as
    those terms name them, found where the walk finds that structure
    declared, through aliases and applications, and never from the path it
    was given: the module declaring the structure, where the walk reads an
    implementation, and, inside an application, that module both as the
    terms name it and as it is declared, such as [M3.M0.Sub0] and
    [M2.M0.Sub0] for the module [Sub0] of [M2]'s [M0] that [M3 := Id M2]
    reaches, the application, the outermost module below the root (a
    library or a functor parameter), if any, that encloses the declaration
    of the functor whose body or type it is, or of the module the
    application reaches, that module itself under the name the environment
    gives it, and those the structure declaring that functor or module was
    typed inside; outside every application, the outermost module below
    the root that is or encloses the declaring module, such as [Ms] for
    the submodule [Ms.Sub] that [R.Sub := X] reaches in [R := F Ms.Sub];
    none where the walk reads no implementation there. The list can hold a
    library or a
    functor parameter, which the rule of check_closure.mli, which this list
    feeds, leaves out.
    Last, inside an application, each argument bound to a non-functor
    parameter of a functor whose body or result type the walk reads that
    structure in, at this level or an outer one, as denoted where it is
    read, such as [M3.M1] for [X2 : TM0] in [M3.Sub3 := F2 M1]; none outside
    every application. It
    reads with a walk of its own, as [resolve] does, so its answer depends
    on the environment and the path alone. Raises [Stop] where the walk
    stops. *)

(** How an implementation declares a module. *)
type declared =
  | Structure
  (** a structure with no type of its own, [Module K. ... End K.], or a
      module declared with no implementation, whose type is all the walk
      reads of it *)
  | Sealed
  (** a structure under a type of its own, [Module K : KT. ... End K.] *)
  | Alias of Names.ModPath.t
  (** [Module K := N] or [Module K : KT := N]: the path [N] denotes where
      the alias is read *)
  | Expression
  (** an application, or a functor *)
  | Absent
  (** no implementation the walk reads declares it, or the walk stops on
      the way *)

val declared : Environ.env -> Names.ModPath.t -> declared
(** How the implementation that declares the module at this path declares
    it, as the walk finds it, from the path's root down, each module the
    one its enclosing implementation declares (an application read in its
    functor's body, an alias where it leads). It reads with a walk of its
    own, as [resolve] does. *)

val walk_debug_flag : CDebug.flag
(** The [-d statement-report-walk] flag. The resolution walk prints a line
    for each module path it resolves and, below, one for each application it
    reads, [[statement-report-walk] application <path>: <reason>]: whether
    that application's functor is a copy of a sealed module's type (see
    [Functor_body]'s [copy]), and why. *)

val debug_counts : Environ.env -> unit
(** With [-d checker-summary], print how many steps the walk took for this
    environment, against the most it takes (mod_impl.ml says what a step
    is). *)
