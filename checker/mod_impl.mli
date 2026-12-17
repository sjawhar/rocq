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

(** Where a reading took a module's entry, which says what it may stand
    for ([Functor_body]'s [copy] states the rule). It is made here alone,
    by the functions below, so every reader of the statement report takes
    the one origin [Mod_impl] gives an entry. There are four: an
    implementation the walk read, or the environment's entry where no seal
    is above it; a declared module's own type, the only entry it has, which
    Print Assumptions reads too (the type of a module or a functor declared
    with no implementation, that functor's result type read as its
    application's implementation, and a functor parameter's type); the
    kernel's own text of a type where the walk read no implementation (the
    environment's entry below a seal or below a functor parameter), whose
    links are those the kernel made for that very path; and what the walk
    found for an application that is a copy and every entry below it, with
    an unchecked manifest of a declared module's own type in the copy
    decision, whose links are not the kernel's for the path it is read at.
    The first two are trusted; the kernel's own text stands for no
    implementation; what the walk found below a copy stands for no
    implementation of a module below it and confirms no link, but is read
    to add what it reaches. *)
type origin

val trusted : origin -> bool
(** Whether an entry of this origin is the module's own: an implementation
    the walk read or a declared module's own type, not a type's text nor
    what the walk found below a copy or an unchecked manifest. *)

val stands_alone : origin -> bool
(** Whether an entry of this origin decides its module where it stands:
    what the walk found below a copy or below an unchecked manifest, whose
    aliases and applications confirm nothing, so that no reader that
    decides a module follows them ([leads] never does); the walk reads the
    hidden body only to add what it reaches. *)

val root_origin : Names.ModPath.t -> origin
(** The origin of the entry at a path's root: a functor parameter's type
    for a functor parameter, an implementation for a library. *)

val entry_origin : origin -> Mod_declarations.module_body -> origin
(** [entry_origin origin mb]: the origin of an entry of the structure that
    the module [mb], of origin [origin], declares, where [mb] is no
    expression: a declared module's own type for a declared module's
    entries, unless [origin] is untrusted; [origin] for a structure's. Both
    readings (mod_impl.ml and module_reading.ml) give entries their origin
    by it. *)

val beneath : origin -> origin -> origin
(** [beneath above origin]: the origin of an entry of origin [origin]
    found below one of origin [above]: an untrusted origin is never cleared
    below, and the text below a copy or a manifest is never made the
    kernel's own text below. *)

(** A structure ascribed a type, whose body [sealed_body] alone gives. *)
type sealed

(** What an entry is, read by its constructor ([read_entry]): an expression
    (an alias, an application, or a functor's expression), a structure with
    no type of its own, whose type is its implementation ([Plain]: a
    functor's result type for a functor), a structure ascribed a type
    ([Ascribed]), or a module declared with no implementation. *)
type entry =
  | Expr of Declarations.module_expression
  | Plain of Mod_declarations.structure_body
  | Ascribed of sealed
  | Declared_module

val read_entry : Mod_declarations.module_body -> entry
(** The one place of the statement report's readers that reads an entry's
    implementation ([Mod_declarations.mod_expr]): every reader that turns an
    entry into fields or a target reads it here. [Earlier]'s base reading,
    which takes no origin, and the rewrite-rule scan of [-compare]
    (check_compare.ml), which reads an expression without following it,
    read it themselves. *)

val sealed_body : origin -> sealed -> Mod_declarations.structure_body option
(** The body of a structure ascribed a type, for an entry of that origin:
    none for the kernel's own text of a seal, whose body the kernel never
    compared with an implementation, so a reader reads its type instead; the
    body for every other origin, which, below a copy, only adds what it
    reaches. A declared module's own type that writes one is an unchecked
    manifest ([manifest_module]): its body is read to add what it reaches,
    and the closure names the parameter its type leaves without a body. *)

val expression_source : Names.ModPath.t -> Mod_declarations.module_body -> Names.ModPath.t option
(** [expression_source p mb]: the module path the expression of the entry
    [mb] of the module at [p] reads its module from, where the kernel does
    not link [p] to it: an alias's target ([Module C : MT := R.K]) or an
    application's last argument ([Module C2 := IdK R.K]). *)

val kernel_alias : Names.ModPath.t -> Mod_declarations.module_body -> bool
(** [kernel_alias p mb]: whether the entry [mb] of the module at [p] is an
    alias, not of a functor, that the kernel links to its target. *)

val manifest_target :
  origin -> Names.ModPath.t -> Mod_declarations.module_body -> Names.ModPath.t option
(** [manifest_target origin p mb]: the target [Y] where the entry [mb] of
    the module at [p] is a manifest of a declared module's own type that
    the kernel does not link: an alias that is not a functor, written with
    a type, as [Module K : KT := Y] in the result type [UD] of
    [Declare Module DF (Z : ELT) : UD]. The kernel compares an
    implementation of [UD] with it by module type alone
    (kernel/subtyping.ml), so it ties no implementation's [K] to [Y]: a
    field of [K] that [KT] leaves without a body stays a parameter. Where
    the base's closure of the statement reads no functor application, the
    reading follows the manifest as the base does ([leads]),
    so that r-same keeps the base's report; elsewhere the manifest decides
    no module below it, and the closure names that parameter beside what
    [Y]'s field reaches, as Print Assumptions reads it
    ([Module_reading.manifest_fields]). *)

val manifest_sealed_body :
  origin -> Names.ModPath.t -> Mod_declarations.module_body ->
  Mod_declarations.structure_body option
(** [manifest_sealed_body origin p mb]: the body of the structure where the
    entry [mb] of the module at [p] is one ascribed a type with a body of its
    own, [Module E : ET. ... End E.], that a declared module's own type
    writes and the kernel does not compare with an implementation's. Where
    the base's closure of the statement reads a functor application, the
    walk reads it in its type, whose fields without a body are the
    parameters the closure names, and the body is what they reach
    ([Module_reading.sealed_reach]). *)

val read_sealed :
  route:bool -> origin -> Names.ModPath.t -> Mod_declarations.module_body -> sealed ->
  Mod_declarations.structure_body option
(** [read_sealed ~route origin p mb sealed]: the body that a reading whose
    statement's r-same flag is [route] reads for the structure that the
    entry [mb] of the module at [p] ascribes a type ([sealed_body]), and
    none, so that the reading reads the type, where [route] holds and the
    structure is ascribed a type with a body of its own,
    [Module E : ET. ... End E.], that a declared module's own type writes
    and the kernel does not compare with an implementation's (rule 4). The
    walk decides the same way. *)

val leads :
  route:bool -> origin -> Names.ModPath.t -> Mod_declarations.module_body -> bool
(** [leads ~route origin p mb], the link test: whether the alias that the
    entry [mb] of the module at [p], of that origin, writes leads to its
    target, for a reading whose statement's r-same flag is [route]: where
    the origin is trusted and the entry is no manifest of a declared
    module's own type ([manifest_target]), or where the kernel links it (an
    alias whose resolver makes [p] another name for its target, with no
    type or the type strengthening keeps; a functor that an alias names);
    never for an entry found below a copy, whose resolver is the copied
    functor's. An unchecked manifest also leads where [route] is false: the
    base's closure of the statement reads no functor application, so
    r-same keeps the base's report, and the base follows the manifest. *)

val environment_origin : Environ.env -> Names.ModPath.t -> origin
(** The origin of the environment's entry at the path, which the
    environment takes from the types of the modules above it: the kernel's
    own text below a module whose implementation a type hides (a structure
    ascribed a type, an alias or an application that the kernel does not
    link) and below a functor parameter (its type is the text the argument
    was checked against); below a module the kernel links to another, as
    below that other one; a declared module's own type below a module
    declared with no implementation; an implementation below a library. At
    a root, its [root_origin]. *)

val environment_entry :
  Environ.env -> Names.ModPath.t -> admitted:(unit -> bool) ->
  Mod_declarations.module_body * origin
(** The module the environment holds at the path, with
    [environment_origin]'s origin, for a reading that finds the module in
    no fields it read; where that origin is the kernel's own text of a
    seal, the module that a declared module's own type gives there
    ([declared_entry]), with its origin, if [admitted ()] holds, which the
    statement report's same-module rule decides ([Module_gate]). Raises
    [Not_found] where the environment holds none. *)

(** The text of a copied type ([Functor_body]'s [copy]), indexed once. *)
type copied = {
  bodiless : Constr.types Names.Id.Map.t;
  (** the declared type of each constant the text leaves without a body *)
  below : copied Names.Id.Map.t;
  (** the text of each submodule it declares that is not a functor *)
}

(** A copied type's text ([text]) and the substitution under which the
    application reads it ([text_subst]); [Functor_body]'s [copy] says which. *)
type copy = { text : copied; text_subst : Mod_subst.substitution }

(** What the expression that implements a module reaches ([resolve]). Each
    answer carries the origin of what the walk reached ([answer_origin]),
    so that a reader takes it from the answer and decides it by no rule of
    its own. *)
type resolution =
  | Module of { path : Names.ModPath.t; origin : origin; linked : bool }
  (** A module that is not a functor, at [path], whose fields the answer
      does not give: the target of an alias, followed through a chain of
      aliases to the first module that is not an alias or to the first
      target that no implementation leads to (where a declared module's
      type holds a linked alias at that target, the walk reads that alias
      too, so that a cycle through it is a stop, and still answers the
      target); the first module that is not a functor that an application
      reaches with no argument left for it, such as the argument of an
      identity functor, whether an implementation leads to it or not (the
      walk reads that module's own expression too, an alias or an
      application, so that a cycle through it is a stop); or, for a
      module that is not implemented by an expression and that the walk
      finds declared at another path than the one [resolve] was given, such
      as a submodule of an alias's target or of the module an identity
      functor is applied to, that path. Its path is the one the expression
      or the declaration denotes where it is read, not renamed to an
      application that reaches it. [origin] is that of the module's own
      entry where the walk reads it, or of the environment's entry where
      the walk finds none; [linked] says whether the kernel links each alias
      and identity application the walk followed to it
      ([Mod_subst.mp_is_alias] at the path it is declared at). *)
  | Functor_body of {
      structure : Mod_declarations.structure_body;
      subst : Mod_subst.substitution;
      copy : copy option;
      origin : origin;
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

      [copy] is, where the functor this body reaches is a copy of a sealed
      module's type, that type's indexed text and its substitution. The
      substitution binds that text's own parameters to the arguments and
      maps its functor path to the application's; the implementation can
      use different parameter identities. Where the arguments do not fit the
      text's parameters, which only a crafted library writes, it maps the
      path alone: the copy stands, and a reference through an unbound
      parameter is read as unresolved. Each field the text leaves without
      a body is named as an assumption wherever the closure reads it in this
      application or a module below it. Its declared type is read in the
      copy's public view, beside what the implementation reaches
      ([Module_reading.copied_field]); a field the
      text gives a body that stays visible through the functor's result
      type is not named, and the implementation view reads the owner's
      body for it, which subtyping makes convertible with the type's.

      The rule is: a copy needs a sealed owner. A sealed owner is (a) a
      module ascribed a type and implemented by a structure, [O : U]
      ([Struct]); or (b) a module that is not a functor, ascribed a type
      and implemented by an alias or an application ([Algebraic] with
      [mod_type_alg = Some _]): an ascribed application [R : HT := H Z], an
      ascribed alias or identity application [Na : U := Ou],
      [Aid : U := Id Ou]. Either may sit at top level or behind other seals
      at any depth. A functor is no sealed owner, whatever type it is
      ascribed: the kernel records the alias or the application that
      implements an ascribed functor, [Gf : FUN := Ou.Sub.FF] or
      [Gq : FUN := F2 Z], and the walk decides where that functor is
      declared, as for any functor, and then at the functor its expression
      reaches. The alias that the kernel's strengthening
      makes of a module a type declares, such as [Oi.Sub] with
      [Oi := Id O] for an [O] that is not sealed, keeps that declaration's
      type but its resolver names its target, so it is no owner.
      - Below a sealed owner, each submodule of its type is held only by a
        type, whichever constructor the text used ([Declare Module Sub : US],
        [Module Sub. ... End Sub.], [Module Sub : US. ... End Sub.], or a
        module nested in one), and whatever the owner's implementation
        gives for it: with [Na : U], [Na.Sub.FF] is a copy where [Na]'s
        implementation is [Include Ou], or writes [Module Sub := Ou.Sub],
        [Module Sub := IdS Ou.Sub] or [Module Sub := Hid] with a sibling
        [Hid], also where an identity application reaches [Na] or [Na.Sub]
        ([IdU Na], [IdS Na.Sub]); the walk follows that alias or
        application to read the body, and keeps [Na] on the path.
      - A functor that is a direct field of a sealed owner, declared
        directly in it, is not a copy: [Ps.F] with [Ps : PT], [RS.G] with
        [RS : HT2 := H Z], or [Nau.FF] with [Nau : USUB := Ou.Sub], wherever
        the walk reads the owner's own entry, in the environment or in an
        implementation. An owner that the walk reads in another owner's
        type is held only by a type there, and its functors are copies
        ([RHP_S.Ps.FF Z] with [RHP_S : HT_P := HP Z] and [HT_P] writing
        [Ps : PT]).
      - A functor ascribed a type and implemented by an alias or an
        application is decided where it is declared, as any functor is, and
        then at the functor that its expression reaches: [Gf Z] with
        [Gf : FUN := Ou.Sub.FF], [Ou] not sealed, reads [Ou.Sub.FF]'s body
        and is no copy, while [Gf' : FUN := O.Sub.FF], with [O : U], reaches
        a copy and is one.
      - A functor with a parameter and a body of its own, sealed by its own
        result type, is read through, whether its body is a structure or an
        expression ([G (X : FT) : ST := F X]): the environment holds the
        body.
      - An application that is not ascribed is no owner, including the
        application of a functor sealed by its own result type whose body
        the environment holds: below it the walk reads the functor's body,
        and the result type's constructor decides nothing.
      - A declared module, and an application whose functor is itself a
        copy or has no body that the walk reads (or whose walk stops: it
        fails closed), are held only by a type.
      The one test, at each functor on the chain the walk follows to the
      body it reads: follow every link the kernel makes (every link the
      environment holds, and a link a type's text gives where the walk read
      its target, from an entry of trusted origin, below); a functor is a
      copy when its enclosing entry came from a type's text, and that text
      gives no link that ties it to the implementation the walk reads; and
      a sealed owner is a module that is not a functor and is ascribed a
      type, but the alias whose resolver names its target, as the kernel's
      strengthening makes. The walk reads the
      functor's own entry in a type's text below a sealed owner, in a
      declared module, in an application of a copy or of a functor whose
      body the walk does not read, or below one of these, whatever that
      entry holds, unless the text gives it as an alias, with a type or
      without one, [Module G := Fs] or [Module G : FUN := Fs], and the walk
      reads that same alias as the functor's implementation, in an
      implementation: the text then links it to [Fs], whose path the walk
      tests. A manifest that a declared module's own type writes and that
      the kernel does not check against every implementation of that type
      (kernel/subtyping.ml compares module types alone) binds none: a
      functor alias, typed or not, makes each application of the functor a
      copy of the declared functor's type; an application, [Module Sub :
      MT := F A] or [Module Sub := F A], whose type no module path
      strengthens, is a copy of that type where it reaches a functor's body
      and is read in that type where it reaches a module, through aliases
      and identity applications, as [Module Sub : MT := Id Y] does
      (mod_impl.ml, [manifest_copy] and [application_reaches]); a typed
      module manifest [Module K : KT := Y] leaves each field of [K] that
      [KT] declares without a body a parameter ([manifest_target]); a
      structure ascribed a type with a body of its own,
      [Module E : ET. ... End E.], whose body the kernel does not compare
      with an implementation's, leaves each field of [E] that [ET] declares
      without a body a parameter, its body read for what it reaches
      ([sealed_body]); and a
      functor applied below any of them, at any depth, through sealed
      structures, aliases and applications of the target, is a copy of its
      declaration in the type, whose text links confirm nothing there. Each
      parameter is named beside what the manifest's target reaches where
      the reading passes an unchecked manifest
      ([Module_reading.manifest_fields], [manifest_module]), beside what a
      sealed structure's body reaches ([Module_reading.sealed_reach]), and,
      for a copy's field, beside what the copy's hidden body reaches
      ([Module_reading.copied_field]). The base is the reading
      that does not enter
      functor applications ([Earlier]'s); r-same (check_closure.mli) keeps
      the base's report where the statement's closure, as the base reads
      it, goes through no functor application: the base tries none, and
      reads no object of a module that the environment holds as an
      application. A try it gives up on and an identity application count;
      there the report is the base's, though it can name less than Print
      Assumptions. An untyped module alias,
      which the kernel checks field by field, and an untyped identity
      application, which it links, decide the module, in a declared
      module's own type too; an identity application whose argument is such
      a manifest ([Sub := Id D2.K]) or a module implemented by an
      application ([Sub : MT := Id Q], [Q := Hq B]) is read as that manifest
      or that application. In the copy decision an unchecked manifest of a
      declared module's own type is read as the text below a copy is.
      Each entry the walk reads carries where it took it ([origin]): an
      implementation the walk read, a declared module's own type, the
      kernel's own text of a type where the walk read no implementation, or
      what it found below a copy. The first two are trusted, as a link the
      kernel records is; the other two stand for no implementation, and each
      entry below one stands for none either:
      - Once the walk decides that an application is a copy, nothing it
        found for that application, at any depth below it, confirms a link
        or stands for the implementation of a module below it: the walk
        read there the copied functor's hidden implementation, while the
        kernel typed the application against the copy's text. So each
        module below is read in that text, each functor there is a copy,
        also one that the walk reaches through a link in that hidden
        implementation ([Module K := Q] in it, with [R.K.G] decided on the
        path the application names it by, not at [Q.G]), and the hidden
        implementation's reach is named beside it.
      - A functor that the walk reaches through an application of a
        functor declared with no body is read in that functor's result
        type, a declared module's own type, as Print Assumptions reads it.
      - An entry that the walk finds in the environment alone, below a
        seal, is the sealing type's text: the walk reads it as its
        declared type alone, never through the alias or the body that text
        writes, which says nothing of the functor the implementation binds
        there, and reads no implementation in it ([implementation]); the
        statement report's reading follows such an entry's alias only where
        the kernel links it ([leads]), so where the walk stops below a
        seal, the closure names the sealed parameter, not what the text's
        alias names.
      Where the owner implements the functor otherwise, the kernel ties
      that implementation to nothing the text names (its subtyping compares
      module types only), and the functor is a copy, with the text entry's
      result type as the copied text. A direct field of a sealed owner
      whose own entry the walk reads in the environment or in an
      implementation is no copy. So a
      functor that the owner's type defines with a body that the functor's
      own result type seals ([Module FF (X : FT) : ST. ... End FF.] in [U])
      is a copy: the application's fields have no body in the environment.
      Each field the copy's text leaves without a body for the application
      is named, also one that the text gives a body that a seal in the
      text hides ([q := 1] in [Module In : ST] of [U]'s [FF]): Print
      Assumptions finds it closed through the owner's hidden body, and
      naming it fails closed, a cost beside that of a functor the
      environment holds only by a type (below). So does an application
      written inside a sealed owner's implementation of the owner's own
      [Sub], whether the implementation gives [Sub] by an [Include], an
      alias, an identity application or a hidden sibling, or writes it as a
      structure ([R := Sub.FF Z] written inside
      [Na : U. Include Ou. ... End Na], also in the body of a functor
      declared there and applied outside [Na], or as the argument of a
      functor applied there, [KK := K Sub]): the walk reads [Sub] in the
      owner's type wherever the application is written, so it is a copy and
      its field is named, though the kernel typed it against the
      implementation's [Sub]. A functor is no copy where the walk reads its
      entry in the
      environment, with no seal above it, or in the body the walk read,
      below an application that is not ascribed or below a seal that hides
      the next module, as where the text of its enclosing module's type
      does not declare the functor itself.

      The chain is the one the walk follows through functor aliases,
      partial applications and functors an expression defines: the first
      copy on it decides, since the walk reaches the body only through
      that copy, so a copy whose hidden implementation is
      [Module FF := F0] reads [F0]'s body as a copy's, and a functor that
      is no copy and is defined by the application of one,
      [F (X : FT) := Ni.FF X], is followed to that copy. At each functor
      the walk decides once, at [E.F], the functor's
      resolved path, in one pass down that path from its root (a library or
      a functor parameter), so every route to the functor gives one answer.
      It reads each module's entry in the scope that the module above it
      gives: in the environment from the root down; in the implementation
      the walk read ([w.read]) below an application that is not ascribed,
      and where the environment or a type's text does not hold the next
      label, as a seal hides it; and in the type's text ([mod_type]) below
      a sealed owner or a module held only by a type. A structure with no
      type of its own ([FullStruct], as a library is) is read where its own
      entry is, and an alias or identity application (a [Module] answer)
      takes the kind of its target, whose path the walk reads the same way,
      as does an entry of the environment that the kernel links to another
      module (the alias that strengthening makes, [Bg.O] with [Bg := Big]),
      and an entry of a type's text that the kernel links to another module
      at the path the text declares it at, where the walk read that module's
      structure as the implementation ([Sub] in [U with Module Sub :=
      Ou.Sub]), on every route to the owner: [O : U with Module Sub :=
      Ou.Sub := Ou] reached as [O], as [Oa := O] or as [Id O] alike, since
      the implementation at [O.Sub] is [Ou.Sub] on each. Otherwise a type's
      text that links [Sub] to [X], as
      [Module Sub := X] or [with Module Sub := X], ties none of its functors
      to [X]'s: the kernel compares the owner's [Sub] with the text by
      module type alone, and the owner may implement [Sub] otherwise, so
      [Sub] is read in the text unless the walk read [X]'s structure there.
      In a body the walk did not read, the next module is read in the type
      (failing closed). [E.F] is canonical through aliases, identity
      applications of a module that is not an application, and an
      [Include] of the functor's owner, but it keeps each sealed owner that
      is not a functor, whose own expression, an alias or an application,
      the walk followed, also where an application reaches that module
      with no argument left: with [Na : U := Ou], [Na.Sub.FF], [N.FF] with
      [N := Na.Sub], [R.Sub.FF] with [R := Id Na], and [Aid.Sub.FF] with
      [Aid : U := Id Ou] are read as [Na.Sub.FF] and [Aid.Sub.FF], where
      [Na] and [Aid] are sealed owners, and not as [Ou.Sub.FF]. It also
      keeps each module that a sealed owner's implementation declares by an
      alias or an application ([owned] in mod_impl.ml), also where an
      application reaches that module or that owner: with
      [Oa : UTA. Module Sub := M0. End Oa] and [Ra := Oa.Sub.FF Z], [E.F] is
      [Oa.Sub.FF], not [M0.FF]; with [N := Hid.Sub] in the implementation of
      a sealed [Ohh2], [R := N.FF Z] in it is read at [Ohh2.N.FF], not at
      [Ohh2.Hid.Sub.FF]. Through an
      identity application of an application that is not ascribed
      ([Rgi := J Rgb], [Rgr2 := J3 Rgr]) the walk reads the application's
      functor body as the identity application's own, so [E.F] keeps the
      identity application's path ([Rgi.In.G], [Rgr2.G]), and the identity
      application takes the kind of its target ([Rgb], [Rgr]); through one
      of an ascribed application ([Ars := J3 RS]), [E.F] passes through
      that sealed owner ([RS.G]). Where the walk holds no entry on [F]'s
      path, as on a link's target, it fails closed: [F] is a copy, whose
      text is the result type of [F]'s own entry. [copy] is [None] for a
      module that is not implemented by an expression (the last case of
      [structure] above). Where the environment holds the applied functor
      only by a type, with no link to an implementation, as after an
      [Include] of a bare functor, the walk reads no body, and the field is
      named in every variant, as Print Assumptions names it. *)
  | No_body
  (** Nothing is read: no implementation leads to the module; it is a
      functor; it is not implemented by an expression and the walk finds it
      declared at the path [resolve] was given, outside every application's
      body; its alias chain ends at a functor; or its application reaches a
      functor declared without a body, with [Declare Module] or in the type
      of a module declared so, or one that no implementation and no such
      type leads to. *)

val answer_origin : resolution -> origin
(** The origin of a module below the module an answer is for, whose fields
    the answer gives: the origin the answer carries, and, where the walk
    reads no body, the kernel's own text, which the environment holds
    there. *)

val manifest_module :
  route:bool -> (Names.ModPath.t -> resolution) -> Environ.env -> origin -> Names.ModPath.t ->
  Mod_declarations.module_body ->
  (Names.ModPath.t option * Mod_declarations.module_signature) option
(** [manifest_module ~route resolved env origin p mb]: what the entry [mb] of the
    module at [p] reaches where it is a manifest of a declared module's own
    type that the kernel does not check: [manifest_target]'s target, the
    module that an application such a manifest writes reaches as the walk
    resolves it ([resolved] gives its copy decisions), as [Sub : MT := Id Y]
    reaches [Y] and [Sub : MT := Id D2.K] reaches [D2.K] inside
    [Declare Module D2 : UD2], where it reaches a module and no functor's
    body (one that reaches a body is a copy), or none for a structure
    ascribed a type with a body of its own, [Module E : ET. ... End E.],
    whose body the kernel does not check either and which is read in place;
    with the type the manifest declares, the module type's own text where
    the environment holds it by its name. *)

val resolve :
  route:bool -> (Names.ModPath.t -> resolution) -> Environ.env -> Names.ModPath.t ->
  resolution * int
(** [resolve ~route resolved env mp]: what the expression that implements
    the module at [mp] reaches, and how many steps the walk took, its
    followers taking an alias only where the link test lets them for the
    statement's r-same flag [route] ([leads]). [resolved]
    must be the caller's own answers of [resolve] for [env]. A nested
    resolution must not reuse an answer that depends on the active
    resolution marks of another outermost resolution. The walk asks
    [resolved] of an expression on the path of each functor on the
    chain it follows to the body it reads ([Functor_body]'s [copy]): at
    each expression above that functor that it reads in the environment or
    in an implementation, hidden ones included, at each module of that
    kind on the path to the target of an alias or identity application
    there, and at each module on that path whose entry in a type's text
    the kernel links to another module ([Sub] in
    [U with Module Sub := Ou.Sub]). Before the walk for [mp] enters
    [copy_verdict] for a functor, it has already read, to find that
    functor, the fields of every module along its path, of every hidden one,
    which it keeps in [w.read], or in [w.reached] where an application
    reaches that module with no argument left ([Hid] in [R := Mk Z] with
    [Mk (X : FT) := Hid]), and of every alias or identity target those
    expressions reached. [resolved] answers a path with a walk of its own, which starts
    with an empty [reading] set, so a chain of such nested resolutions
    never meets the [reading] set of the walk that asked it. In a library
    that coqc compiled no such chain leads back to a path whose resolution
    runs: a module names only modules declared before it, through its
    expression and through the links the kernel gives it, so each nested
    resolution asks about modules declared before the one whose walk asked
    it. A crafted library whose resolver makes a module another name for
    an application can lead [copy_verdict] back to [mp] while [mp]'s
    answer is not yet known; the caller then answers [No_body] for [mp]
    there ([Module_reading.resolution]), so the walk fails closed and
    ends. Nested tainted answers stay in that outermost resolution's pass;
    [Module_reading] can reuse its outermost answer within the statement,
    only with no active resolution marks. Each call reads with a walk of
    its own, which starts with no step taken and nothing read but the
    fields of the libraries and the kept ends of alias chains at the roots
    of libraries, which every walk of the environment shares since they
    depend on it alone: but for that stop, its answer depends on the
    environment and the path alone, because the one caller passes
    [resolve]'s own answers, it takes no step of the -o summary's walk, and
    a run that resolves many paths reads each library's fields once and
    follows each such chain once. The
    modules that enclose the path are read as the -o summary reads them.
    Raises [Stop] where the walk stops. *)

(** What [implementation] reads at a module path, as its documentation
    below describes: the structure it reads as the implementation there
    ([struc]), the modules the terms read there were typed inside
    ([inside]), each argument bound to a non-functor parameter they were
    typed against ([arguments]), and the origin of what it reads
    ([origin]). *)
type 'a implementation = {
  struc : 'a;
  inside : Names.ModPath.t list;
  arguments : Names.ModPath.t list;
  origin : origin;
}

val no_implementation : 'a option implementation
(** What [implementation] answers where the walk reads nothing. *)

val implementation :
  route:bool -> (Names.ModPath.t -> resolution) -> Environ.env -> Names.ModPath.t ->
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
    functor with a body or an expression ([Module E := Mk X]) or of a
    functor declared with no body, read in that functor's result type (a
    sealed structure, or an application reaching a module the walk finds in
    no implementation, such as a declared module or one below it, is not
    followed there), with each of its parameters bound to its argument and
    its path mapped to the application's; never the environment's entry of
    a functor below a seal, the kernel's own text of a type, which stands
    for no implementation ([origin]); a functor such a declared type
    declares with a body or an expression, such as an alias of a functor,
    is read as one the walk finds is. [None] elsewhere. Its origin is that
    of what the walk read, a functor's declared result type being a
    declared module's own type, and an entry below a copy being what the
    walk found below a copy: the walk takes the copy decisions of the
    caller's answers ([resolved], as [resolve] does), in every reading of
    an application it makes.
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
    every application. It reads with a walk of its own, as [resolve] does,
    so its answer depends on the environment, the path and [resolved]
    alone. Raises [Stop] where the walk stops. *)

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

val declared : route:bool -> Environ.env -> Names.ModPath.t -> declared
(** How the implementation that declares the module at this path declares
    it, as the walk finds it, from the path's root down, each module the
    one its enclosing implementation declares (an application read in its
    functor's body, an alias where it leads). An alias is [Alias] only
    where it leads for a reading whose statement's r-same flag is [route]
    ([leads]), else [Sealed]. It reads with a walk of its own, as
    [resolve] does. *)

(** A module that a loaded library stores, as the environment holds it or
    as a stored entry holds it, never one a reading built by substitution or
    strengthening. Only the functions below make one, so the readings that
    compare stored modules by physical equality ([node]'s answers in
    [Module_gate.refused], [Earlier.fields_of_mp]'s origins) compare
    values that a library holds. *)
type stored = private Mod_declarations.module_body

val stored_in_env : Environ.env -> Names.ModPath.t -> stored
(** The module the environment holds at the path. Raises [Not_found]. *)

val stored_modules : stored -> stored Names.Id.Map.t
(** The modules, by label, of the structure that a reading of the stored
    module reads: its implementation for a sealed structure, its type
    otherwise; the first of a label where the structure repeats one, as
    Print Assumptions reads it. *)

val stored_type_modules : stored -> stored Names.Id.Map.t
(** The modules, by label, of the stored module's type (the result type of
    a functor), the first of a label where it repeats one. *)

val node : Environ.env -> Names.ModPath.t -> (stored * stored list) option
(** The module the walk reads at this path, in a walk of its own that reads
    no answer of [resolve], so its answer depends on the environment and the
    path alone: where it finds the module, from the path's root down, as
    [declared] finds it, or else in the type of a module declared with no
    implementation above it, the stored module it reads there, as the entry
    of the implementation that declares it or of that declared module's
    type, and the stored module of each application the walk reads it
    inside, the innermost first, at most [max_depth]; [None] where it finds
    none, or stops on the way. The statement report reads no path that
    holds one node twice among its prefixes ([Module_gate]): a library that
    coqc compiled holds none, and a crafted one whose links lead a module
    back into itself does. The [-o] summary never asks it. *)

val walk_debug_flag : CDebug.flag
(** The [-d statement-report-walk] flag. The resolution walk prints a line
    for each module path it resolves and, below, one for each application
    whose functor body it reads, [[statement-report-walk] application
    <path>: <reason>]: whether that functor, or the first functor on the
    chain the walk followed to it that is a copy, is a copy of a sealed
    module's type (see [Functor_body]'s [copy]), and why: where the walk
    read its entry (the environment, the implementation of a module that
    the walk read, or the type of a sealed owner or of a module held only
    by a type), and the module whose entry decided it, with its kind. An
    application that reaches a module that is not a functor, such as an
    identity application, one of a functor with no body, and one where the
    walk stops print no such line. *)

val debug_line : string -> Names.ModPath.t -> (unit -> string) -> unit
(** [debug_line kind mp why]: with [-d statement-report-walk], the line
    [[statement-report-walk] <kind> <mp>: <why ()>], printed whole; [why]
    is called only with the flag. *)

(** The readers that give a module's origin: of its body, the resolution
    reading ([resolve]'s [Functor_body]) and the fields reading (the fields
    a walk reads for an application); of its entry, the statement report's
    lookup ([Module_reading.lookup_module_in_impl]) and the walk's own. *)
type reader = Resolution_reading | Fields_reading | Lookup_reading | Walk_reading

exception Self_check of string
(** A module whose origin two readers give differently, with the text
    [<module path> is <origin> to <reader> and <origin> to <reader>]. *)

val check_origin : route:bool option -> Names.ModPath.t -> reader -> origin -> unit
(** [check_origin ~route mp reader origin]: where the test sets
    [COQ_TEST_SUITE_STATEMENT_REPORT_SELFCHECK=1], the origin [reader] gives
    the module at [mp], read for the r-same flag [route], is compared with
    the other reader's of the same part of that module for the same flag,
    and raises [Self_check] where they differ; nothing else. Nothing is
    compared with [-d statement-report-walk]. *)

val self_check_count : unit -> int option
(** How many modules two readers gave an origin to, where the test sets the
    switch; [None] where it does not. *)

val debug_counts : Environ.env -> unit
(** With [-d checker-summary], print how many steps the walk took for this
    environment, against the most it takes (mod_impl.ml says what a step
    is). *)
