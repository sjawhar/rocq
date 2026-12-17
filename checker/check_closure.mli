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

val print : Environ.env -> (Opaqueproof.opaque -> Opaqueproof.opaque_proofterm) ->
  Statement_requests.request list -> unit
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
    replaced by an independent signature proof.

    The view rule. Where an application is read, that is where the module
    of a declaration read in the implementation view, or the module of a
    constant or an inductive block it names, is read through a functor
    application (at or under one, or an alias or an identity application,
    or a chain of them, whose source lies at or under one, or a module
    below such an alias, as [C.x] for [C := R.Sub] with [R := F A] and
    [Sub := X] in [F]'s body), the view of that reference follows from the
    modules the term was typed inside. They are found from where the term
    is declared, followed through aliases and applications to the module
    that declares it, never from the path the walk took: that module, under
    the name the walk reads it at, the module declaring it, read inside an
    application both as the term names it and as it is declared (a term of
    [M2]'s [M0.Sub0] read through [M3 := Id M2] was typed inside [M3.M0]),
    and, for a term read outside every application, the outermost module
    below the root that is or encloses the declaring module, or, for a term
    of a functor's body, the application, the outermost module below the
    root that encloses the functor's declaration, the module an application
    reaches, and the modules the structure declaring the functor was typed
    inside; with
    each of these, the module its aliases and identity applications lead
    to at their end; a library or a functor parameter is none of them. The
    term was typed inside the module [p] of a reference where [p] is one of
    them or lies below one, each module on the way down taken as the
    implementation that declares it does: a structure with no type of its
    own, a declared module, a module the walk finds in no implementation,
    and a module that encloses the term are seen; an alias or an identity
    application is seen as the module it leads to, of which the same is
    asked; a structure under a type of its own ([Module K : KT. ... End
    K.]), or an application whose functor's body the walk reads or that
    reads none (a stop of the walk included), is seen through its type, and
    nothing below it was typed inside. It was typed inside [p] too where
    [p] names, through the route that reached the term (the first module
    on [p]'s path whose alias or identity application leads to another
    module, and so on), a module that encloses the term, as [M2.f0] does
    for a term of [M0] read at [M2 : OT0 := M1.Sub1], with [M1 := F1 M0]
    and [Sub1 := X1] in [F1]'s body, or [M1.f0] for [M1 : OT0S := M0] on
    the route; a [p] below none of those modules is asked the same at the
    path that route gives.

    A constant or an inductive block of a module the term was typed inside
    is read in its implementation, even where the environment gives the
    constant a body: the term was typed against that implementation, as a
    term of a functor's body against the body's own definitions, where the
    sealing type can prove one of them with an opaque lemma, and a term of
    [Ms.Sub] reached through [R.Sub := X] in [R := F Ms.Sub] against
    [Ms]'s. So a functor declared in a sealed module keeps the
    implementation of that module's fields, and so does a term read further
    in, in a functor declared in that functor's body or in a module an
    identity application in it reaches. Any other reference takes the
    declaration that was in scope where the term was typed, never the
    final environment's where they differ; a
    seal that encloses the term's own declaration is not in scope for it.
    A reference that a term of a functor's body, or of a functor's result
    type, makes through one of that functor's parameters, read at the
    argument the application binds to it, takes the argument's own public
    declaration, as the argument is declared where the application names it:
    its seal or ascription for a sealed module, its target's declaration for
    an alias or an identity application, its functor's result for an
    application, its type for a declared module, and its own body for a
    plain structure, never the parameter's type; and the implementation is
    read with that declaration, a plain structure's included, since a sealed
    submodule of it can hide a field's implementation behind a manifest
    body, so the report names what each reaches (the implementation rule
    below). That declaration is the
    in-scope reading of the argument, read where the application names it, so
    a seal around the argument that redeclares it, which does not enclose the
    functor's term, is not in scope for it, and is read with the
    implementation. Where the walk cannot classify
    the argument's declaration, or the in-scope reading does not declare the
    reference, it reads that declaration, the environment's and the
    implementation, and names each (fail closed). A
    plain structure's field is its own
    transparent body, which the term rests on, named once, as [Print
    Assumptions] names it.
    For any other reference into a module that encloses the term (one of the
    modules above, or a module above one), that declaration is read below
    the innermost such module on the reference's path. That module is read
    in the implementation its aliases and identity applications lead to,
    which the term was typed inside, where the closure names it through
    them and that implementation can be read; where it cannot, the module
    is read as the environment holds it, which can be the alias's type, a
    seal that encloses the term, and the reference is then read in the
    implementation as well wherever the rule above finds the term was
    typed inside it. A reference that the rule above finds the term was
    typed inside is read so too where the implementation reading of its
    module does not declare it, and the environment's declaration would
    stand for it. Each
    module below it is read as the structure above it declares it: a
    structure with no type of its own as it is; an alias as the type the
    kernel gave it, its target's declaration strengthened; an identity
    application, or another application that reaches a module, as that
    module's own declaration, strengthened, which a module above it gives
    as here, or the environment where no module on its path encloses the
    term; any other application as its type, the functor's result: its
    body, or its declared result type; a sealed structure ([Module K : KT.
    ... End K.]), a declared module and a functor parameter as their type
    gives them. Below a type, each module is read as that type gives it. So
    [Ms.I.f], for [I := Impl A] in a sealed [Ms], is the [f] of [Impl]'s
    body, whatever [Ms]'s type says of [I]; [K.g], for [K : KT] sealed in
    a functor's body, is [KT]'s [g]; and [C.x], for [C := RG.A] with
    [RG := G A] and [G] sealed by [SG], is [SG]'s [A.x]. Where that
    declaration has no body, its proof witness, the implementation, is
    read; each reference it makes is read as one of the term's. Where the
    walk cannot place it (the structure above does not declare a module of
    the path, or the path crosses a functor, or links lead back to a
    module already followed), the reference is read in
    both the environment's declaration and the implementation, and the
    report names what each rests on, which fails closed. A reference into
    no module that encloses the term uses its public declaration where the
    environment gives the constant a body, transparent or opaque, or holds
    the block, as [Print Assumptions] does, and its implementation only
    elsewhere: a term of a functor's body was typed against the
    signatures of the functor's parameters, so it cannot rest on an
    argument's implementation. Where no application is read, a term
    reached from an implementation keeps that view. The stop of
    [axioms_and_flags] takes a node of the earlier reading, which this
    rule does not reach, and asks it in the implementation view where the
    closure reached the constant through the declaration in scope, since
    the reading that does not enter functor applications reads every
    reference of an implementation declaration in that view: the closure
    reads each implementation-view
    reference of that node in the view this rule gives it, the module of
    the node's constant standing for the term's (rows C55 and C56). The
    node the stop builds from a declaration with no body keeps the view of
    each reference its declaration gives (row C48).

    Wherever a reading the walk enters through a functor application (or an
    alias or identity application whose source lies under one) reads a
    declaration in place of an object's implementation -- a seal's
    redeclaration, the declaration in scope, or the final-environment
    declaration an out-of-scope reference reads -- the implementation is
    read with it, whatever the declaration's body, and the report names
    what each reaches. A sealing check compares a field by its type, and a
    manifest or a transparent body can reach, through a conversion, a
    let, a beta-redex, an eta-expansion or a match, an axiom or a flag
    that the implementation rests on and the declaration alone does not
    name; so the declaration read is doubled with the implementation
    whether its body is opaque, transparent or absent. Only a declaration
    that is itself the object's implementation -- a plain structure's own
    field, read where the term was typed inside it -- is read alone, and a
    reference outside every module that encloses the term keeps its public
    declaration, since the term cannot rest on its implementation. Where no
    application is read, the reading that does not enter functor applications
    stays.

    The implementation of a functor application,
    [Module R := F A] or [Module R : T := F A], is F's body with F's
    parameter bound to A, so
    an axiom of that body is named [R.a], as [Print Assumptions] names it;
    an alias, or an identity functor applied to a module, is read through
    that module, its submodules included. A module or a field that a term
    read in an application's implementation names (in the functor's body,
    or in a sealed module an identity application reaches), and that the
    sealing type hides, such as a sibling of the module that names it, is
    read in that implementation as the walk below reads it, as [Print
    Assumptions] reads it, and so is each module below such a module on a
    path; where the walk stops on the way, it stays an axiom, under the
    name the term gives it. A field of a sealed application of a functor
    declared with no body, with [Declare Module] or in the type of a module
    declared so, even one a sealing type hides, below a module that type
    defines as an unsealed structure, an alias, or an application of a
    functor with a body or an expression ([Module E. ... End E.],
    [Module E := X], [Module E := Mk X]) too, applied as it is or through
    a parameter bound to it, is read in that functor's type, with its
    parameters bound to the arguments, as [Print Assumptions] reads it: a
    field that type leaves without a body stays an axiom, and its type is
    read; a field that type defines is read through that definition. Where
    such a module is a sealed structure ([Module E : ET. ... End E.]), an
    application of a functor declared with no body (directly or through an
    expression), or an application that reaches a module the walk finds in
    no implementation, such as a declared module or a module below one, it
    is not followed there: the field is read in the
    functor's type as the environment holds it, where the environment holds
    that functor, and the statement names the sealed parameter, as before,
    where it holds none. A
    functor that such a type declares with a body or an expression, such as
    an alias of a functor, is read in that body, or where that expression
    leads, as [Print Assumptions] reads it. Where
    the alias or the identity application lies in the body of an
    application, that module is read in that body, as [Print Assumptions]
    reads it. Where it lies under no
    application but the module lies below a module whose fields the walk
    below reads from a functor's body, or cannot read (an application, or a
    module in an application's body), the module is the one the environment
    declares; to find it, no module of an application's body is taken as
    the walk below reads it, only as the environment holds it: the module just
    below the outermost such module is the environment's, and each module
    below that is the one its enclosing module's own fields declare, a
    sealed structure's implementation included, or the environment's where
    the enclosing module is implemented by an expression or does not
    declare it. A definition that module gives a field then stands for the
    application's body, and a field it leaves without a body is read as the
    application's, through the walk below; where the environment holds no
    module there, the module is read from its implementation. On the way
    there, an alias, or an application that reaches another module, such
    as an identity functor's, is replaced by the module the walk below says
    it reaches, and the module is the one at the path that gives, read the
    same way.
    This uses the walk of the [-o] summary ([Mod_impl.resolve]), started
    for each module path with nothing read but the fields of the libraries
    and the kept ends of alias chains at their roots (mod_impl.ml's
    [alias_ends]), which every walk of the environment shares: where it
    stops, at an application read inside [Mod_impl.max_depth] nested
    applications, past
    [Mod_impl.max_steps] steps, or at a shape that only a crafted library
    holds, the statement names the sealed parameter, and the other
    statements are not affected. Where no implementation leads to a module,
    that walk also reads a linked alias that a declared module's type holds
    there; mod_impl.ml's [declared_link_at] states that rule, with what the
    read may cost and change. The
    readings around the walk that stop
    only at a module path they have already followed ([Module_reading]'s
    and [Earlier]'s) also read no module path that holds one module twice
    among its prefixes: the module the walk reads at each prefix, with the
    applications it is read inside ([Mod_impl.node]), and, for [Earlier],
    the stored module each prefix reached in its run; nor a module whose
    fields they ask for while they are computing them, which repeats on its
    own path. An honest library holds neither; a crafted one whose links
    lead to paths that grow at each link does, and the reading then answers
    as where the implementation cannot be read, so the statement names the
    sealed parameter, and [rocqchk -compare] fails a theorem whose closure
    met such a refusal ([axioms_and_flags]). With
    [-d statement-report-walk],
    each module path computed this way prints one debug line,
    [[statement-report-walk] walk <path>: <answer>, <n> steps], and a path
    whose answer is a module implemented by an expression has that module
    resolved too, with a line of its own; each application whose functor
    body the walk reads prints one more, [[statement-report-walk]
    application <path>: <reason>], whether that functor, or the first
    functor on the chain the walk followed to it that is a copy, is a copy of a
    sealed module's type, and why (an identity application, an application
    of a functor with no body and a stop print none); each refusal prints
    [[statement-report-walk] same module <path>: <prefix>], fields asked for
    again while they are computed print [[statement-report-walk] fields
    again <path>: they are being computed]. Reusing an answer that rests on
    a resolution stop, or either statement table's answer, prints
    [[statement-report-walk] held <path>: an answer that rests on a stop];
    the report is the
    same with or without the flag. Literal and array terms also
    reach their registered
    primitive type. The flags are the relaxed typing conditions of what
    they reach: [type-in-type], [unsafe-fixpoint], [unchecked-eliminations],
    [assumed-positive], [uip] and [indices-not-mattering]. Statements keep
    request order; axioms and flags are sorted.
    The report never names fewer real assumptions than the reading that does
    not enter functor applications. It names the union of what the reading
    above reaches and every axiom, assumption and flag that reading names,
    except a sealed parameter whose implementation the head's reading
    resolves, where the head names what its implementation reaches in its
    place. That reading is the earlier closure [rocqchk -compare] walks, with
    its guards ([Earlier]: cycles, the reads that take arguments, the budget
    of one computation of fields, and its same-module gate); a constant it names is dropped
    only when the head does not name it and its implementation reading gives
    it a body, and a flag, never a sealed parameter, is always kept.
    This union can keep an extra axiom on an honest library: in
    [C.N.K.c] with [C : T := A], where [Earlier] cannot read [N] and its
    type gives [K : S := A], the environment fallback can follow [K] back
    to [A.c] and name [A.ax], even where [N.K.c]'s implementation is
    closed and [Print Assumptions] names none. The union keeps [A.ax], so
    [-compare] fails unless it is permitted. This naming limit meets no
    refusal of the same-module rule.
    A field that a copy of a sealed module's type leaves without a body is
    an assumption wherever the closure reads it in an application of the
    copy, though the walk reads a body for it there. The node also reads the
    copy text's declared type in its public view, with that text's parameters
    bound to the application's arguments and its functor path renamed to the
    application's. Only the reached field's type is read, beside the
    implementation's type and body.
    [Module N := O.Sub], with [O : U] sealed and [U] writing the functor
    [Sub.FF], holds [N.FF] as the abstract functor [U] writes, with no link to
    [O]'s own [Sub.FF], while an application of [N.FF] reads [O]'s hidden
    implementation. The copy is decided at each functor on the chain the
    walk follows to the body it reads, and the first copy on the chain
    decides; at each functor it is decided once, in one walk down its path
    that reads each module's entry in the
    environment, in the implementation the walk read, or in a type's text,
    as the module above it gives, so every route the walk follows to it
    agrees, the direct [O.Sub.FF Z] included ([Mod_impl.Functor_body]'s
    [copy] states the rule): a copy needs a sealed owner, (a) a module
    ascribed a type and implemented by a structure ([O : U]), or (b) a
    module that is not a functor, ascribed a type and implemented by an
    alias or an application (an ascribed application [R : HT := H Z], an
    ascribed alias or identity application [Na : U := Ou]), at top level
    or behind other seals; the alias that the kernel's strengthening makes
    of a module a type declares has a resolver that names its target, and
    is no owner; the walk follows every link the
    environment holds, and a link a type's text gives where the walk read
    its target in an implementation or in a declared module's type, from
    an entry of trusted origin (below). A
    functor is no sealed owner, whatever type it is
    ascribed: the kernel records the alias or the application that
    implements [Gf : FUN := Ou.Sub.FF] or [Gq : FUN := F2 Z], and the walk
    decides where that functor is declared, as for any functor, and then
    at the functor its expression reaches. The walk keeps a
    sealed owner on the
    path where it follows an alias or an application out of it, also
    where an application reaches it, as [Id Na] does. Below a
    sealed owner, each submodule of its type is held only by a
    type, whichever constructor the text used (a declared module, a
    structure, a sealed structure, or a module nested in one) and whatever
    the owner's implementation gives for it ([Include Ou],
    [Module Sub := Ou.Sub], [Module Sub := IdS Ou.Sub] or a hidden sibling,
    which the walk follows to read the body, keeping the owner on the
    path, also through an identity application of the owner or of its
    [Sub]), wherever the application is written, and a functor in it is a
    copy, whatever its own entry in that
    text holds but a link the text gives it that the walk follows, and
    whatever functor its hidden implementation names; so is a
    functor that a declared module, the result type of such a copy, or the
    result type of a functor whose body the walk does not read declares,
    directly or in a submodule, applied as [R.G A] or [R.In.G A] with
    [R := N.FF Z] or through an identity application of it, also where
    the copy's hidden implementation links [R.K] elsewhere ([Module K :=
    Q] in it): [R.K.G A] is decided on that path, a copy, and what [Q.G]
    reaches is named beside it. A functor that
    is a direct field of a sealed owner whose own entry the walk reads in
    the environment or in an implementation ([Ps.F] with [Ps : PT], or
    [RS.G] of an ascribed application [RS : HT2 := H Z]) is not a copy, nor
    is an unsealed module's own functor. An application that is not
    ascribed is no owner, including the application of a functor sealed by
    its own result type whose body the environment holds: below it the
    walk reads the functor's body, and the result type's
    constructor decides nothing. The one test, at each functor on the chain
    the walk follows: follow every link the kernel makes (every link the
    environment holds, and a link a type's text gives where the walk read
    its target); a functor is a
    copy when its enclosing entry came from a type's text, and that text
    gives no link that ties it to the implementation the walk reads; a
    sealed owner is a module that is not a functor and is ascribed a type,
    but the alias whose resolver names its target, as the kernel's
    strengthening makes. Each entry the walk reads carries its origin
    ([Mod_impl.origin]): an implementation the walk read, a declared
    module's own type, or a type's text where it read no implementation;
    only the first two, and a link the kernel records, are trusted, and
    each entry below one of a type's text is one too. So once the walk
    decides that an application is a copy, nothing it found for that
    application, at any depth below it, confirms a link or stands for an
    implementation; a functor reached through an application of a functor
    declared with no body is read in that functor's result type, as
    [Print Assumptions] reads it; and the environment's entry below a seal,
    the sealing type's text, is read as its declared type alone, its alias
    followed only where the kernel links it, so where the walk stops below
    a seal the closure names the sealed parameter. The kernel's term can
    rest on the abstract
    functor, so the closure names each field [U] leaves without a body as
    an assumption, a field whose body a seal in [U] hides included, in the
    application or a module
    below it, whether a term reaches it directly, through the body of a
    sealed functor that holds the application, or through the reading that
    does not enter functor applications, beside what the hidden
    implementation reaches; the answer fails closed whichever reading the
    term rests on. So on a copy route the closure never names less than
    [Print Assumptions]. It names once a declaration that [Print
    Assumptions] can name under two names (below). Where the environment
    holds the applied functor only by a
    type, with no link to any implementation, as an [Include] of a bare
    functor leaves it ([Module N. Include O.Sub. End N.], or an [Include]
    after an identity application or a typed parameter), no implementation
    is read, and the field is named in every variant, sealed owner or not,
    as Print Assumptions names it. So an answer through such a route is
    refused though its proof rests on no axiom, where the owner is not
    sealed and where the functor is declared directly in a sealed module
    whose implementation the environment holds; so is an answer through an
    application written inside a sealed owner's implementation of the
    owner's own [Sub] (given by an [Include], an alias, an identity
    application or a hidden sibling, or written as a structure), also in
    the body of a functor declared there, or as the argument of a functor
    applied there ([KK := K Sub]): it is a copy, and the field is
    named, though the kernel typed the application against the
    implementation's [Sub]. Where the reading that does
    not enter functor applications gives up through [Not_found] it keeps the
    public declaration and names the sealed parameter, which the
    union keeps (fail closed); where it gives up through [Earlier.Guarded] it
    names nothing there, and the union keeps nothing from it. A name
    stands for the declaration at the path its module's aliases and
    identity applications lead to, of any number of links, each followed
    only where it holds for that field: where the kernel links the module
    or field to its target, or the module's own type leaves the field out
    or without a body. A Const body alone gives no such kernel link. A
    module whose own type gives the field a body of its
    own, or holds its inductive block, keeps it as a declaration of its
    own, which the kernel checked against that type ([B.loop] with
    [B : S := A], where [S] defines [loop], at top level as in a functor's
    body, and [B.N.loop] where [S] defines [N.loop]: the path is read from
    its outermost module down). Names that stand for one declaration are
    named once, where [Print Assumptions] can name the declaration under
    each name. The name kept is the first name, by user name, whose user
    name is its canonical name, or else the first name by user name. So the
    name kept can be an ascribed module's and not the target's: with
    [B : SU := Z] in a functor's body, where [SU] declares [N.loop] without
    a body, [R.B.N.loop] and [R.Z.N.loop] are each their own canonical
    name, and the report keeps [R.B.N.loop], which comes first. Where the
    type makes the field another module's, the field's canonical name is
    that module's: with [B : T with Module N := Y], [R.B.N.loop]'s canonical
    name is [R.Y.loop], and the report keeps [R.Y.loop] where the statement
    reaches it too, and [R.B.N.loop] where it reaches only that name. Where the reading
    that does not enter functor applications names the declaration under
    two or more of the names ([A.loop] and [B2.loop] with [B2 := A]), the
    report keeps each of those names. The
    kernel's canonical name resolves an alias but not an identity
    application, which gives its own fields a fresh canonical name, so a
    declaration reached through a second link, an alias or an identity
    application of a submodule of an identity application, is reached
    under two canonical names that this resolution, not the kernel's,
    tells are one. Where no functor application, an identity application
    included, is read on the way to an alias, the closure reads there the
    module at the end of the alias's chain, as that reading does
    ([Module_reading.fields_of_mp]; rows F596, F597, V10 and V11). So
    where no functor application is read, the report's lines are that
    reading's,
    except where the chain leads back to a module met before on it, to a
    module that is not found, or into a module being read, which only a
    crafted library holds: there the closure reads the alias as it holds
    it. Where an application is read on the way, the closure reads the
    alias as it holds it (row F598); the rule is decided for each alias,
    so one closure can read both ways (row F599).

    The base is the reading that does not enter functor applications
    ([Earlier]). r-same keeps the base's report where the statement's
    closure, as the base reads it, goes through no functor application: the
    base tries none, and reads no object of a module that the environment
    holds as an application. A try counts wherever it is and however it
    ends, an identity application included, and one the reading gives up
    on, taking the module from the environment, included. It is decided
    once for each statement ([Earlier.reads_application] of each object
    that closure reaches), and the head's reading uses that one flag in
    each gate that depends on it: in [Module F (X : ELT). Definition k := D.Sub.c. End F.]
    with [R := F A], the base's closure of [R.k] reads an object of [R],
    which the environment holds as the application [F A], so r-same does
    not bind there, and the report names [D.Sub.c] beside what the
    manifest [Sub : MT := Y] of [D]'s type reaches (row F741). In
    [Module Type UD. Module Sub := Id Y. Module K : MT := Y2. End UD.],
    the base's closure of [(D.Sub.c, D.K.c)] reads an object of [D.Sub],
    which the environment holds as the application [Id Y], linked by the
    kernel or not, so the report names [D.K.c] beside what [Y2] reaches
    (row F747). Where the flag is clear, every gate of the head's reading
    that takes the flag reads as the base does: an unchecked manifest of a
    declared module's own type leads to its target
    ([Mod_impl.leads]) and adds no parameter, so the report is the
    base's (row F699), and a walk that stops still names the sealed
    parameter at the stop (rows S1 to S4), which the earlier reading's
    guard does not name.

    Off copy routes the closure keeps, on purpose, two omissions of the
    reading that does not enter functor applications. In
    each, the declaration that the closure reads gives a field a ground
    definition, one that names no constant, while the declaration that [Print
    Assumptions] reads defines the field from an axiom. [Print Assumptions]
    then names that axiom, and the closure and [rocqchk -compare] name none.
    The rows of misc/statement_report_functor.sh are F51 and F162. F51 reads
    a sealed alias under no application, [C51 : S := RG51.A], of a module of
    the application [RG51 := G243 A5.Sub]: the type of [G243] defines [A.x]
    as [0], and the body of [G243] defines it from the axiom. The closure
    reads the definition that the environment gives [RG51.A], which stands
    for the application's body (the rule above for an alias under no
    application), while [Print Assumptions] reads that body. F162 reads a
    term of a plain sealed module that names [K.g], for a module [K : KT]
    sealed inside that module, where [K] defines [g] as [0] and [KT] defines
    it from the axiom. No application is read, so the closure reads [K]'s
    implementation, as the reading that does not enter functor applications
    reads it, while [Print Assumptions] reads [KT], which the term was typed
    against. Row F376 reads F51's alias as the argument of a functor
    application, through the functor's parameter, and the omission stays
    there: the closure names nothing where [Print Assumptions] names the
    axiom. Row F158 reads F162's shape through an application, and there
    the closure names the axiom, as [Print Assumptions] does. So do rows
    F118 and F209, which read an argument's own manifest definition through
    a functor's parameter: the closure also reads the implementation behind
    that manifest.

    The names on [axiom] and [flag] lines are printed names, not identities:
    the constant [g] of a module [Q] of the library [R.P] and the constant
    [g] of the library [R.P.Q] both print [R.P.Q.g]. No grader may check
    these lines against a permitted list by name; [rocqchk -compare] judges
    each axiom and flag by the object itself ([axioms_and_flags]). *)

(** {6 The closure, for [rocqchk -compare]} *)

type closure_state

val closure_state :
  Environ.env -> (Opaqueproof.opaque -> Opaqueproof.opaque_proofterm) -> closure_state
(** A state the walk's run-wide caches live in; share one across the constants
    of a run. Each report request and [axioms_and_flags] call clears the two
    statement-local tables of tainted, stack-independent answers. *)

val axioms_and_flags :
  closure_state -> ?permitted:(Names.GlobRef.t -> bool) -> Names.Constant.t ->
  (string * Names.GlobRef.t) list * (string * string * Names.GlobRef.t) list
  * Closure_types.refusal option
(** The axioms the constant's proof reaches, each with the name it prints,
    sorted by that name, the relaxed typing flags [(kind, printed
    object, object)] it rests on, sorted by kind and printed name, and the
    first refusal of the same-module rule ([Module_gate]) that a reading of
    its closures met, if one did: a module path that holds one module twice,
    with the prefix that holds the same module ([Same_module]), or a module
    whose fields the reading asked for while computing them
    ([Fields_again]); in the head's walk, in the reading that does not
    enter functor applications, or in that reading's node at the stop. No
    run-wide cache keeps an answer computed while a refusal counted. The
    statement-local tables replay their answers' first refusals, and are
    cleared for each theorem, so every theorem that needs an answer meets
    its refusal in any order. The debug follow-ups of
    [-d statement-report-walk] restore the refusal record they found without
    removing refusals replayed to later ordinary readers.
    [rocqchk -compare] fails a theorem that would pass where one is met. A
    stop of a resolution met again while it runs, and an answer that rests
    on one, are no such refusal.
    An axiom
    or a flag's object is the object itself: two objects that print the
    same name are two entries ([R.P.Q.g] can be the constant [g] of the
    library [R.P.Q] or the constant [g] of a module [Q] of the library
    [R.P]). Each declaration is named once, as the report names it (the
    rule above). Two objects that stand for one declaration are one entry,
    under the name that rule keeps. Where the reading that does not enter
    functor applications names two or more of them, each of those stays an
    entry of its own. A flag of an
    inductive block names its first inductive. The closure is the one the
    statement report walks: through a sealed module's implementation, with
    a bodyless constant, a primitive and a symbol each counting as an
    axiom. With [permitted], the closure that does not enter functor
    applications, with each functor argument bound where its application
    writes it, as [Print Assumptions] binds it (row P59), is walked first, in
    a state of its own, a node whose reading gives up through [Earlier.Guarded]
    counting as none: no axiom, no flag, no reference.
    Then the closure stops at each constant [c] it reaches, in the view [v]
    that reaches it, where [permitted c] holds and either that earlier walk
    names [c] as an axiom, or the environment declares [c] without a body,
    or does not declare it. At such a stop, the earlier state's node for
    [c] in [v], with a body or not, which the earlier walk may not have
    built, stands for [c]'s: [c] is read as that reading reads it, never
    through a functor application, and the walk goes on from the node's
    references, each implementation-view one in the view the rule above
    gives it, with [c]'s module as the term's (rows C55 and C56), so that
    the stop does not read a functor's body where the rule reads a public
    declaration. Where the earlier reading of [c] gives up, or reads no
    declaration of a [c] that the environment does not declare and that
    the earlier walk does not name, [c]'s declaration with no body stands
    for it, an axiom whose type is read: the environment's, or else the one
    this closure reads; where the environment gives [c] a body, [c] is then
    no stop. So the stop never hides what the reading that does not enter
    functor applications read at a permitted constant. The verdict follows from
    this rule; the rows of misc/statement_report_functor.sh named here are
    examples. At a permitted constant that the earlier closure reached and
    at which it stops, the closure takes the earlier reading's node for it,
    except where the walk's bound stands in front of it: the closure then
    names the sealed parameter at the bound, as the report does, so a pass
    can turn into a fail (row C42), and a fail into a pass at a parameter
    that an answer can place there, as it could re-implement one (rows C40
    and C41). From that node's references
    on, as everywhere else, the verdict follows what this closure names.
    Where it reads differently from the earlier reading (an application, an
    alias whose source lies under one, an alias read as it is held where an
    application is read on the way to it (row F598), or the declaration
    the rule above gives a constant or an inductive block of a module
    outside those a term was typed inside: the one in scope where the term
    was typed, or
    the public one, as [Print Assumptions] reads it), a
    verdict can go either way: from pass to fail where this closure names
    an axiom or a flag that the earlier reading did not reach, in a term or
    in the declared type of a permitted constant (rows C30b and C46); from
    fail to pass where the earlier reading named an axiom or a flag that the
    comparator refuses and this closure names none (rows C1 and C4). Row C47
    is not among them: with nothing permitted its theorem fails, naming
    Pre.Shared.bz, which the answer's implementation reaches, so an honest
    answer of that shape fails unless bz is permitted.
    Everything else is read as the statement report reads it. Every theorem
    walks the earlier closure, for the union the report also builds; with
    [permitted] it uses that closure for the stop as well. *)
