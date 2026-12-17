- **Fixed:**
  ``rocqchk -statement-report`` and ``rocqchk -compare`` read the
  implementation of a functor application in the functor's body, as
  ``Print Assumptions`` does. For ``Module FThZ := FTh Z``, where the
  sealed functor ``FTh (X : FT) : ST`` defines ``q := a`` with
  ``Axiom a``, a statement that uses ``FThZ.q`` listed ``FThZ.q`` as its
  axiom; it now lists ``FThZ.a``, and a statement whose application
  reaches no axiom lists none. The walk is the one ``rocqchk -o`` uses,
  started for each module path with nothing read but the fields of the
  libraries and the kept ends of alias chains at their roots, which
  every walk of the environment shares, with its two bounds (64 nested
  applications, 100000 steps) and its stops; where it stops, the
  statement lists the sealed parameter, as before, and the other
  statements are unchanged. The readings around the walk that stop only
  at a module path they have already followed also read no module path
  that holds one module twice among its prefixes (the module the walk
  reads at each prefix, with the applications it is read inside), nor a
  module whose fields they ask for while computing them, which repeats on
  its own path; an honest library holds neither, and a crafted ``.vo``
  whose links lead to paths that grow at each link is refused there, the
  statement listing the sealed parameter. ``rocqchk -compare`` fails a
  theorem whose closures met such a refusal, where nothing else fails it,
  with the reason ``the closure refused the module <path>, whose prefix
  <prefix> holds the same module``, or ``the closure refused the module
  <path>, whose fields it asked for while computing them``. The report,
  and ``rocqchk -compare`` for every theorem, also names every axiom,
  assumption and relaxed typing flag that
  the reading that does not enter functor applications names, except a
  sealed parameter whose implementation the new reading resolves, so it
  never names fewer real assumptions than that reading. This union can
  retain an extra axiom on an honest library: where a prefix cannot be
  read and its declared type gives a sealed alias ``K : S := A``, the
  earlier reading can reach ``A.ax`` through that alias even where the
  implementation is closed. The report keeps that name, and ``-compare``
  fails unless it is permitted. A theorem that
  permits an axiom also uses that reading for a stop: with each functor
  argument bound where its application writes it, so that a functor entered
  again with its arguments in another order no longer captures one; at a
  permitted, task-declared constant that this earlier closure names as an
  axiom, or that the environment declares without a body or does not
  declare, the closure takes the earlier closure's node, reading the
  constant as that closure reads it and never through a functor
  application; where the earlier reading gives up on a constant the
  environment declares without a body or does not declare, or finds no
  declaration of one it does not declare and the earlier closure does not
  name, the constant's declaration stands for it without its body, an
  axiom. So the closure never hides what the earlier reading named at a
  permitted constant. At a permitted constant
  that the earlier closure reached and at which it stops, the closure
  takes the earlier closure's node, except where the walk's step bound
  stands in front of it: the statement then lists the sealed parameter at
  the bound, so a pass can turn into a fail, and a fail into a pass at a
  parameter that an answer can place there, as it could already
  re-implement one. From that node's references on, as everywhere else,
  the verdict follows what the
  new closure names. Where it reads differently from before (an
  application, an alias whose source lies under one, or the declaration
  that the rule below gives a constant or an inductive type of a module
  outside those a term was typed inside), a verdict can go either way: from
  pass to fail where it names an axiom or a flag that the earlier closure
  did not reach, in a term or in the declared type of a permitted
  constant; from fail to pass where the earlier closure named an axiom or
  a flag that the comparator refuses and the new closure names none.
  A theorem costs at most the two closures and one node of the earlier one
  for each such constant and view that the current closure reaches outside
  it. A module or a field that a term read in an application's
  implementation names, and that the sealing type hides, such as a
  sibling of the module that names it, is read in that implementation, as
  ``Print Assumptions`` reads it, and so is each module below it on a
  path; it is no longer listed as an axiom under the name the term gives
  it, except where the walk stops on the way. A field of a sealed
  application of a functor declared with no body, with ``Declare Module``
  or in the type of a module declared so, even one a sealing type hides,
  and below a module that type defines as an unsealed structure, an alias,
  or an application of a functor with a body or an expression
  (``Module E. ... End E.``, ``Module E := X``, ``Module E := Mk X``),
  applied as it is or through a functor's
  parameter, is read in the
  functor's type bound to the
  arguments, as ``Print Assumptions`` reads it: a field that type leaves
  without a body stays an axiom, and its type is read; a field that type
  defines is read through that definition. Where such a module is a sealed
  structure (``Module E : ET. ... End E.``), an application of a functor
  declared with no body (directly or through an expression), or an
  application that reaches a module the walk finds in no implementation,
  such as a declared module or a module below one, it is not followed
  there: the field is read in the functor's type as the
  environment holds it, where the environment holds that functor, and the
  statement lists the sealed parameter, as before, where it holds none.
  A functor that such a type
  declares with a body or an expression, such as ``Module G := F``, is read
  in that body, or where that expression leads, as ``Print Assumptions``
  reads it, in the statement report and ``rocqchk -compare``; ``rocqchk -o``
  does not follow a module the walk does not find, and reads, counts and
  refuses as before. A
  module that an
  alias or an identity application reaches is read in the body of the
  application that holds the alias, where one does, as
  ``Print Assumptions`` reads it; where the alias lies under no
  application but the module lies below an application whose functor's
  body the walk reads, or cannot read, or below a module of such a body,
  the module is the one the environment declares, found without taking a
  module of an application's body as the walk reads it, only as the
  environment holds it: the module just below the outermost such module
  from the environment, and each module below that from its
  enclosing module's own fields, or from the environment where that
  module is an expression or does not declare it; where the environment
  holds no module there, it is read from its implementation. There a
  definition the environment gives the module stands for the
  application's body, where ``Print Assumptions`` reads the body and can
  list an axiom or a relaxed typing condition of it, and a field it
  leaves without a body is read in the application's body. On the way,
  an alias, or an application that reaches another module, such as an
  identity functor's, is replaced by the module the walk says it
  reaches, and the module is read at the path that gives.
  Where a term, or the object it names, is read through an application,
  each object it names is read in the declaration that was in scope where
  the term was typed: in its implementation where the term was typed
  inside the object's module (a proof in a functor's body that rests by
  conversion on the body's own definition of a constant, which the
  sealing type proves with an opaque lemma, lists what that definition
  rests on, as does a proof of a module read through an application on
  the way to it); below such a module, as the modules on the way declare
  it, a sealed or declared module through its type, an alias through its
  target's declaration strengthened, an identity application through its
  target's declaration strengthened, an application through the functor's body or
  declared result type, and a module below a type as that type gives it,
  never through a seal that
  encloses the term (so ``I := Impl A`` in a sealed ``Ms`` is read in
  ``Impl``'s body, whatever ``Ms``'s type says of ``I``); through a
  functor's parameter, as the argument's own public declaration gives it,
  as the argument is declared where the application names it (its seal, its
  target's declaration, its functor's result, its type, or its own body),
  not the parameter's type, even where the argument lies in the module that
  holds the application, or a seal around it, which does not enclose the
  functor's term, redeclares it; where the in-scope reading declares the
  reference without a body, as its public declaration gives it, where that
  has a body or the environment holds the type, as ``Print Assumptions``
  reads it, as for an argument of a functor. Where the walk cannot classify
  the argument's declaration, or the in-scope reading does not declare the
  reference, both that declaration and the environment's are read. Wherever
  a reading entered through a functor application reads a declaration in
  place of an object's implementation, a seal that redeclares it, the
  declaration in scope, or the environment's declaration an out-of-scope
  reference reads, the implementation is read with it, whatever the
  declaration's body, and both are listed, since a manifest or a
  transparent body can reach, through a conversion, a ``let``, a
  beta-redex, an eta-expansion or a match, an axiom or a flag the
  declaration alone does not name; so a proof of ``False`` that a sealing
  type's field hid, opaque or manifest, is no longer passed. Only a
  declaration that is itself the object's implementation, a plain
  structure's own field read where the term was typed inside it, is read
  alone. So for ``Rc : T1 := F Mm``, with ``p := A.x`` in ``F`` and
  ``Mm : TM`` where ``TM`` defines ``x`` while ``Mm``'s implementation of
  ``x`` rests on an axiom, ``Rc.p`` lists both what ``TM`` gives ``x`` and
  that axiom, and a match on a constructor
  of an application lists what the application's type gives the
  constructor. A declaration reached under an alias's or identity
  application's name and under its target's name is listed once, where the
  link holds for that field. The link does not hold where a module's own
  type gives the field a body or an inductive block of its own. The name
  listed is the first name, by user name, that the kernel also uses as
  that object's canonical name, or else the first name. So a module
  ascribed a type can give the name listed where its type declares the
  field for itself (``B : SU := Z``: ``B.N.loop`` and ``Z.N.loop`` are each
  their own canonical name, and the first by user name is listed), and the
  target can where the type makes the field the target's
  (``B : T with Module N := Y``: ``Y.loop`` is listed where the statement
  reaches it, ``B.N.loop`` where it reaches only that). Where the reading that does
  not enter functor applications names two or more names of one
  declaration, each of those names is listed.
  Where the functor an application reaches is a copy of a sealed module's
  type, ``Module N := O.Sub``, with ``O : U`` sealed and ``U`` declaring the
  submodule ``Sub`` in any form (a type of its own, a structure,
  ``Module Sub. Declare Module FF ... End Sub.``, a sealed structure,
  ``Module Sub : US. ... End Sub.``, or a module nested in one of these), and
  its functor ``FF``, the environment holds ``N.FF`` as the abstract functor
  ``U`` writes, with no link to ``O``'s own ``Sub.FF``; the application is
  read through ``O``'s hidden implementation, and each field ``U`` leaves
  without a body is listed as an assumption as well, wherever the report
  reads it in the application or in a module below it, such as a submodule
  of the functor's result type, and whether a term reaches it directly or
  through the hidden body of a sealed functor that holds the application, so
  the report lists no fewer names than a reading that compares ``N.FF`` by
  ``U``'s text, or than ``Print Assumptions`` lists, and fails closed
  whichever reading the term rests on. What such a field's declared type in
  ``U`` names is listed too, with ``FF``'s parameters bound to the
  application's arguments. The
  rule is that a copy needs a sealed owner: (a) a module ascribed a type
  and implemented by a structure, ``O : U``; or (b) a module that is not a
  functor, ascribed a type and implemented by an alias or an application:
  an ascribed application ``R : HT := H Z``, or an ascribed alias or
  identity application ``Na : U := Ou``. Either may sit at top level or
  behind other seals at any depth; the alias that the kernel's
  strengthening makes of a module that a type declares, such as ``Oi.Sub``
  with ``Oi := Id O`` for an ``O`` that is not sealed, has a resolver that
  names its target and is no owner. A functor is no sealed owner, whatever
  type it is ascribed: the walk decides where
  ``Module F : SET := FuncDict`` or ``Gq : FUN := F2 Z`` is declared, as
  for any functor, and then at the functor its alias or application
  reaches, so ``F Nat`` reads ``FuncDict``'s body, as ``Print
  Assumptions`` does. Where the walk follows an alias or an application
  out of a sealed owner, or an application reaches it, as ``Id Na`` does,
  it keeps the owner on the path. A functor with a
  parameter and a body of its own, sealed by its result type, is read
  through, whether that body is a structure or an expression.
  Below a sealed owner, each submodule of its type is held only by a type,
  whichever constructor the text used and whatever the owner's
  implementation gives for it (an ``Include``, an alias, an identity
  application or a hidden sibling, which the walk follows to read the body
  and keeps the owner on the path, also through an identity application of
  the owner or of its ``Sub``), wherever the application is written, and a
  functor in it is a copy, whatever its own entry in that text holds, as
  where ``U`` defines ``Sub.FF`` with a body that ``FF``'s own result type
  seals, unless the text gives it as an alias, with a type or without one,
  that the walk reads as its implementation (below). A functor
  that a declared module, the result type of such a copy, or the result
  type of a functor whose body the walk does not read declares, directly
  or in a submodule, is a copy too (``R.G A`` or ``R.In.G A`` with
  ``R := N.FF Z``, or through an identity application of it), also where
  the copy's hidden implementation links ``R.K`` elsewhere
  (``Module K := Q`` in it): ``R.K.G A`` is decided on that path, a copy,
  and what ``Q.G`` reaches is listed beside it. A direct
  field of a sealed owner whose own entry the walk reads in the environment
  or in an implementation (``Ps.F`` with ``Ps : PT``, ``RS.G`` of an
  ascribed application ``RS : HT2 := H Z``, or ``Nau.FF`` with
  ``Nau : USUB := Ou.Sub``) is not a copy, nor is an unsealed module's own
  functor. An application that is not ascribed is no
  owner, including the application of a functor sealed by its own result
  type whose body the environment holds: below it the walk reads the
  functor's body, and the result type's constructor decides nothing. In
  one test, at each functor on the chain the walk follows to the body it
  reads: follow every link the kernel makes (every link the environment
  holds, and a link a type's text gives where the walk read its target);
  a functor is a copy when its enclosing entry came from a type's text,
  and that text gives no link that ties it to the implementation the walk
  reads; and a
  sealed owner is a module that is not a functor and is ascribed a type,
  but the alias whose resolver names its target. A manifest that a
  declared module's own type writes and that the kernel does not check
  against every implementation of that type binds none: a functor alias,
  typed or not (``Module G := Fs``, ``Module G : FUN := Fs``), makes each
  application of the functor a copy of the declared functor's type; an
  application (``Module Sub : MT := F A`` or ``Module Sub := F A``) that
  reaches a functor's body is a copy of its own type, and one that reaches
  a module, as ``Module Sub : MT := Id Y`` does, is read in its own type,
  so the report lists ``D.Sub.c`` beside what ``Y`` reaches; a typed module
  manifest (``Module K : KT := Y``) leaves each field of ``K`` that ``KT``
  declares without a body a parameter; a structure ascribed a type with a
  body of its own (``Module E : ET. ... End E.``), whose body the kernel
  does not compare with an implementation's, leaves each field of ``E``
  that ``ET`` declares without a body a parameter, its body read for what
  it reaches; and a functor applied below any of
  them, at any depth, through sealed structures, aliases and applications
  of the target, is a copy of its declaration in the type, whose text links
  confirm nothing there. Each is listed beside what the manifest's
  expression reaches; a field that the manifest's type defines is no
  parameter. A declared module that an identity application reaches
  (``Module R := IdU D``) is read in its own type. A statement report
  keeps the report of the reading that does not enter functor
  applications where the statement's closure, as that reading reads it,
  goes through no functor application: that reading tries none, and reads
  no object of a module that the environment holds as an application,
  though the report can name less than ``Print Assumptions`` there. A try
  counts wherever it is and however it ends, an identity application and
  one the reading gives up on included: with
  ``Module F (X : ELT). Definition k := D.Sub.c. End F.`` and
  ``Module R := F A``, the closure of ``R.k`` reads an object of ``R``,
  which the environment holds as the application ``F A``, and the report
  lists ``D.Sub.c`` beside what the manifest reaches. An untyped module
  alias, which the kernel checks, and an untyped identity application,
  which it links, decide the module;
  an identity application whose argument is such a manifest
  (``Module Sub := Id D2.K``) or a module implemented by an application
  (``Module Sub : MT := Id Q`` with ``Module Q := Hq B``) is read as that
  manifest or that application. Each entry the walk reads has an origin: an
  implementation it read, a declared module's own type, the kernel's own
  text of a type where it read no implementation, or what it found below
  a copy; only the first two, and a link the kernel records, are trusted,
  each entry below an untrusted one is untrusted too, and a link that what
  the walk found below a copy writes is never the kernel's. So once the
  walk decides that an application is a copy,
  nothing it found for that application, at any depth below it, confirms
  a link or stands for an implementation; a functor reached through an
  application of a functor declared with no body is read in that
  functor's result type, as ``Print Assumptions`` reads it; and the
  environment's entry below a seal, the sealing type's text, is read as
  its declared type alone, its alias followed only where the kernel links
  it, so where the walk stops below a seal the sealed parameter is listed.
  Where an owner implements a functor that its
  type's text gives as such an alias otherwise, the kernel ties that
  implementation to nothing the text names, and the functor is a copy;
  so is a functor below a submodule that the text links to ``X``
  (``Module Sub := X`` or ``with Module Sub := X``) and the owner
  implements otherwise: the kernel compares the owner's ``Sub`` with the
  text by module type alone, which ties none of its functors to ``X``'s,
  so the walk follows that link only where it reads ``X``'s structure
  there. A
  direct field of a sealed owner whose own entry the walk reads in the
  environment or in an implementation is no copy. The chain goes through
  functor aliases, partial applications and functors an expression
  defines, and the first copy on it decides, so a copy whose hidden
  implementation is ``Module FF := F0`` reads ``F0``'s body as a copy's;
  at each functor it is decided once, at
  its resolved path, in one walk down that path, which reads each module
  in the environment, in the implementation
  the walk read or in a type's text, as the module above it gives, so
  every route the walk follows to it is listed the same way: an alias of
  ``O.Sub``, an alias of ``O`` or of a module that encloses it, a chain of
  such aliases, an identity application, a functor whose parameter is
  bound to it, an ``Include`` of ``O``, nesting in a module or a functor
  body, and the direct ``O.Sub.FF Z`` alike. Where
  the environment holds the applied functor only by a type, with no link to
  any implementation (an
  ``Include`` that copies a bare functor, ``Module N. Include O.Sub. End
  N.``, or an ``Include`` after an identity application or a typed
  parameter), no implementation is read: the field is listed in every
  variant, whether the owner is sealed or not, as ``Print Assumptions``
  lists it. So an answer through such a route is refused though its proof
  rests on no axiom, where the owner is not sealed and where the functor is
  declared directly in a sealed module whose implementation the environment
  holds; so is an answer that rests on a copy's field whose body a seal in
  the type's text hides (``q := 1`` in ``Module In : ST`` of ``U``'s
  ``FF``), which ``Print Assumptions`` finds closed through the owner's
  hidden body; and so is an answer through an application written inside
  a sealed owner's implementation of the owner's own ``Sub`` (given by an
  ``Include``, an alias, an identity application or a hidden sibling, or
  written as a structure), also in the body of a functor declared there or
  as the argument of a functor applied there (``KK := K Sub``):
  the walk reads ``Sub`` in the owner's type, and names the field, though
  the kernel typed the application against the implementation's ``Sub``.
  With ``-d statement-report-walk``, each module path read this way prints
  what the walk found and the steps it took, a path that leads to a module
  implemented by an expression has that module read too, with a line of its
  own, and each application whose functor body the walk reads prints
  whether that functor, or the first functor on the chain the walk followed
  to it that is a copy, is a copy by this rule, and why; each refusal of a
  path that holds one module twice prints a ``same module`` line that names
  the path and its prefix, and fields asked for again while they are
  computed, and an answer taken again that rests on a resolution asked for
  again while it ran, each print a line of their own. On a crafted library
  whose chains of such answers nest deeply, the report now ends: within one
  statement, such an answer, once computed, is taken again rather than
  computed again, except where it depends on what is being computed: a
  resolution nested in another one takes again only what its outermost
  resolution computed, and fields whose computation met, or would now read,
  a module being computed are computed again. With the flag, an answer
  taken again prints a ``held`` line instead of its ``walk`` line.
  Repeated alias-chain reads also reuse their endpoint and the answer to
  whether a term was typed inside a module, asked once for each module.
  Fields that cannot be read are kept as such, under the same rules, so
  the modules below such a module do not read it again. Answers computed
  across a refusal or a cycle are not kept. The bounded implementation
  walks still count and stop as before
  (`#XXXXX <https://github.com/rocq-prover/rocq/pull/XXXXX>`_,
  by Sami Jawhar).
