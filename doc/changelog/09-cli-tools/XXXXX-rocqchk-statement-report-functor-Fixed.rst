- **Fixed:**
  ``rocqchk -statement-report`` and ``rocqchk -compare`` read the
  implementation of a functor application in the functor's body, as
  ``Print Assumptions`` does. For ``Module FThZ := FTh Z``, where the
  sealed functor ``FTh (X : FT) : ST`` defines ``q := a`` with
  ``Axiom a``, a statement that uses ``FThZ.q`` listed ``FThZ.q`` as its
  axiom; it now lists ``FThZ.a``, and a statement whose application
  reaches no axiom lists none. The walk is the one ``rocqchk -o`` uses,
  started anew for each module path, with its two bounds (64 nested
  applications, 100000 steps) and its stops; where it stops, the
  statement lists the sealed parameter, as before, and the other
  statements are unchanged. The report, and ``rocqchk -compare`` for every
  theorem, also names every axiom, assumption and relaxed typing flag that
  the reading that does not enter functor applications names, except a
  sealed parameter whose implementation the new reading resolves, so it
  never names fewer real assumptions than that reading. A theorem that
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
  constructor. A declaration reached
  under an alias's name and under its target's is listed once, under the
  target's.
  Where the functor an application reaches is a copy of a sealed module's
  type, ``Module N := O.Sub``, with ``O : U`` sealed and ``U`` declaring the
  submodule ``Sub``, with a type of its own or written as a structure
  (``Module Sub. Declare Module FF ... End Sub.``), and its functor ``FF``,
  the environment holds ``N.FF`` as the abstract functor ``U`` writes, with
  no link to ``O``'s own ``Sub.FF``; the application is read through ``O``'s
  hidden implementation, and each field ``U`` leaves without a body is
  listed as an assumption as well, wherever the report reads it in the
  application or in a module below it, such as a submodule of the functor's
  result type, and whether a term reaches it directly or through the hidden
  body of a sealed functor that holds the application, so the report lists
  no fewer names than a reading that compares ``N.FF`` by ``U``'s text and
  fails closed whichever reading the term rests on. The copy is decided
  once, at the functor the walk resolves, from the environment's entries
  along its path, so every route the walk follows to it is listed the same
  way: an alias of ``O.Sub``, an alias of ``O`` or of a module that encloses
  it, a chain of such aliases, an identity application, a functor whose
  parameter is bound to it, an ``Include`` of ``O``, nesting in a module or a
  functor body, and the direct ``O.Sub.FF Z`` alike. An unsealed module's
  own functor, which the environment holds with an implementation, and a
  functor declared directly in a sealed module whose implementation the
  environment holds (``Ps : PT`` holding the functor ``F``, ``M := Ps.F Z``),
  are read through that implementation alone and list no such field. Where
  the environment holds the applied functor only by a type, with no link to
  any implementation (an ``Include`` that copies a bare functor,
  ``Module N. Include O.Sub. End N.``, or an ``Include`` after an identity
  application or a typed parameter), no implementation is read: the field is
  listed in every variant, whether the owner is sealed or not, as
  ``Print Assumptions`` lists it. So an answer through such a route is
  refused though its proof rests on no axiom, where the owner is not sealed
  and where the functor is declared directly in a sealed module whose
  implementation the environment holds.
  With ``-d statement-report-walk``, each module path read this way prints
  what the walk found and the steps it took, a path that leads to a module
  implemented by an expression has that module read too, with a line of its
  own, and each application the walk reads prints whether its functor is a
  copy by this rule, and why
  (`#XXXXX <https://github.com/rocq-prover/rocq/pull/XXXXX>`_,
  by Sami Jawhar).
