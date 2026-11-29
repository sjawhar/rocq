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
  statements are unchanged. ``rocqchk -compare`` keeps a sealed parameter
  of an application that the config permits and the task declares as an
  axiom, and does not read its implementation, so an answer that passed by
  resting on such a parameter still passes. The stop holds exactly where
  (1) the module that declares the constant, followed through its aliases
  and identity applications, ends at a functor application (with or
  without a body, or at a bound or a stop of the walk); where (2) a strict
  prefix of that module's path, followed the same way, ends at one and
  the environment's own module at the path gives the constant no body (a
  declared module, a module implemented by an application, no module, or
  a missing or bodyless field); or where (3) that module is implemented
  by an alias or an identity application whose module lies under an
  application whose body does not hold the alias, and the environment
  holds no module at that module's path. An environment module that an
  alias or an identity application implements does not meet (2): the
  walk follows it to the target's constant and decides there. The
  constant may be one that the environment does not hold, a field that a
  sealed module of a pre-checked or shared library hides: it then stays
  an axiom that reaches nothing, as before.
  These are the places where ``rocqchk -compare`` could not read the
  constant's implementation before. A module that an alias or an identity
  application reaches under an application is read, where the alias or
  the identity application lies outside that application's body, as the
  environment holds it (as before), the interface that code outside every
  sealed scope sees; where the environment holds no module at that path,
  and inside that body, from the module's implementation.
  With ``-d statement-report-walk``, each module path read this way prints
  what the walk found and the steps it took, and a path that leads to a
  module implemented by an expression has that module read too, with a
  line of its own
  (`#XXXXX <https://github.com/rocq-prover/rocq/pull/XXXXX>`_,
  by Sami Jawhar).
