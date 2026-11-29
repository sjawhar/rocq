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
  ``rocqchk -compare`` could not read the constant's implementation
  before: the module that declares the constant, followed through its
  aliases and identity applications, ends at a functor application (with
  or without a body, or at a bound or a stop of the walk), or the
  constant lies under such an application and the environment's own
  module at its path gives it no body in its implementation. With
  ``-d statement-report-walk``, each module path read this way prints
  what the walk found and the steps it took
  (`#XXXXX <https://github.com/rocq-prover/rocq/pull/XXXXX>`_,
  by Sami Jawhar).
