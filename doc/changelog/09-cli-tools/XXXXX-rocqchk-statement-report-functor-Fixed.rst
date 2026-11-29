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
  statements are unchanged. For each theorem that permits an axiom,
  ``rocqchk -compare`` first walks the closure it walked before it read
  functor applications; a permitted, task-declared constant that this
  earlier closure names as an axiom, or such a sealed parameter that it
  cannot read, stays an axiom and is read no further, so an answer that
  passed by resting on such a constant still passes; where that earlier
  walk gives up on a library, it opens no stop. It also builds that
  closure's node for each permitted bodyless constant the current closure
  reaches outside it, so a theorem costs at most the two closures. A
  module that an alias or an identity application reaches is read in the
  body of the application that holds the alias, where one does, as
  ``Print Assumptions`` reads it; where the alias lies under no
  application but the module lies under one, the module is read as
  before, the module just below the application from the environment and
  each module below that from its own fields; where the environment holds
  no module there, or that reading gives up, it is read from its
  implementation. There, as before, a definition the environment gives
  the module stands for the application's body, where
  ``Print Assumptions`` reads the body and can list an axiom or a relaxed
  typing condition of it. A constant that the environment defines in a
  module at or under an application keeps that definition, as in
  ``Print Assumptions``.
  With ``-d statement-report-walk``, each module path read this way prints
  what the walk found and the steps it took, and a path that leads to a
  module implemented by an expression has that module read too, with a
  line of its own
  (`#XXXXX <https://github.com/rocq-prover/rocq/pull/XXXXX>`_,
  by Sami Jawhar).
