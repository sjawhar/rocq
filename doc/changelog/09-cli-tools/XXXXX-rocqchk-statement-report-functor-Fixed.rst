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
  functor applications; at a permitted, task-declared constant that this
  earlier closure names as an axiom, or that the environment declares
  without a body or does not declare, the closure takes the earlier
  closure's node, reading the constant as that closure reads it and never
  through a functor application; where the earlier reading gives up on a
  constant the environment declares without a body or does not declare, or
  finds no declaration of one it does not declare and the earlier closure
  does not name, the constant's declaration stands for it without its
  body, an axiom. So the closure never hides what it read at a permitted
  constant before it read functor applications. An answer that passed
  before fails now through a permitted name only where the walk's step
  bound stands in front of it, the statement then listing the sealed
  parameter at the bound; with no permitted name on its path, it fails
  where the closure reads further than before and ``Print Assumptions``
  lists an axiom there. An answer that failed before passes now in four
  places only: by the fix itself, where the closure reads an application
  and finds no axiom, or only permitted ones that are the task's; at a
  permitted, task-declared constant that the earlier closure reached
  through an alias of an application; at a permitted, task-declared
  constant that only the new closure reaches, through an application it
  reads, where the closure stops and does not read that constant's body;
  and past the walk's step bound, where a permitted sealed parameter stays
  an axiom, as the statement lists it, and an answer can place one there.
  A theorem costs at most the two closures and one node of the earlier one
  for each such constant and view that the current closure reaches outside
  it. A module that an
  alias or an identity application reaches is read in the body of the
  application that holds the alias, where one does, as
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
