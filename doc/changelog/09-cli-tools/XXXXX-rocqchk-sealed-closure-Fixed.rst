- **Fixed:**
  the axioms and relaxed typing conditions that ``rocqchk -compare`` and
  ``rocqchk -statement-report`` find for a constant now include those of
  every declaration of the implementation of each sealed module of the
  answer that the walk reaches (``Module X : T. ... End X.``,
  ``Module X : T := E.``, or an application whose head is or lies in a
  sealed module), and of each module inside it but functors. They also
  include those of each sealed module that the head of an application or of
  an alias on the walked object's path is or lies in, the head read through
  the aliases and applications it names and a functor parameter read as the
  argument bound to it. The kernel checks a sealed module's signature in the
  environment of its whole implementation, so the signature can rest on a
  declaration that no term names. The walk followed terms only, so with a
  signature that gives ``c`` an opaque body, ``h`` the body ``proj1_sig c``
  and ``u : h = 1`` no body, and an implementation whose ``c`` uses
  ``Axiom ax : False``, a proof of ``0 = 1`` from ``M.c`` and ``M.u`` was
  found to rest on no axiom; it now rests on ``M.ax``. A declaration the
  walk reaches under a module whose implementation it cannot read (the
  application of a functor whose body is not a module path), where that
  module is sealed or lies in a sealed one, is now an axiom itself. The
  sealed modules of a library that the answer cannot write (for
  ``-compare``, a pre-checked or shared one; for ``-statement-report``, one
  read from the checker's own library roots) are not walked whole, unless
  the answer writes an alias, an ``Include`` or a functor application of one
  of them or of a module that lies in one. The module that a functor
  application names is now the module the kernel names: an argument is read
  where the application is written, so a functor entered again with its
  arguments in another order no longer reads another argument's module
  (`#XXXXX <https://github.com/rocq-prover/rocq/pull/XXXXX>`_,
  by Sami Jawhar).
