- **Fixed:**
  the axioms and relaxed typing conditions that ``rocqchk -compare`` and
  ``rocqchk -statement-report`` find for a constant now include those of
  every declaration of the implementation of each sealed module that the
  walk reaches (``Module X : T. ... End X.``, ``Module X : T := E.``, or
  the application of a functor that is one), and of each module inside it
  but functors. The kernel checks a sealed module's signature in the
  environment of its whole implementation, so the signature can rest on a
  declaration that no term names. The walk followed terms only, so with a
  signature that gives ``c`` an opaque body, ``h`` the body
  ``proj1_sig c`` and ``u : h = 1`` no body, and an implementation whose
  ``c`` uses ``Axiom ax : False``, a proof of ``0 = 1`` from ``M.c`` and
  ``M.u`` was found to rest on no axiom; it now rests on ``M.ax``. A
  declaration the walk reaches under a module whose implementation it
  cannot read (a functor application), where that module is sealed or lies
  in a sealed one, is now an axiom itself
  (`#XXXXX <https://github.com/rocq-prover/rocq/pull/XXXXX>`_,
  by Sami Jawhar).
