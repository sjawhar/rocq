- **Fixed:**
  the axioms and relaxed typing conditions that ``rocqchk -compare`` and
  ``rocqchk -statement-report`` find for a constant now include those of
  every declaration of the implementation of each sealed module of the
  answer that the walk reaches, and of each module inside it but functors. A
  declaration lies in a module when its user or its canonical name does, and
  a head of an application or of an alias is read through the aliases and
  applications it names, and a functor parameter as the argument bound to
  it. The walk reaches the outermost sealed module
  (``Module X : T. ... End X.``, ``Module X : T := E.``, or an application
  whose head is or lies in one) that a walked declaration lies in, and each
  sealed module that the head of a module it lies in is or lies in. The
  kernel checks a sealed module's signature in the environment of its whole
  implementation, so the signature can rest on a declaration that no term
  names. The walk followed terms only, so with a signature that gives ``c``
  an opaque body, ``h`` the body ``proj1_sig c`` and ``u : h = 1`` no body,
  and an implementation whose ``c`` uses ``Axiom ax : False``, a proof of
  ``0 = 1`` from ``M.c`` and ``M.u`` was found to rest on no axiom; it now
  rests on ``M.ax``. A functor parameter's type hides bodies as a seal does,
  so for a constant with no public body whose body the walk reads from an
  implementation, the walk also reaches every declaration of the outermost
  module of the constant's own path, unless another walk covers the
  constant's module. A declaration the walk reaches that lies in a module
  whose implementation it cannot read (the application of a functor whose
  body is not a module path, or a module whose reading cannot end, which
  only a library written by other means than the kernel holds, or that nests
  more than 4096 readings of aliases and applications), where that module is
  sealed or lies in a sealed one, is now an axiom itself. The sealed modules
  of a library that the answer cannot write (for ``-compare``, a pre-checked
  or shared one; for ``-statement-report``, one read from the checker's own
  library roots) are not walked whole, unless the answer writes an alias, an
  ``Include`` or a functor application of one of them or of a module that
  lies in one. The module that a functor application names is now the module
  the kernel names: an argument is read where the application is written, so
  a functor entered again with its arguments in another order no longer
  reads another argument's module
  (`#XXXXX <https://github.com/rocq-prover/rocq/pull/XXXXX>`_,
  by Sami Jawhar).
