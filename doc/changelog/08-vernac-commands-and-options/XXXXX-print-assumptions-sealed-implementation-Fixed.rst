- **Fixed:**
  :cmd:`Print Assumptions`, :cmd:`Print Opaque Dependencies`,
  :cmd:`Print Transparent Dependencies` and :cmd:`Print All Dependencies`
  read a constant or an inductive of a sealed module only from the final
  environment's declaration whenever that declaration had a body or held the
  block, also where the term that names it was typed against the module's
  implementation, or against a type in scope there, and so named no flag or
  axiom of that implementation. A constant or an inductive that a term names
  is now also read from the declaration in scope where the term was typed:
  the implementation of a module the term was typed inside, the type that
  implementation gives a module, or the declaration a functor's argument has
  where the application is written. A field of a module implemented by a
  path :g:`P` (or :g:`Id P`, for an identity functor :g:`Id`), read from
  outside that module where its own declaration has no body, is read as the
  field of :g:`P` is declared where the module is written, when that
  declaration has a body, with the names of :g:`P` it mentions read as the
  module's own. Everything the final environment's reading reads
  is still read, so these commands name each flag and axiom they named
  before
  (`#XXXXX <https://github.com/rocq-prover/rocq/pull/XXXXX>`_,
  by Sami Jawhar).
