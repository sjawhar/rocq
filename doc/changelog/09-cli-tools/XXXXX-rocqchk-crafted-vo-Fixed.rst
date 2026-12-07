- **Fixed:**
  ``rocqchk`` failed with an anomaly (exit code 129), or printed bytes of
  memory, on some damaged or crafted ``.vo`` files: an opaque proof index
  outside its table, or a table that no loaded library holds; libraries
  whose dependencies form a cycle or name a dependency by the empty path; a
  missing ``summary``, ``library`` or ``opaques`` segment; a negative
  segment position; a segment name length that is negative or longer than
  the runtime's longest string; a summary of the wrong shape; a value that
  fails validation. Each now ends the run with exit code 1 and the error
  ``Corrupted file "<file>": library <library>, segment <segment>:
  <reason>. Try to rebuild it.``, at every ``-j``, also when
  ``-statement-report``, ``-compare`` or ``-o`` reads the opaque proof. A
  segment name longer than the rest of the file allocates nothing and is
  still reported as ``premature end of file``. A text that ``rocqchk``
  prints from a ``.vo`` file in its errors is cut to 1024 bytes (the OCaml
  version to 64), and is escaped in these new errors, in a quoted name, in
  the OCaml version and wherever it is cut. ``rocq compile`` and ``rocq
  native-precompile`` report a missing segment or a bad segment name
  length as ``Corrupted file "<file>": segment <segment>: <reason>. Try to
  rebuild it.`` instead of an anomaly
  (`#XXXXX <https://github.com/rocq-prover/rocq/pull/XXXXX>`_,
  by Sami Jawhar).
