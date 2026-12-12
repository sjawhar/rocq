#!/usr/bin/env bash

# rocqchk accepts a module alias of a module that holds a Private Inductive,
# but it must not accept a library that matches on a private inductive type
# through Include (rocq-prover/rocq#21113): when rocq compile accepts such a
# library, rocqchk must refuse it.

set -e

D=misc/rocqchk-private-include-scope

rm -f "$D"/*.vo "$D"/*.vok "$D"/*.vos "$D"/*.glob "$D"/out.log

if $coqc -R "$D" PrivateIncludeScope "$D/IncludeMatch.v"; then
  if "$BIN"rocqchk -o -R "$D" PrivateIncludeScope PrivateIncludeScope.IncludeMatch > "$D/out.log" 2>&1; then
    echo "rocqchk accepted a match on a private inductive type through Include"
    cat "$D/out.log"
    exit 1
  fi
fi
