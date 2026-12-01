#!/usr/bin/env bash

# rocqchk's Mod_checking.check_mexpr must look the argument of a functor
# application up before it checks the subtyping of the argument against the
# functor's parameter: Subtyping.check_subtypes asserts false on an argument
# path the environment does not hold. A forged Module R := F Nowhere, whose
# argument no library holds, must be refused for the unknown module, as a
# module alias with an unknown target is.

set -e

D=misc/rocqchk-mexpr-apply
ROOT=MexprApply
W=$(mktemp -d)
trap 'rm -rf "$W"' EXIT
LOG=$W/out.log

cp "$D/MApply.v" "$W/MApply.v"
$coqc -noinit -R "$W" "$ROOT" "$W/MApply.v"

# The honest library is accepted.
if ! "$BIN"rocqchk -R "$W" "$ROOT" "$ROOT.MApply" > "$LOG" 2>&1; then
  echo "rocqchk refused the honest library"
  cat "$LOG"
  exit 1
fi

# The forged library, whose module R applies F to the module Nowhere that no
# library holds, is refused for the unknown module.
ocaml "$D/forge.ml" "$W/MApply.vo" "$W/MApply.vo"
if "$BIN"rocqchk -R "$W" "$ROOT" "$ROOT.MApply" > "$LOG" 2>&1; then
  echo "rocqchk accepted the forged library"
  cat "$LOG"
  exit 1
elif ! grep -Eq 'Unknown module: MexprApply\.MApply\.Nowhere' "$LOG"; then
  echo "rocqchk did not refuse the forged library for the unknown module Nowhere"
  cat "$LOG"
  exit 1
fi

echo "rocqchk_mexpr_apply: ok"
