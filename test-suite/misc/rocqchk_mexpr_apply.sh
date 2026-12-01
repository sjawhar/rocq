#!/usr/bin/env bash

# A forged functor application whose argument no library holds is refused as
# an unknown module.

set -e

D=misc/rocqchk-mexpr-apply
ROOT=MexprApply
W=$(mktemp -d)
trap 'rm -rf "$W"' EXIT
LOG=$W/out.log

cat > "$W/MApply.v" <<'EOF'
Module Type Arg. End Arg.

Module A : Arg. End A.

Module F (P : Arg). End F.

Module R := F A.
EOF
$coqc -noinit -R "$W" "$ROOT" "$W/MApply.v"

# The honest library is accepted.
if ! "$BIN"rocqchk -R "$W" "$ROOT" "$ROOT.MApply" > "$LOG" 2>&1; then
  echo "rocqchk refused the honest library"
  cat "$LOG"
  exit 1
fi

# The forged library, whose module R applies F to the module Nowhere that no
# library holds, is refused for the unknown module.
ocaml "$D/forge.ml" "$W/MApply.vo"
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
