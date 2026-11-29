#!/usr/bin/env bash

# Typing a projection looks up its field type by the user name of its
# inductive, and compares that inductive with the inductive of the projected
# term by canonical names: a projection whose inductive has the user name R2
# and the canonical name of R must be refused.

set -e

D=misc/rocqchk-projection-names
W=$(mktemp -d)
trap 'rm -rf "$W"' EXIT

cp "$D/Attack.v" "$W/"
$coqc -noinit -R "$W" ProjectionNames "$W/Attack.v"

check() {
  "$BIN"rocqchk -R "$W" ProjectionNames ProjectionNames.Attack > "$W/out.log" 2>&1
}

if ! check; then
  echo "rocqchk refused the honest library"
  cat "$W/out.log"
  exit 1
fi

ocaml "$D/forge.ml" "$W/Attack.vo"

if check; then
  echo "rocqchk accepted a forged projection inductive and a closed proof of False"
  cat "$W/out.log"
  exit 1
fi

if ! grep -q "Type error: IllFormedInductive" "$W/out.log"; then
  echo "unexpected rocqchk failure for a forged projection inductive"
  cat "$W/out.log"
  exit 1
fi
