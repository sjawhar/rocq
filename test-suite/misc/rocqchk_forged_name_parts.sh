#!/usr/bin/env bash

# rocqchk must refuse a .vo file whose term holds a leaf with the user name of
# an earlier leaf and another canonical name (forge.ml forges each case).

set -u

D=misc/rocqchk-forged-name-parts
W=$(mktemp -d)
trap 'rm -rf "$W"' EXIT

status=0

compile() { # compile <library>
  mkdir "$W/$1"
  cp "$D/$1.v" "$W/$1/" &&
    $coqc -noinit -R "$W/$1" Forged "$W/$1/$1.v" ||
    { echo "could not compile $1.v"; exit 1; }
}

forge() { # forge <case> <library>
  mkdir "$W/$1"
  ocaml "$D/forge.ml" "$1" "$W/$2/$2.vo" "$W/$1/$2.vo" ||
    { echo "could not forge case $1"; exit 1; }
}

check() { # check <dir> <library>
  "$BIN"rocqchk -R "$W/$1" Forged "Forged.$2" > "$W/$1.log" 2>&1
}

accepted() { # accepted <library>
  if check "$1" "$1"; then
    echo "$1: accepted"
  else
    echo "FAILURE: rocqchk refused the honest library $1"
    cat "$W/$1.log"
    status=1
  fi
}

refused() { # refused <case> <library> <type error>
  if check "$1" "$2"; then
    echo "FAILURE: case $1: rocqchk accepted the forged library"
    cat "$W/$1.log"
    status=1
  elif ! grep -q -x -F "Fatal Error: Type error: $3" "$W/$1.log"; then
    echo "FAILURE: case $1: rocqchk refused the forged library, but not with $3"
    cat "$W/$1.log"
    status=1
  else
    echo "$1: refused with $3"
  fi
}

compile Leaves
compile ProofOfFalse
for case in const ind construct subst-const subst-ind; do
  forge "$case" Leaves
done
forge false ProofOfFalse

accepted Leaves
accepted ProofOfFalse
refused const Leaves IllFormedConstant
refused ind Leaves IllFormedInductive
refused construct Leaves IllFormedInductive
refused subst-const Leaves IllFormedConstant
refused subst-ind Leaves IllFormedInductive
refused false ProofOfFalse IllFormedConstant

exit $status
