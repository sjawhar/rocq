#!/usr/bin/env bash

# The whole rocqchk -o output of three libraries whose functor applications
# apply a functor declared with no body (checker/mod_impl.ml, applied's
# no_body), each compared with the output pinned beside it in
# misc/rocqchk-declared-functor/<library>.out:
#   PDeclO  a sealed application of a functor that the type of a declared
#           module declares, Rd : T1 := D2.G Md, where the walk of the
#           implementations does not find the functor, and of a functor
#           declared with Declare Module, Rg : T1 := Gd Md, where it does,
#           both of type FG2, which declares p and q, and T1 hides q. The
#           Axioms section lists Rg.q from the result type of the functor
#           the walk finds, and no Rd.q: the type of the functor it does not
#           find is read for the application's fields, not listed.
#   PDeclM  Rm : T1 := Gm Mm and Ru := Gm Mm, with Gm declared and its type
#           FGm defining p from its parameter's x, and declaring q and the
#           submodule Sub: the Axioms section lists Ru.q, Rm.p, Mm.ax,
#           Ru.Sub.x, Rm.q and Rm.Sub.x in that order: Rm.p, which Rm's type
#           leaves without a body, comes in the environment's order, not
#           with the application's names.
#   PDeep   a functor declared with Declare Module applied inside 64 nested
#           applications, R := F64 A with each Fi's N := F(i-1) X: the
#           application has no body to read, so the walk's depth bound does
#           not apply to it, and the summary lists R.N...N.hp (64 times N)
#           instead of refusing.
# A library's output that differs from its pinned file fails the test, with
# the difference.
set -eu

D=misc/rocqchk-declared-functor
d=$(mktemp -d)
trap 'rm -rf "$d"' EXIT

for l in PDeclO PDeclM PDeep; do
  cp "$D/$l.v" "$d/"
  $coqc -Q "$d" DeclFunctor "$d/$l.v"
  R=0
  timeout 120 "$BIN"rocqchk -o -silent -Q "$d" DeclFunctor -norec "DeclFunctor.$l" > "$d/$l.log" 2>&1 || R=$?
  if [ "$R" != 0 ]; then
    echo "rocqchk -o exited with $R on DeclFunctor.$l"
    cat "$d/$l.log"
    exit 1
  fi
  if ! diff -u "$D/$l.out" "$d/$l.log"; then
    echo "rocqchk -o printed another output for DeclFunctor.$l than $D/$l.out"
    exit 1
  fi
done
