#!/usr/bin/env bash
# Print Assumptions walks a long chain of definitions within an 8 MiB stack
# also where the chain is read in a view other than the public one: the
# implementation of a sealed module, or the declared type of a module, which
# the walk reads under names of its own besides the public ones; and where
# each link of the chain is in the context a section's discharge abstracts
# over. The files are generated here, compiled with -R . P, with an 8 MiB
# stack (ulimit -s 8192):
# - SealedChain50000: Definition x(k) := S x(k-1) over Axiom A, in
#   Module Type T (with Parameter z) and in Module M : T (with z := x50000),
#   queried with Print Assumptions M.z, which reads M's implementation.
# - DeclChain50000: the same chain in Module Type T (with z := x50000) and in
#   the implementation of K : T inside Module O : OS, where OS declares K : T;
#   queried with Print Assumptions O.y for y := K.z, which reads K.z, and so
#   the chain, in K's declared type.
# - SectionChain30000: Lemma L0 := A, then for each k up to 30,000 a
#   Section S(k) with Let y := L(k-1) and Lemma L(k) := y; queried with
#   Print Assumptions L30000. The discharge of L(k) abstracts over y := L(k-1),
#   so the walk of L(k)'s body reaches L(k-1) through that context.
# - SectionPairChain30000: the same, with a second Let z := 0 after y in each
#   section and L(k) := y + z, so that the link y is the outer of the two
#   declarations of the context.
# Each must print the axiom A, and nothing else. At 60,000 definitions the
# kernel overflows the stack checking the modules, before any query, so 50,000
# is close to the deepest chain such a module can hold. The walk in these
# views takes a little more stack per level than the walk of the public view
# (it walks the first of a reference's two names by a call that is not a tail
# call) and passes here; a walk that needs much more stack per level than the
# public view's overflows here. The walk of a section's context walks each
# declaration by calls under one frame of its own and goes on to the next by a
# jump back into that frame, whatever the number of declarations; it passes at
# 38,000 sections of one Let and at 36,000 of two. A walk that also held the
# frame of the function that starts it across each declaration but the
# innermost (a fold the compiler copied into that function) overflowed at
# 29,000 sections of two Lets; one that held it across every declaration,
# with a larger frame for the body (a [snd] around the fold), overflowed at
# 30,000 sections of one Let.
#
# The files are a script of their own, not cases of
# print-assumptions-memo-limits.sh, so that they run beside it.
#
# OCaml 5 ignores ulimit -s (it runs OCaml code on its own stack): the files
# are skipped there, rather than pass on a walk that cannot overflow.

set -e

export PATH=$BIN:$PATH
export LC_ALL=C

# The stack cap bounds the Print Assumptions walk. On a build configured with
# -native-compiler yes, rocq c also compiles each file to native code by
# default, and the cap would then bound ocamlopt on these files instead.
rocq() {
  if [ "$1" = c ]; then shift; command rocq c -native-compiler no "$@"
  else command rocq "$@"; fi
}

case $(rocq --version) in
  *"compiled with OCaml 4."*) ;;
  *) echo "Skipping: not built with OCaml 4, whose stack the files are measured against."; exit 0 ;;
esac

cd misc
rm -rf print-assumptions-sealed-chain/_test
mkdir -p print-assumptions-sealed-chain/_test
cd print-assumptions-sealed-chain/_test

defs() {
  echo "Definition x0 : nat := A."
  for ((k = 1; k <= $1; k++)); do echo "Definition x$k : nat := S x$((k - 1))."; done
}

sealed() {
  echo "Axiom A : nat."
  echo "Module Type T."; defs "$1"; echo "Parameter z : nat."; echo "End T."
  echo "Module M : T."; defs "$1"; echo "Definition z : nat := x$1."; echo "End M."
  echo "Print Assumptions M.z."
}

decl() {
  echo "Axiom A : nat."
  echo "Module Type T."; defs "$1"; echo "Definition z : nat := x$1."; echo "End T."
  echo "Module Type OS. Declare Module K : T. Parameter y : nat. End OS."
  echo "Module O : OS."
  echo "Module K : T."; defs "$1"; echo "Definition z : nat := x$1."; echo "End K."
  echo "Definition y : nat := K.z."
  echo "End O."
  echo "Print Assumptions O.y."
}

section() {
  echo "Axiom A : nat."
  echo "Lemma L0 : nat. Proof. exact A. Qed."
  for ((k = 1; k <= $1; k++)); do
    echo "Section S$k. Let y : nat := L$((k - 1)). Lemma L$k : nat. Proof. exact y. Qed. End S$k."
  done
  echo "Print Assumptions L$1."
}

section2() {
  echo "Axiom A : nat."
  echo "Lemma L0 : nat. Proof. exact A. Qed."
  for ((k = 1; k <= $1; k++)); do
    echo "Section S$k. Let y : nat := L$((k - 1)). Let z : nat := 0. Lemma L$k : nat. Proof. exact (y + z). Qed. End S$k."
  done
  echo "Print Assumptions L$1."
}

sealed 50000 > SealedChain50000.v
decl 50000 > DeclChain50000.v
section 30000 > SectionChain30000.v
section2 30000 > SectionPairChain30000.v

want="Axioms:
A : nat"
status=0
for f in SealedChain50000 DeclChain50000 SectionChain30000 SectionPairChain30000; do
  (ulimit -s 8192; rocq c -q -R . P "$f.v" > "$f.v.log" 2>&1) || true
  got=$(cat "$f.v.log")
  if [ "$got" != "$want" ]; then
    echo "$f: unexpected output:"
    echo "$got" | head -20
    status=1
  fi
done
exit $status
