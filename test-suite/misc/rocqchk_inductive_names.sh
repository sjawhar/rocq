#!/usr/bin/env bash

# rocqchk compares the stored terms of an inductive block with the block it
# rebuilds by canonical parts only, while typing reads the stored terms by
# user parts: a stored term whose leaf has the user part of another
# declaration and its own canonical part must be refused.

set -e

D=misc/rocqchk-inductive-names
W=$(mktemp -d)
trap 'rm -rf "$W"' EXIT

mkdir "$W/honest"
cp "$D/Attack.v" "$W/honest/"
$coqc -noinit -R "$W/honest" InductiveNames "$W/honest/Attack.v"

check() {
  "$BIN"rocqchk -o -R "$W/$1" InductiveNames InductiveNames.Attack > "$W/$1.log" 2>&1
}

# The library as compiled: accepted.
if ! check honest; then
  echo "rocqchk refused the honest library"
  cat "$W/honest.log"
  exit 1
fi

# Each mode of forge.ml (which says what it changes) and the error that
# refuses it. Typing reads mind_user_lc for constructors, mind_user_arity for
# inductives, mind_nf_lc, mind_params_ctxt and the indices of mind_arity_ctxt
# for case analysis, and the field types of a primitive record for
# projections. rocqchk also rebuilds the block from mind_user_lc and
# mind_params_ctxt (to_entry passes the stored parameters to Indtypes) and
# types them, so user_lc and params_ctxt were refused before the stored terms
# were checked.
failed=0
for case in user_lc:IllFormedConstant nf_lc:IllFormedConstant \
            record:IllFormedConstant params_ctxt:IllFormedConstant \
            arity_ctxt:IllFormedConstant user_arity:IllFormedConstant \
            inductive:IllFormedInductive construct:IllFormedInductive \
            case:IllFormedInductive proj:IllFormedInductive; do
  mode=${case%%:*}
  error=${case#*:}
  mkdir "$W/$mode"
  cp "$W/honest/Attack.vo" "$W/$mode/"
  ocaml "$D/forge.ml" "$mode" "$W/$mode/Attack.vo"
  if check "$mode"; then
    echo "rocqchk accepted a forged library ($mode)"
    cat "$W/$mode.log"
    failed=1
  elif ! grep -qx "Fatal Error: Type error: $error" "$W/$mode.log"; then
    echo "unexpected rocqchk failure for a forged library ($mode)"
    cat "$W/$mode.log"
    failed=1
  fi
done
exit "$failed"
