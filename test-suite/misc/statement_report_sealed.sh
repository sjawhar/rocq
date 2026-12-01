#!/usr/bin/env bash

# rocqchk -statement-report walks every declaration of the implementation of
# each sealed module that the closure reaches. StmtSealed.Sealed.goal_proof
# proves 0 = 1 from M.c and M.u, and only the kernel's check of M's signature
# reaches M's axiom ax: the report names it whether the library is checked,
# loaded with -norec, or admitted. A lemma of a reached sealed implementation
# that no term uses, and whose opaque body cannot be read, is an axiom, with
# the warning. A rewrite rule of a reached sealed implementation reaches what
# its right-hand side names.
set -eu

D=misc/statement_report_sealed
d=$(mktemp -d)
trap 'rm -rf "$d"' EXIT
cp "$D/Sealed.v" "$D/Rules.v" "$d/"

$coqc -Q "$d" StmtSealed "$d/Sealed.v"
$coqc -allow-rewrite-rules -Q "$d" StmtSealed "$d/Rules.v"

# report <out> <requests> <rocqchk arguments>: a whole report, printed.
report () {
  local out=$1 requests=$2; shift 2
  "$BIN"rocqchk -silent -statement-report "$requests" -Q "$d" StmtSealed "$@" > "$out" 2>&1 \
    || { cat "$out"; echo "rocqchk exited non-zero: $*"; exit 1; }
  sed -n '/^STATEMENT REPORT$/,/^END STATEMENT REPORT$/p' "$out"
  grep -q '^END STATEMENT REPORT$' "$out" || { cat "$out"; echo "no whole report: $*"; exit 1; }
}

# expect <out> <line>: the report holds the line.
expect () {
  grep -qxF -- "$2" "$1" || { cat "$1"; echo "missing: $2"; exit 1; }
}

printf 'goal StmtSealed.Sealed.goal_proof -\n' > "$d/goal"
report "$d/checked" "$d/goal" StmtSealed.Sealed
expect "$d/checked" 'axiom goal StmtSealed.Sealed.M.ax'
report "$d/norec" "$d/goal" -norec StmtSealed.Sealed
expect "$d/norec" 'axiom goal StmtSealed.Sealed.M.ax'
report "$d/admitted" "$d/goal" -admit StmtSealed.Sealed -norec StmtSealed.Rules
expect "$d/admitted" 'axiom goal StmtSealed.Sealed.M.ax'

# W.secret is read, so it is no axiom; then the read fails (the test seam of
# check_closure.ml's test_unreadable_opaque), and it is one.
printf 'unread StmtSealed.Sealed.unread_model -\n' > "$d/unread"
report "$d/read" "$d/unread" StmtSealed.Sealed
expect "$d/read" 'statement unread StmtSealed.Sealed.unread_model - not-requested 0 0'
if grep -q 'could not be read' "$d/read"; then cat "$d/read"; echo "a readable body was warned"; exit 1; fi
COQ_TEST_SUITE_STATEMENT_REPORT_UNREADABLE=StmtSealed.Sealed.W.secret \
  report "$d/unreadable" "$d/unread" StmtSealed.Sealed
expect "$d/unreadable" 'axiom unread StmtSealed.Sealed.W.secret'
grep -q 'Statement report: the opaque body of StmtSealed.Sealed.W.secret could not be read' "$d/unreadable" \
  || { cat "$d/unreadable"; echo "no warning for StmtSealed.Sealed.W.secret"; exit 1; }

printf 'rule StmtSealed.Rules.rule_model -\n' > "$d/rule"
report "$d/rules" "$d/rule" StmtSealed.Rules
expect "$d/rules" 'axiom rule StmtSealed.Rules.R.s'
expect "$d/rules" 'axiom rule StmtSealed.Rules.A.far'
