#!/usr/bin/env bash

# Reproduction for rocqchk name-part hash-consing (U1, U2), unchecked
# delta-resolver entries (U3, U4) and stored inductive-block terms compared
# by canonical part only (U5, U5b). Asserts the FIXED behaviour (every honest
# .vo accepted, every forged .vo refused) and prints one CASE summary line
# per case.

D=misc/rocqchk-name-parts-repro
W=$(mktemp -d)
trap 'rm -rf "$W"' EXIT

failures=0
case_lines=()

first_fatal() {
  local log=$1 line
  line=$(grep -m1 -E 'Fatal Error:|Error:|Anomaly|Uncaught exception' "$log" 2>/dev/null | tr '\r\n' '  ' | sed 's/[[:space:]]*$//')
  if [ -z "$line" ]; then
    echo "none"
  else
    printf '%s\n' "$line"
  fi
}

run_case() {
  local id=$1 dir=$2 root=$3 lib=$4
  shift 4
  # remaining args are extra flags for rocqchk (e.g., -o for U2)
  local extra=("$@")
  local hlog="$dir/honest.log"
  local flog="$dir/forged.log"

  local honest_res forged_res forged_rc fatal_line

  "$BIN"rocqchk "${extra[@]}" -R "$dir/honest" "$root" "$root.$lib" > "$hlog" 2>&1
  if [ $? -eq 0 ]; then
    honest_res=accepted
  else
    honest_res=refused
    failures=$((failures + 1))
  fi

  "$BIN"rocqchk "${extra[@]}" -R "$dir/forged" "$root" "$root.$lib" > "$flog" 2>&1
  forged_rc=$?
  if [ "$forged_rc" -eq 0 ]; then
    forged_res=accepted
    failures=$((failures + 1))
  else
    forged_res=refused
  fi

  fatal_line=$(first_fatal "$flog")

  echo "=== $id honest ($honest_res) ==="
  cat "$hlog"
  echo "=== $id forged ($forged_res, exit=$forged_rc) ==="
  cat "$flog"

  local summary="CASE $id honest=$honest_res forged=$forged_res exit=$forged_rc first-fatal=$fatal_line"
  case_lines+=("$summary")
  echo "$summary"
}

compile_v() {
  local dir=$1 root=$2 src=$3 name=$4
  mkdir -p "$dir"
  cp "$src" "$dir/$name.v"
  if ! $coqc -noinit -R "$dir" "$root" "$dir/$name.v"; then
    echo "ERROR: failed to compile $src" >&2
    exit 2
  fi
}

# --- U1: opaque Qed proof with honest Const d then forged Dual(d, c) ---
mkdir -p "$W/u1/honest" "$W/u1/forged"
compile_v "$W/u1/honest" U1 "$D/u1/U1.v" U1
if ! ocaml "$D/forge.ml" u1 "$W/u1/honest/U1.vo" "$W/u1/forged/U1.vo"; then
  echo "ERROR: forging U1 failed" >&2
  exit 2
fi
run_case U1 "$W/u1" U1 U1

# --- U2: forged T : f O = g O + boom : False, checked with rocqchk -o ---
mkdir -p "$W/u2/honest" "$W/u2/forged"
compile_v "$W/u2/honest" U2 "$D/u2/U2.v" U2
if ! ocaml "$D/forge.ml" u2 "$W/u2/honest/U2.vo" "$W/u2/forged/U2.vo"; then
  echo "ERROR: forging U2 failed" >&2
  exit 2
fi
run_case U2 "$W/u2" U2 U2 -o

# --- U3: extra resolver entry in Outer for name inside nested functor F ---
mkdir -p "$W/u3/honest" "$W/u3/forged"
compile_v "$W/u3/honest" U3 "$D/u3/U3.v" U3
if ! ocaml "$D/forge.ml" u3 "$W/u3/honest/U3.vo" "$W/u3/forged/U3.vo"; then
  echo "ERROR: forging U3 failed" >&2
  exit 2
fi
run_case U3 "$W/u3" U3 U3

# --- U4: extra resolver entry for undeclared constant label ---
mkdir -p "$W/u4/honest" "$W/u4/donor" "$W/u4/forged"
compile_v "$W/u4/honest" U4 "$D/u4/U4.v" U4
compile_v "$W/u4/donor" U4 "$D/u4/donor/U4.v" U4
if ! ocaml "$D/forge.ml" u4 "$W/u4/honest/U4.vo" "$W/u4/donor/U4.vo" "$W/u4/forged/U4.vo"; then
  echo "ERROR: forging U4 failed" >&2
  exit 2
fi
run_case U4 "$W/u4" U4 U4

# --- U5: T's mind_nf_lc leaf g gets user part A.g + boom : False, checked with rocqchk -o ---
mkdir -p "$W/u5/honest" "$W/u5/forged"
compile_v "$W/u5/honest" U5 "$D/u5/U5.v" U5
if ! ocaml "$D/forge.ml" u5 "$W/u5/honest/U5.vo" "$W/u5/forged/U5.vo"; then
  echo "ERROR: forging U5 failed" >&2
  exit 2
fi
run_case U5 "$W/u5" U5 U5 -o

# --- U5b: T's mind_user_lc leaf g alone gets user part A.g ---
mkdir -p "$W/u5b/honest" "$W/u5b/forged"
compile_v "$W/u5b/honest" U5b "$D/u5b/U5b.v" U5b
if ! ocaml "$D/forge.ml" u5b "$W/u5b/honest/U5b.vo" "$W/u5b/forged/U5b.vo"; then
  echo "ERROR: forging U5b failed" >&2
  exit 2
fi
run_case U5b "$W/u5b" U5b U5b -o

echo "=== SUMMARY ==="
for line in "${case_lines[@]}"; do
  echo "$line"
done

if [ "$failures" -ne 0 ]; then
  exit 1
fi
exit 0
