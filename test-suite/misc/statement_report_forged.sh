#!/usr/bin/env bash

# rocqchk -statement-report ends on a library that holds a module whose
# reading does not end, and counts what lies in it as an axiom. Such a
# library is one coqc does not write: forge.ml of misc/rocqchk-walk-stop and
# of misc/rocqchk-functor-loop writes each shape into a copy of an honest
# library, which rocqchk reads admitted, since it does not check it:
#   alias-cycle             Self := Self
#   alias-two-cycle         Ping := Pong and Pong := Ping
#   implementation-cycle    Up := Down and Down := Up.C
#   functor-implementation  NotF, which is not a functor, gets a functor's
#                           expression: more parameters than its type has
#   with-functor            RW applies a 'with' constraint
#   expression-arguments    Gexpr's expression binds two parameters, and its
#                           type has one
#   path-chain              Chain.M := Chain and Chain.G (X : S) := X.M.G
#                           X.M: the reading of RC := Chain.G Chain grows by
#                           one M at each step
#   argument-chain          G := G A: the reading of RG := G A grows by one
#                           argument at each step
#   functor-loop            F's body holds Grow := F Loc, so R := F A reads
#                           Grow as F applied to two arguments
# For each, the request names a statement that reaches a field of the forged
# module. The report must end within 120 s, with no stack overflow and no
# anomaly, and list at least one axiom for it: the field lies in a module the
# checker cannot read, or has no body where it is declared.
set -eu

d=$(mktemp -d)
trap 'rm -rf "$d"' EXIT

# The honest libraries, with a statement for each shape. G0 and G get a
# sealed field with a body, so that RG and R.Grow have a field to state.
sq='Module Type SQ. Parameter q : unit. End SQ.'
mkdir "$d/stops" "$d/loop"
awk -v sq="$sq" '
  $0 == "Module G0 (X : S) (Y : S). End G0." {
    print sq; print "Module G0 (X : S) (Y : S) : SQ. Definition q := tt. End G0."; n++; next }
  { print }
  END { exit n != 1 }' misc/rocqchk-walk-stop/Stops.v > "$d/stops/Stops.v"
cat >> "$d/stops/Stops.v" <<'EOF'

Definition s_alias_cycle := Self.p.
Definition s_alias_two_cycle := Ping.p.
Definition s_implementation_cycle := Up.C.p.
Definition s_functor_implementation := NotF.p.
Definition s_with_functor := RW.ax.
Definition s_expression_arguments := RE.ax.
Definition s_path_chain := RC.ax.
Definition s_argument_chain := RG.q.
EOF
awk -v sq="$sq" '
  $0 == "Module G (X : S). End G." {
    print sq; print "Module G (X : S) : SQ. Definition q := tt. End G."; n++; next }
  { print }
  END { exit n != 1 }' misc/rocqchk-functor-loop/Loop.v > "$d/loop/Loop.v"
printf '\nDefinition s_functor_loop := R.Grow.q.\n' >> "$d/loop/Loop.v"
$coqc -noinit -Q "$d/stops" Forged "$d/stops/Stops.v"
$coqc -noinit -Q "$d/loop" Forged "$d/loop/Loop.v"

# forged <library> <forge.ml> <shape or -> <statement>
forged() {
  local lib=$1 forge=$2 shape=$3 stmt=$4 c=$d/$3
  mkdir "$c"
  cp "$d/$(echo "$lib" | tr 'A-Z' 'a-z')/$lib.vo" "$c/"
  if [ "$shape" = functor-loop ]; then ocaml "$forge" "$c/$lib.vo" > "$c/forge.out" 2>&1
  else ocaml "$forge" "$shape" "$c/$lib.vo" > "$c/forge.out" 2>&1; fi \
    || { cat "$c/forge.out"; echo "forge.ml $shape failed"; exit 1; }
  printf '%s %s\n' "$shape" "Forged.$lib.$stmt" > "$c/req"
  timeout 120 "$BIN"rocqchk -silent -statement-report "$c/req" -Q "$c" Forged -admit "Forged.$lib" \
    > "$c/out" 2>&1 || { cat "$c/out"; echo "$shape: rocqchk exited non-zero or ran past 120 s"; exit 1; }
  if grep -qi 'stack overflow\|anomaly' "$c/out"; then cat "$c/out"; echo "$shape: no clean end"; exit 1; fi
  grep -q '^END STATEMENT REPORT$' "$c/out" || { cat "$c/out"; echo "$shape: no whole report"; exit 1; }
  grep -q "^statement $shape Forged\.$lib\.$stmt - not-requested [1-9][0-9]* " "$c/out" \
    || { cat "$c/out"; echo "$shape: the statement lists no axiom"; exit 1; }
  echo "ok $shape"
}

for s in alias-cycle:s_alias_cycle alias-two-cycle:s_alias_two_cycle \
         implementation-cycle:s_implementation_cycle \
         functor-implementation:s_functor_implementation with-functor:s_with_functor \
         expression-arguments:s_expression_arguments path-chain:s_path_chain \
         argument-chain:s_argument_chain; do
  forged Stops misc/rocqchk-walk-stop/forge.ml "${s%%:*}" "${s#*:}"
done
forged Loop misc/rocqchk-functor-loop/forge.ml functor-loop s_functor_loop
