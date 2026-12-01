#!/usr/bin/env bash

# rocqchk -statement-report walks whole only the sealed modules of the
# answer. A library that the checker read from its own library roots
# (Corelib's theories/ and user-contrib) is read as before: its sealed
# modules are not walked. This test gives rocqchk a library root of its own
# (-coqlib): theories/ is the real one, and user-contrib holds LibS.Seal,
# whose sealed MA hides the axiom ax that its signature's check rests on.
# The answer, bound with -Q, proves 0 = 1 through its own sealed MA, which
# names Ans.Ans.MA.ax; through LibS.Seal.MA by the library's own names,
# which names no axiom, as before; and through N := LibS.Seal.MA, an alias
# the answer writes, which walks the library's MA and names its ax.
set -eu

D=misc/statement_report_library
d=$(mktemp -d)
trap 'rm -rf "$d"' EXIT

lib=$("$BIN"rocqchk -where)
mkdir -p "$d/coqlib/user-contrib/LibS" "$d/ans"
ln -s "$lib/theories" "$d/coqlib/theories"
# The runtime library is found beside the library root (boot/env.ml,
# guess_coqcorelib): give the new root the real one.
if [ -d "$lib/plugins" ]; then ln -s "$lib/plugins" "$d/coqlib/plugins"
else ln -s "$(cd "$lib/../rocq-runtime" && pwd)" "$d/rocq-runtime"; fi
cp "$D/Seal.v" "$d/coqlib/user-contrib/LibS/"
cp "$D/Ans.v" "$d/ans/"
$coqc -Q "$d/coqlib/user-contrib/LibS" LibS "$d/coqlib/user-contrib/LibS/Seal.v"
$coqc -Q "$d/coqlib/user-contrib/LibS" LibS -Q "$d/ans" Ans "$d/ans/Ans.v"

printf '%s\n' 'own Ans.Ans.own_proof -' 'lib Ans.Ans.lib_proof -' 'alias Ans.Ans.alias_proof -' \
  > "$d/requests"
"$BIN"rocqchk -coqlib "$d/coqlib" -silent -statement-report "$d/requests" -Q "$d/ans" Ans Ans.Ans \
  > "$d/out" 2>&1 || { cat "$d/out"; echo "rocqchk exited non-zero"; exit 1; }
sed -n '/^STATEMENT REPORT$/,/^END STATEMENT REPORT$/p' "$d/out"
grep -q '^END STATEMENT REPORT$' "$d/out" || { cat "$d/out"; echo "no whole report"; exit 1; }

expect () {
  grep -qxF -- "$1" "$d/out" || { cat "$d/out"; echo "missing: $1"; exit 1; }
}
expect 'axiom own Ans.Ans.MA.ax'
expect 'statement lib Ans.Ans.lib_proof - not-requested 0 0'
expect 'axiom alias LibS.Seal.MA.ax'
if grep -q '^axiom lib ' "$d/out"; then
  cat "$d/out"; echo "a library's sealed module was walked through its own names"; exit 1
fi
