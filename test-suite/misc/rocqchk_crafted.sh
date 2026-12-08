#!/usr/bin/env bash
# rocqchk must end a crafted .vo file in a clean refusal: exit 1 and the line
#
#   Fatal Error: User error: Corrupted file "<file>": library <l>, segment <s>: <reason>. Try to rebuild it.
#
# where stock ends in an anomaly (exit 129), a Failure, a signal, an out-of-memory or bytes copied raw from the
# file, and an honest file must check as it does in stock. Each row of misc/rocqchk_crafted/cases.tsv is one case:
#
#   W1, W2    an opaque proof's index outside its table, a handle that names a table no library holds (O*, WK-*),
#             at -j 1 and in a worker at -j 2, through -o, -statement-report (W3, W4) and -compare, and through a
#             forged delta-resolver equivalence (O5-dual: the refusal names the user name and the canonical one)
#   W5, W6    a dependency cycle (D1-D3, D9) and a dependency named by the empty path (D7)
#   W7, W13   a missing segment (S1-S3, S8), with coqc's and rocq native-precompile's refusal (C1-C10)
#   W8        a negative segment position (S6), an unreadable position at or past EOF (S7-maxpos, S7-maxeof,
#             S7-atend), and a sparse hole whose read overflows the file offset (S7-hole)
#   W9        the table of segments: name lengths, the reader's errors (T1-T13)
#   W10       a summary that is not a record of 5 fields (P1-P3)
#   W11       escaped and bounded texts (P4-P6, N2, N3, WK-*, the long chains and names)
#   W12       Validate's refusal, its `Context:` dump kept as in stock (V1-V5)
#   H         controls: honest files and the refusals stock already makes with exit 1, as in stock
#
# routes rec (the client with its closure), norec, dep (the forged library a dependency), depval, admit, and chal
# (the forged files as the challenge of a -compare run), at -j 1, 2 and 16. For a REF row the judge reads the exit
# status, the whole refusal line with the tree's absolute path, the row's extras (no `Statement report` warning,
# no verdict file, the -j 2 worker's line and the main process's `Worker process PID exited with code 1`), and
# the refusal holds only 0x0A and 0x20-0x7E apart from the path; runner.py documents each check.
#
# This script makes the trees: the honest fixtures of rocqchk_crafted/src/ (in each ORDER), the 120-library ring,
# the long-named n1 and wk<n> libraries written here, the inputs of the reproducer, rebuilt by its own
# make_inputs.py and recdep.ml (rocqchk_crafted/repro/, from
# bet2469-preexisting-repro.tar.gz, sha256 ab4cc2d3446f25526690a15e67d1e86ad676b8c853c50bbd9e5942dd895eec0c,
# whose README.md has sha256 b51c6bd922da83e8aa1b1f9aa3659617d3a4a6e855d6f011d87968be5e1c8fdc), then each
# forged tree, a copy of an honest one whose .vo files rocqchk_crafted/edit.ml (values, through
# misc/rocqchk_forge_lib.ml) or rocqchk_crafted/vot.py (header and table of segments) rewrites. A tree that
# cannot be made fails each row that reads it, except optional near-maximum sparse files on an unavailable
# tmpfs or a filesystem that refuses their size. Then runner.py runs the rows: `ok <id>`, `FAIL <id> (path <W>):
# <what differs>` or `skipped <id>` (optional sparse files, or C6-C8, C10 without the native compiler), and the last
# line `cases: <run> run, <ok> ok, <seconds> s`. Each row's output is misc/rocqchk_crafted.out/<id>.out, its exit
# status <id>.exit (the number, the signal's name or `timeout`), the verdict file of a -compare run that wrote one
# <id>.verdict, and the trees' log misc/rocqchk_crafted.out/trees.log. Run from test-suite/, as the misc rule of
# test-suite/Makefile runs it.

: "${BIN:=$(dirname "$(command -v rocq)")/}"
[ -f misc/rocqchk_forge_lib.ml ] || { echo "misc/rocqchk_crafted.sh: run it from test-suite/"; exit 1; }

start=$(date +%s)
TS=$(pwd)
H=$TS/misc/rocqchk_crafted
O=$TS/misc/rocqchk_crafted.out
BINDIR=$(cd "$BIN" && pwd) || { echo "misc/rocqchk_crafted.sh: no directory $BIN"; exit 1; }
RQ=$BINDIR/rocq
RC=$BINDIR/rocqchk
rm -rf "$O"
mkdir -p "$O"
W=$(mktemp -d) && W=$(cd "$W" && pwd -P) || { echo "misc/rocqchk_crafted.sh: mktemp -d failed"; exit 1; }
SPARSE=
trap 'rm -rf "$W"; if [ -n "$SPARSE" ]; then rm -rf "$SPARSE"; fi' EXIT
TR=$W/trees
mkdir -p "$TR"
LOG=$O/trees.log
: > "$LOG"
# Huge sparse files must be on tmpfs, not the ordinary trees' overlay filesystem.
sparse_why=
if [ "$(stat -f -c %T /dev/shm 2>> "$LOG")" != tmpfs ]; then
  sparse_why="/dev/shm is not an available tmpfs"
elif ! SPARSE=$(mktemp -d /dev/shm/rocqchk-crafted.XXXXXX 2>> "$LOG"); then
  sparse_why="cannot create a private directory on /dev/shm"
fi

# status <tree> <text>: "honest", "ok: <verified lines>", "FAILED: <why>" or "skipped: <filesystem reason>"
status() {
  echo "$2" > "$TR/$1/forge.status"
  case $2 in FAILED*) echo "note: tree $1 was not made (misc/rocqchk_crafted.out/trees.log)" ;; esac
}
made() { grep -q -e '^honest$' -e '^ok:' "$TR/$1/forge.status" 2> /dev/null; }
clean_aux() { find "$1" \( -name '*.glob' -o -name '.*.aux' -o -name '*.vos' -o -name '*.vok' \) -delete; }
# compiled <tree> <file.v>...: compile the files in that order in the tree, bound to T, and record its status
compiled() {
  local t=$1 f
  shift
  if ( cd "$TR/$t" && for f in "$@"; do "$RQ" c -q -native-compiler no -R . T "$f" || exit 1; done ) \
       >> "$LOG" 2>&1; then
    clean_aux "$TR/$t"
    status "$t" honest
  else
    status "$t" "FAILED: it does not compile"
  fi
}

# The honest fixtures. When src/c5/X.v is missing or empty, every row that reads c5 or a tree forged from it must
# FAIL.
for fam in c5 c5s c5a c5as c5u c5d c3 chain diamond; do
  mkdir -p "$TR/$fam"
  cp "$H/src/$fam/"*.v "$TR/$fam/" 2>> "$LOG"
  mapfile -t order < "$H/src/$fam/ORDER"
  compiled "$fam" "${order[@]/%/.v}"
done
# ring: L000 requires L001, ..., L118 requires L119; the forger makes L119 require L000, a cycle of 120 libraries
# whose chain of names is longer than 1,024 bytes
mkdir -p "$TR/ring"
printf 'Definition l := Prop.\n' > "$TR/ring/L119.v"
for i in $(seq 118 -1 0); do
  printf 'Require T.L%03d.\nDefinition l := T.L%03d.l.\n' $((i + 1)) $((i + 1)) > "$TR/ring/$(printf 'L%03d' "$i").v"
done
compiled ring $(for i in $(seq 119 -1 0); do printf 'L%03d.v ' "$i"; done)
# n1: an honest library whose name is 1,058 bytes, T.<210 a>.<210 b>.<210 c>.<210 d>.<210 e>.X (each component
# under the 255 bytes of a file name), and its client T.Y
d5=$(for c in a b c d e; do printf "$c%.0s" $(seq 210); printf /; done)
d5=${d5%/}
mkdir -p "$TR/n1/$d5"
printf 'Definition x := Prop.\n' > "$TR/n1/$d5/X.v"
ln="T.${d5//\//.}.X"
printf 'Require %s.\nDefinition y := %s.x.\n' "$ln" "$ln" > "$TR/n1/Y.v"
compiled n1 "$d5/X.v" Y.v
# wk<n>: X's opaque constant is named so that T.X.<name> is n bytes (n = 1023, 1024, 1025; the name is q, then
# alpha, two bytes of UTF-8, then a's), for the worker's line `while checking the opaque proof of <name>.`
for n in 1023 1024 1025; do
  lab=$'q\xce\xb1'$(printf 'a%.0s' $(seq $((n - 7))))
  mkdir -p "$TR/wk$n"
  printf 'Theorem %s : Type. Proof. exact Prop. Qed.\nDefinition s : Type := %s.\n' "$lab" "$lab" > "$TR/wk$n/X.v"
  compiled "wk$n" X.v
done
# The reproducer's inputs, rebuilt by its own make_inputs.py (which compiles repro/src/ and runs
# recdep.ml, both from test-suite/)
REP=$W/repro/out
reprows=(honest r1-emptytable r2-recdep r3-noopq r3-nosum r4-namelen-neg r5-sum-is-opq r5-sum-is-lib)
if python3 "$H/repro/make_inputs.py" "$RQ" "$REP" >> "$LOG" 2>&1; then
  for row in "${reprows[@]}"; do
    mkdir -p "$TR/rep-$row"
    cp "$REP/inputs/$row/"*.vo "$TR/rep-$row/"
    if [ "$row" = honest ]; then status rep-honest honest; else status "rep-$row" "ok: make_inputs.py row $row"; fi
  done
else
  for row in "${reprows[@]}"; do
    mkdir -p "$TR/rep-$row"
    status "rep-$row" "FAILED: make_inputs.py failed"
  done
fi

# forged <tree> <base tree> <command>...: copy the base tree to <tree> and run the command here (test-suite/),
# @D@ being the tree; the tree is made when the command exits 0 and prints a `verified` line.
E=$H/edit.ml
V=$H/vot.py
forged() {
  local t=$1 base=$2 rc x args=() out=$W/forge.out
  shift 2
  rm -rf "${TR:?}/$t"
  mkdir -p "$TR/$t"
  if ! made "$base"; then
    status "$t" "FAILED: its base tree $base was not made"
    return
  fi
  cp -a "$TR/$base/." "$TR/$t/" && rm -f "$TR/$t/forge.status"
  for x in "$@"; do args+=("${x//@D@/$TR/$t}"); done
  "${args[@]}" > "$out" 2>&1
  rc=$?
  { printf '=== %s: %s\n' "$t" "${args[*]}"; cat "$out"; printf '=== exit %s\n' "$rc"; } >> "$LOG"
  if [ "$rc" = 0 ] && grep -q -a '^verified' "$out"; then
    status "$t" "ok: $(grep -a '^verified' "$out" | tr -d '\000' | tr '\n' ' ' | head -c 1500)"
  else
    status "$t" "FAILED: the forger failed"
  fi
}
# redigested <tree> <base tree> <edit>...: forged, the edit.ml command <edit> on X.vo, then Client.vo redigested
# against the new X.vo (the sh -c string joins the edit's words with single spaces)
redigested() {
  local t=$1 b=$2
  shift 2
  forged "$t" "$b" sh -c "ocaml '$E' $* && ocaml '$E' redigest @D@/Client.vo @D@/X.vo T.X"
}
# sparse <tree> <segment> <position>: copy only the small honest c5 tree, edit its position, then extend X.vo.
# Position and file length change no library payload, so Client.vo needs no new digest.
sparse() {
  local t=$1 s=$2 pos=$3 rc out=$W/forge.out
  mkdir -p "$TR/$t"
  if ! made c5 || [ ! -f "$TR/c5/X.vo" ] || [ ! -f "$TR/c5/Client.vo" ]; then
    status "$t" "FAILED: its base tree c5 was not made"
    return
  fi
  if [ -n "$sparse_why" ]; then
    status "$t" "skipped: $sparse_why"
    return
  fi
  if ! mkdir "$SPARSE/$t" || ! cp -a "$TR/c5/." "$SPARSE/$t/"; then
    status "$t" "FAILED: cannot copy its base tree c5"
    return
  fi
  rmdir "$TR/$t" && ln -s "$SPARSE/$t" "$TR/$t" || {
    mkdir -p "$TR/$t"
    status "$t" "FAILED: cannot link its sparse tree"
    return
  }
  python3 "$V" sparse "$TR/$t/X.vo" "$s" "$pos" 9223372036854775806 > "$out" 2>&1
  rc=$?
  { printf '=== %s: sparse %s %s\n' "$t" "$s" "$pos"; cat "$out"; printf '=== exit %s\n' "$rc"; } >> "$LOG"
  if [ "$rc" = 0 ] && grep -q -a '^verified sparse:' "$out"; then
    status "$t" "ok: $(cat "$out")"
  elif [ "$rc" = 3 ]; then
    status "$t" "skipped: filesystem refused sparse extension"
  else
    status "$t" "FAILED: the forger failed"
  fi
}
# W1: an opaque index outside its table (c3: three proofs, its table cut to 2, q2's index 2 = the length)
forged o2 c3 ocaml "$E" table @D@/X.vo @D@/X.vo cut 2
forged o3 c5 ocaml "$E" handle @D@/X.vo @D@/X.vo q index 1001
forged o4 c5 ocaml "$E" handle @D@/X.vo @D@/X.vo q index -1
forged o4max c5 ocaml "$E" handle @D@/X.vo @D@/X.vo q index max
forged o4min c5 ocaml "$E" handle @D@/X.vo @D@/X.vo q index min
forged o4p c5 ocaml "$E" handle @D@/X.vo @D@/X.vo q index 2
forged o7 c5 ocaml "$E" table @D@/X.vo @D@/X.vo cut 0
forged o6 c5s ocaml "$E" table @D@/X.vo @D@/X.vo cut 0
forged o10 c5 ocaml "$E" table @D@/X.vo @D@/X.vo none 0
forged o7u c5u ocaml "$E" table @D@/X.vo @D@/X.vo cut 0
for n in 1023 1024 1025; do forged "wk$n-cut" "wk$n" ocaml "$E" table @D@/X.vo @D@/X.vo cut 0; done
# nonempty tables on the report, compare and -o routes (Client redigested: the admitted X's library changed)
redigested o3r c5 handle @D@/X.vo @D@/X.vo q index 1001
redigested o4r c5 handle @D@/X.vo @D@/X.vo q index -1
redigested o6neg c5s mhandle @D@/X.vo @D@/X.vo M q index -1
redigested o6eq c5s mhandle @D@/X.vo @D@/X.vo M q index 1
redigested o6far c5s mhandle @D@/X.vo @D@/X.vo M q index 1001
# W2: a handle that names a library no loaded library holds (Client redigested for the admitted report rows)
redigested o5 c5 handle @D@/X.vo @D@/X.vo q dp T.Nope
forged o5long c5 ocaml "$E" handle @D@/X.vo @D@/X.vo q dp "T.{ctl:1048576}"
redigested o5a c5a handle @D@/X.vo @D@/X.vo q dp T.Nope
redigested o5as c5as mhandle @D@/X.vo @D@/X.vo M q dp T.Nope
redigested o5s c5s mhandle @D@/X.vo @D@/X.vo M q dp T.Nope
# W2 through a handle whose library is not a library name (a 16-byte NUL string, tag 252, not a list): Validate
# refuses it on a validated route, so only the dependency route (X a dependency of the checked Client, -o reading
# its sealed M.q) reaches the is_dirpath guards (without them, LibraryOrdered.compare's List.rev segfaults)
redigested o5n c5s mhandle @D@/X.vo @D@/X.vo M q dpraw 16
# W2 through a forged delta-resolver equivalence (c5d): the admitted Holder's root resolver gives q the canonical
# name T.Target.q and q's handle names T.Nope; Client is compiled again against that Holder.vo (a redigested client
# would lose the pair), so that its `use` names the pair the compiler reads through the resolver (cterm prints it).
# coqc runs in a subshell in the tree: edit.ml's #use is relative to test-suite/.
forged o5d c5d sh -c "ocaml '$E' handle @D@/Holder.vo @D@/Holder.vo q dp T.Nope && ocaml '$E' equiv @D@/Holder.vo @D@/Holder.vo q T.Target && (cd @D@ && '$RQ' c -q -native-compiler no -R . T Client.v && rm -f Client.glob .Client.aux Client.vos Client.vok) && ocaml '$E' cterm @D@/Client.vo use"
# W5, W6: the dependency walk
forged d1 c5 ocaml "$E" deps @D@/X.vo @D@/X.vo add T.X @D@/X.vo
forged d3 chain ocaml "$E" deps @D@/C.vo @D@/C.vo add T.A @D@/A.vo
forged d7 c5 ocaml "$E" deps @D@/X.vo @D@/X.vo name ""
forged d9 ring ocaml "$E" deps @D@/L119.vo @D@/L119.vo add T.L000 @D@/L000.vo
forged d7lib c5 ocaml "$E" cdeps @D@/X.vo @D@/X.vo name ""
# W7, W8: the segment lookup and position
forged s2 c5 python3 "$V" rename @D@/X.vo library librarz
forged s2c c5 python3 "$V" rename @D@/X.vo summary summarz
forged s5 c5 python3 "$V" rename @D@/X.vo vmlibrary vmlibrarz
for s in summary library opaques; do
  forged "s6-$s" c5 python3 "$V" position @D@/X.vo "$s" -1
  forged "s6b-$s" c5 python3 "$V" position @D@/X.vo "$s" -2
  forged "s6c-$s" c5 python3 "$V" position @D@/X.vo "$s" -9223372036854775808
  forged "s7-$s" c5 python3 "$V" position @D@/X.vo "$s" end+1000
  # a position past the end of the file and past the largest offset lseek takes (Linux: EINVAL), as a crafted
  # file can hold it: the seek must not end in Sys_error (BET-2483 tester)
  forged "s7max-$s" c5 python3 "$V" position @D@/X.vo "$s" 9223372036854775807
  forged "s9z-$s" c5 python3 "$V" position @D@/X.vo "$s" 0
  forged "s9l-$s" c5 python3 "$V" position @D@/X.vo "$s" end-1
done
# One private tmpfs directory holds all sparse trees; never copy or inspect X.vo in full after extension.
for s in summary library opaques; do
  sparse "s7eof-$s" "$s" 9223372036854775807
  sparse "s7end-$s" "$s" 9223372036854775806
  sparse "s7hole-$s" "$s" end-100
  for offset in 65535 65536 65537 200000; do sparse "s7hole$offset-$s" "$s" "end-$offset"; done
done
forged t7neg2 rep-honest python3 "$V" sumpos @D@/X.vo -2
# W9: the table of segments (the reproducer's honest X.vo and ClX.vo)
forged t2 rep-honest python3 "$V" namelen @D@/X.vo 0 0x80000000
forged t3 rep-honest python3 "$V" namelen @D@/X.vo 0 0x7FFFFFFF
forged t4 rep-honest python3 "$V" namelen-left @D@/X.vo 0 1
forged t5 rep-honest python3 "$V" namelen-left @D@/X.vo 0 0
forged t12 rep-honest python3 "$V" namelen @D@/X.vo 0 0x40000000
forged t6neg rep-honest python3 "$V" count @D@/X.vo 0xFFFFFFFF
forged t6max rep-honest python3 "$V" count @D@/X.vo 0x7FFFFFFF
forged t6zero rep-honest python3 "$V" count @D@/X.vo 0
forged t7neg rep-honest python3 "$V" sumpos @D@/X.vo -1
forged t7past rep-honest python3 "$V" sumpos @D@/X.vo end+100
forged t7hdr rep-honest python3 "$V" sumpos @D@/X.vo 4
forged t7zero rep-honest python3 "$V" sumpos @D@/X.vo 0
forged t7entry rep-honest python3 "$V" sumpos-entry @D@/X.vo 1 4
forged t8pos rep-honest sh -c "python3 '$V' cut @D@/X.vo \$(python3 '$V' table @D@/X.vo | tail -n 1 | cut -f2) pos"
forged t8len rep-honest sh -c "python3 '$V' cut @D@/X.vo \$(python3 '$V' table @D@/X.vo | tail -n 1 | cut -f2) len"
forged t8dig rep-honest sh -c "python3 '$V' cut @D@/X.vo \$(python3 '$V' table @D@/X.vo | tail -n 1 | cut -f2) digest"
forged t8f0 rep-honest python3 "$V" truncate @D@/X.vo 0
forged t8f4 rep-honest python3 "$V" truncate @D@/X.vo 4
forged t8f15 rep-honest python3 "$V" truncate @D@/X.vo 15
forged t10 rep-honest python3 "$V" magic @D@/X.vo 0x12345678
forged t11 rep-honest python3 "$V" version @D@/X.vo 0x12345678
forged t13 rep-honest sh -c "rm @D@/X.vo && mkdir @D@/X.vo && test -d @D@/X.vo && echo 'verified isdir: X.vo is a directory'"
# W10, W11: the summary's version field and representation, and the printed texts
forged p3 rep-honest ocaml "$E" ocaml @D@/X.vo @D@/X.vo imm
forged p3si rep-honest ocaml "$E" sumimm @D@/X.vo @D@/X.vo
forged n1lab n1 sh -c "f=\$(find @D@ -name X.vo) && ocaml '$E' label \"\$f\" \"\$f\" x lit:1x"
forged n1comp n1 sh -c "f=\$(find @D@ -name X.vo) && ocaml '$E' compname \"\$f\" \"\$f\" T.Z"
forged p3b rep-honest ocaml "$E" ocaml @D@/X.vo @D@/X.vo block
forged p3tag rep-honest ocaml "$E" sumtag @D@/X.vo @D@/X.vo 1
forged p3s4 rep-honest ocaml "$E" sumsize @D@/X.vo @D@/X.vo 4
forged p3s6 rep-honest ocaml "$E" sumsize @D@/X.vo @D@/X.vo 6
forged p4 rep-honest ocaml "$E" ocaml @D@/X.vo @D@/X.vo ctl:1048576
forged p4c rep-honest ocaml "$E" ocaml @D@/X.vo @D@/X.vo ctl:40
forged p5 rep-honest ocaml "$E" ocaml @D@/X.vo @D@/X.vo lit:4.14.1
for s in 63 64 65; do forged "p5-$s" rep-honest ocaml "$E" ocaml @D@/X.vo @D@/X.vo "ascii:$s"; done
forged p5empty rep-honest ocaml "$E" ocaml @D@/X.vo @D@/X.vo lit:
forged p6label c5 ocaml "$E" label @D@/X.vo @D@/X.vo s ctl:1048576
for s in 1023 1024 1025; do forged "p6l-$s" c5 ocaml "$E" label @D@/X.vo @D@/X.vo s "ctl:$s"; done
forged p6comp c5 ocaml "$E" compname @D@/X.vo @D@/X.vo "T.{ctl:1048576}"
forged p6clash c5 ocaml "$E" mdname @D@/X.vo @D@/X.vo "T.{ascii:1048576}"
forged p6notfound c5 ocaml "$E" deps @D@/X.vo @D@/X.vo name "T.{ascii:1048576}"
forged p6unmapped c5 ocaml "$E" deps @D@/X.vo @D@/X.vo name "{ascii:1048576}.Y"
forged p6nfu c5 ocaml "$E" deps @D@/X.vo @D@/X.vo name $'T.{lit:\xce\xb1\xce\xb2\xce\xb3}'
forged p6bad8 c5 ocaml "$E" label @D@/X.vo @D@/X.vo s bad8:1048576
# W12: Validate (the reproducer's row 5 shapes are read validated from rep-r5-*)
forged v2 c5 python3 "$V" wrongtype @D@/X.vo opaques library
forged v3 c5 python3 "$V" wrongtype @D@/X.vo library summary
forged v4 c5 python3 "$V" wrongtype @D@/X.vo summary library
# the coqc client, beside each tree a coqc row reads
for t in s2 s2c s5 rep-r3-noopq rep-r3-nosum t2 c5 o7; do cp "$H/src/use/Use.v" "$TR/$t/"; done

# The rows. The build's OCaml version is in the version-mismatch message; rocq native-precompile needs OCaml's
# native compiler, with which a build has native dynlink.
ocamlv=$("$RQ" --print-version 2> /dev/null | cut -d' ' -f2)
coqlib=$("$RQ" -where 2> /dev/null)
if "$RQ" -config 2> /dev/null | grep -qx 'HASNATDYNLINK=true'; then native=yes; else native=no; fi
maxint=$(printf 'print_int max_int;;\n' | ocaml -stdin)
python3 "$H/runner.py" --cases "$H/cases.tsv" --trees "$TR" --work "$W/cases" --out "$O" --repro "$REP" \
  --rc "$RC" --rq "$RQ" --coqlib "$coqlib" --ocaml-version "$ocamlv" --native "$native" --start "$start" \
  --max-int "$maxint"
rc=$?
exit "$rc"
