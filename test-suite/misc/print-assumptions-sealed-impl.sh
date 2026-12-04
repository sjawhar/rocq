#!/usr/bin/env bash
# Print Assumptions reads each name of a sealed module from the declaration
# its term was typed against, on every route a query takes. The table of rows
# is misc/print-assumptions-sealed-impl/: the row files, and expected.tsv, one
# line per case, the one owner of each case's query file and of the exact
# bytes the case must print. A case is one rocq c process whose stdout is
# judged whole, against the case's stdout bytes. Its id is <row>/<leg>.
#
# expected.tsv's columns: row, leg, file (relative to the table's
# directory), lib (the library name the leg compiles the file under, or - for
# an inline leg), flags (-, or a comma list of plugin, rewrite and
# impredicative-set), qfile (the exact text of Q_<row>.v, or - for an inline
# leg), source (where the bytes come from, for the reader) and stdout. In
# qfile and stdout, \\ is a backslash, \n a newline and \t a tab; no other
# escape exists. A line that starts with # is a comment.
#
# Every process is "rocq c -Q . T <file>", with the row's flags before -Q
# (plugin: -I <plugin>/src; rewrite: -allow-rewrite-rules;
# impredicative-set: -impredicative-set), under timeout --foreground 60, with
# stdin /dev/null, in a directory of its leg made fresh with mktemp -d:
#
# - inline: the row's file copied as <base name of the file>.v and
#   compiled; its stdout is the case.
# - library: setup, the library file <lib>.v compiled; then the case,
#   Q_<row>.v (qfile, byte for byte) compiled. <lib>.v is the row's file byte
#   for byte for a B or K row (a fixture, compiled under its own name), or
#   for a G, H or P row the row's file less every line that starts, after
#   leading blanks, with "Print Assumptions ", "Print All Dependencies ",
#   "Print Opaque Dependencies " or "Print Transparent Dependencies ".
# - shared-cold, shared-warm: the library leg twice in one directory, every
#   command with ROCQ_ASSUMPTIONS_SHARED_DIR set to one more directory, made
#   fresh and empty for the pair: cold = the library compiled, then the
#   query; warm = the library compiled again, then the query again. The warm
#   query must print the bytes of its line (the cold run's) and must write no
#   file in the shared directory: the files of that directory, by path and
#   sha256, before the warm compile of the library and after the warm query.
# - vok (G10): setup, "rocq c -Q . T -vos <lib>.v" and then "rocq c -Q . T
#   -vos Q_<row>.v", each of which must exit 0 and print nothing on stdout
#   or stderr; then the case, "rocq c -Q . T -vok Q_<row>.v", as
#   misc/print-assumptions-vok.sh runs them.
#
# The plugin of the plugin rows (coq-test-suite.elim_flag) is built once,
# before any case, as a setup step: misc/unchecked-eliminations/src and
# misc/unchecked-eliminations/_CoqProject are copied into a directory made
# with mktemp -d (misc/unchecked-eliminations.sh builds in place, so the two
# tests never share a build), then "rocq makefile -f _CoqProject -o
# Makefile" and "make src/elim_flag_plugin.cmxs" run there with $BIN on
# PATH, COQBIN=$BIN and the test suite's OCAMLPATH.
#
# The rows and each row's legs are pinned in this script (pin below), not
# read from expected.tsv, so that deleting a row's lines from expected.tsv
# fails instead of leaving the test with fewer cases. The pin gives the
# required cases, in the order the script judges them. A case is judged when
# a line of expected.tsv gives it; only the required cases run.
#
# A build has no UncheckedOpaque arm when its ../vernac/assumptions.ml, a
# fixed path that no variable or flag of a run moves, does not hold the text
# "Axiom (UncheckedOpaque "; that arm, and the Set Skip Qed Typecheck option
# its rows use, come from other members of the release.
# Such a build skips each case of the rows that the rows column of the line
# of arms.tsv whose where is const and whose fragment starts with "Axiom
# (UncheckedOpaque " names, and leaves that line out of the arm inventory. A
# skipped case is not required, and gives, in its place in the pin's order,
# the line
#
#   skip <case>: this build has no UncheckedOpaque arm
#
# A build with the arm skips no case.
#
# Each required case gives one line, in the pin's order, the first of these
# whose condition holds (<step> names a setup step: plugin build, mktemp -d,
# lib-compile, warm lib-compile, vos <lib>.v, vos Q_<row>.v):
#
#   FAIL <case>: not judged
#       no line of expected.tsv gives the case;
#   FAIL <case>: judged twice
#       two or more lines of expected.tsv give the case;
#   FAIL <case>: expected.tsv line <n>: <why>
#       the case's line is not one the script can run: not 8 fields, an
#       empty field, a bad escape, a flag it does not know, or a lib or qfile
#       of - on a leg that needs it;
#   FAIL <case>: missing
#       the case's file is absent from misc/print-assumptions-sealed-impl/;
#   FAIL <case>: setup plugin build: exit <n>: <first stderr line>
#   FAIL <case>: setup plugin build: no src/elim_flag_plugin.cmxs
#   FAIL <case>: setup plugin build: mktemp -d failed
#       a plugin case, when the plugin build failed;
#   FAIL <case>: setup mktemp -d: failed
#       mktemp -d made no directory for the case's leg;
#   FAIL <case>: setup <step>: did not end in 60 s
#   FAIL <case>: setup <step>: exit <n>: <first stderr line>
#       a setup step of the case's leg exited 124 (the limit) or another
#       non-zero status, so the case did not run;
#   FAIL <case>: setup <step>: printed <first line>
#       a -vos step of the vok leg printed something (its first line of
#       stdout, else of stderr);
#   FAIL <case>: did not end in 60 s
#       the case exited 124, the limit;
#   FAIL <case>: exit <n>: <first stderr line>
#       the case exited <n>, not 0;
#   FAIL <case>: no output
#       the case exited 0 with an empty stdout;
#   FAIL <case>: printed <bytes>, written <bytes>
#       its stdout is not expected.tsv's stdout, byte for byte; both are
#       shown escaped as expected.tsv escapes them;
#   FAIL <row>/shared-warm: printed other bytes than the cold run: warm <bytes>, cold <bytes>
#       the warm query printed expected.tsv's bytes, but the cold query of
#       its row, run in the same pair, printed other bytes (both shown
#       escaped); a warm run with no cold query in its pair skips this;
#   FAIL <case>: tag in output
#       "<implementation>" or "<declared>", the tag of the implementation
#       view or of the declared view, is in its stdout or stderr;
#   FAIL <row>/shared-warm: wrote the shared directory: <a> added, <c> changed, first <path>
#       the warm run's own reason: <a> files of the shared directory were
#       added and <c> changed (by sha256) between the warm compile of the
#       library and the end of the warm query; <path> is the first of them;
#   ok <case>
#       none of the above.
#
# Then one line for each line of expected.tsv whose case the pin does not
# hold (once per case):
#
#   FAIL <case>: not a case of the pin
#
# Then the arm inventory. It reads $ASSUMPTIONS_ML (default
# ../vernac/assumptions.ml) and arms.tsv. In the source, it finds the
# function assumptions (the top-level "let assumptions", up to the next line
# that starts in column 0); in it, the fold's "| ConstRef" arm (where const)
# and "| IndRef" arm (where ind), each up to the next line indented no deeper
# than its own; in each, every "ContextObjectMap.add (Axiom (<Ctor> <arg>",
# whose fragment is "Axiom (<Ctor> <arg>"; in collect_theory_flags (up to its
# "in" line), every "has_<x> := true" (where theory); and, outside
# collect_theory_flags, every line of the function that sets "has_<x> :=
# true" (where env; the fragment is the line without its leading blanks and
# "| "). An arm is identified by (where, fragment), never by line number.
# Its lines:
#
#   FAIL arms: <why>
#       one line for each of: the source or arms.tsv absent; no function
#       assumptions, or not one "| ConstRef" arm, one "| IndRef" arm and one
#       collect_theory_flags in it; an Axiom of no form "Axiom (<Ctor>
#       <arg>", or outside both arms; an arm of the source with no line of
#       arms.tsv; a line of arms.tsv whose arm is not in the source, or that
#       is a second line for one arm, or not 7 fields, or of a where other
#       than const, ind, theory and env; a row line that names no row, a row
#       not in expected.tsv, or no mutant; a structural line that names no
#       evidence; a class other than row and structural;
#   ok arms: <n> arms of <source>, each with its line of arms.tsv
#       none of the above.
#
# Then:
#
#   cases required: <n>
#       the cases of the pin (870), less the skipped cases;
#   cases judged: <n>
#       the cases that lines of expected.tsv give, less the skipped cases;
#   cases passed: <n>
#       the ok lines.
#
# It exits 0 only when every case passed, the three counts are 870 less the
# skipped cases and the arm inventory passed. Every directory the script
# makes with mktemp -d it deletes by its exact path. It kills nothing:
# timeout --foreground 60 is its one limit. When mktemp -d makes no scratch
# directory at the start, its one line is "FAIL setup: mktemp -d failed".
# When ../vernac/assumptions.ml is absent, a first line "FAIL setup:
# ../vernac/assumptions.ml is absent" says so, and no case is skipped.

export PATH=$BIN:$PATH
export LC_ALL=C
# Only the shared legs set this variable.
unset ROCQ_ASSUMPTIONS_SHARED_DIR

here=misc/print-assumptions-sealed-impl
own_source=../vernac/assumptions.ml
arms_source=${ASSUMPTIONS_ML:-$own_source}
limit=60
total=870
# The query lines removed from a G, H or P row's file to make its library.
queries='^[[:space:]]*(Print Assumptions|Print All Dependencies|Print Opaque Dependencies|Print Transparent Dependencies) '

# The pin: each row as <row>:<legs>, in the order the cases are judged, where
# the legs are i (inline), l (library), s (shared-cold, then shared-warm)
# and v (vok), in that order.
pin="
B1:ls B2:ls B3:ls B4:ls B5:ls B6:ls B7:ls B8:ls B9:ls B10:ls
B11:ls B12:ls B13:ls B14:ls B15:ls B16:ls B17:ls B18:ls B19:ls B20:ls
B21:ls B22:ls B23:ls B24:ls B25:ls B26:ls B27:ls B28:ls B29:ls B30:ls
B31:ls B32:ls B33:ls B34:ls B35:ls B36:ls B37:ls B38:ls B39:ls B40:ls
B41:ls B42:ls B43:ls B44:ls B45:ls B46:ls B47:ls B48:ls B49:ls
B50:ls B51:ls B52:ls B53:ls B54:ls B55:ls B56:ls B57:ls B58:ls B59:ls B60:ls B61:ls
B62:ls B63:ls B64:ls B65:ls B66:ls B67:ls B68:ls
K1a:ls K1b:ls K2a:ls K2b:ls K3a:ls K3b:ls K4:ls K5:ls K6:ls
K7a:ls K7b:ls K7c:ls K8a:ls K8b:ls K8c:ls K9a:ls K9b:ls K9c:ls
K10:ls K11b:ls K11c:ls K11d:ls K12:ls K13:ls
K14a:ls K14b:ls K14c:ls K14d:ls K14e:ls K14f:ls K14g:ls K14h:ls
G1:ils G2:ils G3:ils G4:ils G5:ils G6:i G7:ils G8:ils G9:ils G10:v G11:ils
P01:ils P03:ils P05:ils P06:ils P07:ils P08:ils P09:ils P10:ils P11:ils
P12:ils P13:ils P14:ils P15:ils P16:ils P17:ils P18:ils P19:ils P20:ils
P22:ils P23:ils P24:ils P25:ils P26:ils P27:ils P28:ils P29:ils P30:ils
P31:ils P32:ils P33:ils P34:ils P35:ils P36:ils
P37:ils P38:ils P39:ils P40:ils P41:ils P42:ils P43:ils P44:ils P45:ils P46:ils
P47:ils P48:ils P49:ils P50:ils P51:ils
P52:ils P53:ils P54:ils P55:ils P56:ils P57:ils P58:ils P59:ils
P60:ils P61:ils P62:ils P63:ils P64:ils P65:ils P66:ils P67:ils P68:ils P69:ils
P70:ils P71:ils P72:ils P73:ils P74:ils P75:ils P76:ils P77:ils P78:ils P79:ils
P80:ils P81:ils P82:ils P83:ils P84:ils P85:ils P86:ils P87:ils P88:ils P89:ils
P90:ils P91:ils P92:ils P93:ils P94:ils P95:ils P96:ils P97:ils P98:ils P99:ils
P100:ils P101:ils P102:ils P103:ils P104:ils P105:ils P106:ils P107:ils P108:ils P109:ils
P110:ils P111:ils P112:ils P113:ils P114:ils P115:ils P116:ils
H1:il H1c:il H2:ils H2c:ils H3:ils H3c:ils H4:ils H4c:ils H5:ils H5c:ils
H7:ils H7c:ils H8:ils H8c:ils H8a:il H8ac:il H6:il H6c:il H9:il H9c:il
H10:il H10c:il H11:il H11c:il H12:ils H12c:ils
"

passed=0
failed=0
skipped=0
rc=0

# [verdict <case> <reason>]: "ok <case>" when <reason> is empty, else
# "FAIL <case>: <reason>".
verdict() {
  if [ -z "$2" ]; then
    echo "ok $1"
    passed=$((passed + 1))
  else
    echo "FAIL $1: $2"
    failed=1
  fi
}

# [same <file> <file>]: the two files hold the same bytes.
same() { cmp -s "$1" "$2"; }

# [escaped <file>]: the bytes of <file> on one line, escaped as expected.tsv
# escapes them.
escaped() {
  awk 'function esc(s,   o, i, c) {
         o = ""
         for (i = 1; i <= length(s); i++) {
           c = substr(s, i, 1)
           if (c == "\\") o = o "\\\\"
           else if (c == "\t") o = o "\\t"
           else o = o c
         }
         return o
       }
       NR > 1 { printf "%s", "\\n" }
       { printf "%s", esc($0) }' "$1"
  if [ -s "$1" ] && [ -z "$(tail -c 1 "$1")" ]; then printf '%s' '\n'; fi
}

# [rocq_c <dir> <label> <shared dir or empty> <args>...]: one "rocq c
# <args>" in <dir> under the limit, stdin /dev/null, stdout <dir>/<label>.out
# and stderr <dir>/<label>.err, with ROCQ_ASSUMPTIONS_SHARED_DIR set when the
# third argument is not empty. Its status goes to rc.
rocq_c() {
  local d=$1 label=$2 shared=$3
  shift 3
  (cd "$d" && env ${shared:+"ROCQ_ASSUMPTIONS_SHARED_DIR=$shared"} \
     timeout --foreground "$limit" rocq c "$@") \
    < /dev/null > "$d/$label.out" 2> "$d/$label.err"
  rc=$?
}

# [step_failed <dir>/<label>]: after rocq_c, when the step failed, prints
# its reason and returns 0; else returns 1.
step_failed() {
  if [ "$rc" = 124 ]; then
    echo "did not end in $limit s"
  elif [ "$rc" != 0 ]; then
    echo "exit $rc: $(head -n 1 "$1.err")"
  else
    return 1
  fi
}

# [loud <dir>/<label>]: as step_failed, and a step that printed anything on
# stdout or stderr fails too.
loud() {
  step_failed "$1" && return 0
  if [ -s "$1.out" ]; then
    echo "printed $(head -n 1 "$1.out")"
  elif [ -s "$1.err" ]; then
    echo "printed $(head -n 1 "$1.err")"
  else
    return 1
  fi
}

# [judge <case> <dir>/<label> <written> <own reason> <cold>]: after rocq_c
# of the case, its line, the first of the header's case verdicts whose
# condition holds; <own reason> is the warm run's, and <cold> the stdout of
# its row's cold query in the same pair, both empty for any other case.
judge() {
  local out=$2.out err=$2.err why=
  if why=$(step_failed "$2"); then
    :
  elif [ ! -s "$out" ]; then
    why="no output"
  elif ! same "$out" "$3"; then
    why="printed $(escaped "$out"), written $(escaped "$3")"
  elif [ -n "$5" ] && ! same "$out" "$5"; then
    why="printed other bytes than the cold run: warm $(escaped "$out"), cold $(escaped "$5")"
  elif grep -q -F -e '<implementation>' -e '<declared>' "$out" "$err"; then
    why="tag in output"
  else
    why=$4
  fi
  verdict "$1" "$why"
}

# [write_inputs <row> <file> <lib> <n> <dir>]: the library file <lib>.v and
# Q_<row>.v of a library, shared or vok leg in <dir> (see the header).
write_inputs() {
  case "$1" in
    B*|K*) cp "$here/$2" "$5/$3.v" ;;
    *) grep -v -E "$queries" "$here/$2" > "$5/$3.v" ;;
  esac
  cp "$scratch/$4.q" "$5/Q_$1.v"
}

# [snapshot <dir>]: a line "#", then each file under <dir> as "<sha256>
# <path>", sorted by path.
snapshot() {
  echo '#'
  (cd "$1" && find . -type f -exec sha256sum {} +) | sort -k 2
}

# [wrote <before> <after>]: the warm run's own reason when snapshot <after>
# holds a file absent from <before> or with other bytes; else nothing.
wrote() {
  awk 'NR == FNR { if ($0 != "#") b[substr($0, 67)] = substr($0, 1, 64); next }
       $0 == "#" { next }
       { p = substr($0, 67); h = substr($0, 1, 64)
         if (!(p in b)) added++
         else if (b[p] != h) changed++
         else next
         if (first == "") first = p }
       END { if (added + changed)
               printf "wrote the shared directory: %d added, %d changed, first %s", added, changed, first }' "$1" "$2"
}

# [pair_close]: deletes the directories of the open shared pair, if any.
pair_close() {
  if [ -n "$pair_d" ]; then rm -rf "$pair_d"; fi
  if [ -n "$pair_shared" ]; then rm -rf "$pair_shared"; fi
  pair_row=
  pair_d=
  pair_shared=
}

# [pair_open <row>]: a fresh work directory and a fresh empty shared
# directory for the shared pair of <row>; returns 1 when mktemp -d fails.
pair_open() {
  pair_close
  pair_row=$1
  pair_d=$(mktemp -d) && pair_shared=$(mktemp -d)
}

# [run_case <row> <leg> <n> <file> <lib> <flags>]: the case <row>/<leg> of
# line <n> of expected.tsv, run as its leg says (see the header), and its
# line.
run_case() {
  local row=$1 leg=$2 n=$3 file=$4 lib=$5 flags=$6 key=$1/$2 d why cold
  local -a fargs=()
  if [ ! -f "$here/$file" ]; then
    verdict "$key" missing
    return
  fi
  case ",$flags," in
    *,plugin,*)
      if [ -n "$plugin_why" ]; then
        verdict "$key" "setup plugin build: $plugin_why"
        return
      fi
      fargs+=(-I "$plugin/src") ;;
  esac
  case ",$flags," in *,rewrite,*) fargs+=(-allow-rewrite-rules) ;; esac
  case ",$flags," in *,impredicative-set,*) fargs+=(-impredicative-set) ;; esac
  case "$leg" in
    inline)
      d=$(mktemp -d) || { verdict "$key" "setup mktemp -d: failed"; return; }
      cp "$here/$file" "$d/${file##*/}"
      rocq_c "$d" case "" "${fargs[@]}" -Q . T "${file##*/}"
      judge "$key" "$d/case" "$scratch/$n.want" ""
      rm -rf "$d"
      ;;
    library)
      d=$(mktemp -d) || { verdict "$key" "setup mktemp -d: failed"; return; }
      write_inputs "$row" "$file" "$lib" "$n" "$d"
      rocq_c "$d" lib "" "${fargs[@]}" -Q . T "$lib.v"
      if why=$(step_failed "$d/lib"); then
        verdict "$key" "setup lib-compile: $why"
      else
        rocq_c "$d" case "" "${fargs[@]}" -Q . T "Q_$row.v"
        judge "$key" "$d/case" "$scratch/$n.want" ""
      fi
      rm -rf "$d"
      ;;
    shared-cold)
      pair_open "$row" || { verdict "$key" "setup mktemp -d: failed"; pair_close; return; }
      write_inputs "$row" "$file" "$lib" "$n" "$pair_d"
      rocq_c "$pair_d" cold-lib "$pair_shared" "${fargs[@]}" -Q . T "$lib.v"
      if why=$(step_failed "$pair_d/cold-lib"); then
        verdict "$key" "setup lib-compile: $why"
      else
        rocq_c "$pair_d" cold "$pair_shared" "${fargs[@]}" -Q . T "Q_$row.v"
        judge "$key" "$pair_d/cold" "$scratch/$n.want" ""
      fi
      ;;
    shared-warm)
      # The warm run shares the directories of its row's cold run; with no
      # cold run of its row, it has fresh ones. The snapshots of the shared
      # directory go to the work directory, outside it.
      if [ "$pair_row" != "$row" ] || [ -z "$pair_shared" ]; then
        pair_open "$row" || { verdict "$key" "setup mktemp -d: failed"; pair_close; return; }
      fi
      snapshot "$pair_shared" > "$pair_d/shared.before"
      write_inputs "$row" "$file" "$lib" "$n" "$pair_d"
      rocq_c "$pair_d" warm-lib "$pair_shared" "${fargs[@]}" -Q . T "$lib.v"
      if why=$(step_failed "$pair_d/warm-lib"); then
        verdict "$key" "setup warm lib-compile: $why"
      else
        rocq_c "$pair_d" warm "$pair_shared" "${fargs[@]}" -Q . T "Q_$row.v"
        snapshot "$pair_shared" > "$pair_d/shared.after"
        cold=
        if [ -f "$pair_d/cold.out" ]; then cold=$pair_d/cold.out; fi
        judge "$key" "$pair_d/warm" "$scratch/$n.want" \
          "$(wrote "$pair_d/shared.before" "$pair_d/shared.after")" "$cold"
      fi
      pair_close
      ;;
    vok)
      d=$(mktemp -d) || { verdict "$key" "setup mktemp -d: failed"; return; }
      write_inputs "$row" "$file" "$lib" "$n" "$d"
      rocq_c "$d" vos-lib "" "${fargs[@]}" -Q . T -vos "$lib.v"
      if why=$(loud "$d/vos-lib"); then
        verdict "$key" "setup vos $lib.v: $why"
      else
        rocq_c "$d" vos-query "" "${fargs[@]}" -Q . T -vos "Q_$row.v"
        if why=$(loud "$d/vos-query"); then
          verdict "$key" "setup vos Q_$row.v: $why"
        else
          rocq_c "$d" case "" "${fargs[@]}" -Q . T -vok "Q_$row.v"
          judge "$key" "$d/case" "$scratch/$n.want" ""
        fi
      fi
      rm -rf "$d"
      ;;
  esac
}

scratch=$(mktemp -d) || { echo "FAIL setup: mktemp -d failed"; exit 1; }

# The skip (see the header), decided from the build's own source alone: with
# no UncheckedOpaque arm there, skip_rows holds the rows of arms.tsv's line
# for that arm.
skip_rows=
opaque_arm='Axiom (UncheckedOpaque '
if [ ! -f "$own_source" ]; then
  echo "FAIL setup: $own_source is absent"
  failed=1
elif ! grep -q -F "$opaque_arm" "$own_source" && [ -f "$here/arms.tsv" ]; then
  skip_rows=$(awk -F '\t' -v arm="$opaque_arm" \
    '!/^#/ && $2 == "const" && index($3, arm) == 1 { gsub(",", " ", $5); printf "%s ", $5 }' "$here/arms.tsv")
fi

# The plan: from the pin and expected.tsv, one line per case of the pin in
# its order, "<row> <leg> <what> <n> <file> <lib> <flags>" (tab-separated;
# <what> is "run", "skip" for a case of a row of skip_rows, or the case's
# reason not to run, <n> the case's line among the data lines of
# expected.tsv), then one line per case of expected.tsv that the pin does not
# hold. For data line <n>, <n>.q holds its qfile and <n>.want its stdout,
# decoded; required, judged and rows hold the cases of the pin and the cases
# of expected.tsv, each less the skipped cases, and the rows of expected.tsv.
PIN=$pin awk -F '\t' -v dir="$scratch" -v skip=" $skip_rows " '
  function dec(s,   o, p, c) {
    o = ""
    while ((p = index(s, "\\")) > 0) {
      c = substr(s, p + 1, 1)
      if (c == "\\") o = o substr(s, 1, p - 1) "\\"
      else if (c == "n") o = o substr(s, 1, p - 1) "\n"
      else if (c == "t") o = o substr(s, 1, p - 1) "\t"
      else { bad_escape = 1; return o }
      s = substr(s, p + 2)
    }
    return o s
  }
  /^#/ || $0 == "" { next }
  {
    n++
    key = $1 "/" $2
    if (!(key in cnt)) { first[key] = n; keys[++nk] = key; keyrow[key] = $1; keyleg[key] = $2 }
    cnt[key]++
    if (!($1 in rowseen)) { rowseen[$1] = 1; rows = rows " " $1 }
    lineno[n] = FNR
    why = ""
    if (NF != 8) why = NF " fields, not 8"
    else {
      for (i = 1; i <= 8; i++) if ($i == "" && why == "") why = "field " i " is empty"
      if (why == "" && $5 != "-") {
        nf = split($5, f, ",")
        for (i = 1; i <= nf; i++)
          if (f[i] != "plugin" && f[i] != "rewrite" && f[i] != "impredicative-set" && why == "")
            why = "flag " f[i] " unknown"
      }
      if (why == "" && $2 != "inline" && ($4 == "-" || $6 == "-")) why = "no lib or no qfile on a " $2 " leg"
      if (why == "") {
        bad_escape = 0
        q = dec($6); w = dec($8)
        if (bad_escape) why = "a bad escape"
        else {
          printf "%s", q > (dir "/" n ".q"); close(dir "/" n ".q")
          printf "%s", w > (dir "/" n ".want"); close(dir "/" n ".want")
        }
      }
    }
    bad[n] = why
    info[n] = $3 "\t" $4 "\t" $5
  }
  END {
    legname["i"] = "inline"; legname["l"] = "library"; legname["v"] = "vok"
    np = split(ENVIRON["PIN"], e, " ")
    for (j = 1; j <= np; j++) {
      c = index(e[j], ":")
      row = substr(e[j], 1, c - 1); codes = substr(e[j], c + 1)
      nl = 0
      for (i = 1; i <= length(codes); i++) {
        x = substr(codes, i, 1)
        if (x == "s") { legs[++nl] = "shared-cold"; legs[++nl] = "shared-warm" }
        else legs[++nl] = legname[x]
      }
      for (i = 1; i <= nl; i++) {
        key = row "/" legs[i]
        pinned[key] = 1
        if (index(skip, " " row " ")) { print row "\t" legs[i] "\tskip\t-\t-\t-\t-"; continue }
        required++
        m = first[key]
        if (!(key in cnt)) what = "not judged"
        else if (cnt[key] > 1) what = "judged twice"
        else if (bad[m] != "") what = "expected.tsv line " lineno[m] ": " bad[m]
        else what = "run"
        if (what == "run") print row "\t" legs[i] "\trun\t" m "\t" info[m]
        else print row "\t" legs[i] "\t" what "\t-\t-\t-\t-"
      }
    }
    for (i = 1; i <= nk; i++) {
      if (!(keys[i] in pinned))
        print keyrow[keys[i]] "\t" keyleg[keys[i]] "\tnot a case of the pin\t-\t-\t-\t-"
      if (!(keyrow[keys[i]] != "" && index(skip, " " keyrow[keys[i]] " "))) judged++
    }
    print required + 0 > (dir "/required")
    print judged + 0 > (dir "/judged")
    print rows > (dir "/rows")
  }' "$here/expected.tsv" > "$scratch/plan"

# The plugin, built once (see the header).
plugin_why=
if plugin=$(mktemp -d); then
  (cp -R misc/unchecked-eliminations/src "$plugin/src" \
     && cp misc/unchecked-eliminations/_CoqProject "$plugin/_CoqProject" \
     && cd "$plugin" \
     && export COQBIN=$BIN \
     && rocq makefile -f _CoqProject -o Makefile \
     && make src/elim_flag_plugin.cmxs) \
    < /dev/null > "$scratch/plugin.out" 2> "$scratch/plugin.err"
  rc=$?
  if [ "$rc" != 0 ]; then
    plugin_why="exit $rc: $(head -n 1 "$scratch/plugin.err")"
  elif [ ! -f "$plugin/src/elim_flag_plugin.cmxs" ]; then
    plugin_why="no src/elim_flag_plugin.cmxs"
  fi
else
  plugin=
  plugin_why="mktemp -d failed"
fi

pair_row=
pair_d=
pair_shared=
while IFS=$'\t' read -r row leg what n file lib flags <&3; do
  if [ "$what" = run ]; then
    run_case "$row" "$leg" "$n" "$file" "$lib" "$flags"
  elif [ "$what" = skip ]; then
    echo "skip $row/$leg: this build has no UncheckedOpaque arm"
    skipped=$((skipped + 1))
  else
    verdict "$row/$leg" "$what"
    if [ "$leg" = shared-warm ]; then pair_close; fi
  fi
done 3< "$scratch/plan"
pair_close

# The arm inventory (see the header).
arms_ok=1
if [ ! -f "$arms_source" ]; then
  echo "FAIL arms: $arms_source is absent"
  arms_ok=0
elif [ ! -f "$here/arms.tsv" ]; then
  echo "FAIL arms: $here/arms.tsv is absent"
  arms_ok=0
else
  # The arms of the source, "A <where> <fragment> <line>", and its problems,
  # "P <why>", after a line "#".
  awk '
    function problem(s) { print "P\t" s }
    BEGIN { print "#" }
    !infn && /^let assumptions([^A-Za-z0-9_'"'"'].*)?$/ {
      if (found) problem("a second let assumptions at line " NR)
      infn = 1; found = 1; next
    }
    infn && /^[^ \t]/ { infn = 0 }
    !infn { next }
    {
      match($0, /^[ \t]*/); ind = RLENGTH
      if (arm != "" && $0 !~ /^[ \t]*$/ && ind <= armind) arm = ""
      if ($0 ~ /^[ \t]*\| ConstRef[ (]/) { arm = "const"; armind = ind; nconst++ }
      else if ($0 ~ /^[ \t]*\| IndRef[ (]/) { arm = "ind"; armind = ind; nind++ }
      if ($0 ~ /let collect_theory_flags/) { intheory = 1; ntheory++ }
      if (intheory) {
        s = $0
        while (match(s, /has_[A-Za-z0-9_]+ := true/)) {
          print "A\ttheory\t" substr(s, RSTART, RLENGTH) "\t" NR
          s = substr(s, RSTART + RLENGTH)
        }
        if ($0 ~ /^[ \t]*in[ \t]*$/) intheory = 0
      } else if ($0 ~ /has_[A-Za-z0-9_]+ := true/) {
        s = $0; sub(/^[ \t]*/, "", s); sub(/^\| /, "", s); sub(/[ \t]+$/, "", s)
        print "A\tenv\t" s "\t" NR
      }
      if (index($0, "ContextObjectMap.add (Axiom (")) {
        if (!match($0, /Axiom \([A-Z][A-Za-z0-9_]* [a-z_][A-Za-z0-9_'"'"']*/))
          problem("line " NR ": an Axiom not of the form Axiom (<Ctor> <arg>")
        else if (arm == "")
          problem("line " NR ": " substr($0, RSTART, RLENGTH) " is in neither the | ConstRef nor the | IndRef arm")
        else print "A\t" arm "\t" substr($0, RSTART, RLENGTH) "\t" NR
      }
    }
    END {
      if (!found) problem("no let assumptions")
      else {
        if (nconst != 1) problem((nconst + 0) " | ConstRef arms in assumptions, not 1")
        if (nind != 1) problem((nind + 0) " | IndRef arms in assumptions, not 1")
        if (ntheory != 1) problem((ntheory + 0) " collect_theory_flags in assumptions, not 1")
      }
    }' "$arms_source" > "$scratch/arms.src"
  awk -F '\t' -v src="$arms_source" -v rows=" $(cat "$scratch/rows") " \
    -v noarm="${skip_rows:+1}" -v opaque="$opaque_arm" '
    function fail(s) { print "FAIL arms: " s; nfail++ }
    NR == FNR {
      if ($1 == "P") fail($2 " (" src ")")
      else if ($1 == "A" && !(($2 SUBSEP $3) in at)) { at[$2 SUBSEP $3] = $4; arms[++na] = $2 SUBSEP $3 }
      next
    }
    /^#/ || $0 == "" { next }
    NF != 7 { fail("arms.tsv line " FNR ": " NF " fields, not 7"); next }
    noarm && $2 == "const" && index($3, opaque) == 1 { next }
    {
      id = $1; k = $2 SUBSEP $3
      if (k in line) { fail(id ": a second line for the " $2 " arm " $3 " (first " line[k] ")"); next }
      line[k] = id
      if ($2 !~ /^(const|ind|theory|env)$/) fail(id ": where " $2 " is none of const, ind, theory, env")
      else if (!(k in at)) fail(id ": its " $2 " arm " $3 " is not in " src)
      if ($4 == "row") {
        if ($5 == "-" || $5 == "") fail(id ": a row line that names no row")
        else {
          nr = split($5, r, ",")
          for (i = 1; i <= nr; i++)
            if (index(rows, " " r[i] " ") == 0) fail(id ": row " r[i] " is not in expected.tsv")
        }
        if ($6 == "-" || $6 == "") fail(id ": a row line with no mutant")
      } else if ($4 == "structural") {
        if ($7 == "-" || $7 == "") fail(id ": a structural line with no evidence")
      } else fail(id ": class " $4 " is neither row nor structural")
    }
    END {
      for (i = 1; i <= na; i++)
        if (!(arms[i] in line)) {
          split(arms[i], p, SUBSEP)
          fail("the " p[1] " arm " p[2] " (" src " line " at[arms[i]] ") has no line in arms.tsv")
        }
      if (!nfail) print "ok arms: " na " arms of " src ", each with its line of arms.tsv"
      exit (nfail > 0)
    }' "$scratch/arms.src" "$here/arms.tsv" || arms_ok=0
fi

required=$(cat "$scratch/required")
judged=$(cat "$scratch/judged")
echo "cases required: $required"
echo "cases judged: $judged"
echo "cases passed: $passed"

if [ -n "$plugin" ]; then rm -rf "$plugin"; fi
rm -rf "$scratch"

want=$((total - skipped))
[ "$failed" = 0 ] && [ "$arms_ok" = 1 ] && [ "$required" = "$want" ] \
  && [ "$judged" = "$want" ] && [ "$passed" = "$want" ]
