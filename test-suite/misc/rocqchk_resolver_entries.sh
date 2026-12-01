#!/usr/bin/env bash

# rocqchk must check the delta resolver entries that no alias check reads,
# by the rule of checker/mod_checking.ml: forge.ml gives one resolver of a
# compiled library one entry, and rocqchk accepts or refuses the result.

set -e

. misc/rocqchk-delta-alias/forge-lib.sh
ROOT=ResolverEntries
W=$(mktemp -d)
trap 'rm -rf "$W"' EXIT
LOG=$W/out.log
L=$ROOT.Lib
O=$L.Outer

mkdir "$W/forged"
cp "$D/entries/Lib.v" "$W/Lib.v"
cp coqchk/resolver_functor_alias.v "$W/Alias.v"
$coqc -noinit -allow-rewrite-rules -R "$W" "$ROOT" "$W/Lib.v"
$coqc -R "$W" "$ROOT" "$W/Alias.v"
accept honest "$W" Lib Alias

# entry <library> <command> <argument>...: forged/<library>.vo is
# <library>.vo with forge.ml <command> <argument>... applied.
entry() {
  local lib=$1 command=$2
  shift 2
  rm -f "$W"/forged/*
  forge "$command" "$W/$lib.vo" "$W/forged/$lib.vo" "$@"
}

# accepted <case> <library>: rocqchk must accept forged/<library>.vo.
accepted() { accept "$1" "$W/forged" "$2"; }

# refused <case> <library> <owner> <text>: rocqchk must refuse
# forged/<library>.vo with the fatal error "The delta resolver of <owner>
# <text>", where only a dot is special in an extended regular expression.
refused() {
  local line="Fatal Error: The delta resolver of $3 $4"
  refuse "$1" "^${line//./\\.}\$" "$W/forged" "$2"
}

entry Lib kn-entry Outer Outer.F.x Other.x
accepted functor Lib
entry Lib kn-entry Outer Outer.F.x Other.ghost
refused functor-label Lib "$O" \
  "has an invalid entry $O.F.x -> $L.Other.ghost: the target does not have the label of the key."
entry Lib kn-entry Outer Outer.F.x Outer.x
refused functor-undeclared Lib "$O" \
  "has an invalid entry $O.F.x -> $O.x: the target is not declared."
entry Lib kn-entry Outer Outer.F.x Other.x 1
refused functor-hash Lib "$O" \
  "has an invalid entry $O.F.x -> $L.Other.x: the stored hash of the key is not the hash of its name."

entry Lib kn-entry . ghost Other.ghost
accepted undeclared Lib
entry Lib kn-entry . ghost real
refused undeclared-label Lib "$L" \
  "has an invalid entry $L.ghost -> $L.real: the target does not have the label of the key."
entry Lib kn-entry . ghost Outer.ghost
refused undeclared-undeclared Lib "$L" \
  "has an invalid entry $L.ghost -> $O.ghost: the target is not declared."

# The resolvers of a module type, a functor and a module's implementation.
for owner in Arg Outer.F impl:S; do
  m=${owner#impl:}
  entry Lib kn-entry "$owner" "$m.ghost" Other.ghost
  accepted "$owner" Lib
  entry Lib kn-entry "$owner" "$m.ghost" Outer.ghost
  refused "$owner-undeclared" Lib "$L.$m" \
    "has an invalid entry $L.$m.ghost -> $O.ghost: the target is not declared."
done

# The resolver of the type of the parameter P of Outer.F, whose path rocqchk
# prints after a dirpath.
entry Lib kn-entry ^Outer.F ^Outer.F:ghost Other.ghost
accepted parameter Lib
entry Lib kn-entry ^Outer.F ^Outer.F:ghost Outer.ghost
refuse parameter-undeclared \
  "^Fatal Error: The delta resolver of [^ ]+\.P has an invalid entry [^ ]+\.P\.ghost -> ${O//./\\.}\.ghost: the target is not declared\.\$" \
  "$W/forged" Lib

for target in Other Outer Arg Outer.F ^Outer.F .; do
  entry Lib mp-entry Outer Outer.Other "$target"
  accepted "module-$target" Lib
done
entry Lib mp-entry Outer Outer.Other Outer.F.Other
refused module-undeclared Lib "$O" \
  "has an invalid entry $O.Other -> $O.F.Other: the target is not declared."

# A key at the declared module Outer2, which holds a module type.
entry Lib mp-entry . Outer2 Nowhere
refused module-declared Lib "$L" \
  "has an invalid entry $L.Outer2 -> $L.Nowhere: the target is not declared."

entry Lib kn-entry A A.r C.r
accepted rules Lib
entry Lib kn-entry A A.r D.r
refused rules-constant Lib "$L.A" \
  "has an invalid entry $L.A.r -> $L.D.r: the key is a rewrite rules block and the target is not."
entry Lib kn-entry A A.r Other.r
refused rules-undeclared Lib "$L.A" \
  "has an invalid entry $L.A.r -> $L.Other.r: the target is not declared."

entry Lib kn-entry Outer Other.x Outer.F.x
refused outside-name Lib "$O" \
  "has an invalid entry $L.Other.x -> $O.F.x: the key is outside of $O."
entry Lib mp-entry Outer Other Outer
refused outside-path Lib "$O" \
  "has an invalid entry $L.Other -> $O: the key is outside of $O."
# A key outside the owner that no library declares, with a declared target.
entry Lib kn-entry Outer Nowhere.ghost Other.ghost
refused outside-undeclared-name Lib "$O" \
  "has an invalid entry $L.Nowhere.ghost -> $L.Other.ghost: the key is outside of $O."
entry Lib mp-entry Outer Nowhere Other
refused outside-undeclared-path Lib "$O" \
  "has an invalid entry $L.Nowhere -> $L.Other: the key is outside of $O."
entry Lib mp-entry Outer . Other
refused above Lib "$O" \
  "has an invalid entry $L -> $L.Other: the key is a prefix of $O."
entry Lib root Outer .
refused root Lib "$O" "is not rooted at $O."

# An inline hint in the resolver of the module type Arg: a key below the
# owner gives its field no other name and is accepted; a key outside the
# owner is refused, as a kernel name key there is.
entry Lib inline Arg Arg.p
accepted inline Lib
entry Lib inline Arg Other.ghost
refused inline-outside Lib "$L.Arg" \
  "has an invalid inline hint $L.Other.ghost: the key is outside of $L.Arg."

# A lift mark in the resolver of Outer: a key at or below the owner marks a
# module untouched by substitution and is accepted; a key outside the owner
# is refused, as a module path key there is.
entry Lib lift Outer Outer.F
accepted lift Lib
entry Lib lift Outer Other
refused lift-outside Lib "$O" \
  "has an invalid lift mark $L.Other: the key is outside of $O."

# The honest entries of M.E.K and M.E.L in coqchk/resolver_functor_alias.v,
# retargeted to a path that no declaration holds.
for k in K L; do
  entry Alias mp-target M "M.E.$k" Z
  refused "Alias-$k-undeclared" Alias "$ROOT.Alias.M" \
    "has an invalid entry $ROOT.Alias.M.E.$k -> $ROOT.Alias.Z: the target is not declared."
done

exit $fail
