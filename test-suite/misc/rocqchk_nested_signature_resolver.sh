#!/usr/bin/env bash

# When rocqchk checks, by subtyping, that a module's implementation matches its
# stored type, it substitutes the stored type through the implementation's delta
# resolver. A nested module type keeps its own resolver, which the kernel does
# not merge into the enclosing module's, so an entry of that resolver keyed below
# the nested module type's path is spurious; read through the substitution it
# could rename a name there and hide a mismatch between an implementation field
# and the stored field it does not equal. Subtyping.check_signatures binds each
# nested module type's path with its own resolver, so such an entry renames
# nothing while the honest aliases of the module type still apply.
#
# Each forged library edits one leaf of a stored type and adds the resolver
# entry that would rename it back; rocqchk must refuse each with a module typing
# error:
#   B-kn, B-mp          the entry in M's implementation resolver, M.T.N.y ->
#                       M.T.y (a kernel name) or M.T.N -> M.T (a module path);
#   B-deep-kn, B-deep-mp the entry in M.T's own resolver but keyed below U, a
#                       module type nested one level deeper, refused by the same
#                       binding applied to U.

set -e

. misc/rocqchk-delta-alias/forge-lib.sh
ROOT=NSR
src=misc/rocqchk-nested-signature-resolver
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
LOG=$work/out.log

build "$src" Lib ClientOk
accept honest "$src" Lib ClientOk

for c in \
  "B-kn      kn impl:M   M.T.N.y   M.T.y   M.T.q   y M.T.N.y" \
  "B-mp      mp impl:M   M.T.N     M.T     M.T.q   y M.T.N.y" \
  "B-deep-kn kn impl:M/T M.T.U.P.w M.T.U.w M.T.U.s w M.T.U.P.w" \
  "B-deep-mp mp impl:M/T M.T.U.P   M.T.U   M.T.U.s w M.T.U.P.w"; do
  set -- $c
  F=$work/$1
  mkdir -p "$F"
  forge "$2-entry" "$src/Lib.vo" "$F/entry.vo" "$3" "$4" "$5"
  forge leaf "$F/entry.vo" "$F/Lib.vo" "$6" "$7" 1 "$8"
  refuse "$1" "Module typing error" "$F" Lib
done

exit $fail
