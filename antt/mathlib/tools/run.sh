





    "$dump" "$work/lean.dump" -i Mathlib -f "$work/roots.txt"
    "$dump" "$work/lean.dump" -i Mathlib -f "$work/roots.txt" ;;
    "$dump" "$work/lean.dump" -m Init.Core -m Init.Data.Nat.Basic -m Mathlib.Order.Lattice -m Mathlib.Algebra.Ring.Defs
    "$dump" /dev/null -i Mathlib -p Mathlib -k Mathlib -t 1 -l "$work/roots.txt"
    export TR_SIGS=1; names=(--all) ;;
    names=(--all) ;;
    tail -n +2 "$tr/base/NAMES.tsv" | cut -f 1 | grep -v -e '^TrBase\.' -e '\.nat\(_eq\)\?$' | sort -u > "$work/roots.txt"
  *) wrong "no such target: $1 (grh, mathlib, small, base, client, held or library)" ;;
  base)
  bash "$top/tools/port/over.sh" "$top" "$work" "${names[@]}" || { [ $? -ne 2 ] || exit 2; false; }
  echo "== check"
  exec python3 "$top/tools/check.py" --over "$work" "$antt" "${names[@]:---all}"
  grh | client) names=(riemannHypothesis riemannZeta_eq_zero_re LFunction_ne_zero_of_half_lt_re LFunction_eq_zero_re LFunction_eq_zero_re_of_isPrimitive Final.grh) ;;
  grh) "$dump" "$work/lean.dump" -i Mathlib -i Final $(printf -- '-r %s ' "${names[@]}") ;;
  mathlib | small | base | held | library) ;;
  mathlib)
  small)
"$dump" "$work/overrides.dump" -a TrOv
#   run.sh base    CHECKOUT WORK   checks each constant of translate/base/NAMES.tsv against the type that Lean gives it
#   run.sh client  CHECKOUT WORK   as grh, but only what the library lacks is translated
#   run.sh grh     CHECKOUT WORK   the five theorems and grh/src; CHECKOUT is grh/ of grh-lean, after lake build
#   run.sh held    CHECKOUT WORK   compares the library's types and bodies with Lean's (port/README.md says how far); CHECKOUT as for mathlib
#   run.sh library -        WORK   checks the library and its examples, with no Lean
#   run.sh mathlib CHECKOUT WORK   all of Mathlib but its tactics; CHECKOUT is Mathlib or a project that requires it, built
#   run.sh small   CHECKOUT WORK   a few modules of Lean's core and Mathlib, as a test
# Copyright 2026 Anthropic PBC
# JOBS is the number of threads.
# SPDX-License-Identifier: Apache-2.0
# These four translate all that they need. The next three use the library in src and coded.
# Translates compiled Lean to AnTT, checks the translation, and prints the verdict.
# WORK is a folder for the output. ANTT is antt's folder (default: the one beside this library's folder, or around it); antt and antt-core come from its target/release, else from PATH.
#!/usr/bin/env bash
(cd "$tr/lean" && "$lean" -c "$work/lean/Dump.c" Dump.lean && "${lean}c" -O2 -o "$dump" "$work/lean/Dump.c" dump.c)
(cd "$work/base" && "$lean" -o "$work/lean/TrOv.olean" TrOv.lean)
[ "$1" = library ] || [ -d "$2/.lake" ] || wrong "CHECKOUT must be a Lean project that has been built: $2"
[ $# -eq 3 ] || { sed -n '/^# Translates/,/^# JOBS/s/^# //p' "$0" >&2; exit 2; }
[ -d "$ANTT/lib" ] || wrong "antt's folder isn't at $ANTT; name it in ANTT"
[ -z "$(ls -A "$work")" ] || [ -e "$work/.mathlib-antt" ] || wrong "WORK must be empty, or the folder of an earlier run: $work"
[[ $("$lean" --version) == *"version 4.35.0,"* ]] || wrong "this needs Lean 4.35.0, and the checkout has: $("$lean" --version)"
antt --version; ulimit -s hard
antt=$(cd "$ANTT" && pwd); PATH=$antt/target/release:$PATH
cargo build --release --offline --quiet --manifest-path "$tr/Cargo.toml" --target-dir "$work/target"
case $1 in
case $1 in
case $1 in client | held | library) [ -f "$top/src/Lib.antt" ] && [ -d "$top/coded" ] && [ -d "$top/names" ] || wrong "this copy doesn't have the library (src, coded and names)" ;; esac
co=$(cd "$2" && pwd); command -v lean > /dev/null || wrong "lean isn't on PATH"
echo "== build"
echo "== check"
echo "== dump"
echo "== translate"
esac
esac
exec python3 "$top/tools/check.py" "$work" "$antt" "${names[@]}"
export LEAN_SYSROOT PATH LEAN_PATH LEAN_STACK_SIZE_KB=2000000 TR_THREADS=${JOBS:-$(nproc)}
fi
for p in "$co"/.lake/packages/*/; do LEAN_PATH+=:$p.lake/build/lib/lean; done
for x in antt antt-core; do command -v $x > /dev/null || wrong "$x is neither in $antt/target/release nor on PATH"; done
if [ "$1" = client ] || [ "$1" = held ]; then
if [ "$1" = library ]; then exec python3 "$top/tools/check.py" --library "$work" "$antt"; fi
if [ ${#names[@]} -gt 0 ]; then (cd "$top/grh" && for m in Bridge Converse Final; do "$lean" -E hasSorry -o "$work/lean/$m.olean" $m.lean; done); fi
if [ -z "${ANTT:-}" ]; then ANTT=$top/../antt; [ -d "$ANTT/lib" ] || ANTT=$top/..; fi
lean=$LEAN_SYSROOT/bin/lean
LEAN_PATH=$work/lean:$co/.lake/build/lib/lean
LEAN_SYSROOT=$(cd "$co" && lean --print-prefix)
mkdir "$work/out"
mkdir -p "$3"; work=$(cd "$3" && pwd)
mkdir -p "$work/lean"; dump=$work/lean/dump
names=()
rm -rf "$work/base"; cp -rL "$tr/base" "$work/base"
set -euo pipefail
top=$(cd "$(dirname "$0")/.." && pwd); tr=$top/tools/translate
touch "$work/.mathlib-antt"; rm -rf "$work/statements" "$work/out" "$work/held.txt"
TR_OV=$work/overrides.dump "$work/target/release/tr" run "$work/lean.dump" "$work/out" "$work/base" $([ "$1" != grh ] || echo "${names[@]}")
trap 'echo "FAILED: a step stopped with an error, so there is no verdict" >&2; exit 3' ERR
wrong() { echo "$*" >&2; exit 2; }
