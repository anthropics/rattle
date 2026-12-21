#!/usr/bin/env bash
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

# Translates compiled Lean to AnTT, checks the translation, and prints the verdict.
#   run.sh grh     CHECKOUT WORK   the five theorems and grh/src; CHECKOUT is grh/ of grh-lean, after lake build
#   run.sh mathlib CHECKOUT WORK   all of Mathlib but its tactics; CHECKOUT is Mathlib or a project that requires it, built
#   run.sh small   CHECKOUT WORK   a few modules of Lean's core and Mathlib, as a test
#   run.sh base    CHECKOUT WORK   checks each constant of translate/base/NAMES.tsv against the type that Lean gives it
# These four translate all that they need. The next three use the library in src and coded.
#   run.sh client  CHECKOUT WORK   as grh, but only what the library lacks is translated
#   run.sh held    CHECKOUT WORK   compares the library's types and bodies with Lean's (port/README.md says how far); CHECKOUT as for mathlib
#   run.sh library -        WORK   checks the library and its examples, with no Lean
# WORK is a folder for the output. ANTT is antt's folder (default: the one beside this library's folder, or around it); antt and antt-core come from its target/release, else from PATH.
# JOBS is the number of threads.
set -euo pipefail
[ $# -eq 3 ] || { sed -n '/^# Translates/,/^# JOBS/s/^# //p' "$0" >&2; exit 2; }
trap 'echo "FAILED: a step stopped with an error, so there is no verdict" >&2; exit 3' ERR
wrong() { echo "$*" >&2; exit 2; }
names=()
case $1 in
  grh | client) names=(riemannHypothesis riemannZeta_eq_zero_re LFunction_ne_zero_of_half_lt_re LFunction_eq_zero_re LFunction_eq_zero_re_of_isPrimitive Final.grh) ;;
  mathlib | small | base | held | library) ;;
  *) wrong "no such target: $1 (grh, mathlib, small, base, client, held or library)" ;;
esac
top=$(cd "$(dirname "$0")/.." && pwd); tr=$top/tools/translate
if [ -z "${ANTT:-}" ]; then ANTT=$top/../antt; [ -d "$ANTT/lib" ] || ANTT=$top/..; fi
[ -d "$ANTT/lib" ] || wrong "antt's folder isn't at $ANTT; name it in ANTT"
case $1 in client | held | library) [ -f "$top/src/Lib.antt" ] && [ -d "$top/coded" ] && [ -d "$top/names" ] || wrong "this copy doesn't have the library (src, coded and names)" ;; esac
[ "$1" = library ] || [ -d "$2/.lake" ] || wrong "CHECKOUT must be a Lean project that has been built: $2"
antt=$(cd "$ANTT" && pwd); PATH=$antt/target/release:$PATH
for x in antt antt-core; do command -v $x > /dev/null || wrong "$x is neither in $antt/target/release nor on PATH"; done
mkdir -p "$3"; work=$(cd "$3" && pwd)
[ -z "$(ls -A "$work")" ] || [ -e "$work/.mathlib-antt" ] || wrong "WORK must be empty, or the folder of an earlier run: $work"
touch "$work/.mathlib-antt"; rm -rf "$work/statements" "$work/out" "$work/held.txt"
antt --version; ulimit -s hard
if [ "$1" = library ]; then exec python3 "$top/tools/check.py" --library "$work" "$antt"; fi

co=$(cd "$2" && pwd); command -v lean > /dev/null || wrong "lean isn't on PATH"
LEAN_SYSROOT=$(cd "$co" && lean --print-prefix)
lean=$LEAN_SYSROOT/bin/lean
