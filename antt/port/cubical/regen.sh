
  chmod -R u+w "$LIB.partial"
  cp -r "$(dirname "$CUB")/Cubical" "$CUB" "$LIB.partial/"
  echo "regen.sh: no cubical library at $CUB — set CUBICAL_AGDA_LIB to its cubical.agda-lib" >&2
  exit 2
  if [[ -e "$LIB.partial" ]]; then chmod -R u+w "$LIB.partial"; rm -rf "$LIB.partial"; fi
  mkdir "$LIB.partial"
  mkdir -p "$WORK"
  mv "$LIB.partial" "$LIB"
  { printf '%s\n\n' "$NOTICE"; cat "$file"; } > "$file.new" && mv "$file.new" "$file"
"$BIN/agda2antt" port --library "$LIB/$(basename "$CUB")" --header-note "$NOTE" --work "$WORK" --out "$TREE/src" "${ROOTS[@]}"
"$BIN/agda2antt" prune --root "$TREE" --antt "$BIN/antt"
"$BIN/agda2antt" residue --root "$TREE" --antt "$BIN/antt" --work "$WORK"
#   port/cubical/regen.sh [WORKDIR]
# "Commands") and an installed library may be read-only: work on a copy of its sources under WORKDIR,
# `unfoldable` marks, which the converter does not write.
# a whole one
# Copyright 2026 Anthropic PBC
# directory, never committed (cleared first, so tables of modules no
# each file begins with the notice that its twin under third_party/cubical has
# It leaves the checked-in src/ alone, which is the source: there definitions have `unfolding` lines and
# longer generated do not linger)
# made under another name and moved into place, so that an interrupted copy is never taken for
# name of the library's directory: give a fresh WORKDIR when that directory's contents change.
# residue tables to WORKDIR/residue, prune the tree to the declarations antt admits, then `antt fmt` it.
# Run from anywhere on a machine with agda + cubical-0.9 (see
# sorted: the order in which the dumps are read decides the order of a module's declarations
# SPDX-License-Identifier: Apache-2.0
# the cubical library from $CUBICAL_AGDA_LIB if set. WORKDIR keeps a copy of the library under the
# the residue (what antt does not admit, and why) is the repair worklist: written to the work
# the tree begins with what is written by hand
# the tree keeps only what antt admits: every module must check in full, and a module
# tools/agda2antt/README.md):
# Translate the roots in ROOTS from Agda into a tree of its own, WORKDIR/tree: splice overrides/, write the
# Under --no-forcing Agda writes interface files beside the library (tools/agda2antt/README.md,
# Uses $CARGO_TARGET_DIR if set, else target/ under the antt directory; takes
# with nothing admitted is left out
#!/usr/bin/env bash
BIN=${CARGO_TARGET_DIR:-target}/release
cd "$(dirname "$0")/../.."
cp -rL port/cubical/src/Cubical/Core "$TREE/src/Cubical/"
cp -rL port/cubical/{antt-project.json,SPELLINGS.tsv,overrides} "$TREE/"
CUB=${CUBICAL_AGDA_LIB:-$(printf '%s\n' /nix/store/*-cubical-0.9/cubical.agda-lib | head -1)}
done
echo "regen: residue tables in $WORK/residue; the admitted declarations in $TREE/src"
fi
fi
find "$TREE/src" -name '*.antt' -print0 | xargs -0 "$BIN/antt" fmt
grep -rLxF --include='*.antt' -e "$NOTICE" "$TREE/src" | while IFS= read -r file; do
if [[ ! -d "$LIB" ]]; then
if [[ ! -f "$CUB" ]]; then
LIB="$WORK/$(basename "$(dirname "$CUB")")"
mapfile -t ROOTS < <(grep -v '^#' port/cubical/ROOTS | grep . | LC_ALL=C sort)
mkdir -p "$TREE/src/Cubical"
NOTE="Written by port/cubical/regen.sh, to compare with port/cubical/src. Only the declarations antt admits are kept here; the rest, and why, are the residue tables that regeneration writes into its work directory (tools/agda2antt/README.md)."
NOTICE=$(head -n 1 port/cubical/src/Cubical/Foundations/Prelude.antt)
rm -rf "$TREE"
rm -rf "$WORK/residue"
set -euo pipefail
tools/workspace/run cargo build --release -q -p antt -p agda2antt
TREE="$WORK/tree"
WORK=${1:-${XDG_CACHE_HOME:-$HOME/.cache}/agda2antt-work}
