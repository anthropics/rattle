#!/usr/bin/env bash
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

# Translate the roots in ROOTS from Agda into a tree of its own, WORKDIR/tree: splice overrides/, write the
# residue tables to WORKDIR/residue, prune the tree to the declarations antt admits, then `antt fmt` it.
# It leaves the checked-in src/ alone, which is the source: there definitions have `unfolding` lines and
# `unfoldable` marks, which the converter does not write.
# Run from anywhere on a machine with agda + cubical-0.9 (see
# tools/agda2antt/README.md):
#   port/cubical/regen.sh [WORKDIR]
# Uses $CARGO_TARGET_DIR if set, else target/ under the antt directory; takes
# the cubical library from $CUBICAL_AGDA_LIB if set. WORKDIR keeps a copy of the library under the
# name of the library's directory: give a fresh WORKDIR when that directory's contents change.
set -euo pipefail
cd "$(dirname "$0")/../.."
WORK=${1:-${XDG_CACHE_HOME:-$HOME/.cache}/agda2antt-work}
CUB=${CUBICAL_AGDA_LIB:-$(printf '%s\n' /nix/store/*-cubical-0.9/cubical.agda-lib | head -1)}
if [[ ! -f "$CUB" ]]; then
  echo "regen.sh: no cubical library at $CUB — set CUBICAL_AGDA_LIB to its cubical.agda-lib" >&2
  exit 2
fi
# Under --no-forcing Agda writes interface files beside the library (tools/agda2antt/README.md,
# "Commands") and an installed library may be read-only: work on a copy of its sources under WORKDIR,
# made under another name and moved into place, so that an interrupted copy is never taken for
# a whole one
LIB="$WORK/$(basename "$(dirname "$CUB")")"
if [[ ! -d "$LIB" ]]; then
  mkdir -p "$WORK"
  if [[ -e "$LIB.partial" ]]; then chmod -R u+w "$LIB.partial"; rm -rf "$LIB.partial"; fi
  mkdir "$LIB.partial"
