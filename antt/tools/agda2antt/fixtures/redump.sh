#!/usr/bin/env bash
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

# Makes the fixtures' dumps again: all of them, or those of the fixtures named.
# Needs Agda 2.8.0 and cubical-0.9 (tools/agda2antt/README.md).
#   tools/agda2antt/fixtures/redump.sh [WORKDIR [FIXTURE...]]
# All the dumps together are too large a diff for one reviewed change: re-make what the change needs.
# The roots of a fixture are the dumps it already has: to add one, create an empty dumps/ROOT.dump.
# Then bless the expected texts: AGDA2ANTT_BLESS_FIXTURES=1 cargo test -p agda2antt
set -euo pipefail
WORK=$(realpath -m "${1:-${XDG_CACHE_HOME:-$HOME/.cache}/agda2antt-redump}")
ONLY=" ${*:2} "
wanted() { [[ "$ONLY" == "  " || "$ONLY" == *" $1 "* ]]; }
cd "$(dirname "$0")/../../.."
FIX=tools/agda2antt/fixtures
tools/workspace/run cargo build --release -q -p agda2antt
BIN=${CARGO_TARGET_DIR:-target}/release/agda2antt
# Agda writes interface files beside a library, and an installed library may be read-only
# shellcheck disable=SC2012 # Nix store names hold no spaces or newlines
CUB=${CUBICAL_AGDA_LIB:-$(ls -d /nix/store/*-cubical-0.9/cubical.agda-lib | head -1)}
LIB="$WORK/cubical"
if [[ ! -d "$LIB" ]]; then
  mkdir -p "$LIB.partial"
  cp -r "$(dirname "$CUB")/Cubical" "$CUB" "$LIB.partial/"
  chmod -R u+w "$LIB.partial"
  mv "$LIB.partial" "$LIB"
fi

# redump NAME DUMPS-DIR LIBRARY-FILE [dump's other arguments...]
redump() {
  local name=$1 dumps=$2 lib=$3
  shift 3
  local src="$WORK/$name/agda" roots=()
  rm -rf "${WORK:?}/$name"
  mkdir -p "$src"
  cp -r "$(dirname "$lib")/." "$src/"
