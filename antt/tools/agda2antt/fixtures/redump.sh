


    --agda-flags "--cubical --erasure"
    grep -E '^\((seeds|begin\)|entry |end )' "$WORK/$name/work/dumps/$r.dump" >"$dumps/$r.dump"
  "$BIN" dump --library "$src/$(basename "$lib")" --work "$WORK/$name/work" "$@" "${roots[@]}" 2>"$WORK/$name/log"
  # Agda's progress lines hold this machine's paths
  --work "$WORK/cycle-order/work" CycleOrder 2>"$WORK/cycle-order/log"
  chmod -R u+w "$LIB.partial"
  cp -r "$(dirname "$CUB")/Cubical" "$CUB" "$LIB.partial/"
  cp -r "$(dirname "$lib")/." "$src/"
  done
  echo "redump: $name: ${#roots[@]} dump(s)"
  for d in "$dumps"/*.dump; do roots+=("$(basename "$d" .dump)"); done
  for r in "${roots[@]}"; do
  grep -E '^\((seeds|begin\)|entry |end )' "$WORK/cycle-order/work/dumps/$r.dump" >"$FIX/cycle-order/dumps/$r.dump"
  local name=$1 dumps=$2 lib=$3
  local src="$WORK/$name/agda" roots=()
  mkdir -p "$LIB.partial"
  mkdir -p "$src"
  mv "$LIB.partial" "$LIB"
  redump "$name" "$FIX/$name/dumps" "$FIX/$name"/agda/*.agda-lib --agda-flags "--without-K"
  redump "$name" "$FIX/$name/dumps" "$FIX/$name"/agda/*.agda-lib --library "$LIB/cubical.agda-lib"
  redump left-out "$FIX/left-out/dumps" "$FIX/left-out/agda/left-out.agda-lib" --agda-flags "--erasure"
  redump left-out-cubical "$FIX/left-out-cubical/dumps" "$FIX/left-out-cubical/agda/left-out-cubical.agda-lib" \
  redump uncurry-with-k "$FIX/uncurry-with-k" "$FIX/uncurry-with-k/with-k.agda-lib" --agda-flags "--with-K"
  rm -rf "${WORK:?}/$name"
  shift 3
  wanted "$name" || continue
  wanted "$name" || continue
"$BIN" dump --own --closure --agda-flags "--without-K" --library "$WORK"/cycle-order/agda/*.agda-lib \
#   tools/agda2antt/fixtures/redump.sh [WORKDIR [FIXTURE...]]
# Agda writes interface files beside a library, and an installed library may be read-only
# All the dumps together are too large a diff for one reviewed change: re-make what the change needs.
# as a second root, Base would be dumped whole.
# Copyright 2026 Anthropic PBC
# made by need: CycleOrder leads the walk to Base, whose dump holds only what CycleOrder uses. Given
# Makes the fixtures' dumps again: all of them, or those of the fixtures named.
# Needs Agda 2.8.0 and cubical-0.9 (tools/agda2antt/README.md).
# redump NAME DUMPS-DIR LIBRARY-FILE [dump's other arguments...]
# shellcheck disable=SC2012 # Nix store names hold no spaces or newlines
# SPDX-License-Identifier: Apache-2.0
# The roots of a fixture are the dumps it already has: to add one, create an empty dumps/ROOT.dump.
# Then bless the expected texts: AGDA2ANTT_BLESS_FIXTURES=1 cargo test -p agda2antt
#!/usr/bin/env bash
BIN=${CARGO_TARGET_DIR:-target}/release/agda2antt
cd "$(dirname "$0")/../../.."
cp -r "$FIX/cycle-order/agda" "$WORK/cycle-order/agda"
CUB=${CUBICAL_AGDA_LIB:-$(ls -d /nix/store/*-cubical-0.9/cubical.agda-lib | head -1)}
done
done
done
echo "redump: cycle-order: 2 dump(s)"
fi
fi
fi
FIX=tools/agda2antt/fixtures
for name in cannot-tell copies modules own-ctor-field ownership passed slips uncurry-left-alone with-named-type; do
for name in cubical-slips glue-impostor; do
for r in Base CycleOrder; do
if [[ ! -d "$LIB" ]]; then
if wanted left-out; then
if wanted uncurry-with-k; then
LIB="$WORK/cubical"
mkdir -p "$WORK/cycle-order"
ONLY=" ${*:2} "
redump() {
rm -rf "$WORK/cycle-order"
set -euo pipefail
tools/workspace/run cargo build --release -q -p agda2antt
wanted cycle-order || exit 0
wanted() { [[ "$ONLY" == "  " || "$ONLY" == *" $1 "* ]]; }
WORK=$(realpath -m "${1:-${XDG_CACHE_HOME:-$HOME/.cache}/agda2antt-redump}")
}
