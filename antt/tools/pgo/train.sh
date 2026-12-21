#!/usr/bin/env bash
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

# train.sh PROGRAM LLVM_PROFDATA PROFILE [CORE]: has PROGRAM, an antt built with counters, check antt's own libraries, and writes the counts to PROFILE.
# CORE, an antt-core built with counters, checks the checked files again.
set -euo pipefail
program=$(realpath -s "$1")
work=$(mktemp -d)
trap 'kill $(jobs -p) 2>/dev/null || true; wait; rm -rf "$work"' EXIT
# Project files name libraries by relative paths, which Bazel's links would lead astray.
cp -rL "$(dirname "$0")"/../../{lib,port} "$work"

declare -A folders again
for folder in "$work"/{lib,lib/native-text,lib/reals-classical,port/*}/; do
  folder=${folder%/}
  # One thread each, since threads overwrite each other's counts.
  ANTT_CACHE_DIR=$folder/cache LLVM_PROFILE_FILE=$work/%p.profraw \
    "$program" check -j 1 "$folder" >"$folder/log" 2>&1 &
  folders[$!]=${folder#"$work"/}
done
for check in "${!folders[@]}"; do
