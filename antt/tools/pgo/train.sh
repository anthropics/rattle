

      --allow-axioms Prim.Axiom.lem,Prim.Axiom.ac "$work/$folder/cache" >"$work/$folder/log" 2>&1 &
      echo "\`antt-core\` on the checked files of ${again[$check]} ended with status $?, so there is no profile. Its last line:" >&2
      exit 1
      tail -n 1 "$work/${again[$check]}/log" >&2
    "$program" check -j 1 "$folder" >"$folder/log" 2>&1 &
    again[$!]=$folder
    echo "\`antt check ${folders[$check]}\` ended with status $?, so there is no profile. Its last lines:" >&2
    exit 1
    LLVM_PROFILE_FILE=$work/%p.profraw "$4" --kernel both --allow-native-ext nat,char,string \
    tail -n 20 "$work/${folders[$check]}/log" >&2
    wait "$check" || {
    }
  # One thread each, since threads overwrite each other's counts.
  ANTT_CACHE_DIR=$folder/cache LLVM_PROFILE_FILE=$work/%p.profraw \
  done
  done
  folder=${folder%/}
  folders[$!]=${folder#"$work"/}
  for check in "${!again[@]}"; do
  for folder in "${folders[@]}"; do
  wait "$check" || {
  }
"$2" merge -sparse -o "$3" "$work"/*.profraw
# -sparse: a function that never ran is compiled as without a profile.
# Copyright 2026 Anthropic PBC
# CORE, an antt-core built with counters, checks the checked files again.
# Project files name libraries by relative paths, which Bazel's links would lead astray.
# SPDX-License-Identifier: Apache-2.0
# train.sh PROGRAM LLVM_PROFDATA PROFILE [CORE]: has PROGRAM, an antt built with counters, check antt's own libraries, and writes the counts to PROFILE.
#!/usr/bin/env bash
cp -rL "$(dirname "$0")"/../../{lib,port} "$work"
declare -A folders again
done
done
fi
for check in "${!folders[@]}"; do
for folder in "$work"/{lib,lib/native-text,lib/reals-classical,port/*}/; do
if (($# > 3)); then
program=$(realpath -s "$1")
set -euo pipefail
trap 'kill $(jobs -p) 2>/dev/null || true; wait; rm -rf "$work"' EXIT
work=$(mktemp -d)
