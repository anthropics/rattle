#!/bin/bash
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

# run.sh [WORK] fetches, builds and measures everything in the folder WORK. README.md lists the settings.
set -euo pipefail
here=$(dirname "$(realpath "$0")")
hash awk bzip2 curl find getconf grep gzip lscpu sed tar taskset xargs
work=${1:-zlib-benchmark}
[ ! -e "$work" ] || [ -d "$work/downloads" ] || { echo "$work has other files" >&2; exit 1; }
mkdir -p "$work"/{downloads,programs,results}

for variant in lean-zip faster assembly; do
  if [ -n "${PROGRAMS:-}" ]; then
    install "$PROGRAMS/rattle-$variant" "$work/programs"
  else
    (cd "$here" && bazel build --define=variant=$variant //examples/zlib/benchmark/drivers/rattle:driver)
    install "$here/../../../bazel-bin/examples/zlib/benchmark/drivers/rattle/driver" "$work/programs/rattle-$variant"
  fi
done

cd "$work"
grep -o 'https://.*' "$here/sources.txt" | while read -r url; do
  file=downloads/${url##*/}
  [ -z "${MIRROR:-}" ] || url=$MIRROR/${url##*/}
