


    [ ! -d "$own.$step.cache" ] || echo "$own.$step.cache"
  # A verdict type checks its own part of each crate of the library.
  done
  for step in contracts theorem $([[ $crate = library/* ]] || echo typing) verdict; do
  own=$bin/${crate%:*}/$(name "$crate")
# caches.sh FOLDER: lists, in order, the caches that `bazel build //FOLDER` left as it proved that program.
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
#!/bin/bash
bin=$(realpath "${BIN:-bazel-bin}")
cd "$(dirname "$0")/../.."
done
for crate in $(crates "$1"); do
ls -d "$bin"/bazel/checked_linux_logic "$bin"/compiler/*logic 2> /dev/null
set -euo pipefail
source bootstrap/steps.sh
