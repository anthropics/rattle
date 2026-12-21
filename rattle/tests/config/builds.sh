#!/bin/bash
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

# Builds programs with other limits than the build's, at each level and with no proofs, and runs them.
set -euo pipefail

rattle=$(realpath -s "$RATTLE")
here=$(realpath -s "$(dirname "$0")")
core=$here/../../library/core/src/lib.rt
mkdir -p "$1"
cd "$1"

# step STEP CRATE ARGUMENT...
step() {
    "$rattle" "$1" --library-crates core --crate-name "$2" --output "$2.$1" "${limits[@]}" "${@:3}"
}

# exits STATUS ROOT LEVEL...
exits() {
    local level status
    for level in "${@:3}"; do
        step build app --unproved $level "core=$core" "app=$2,core"
        ./app.build && status=0 || status=$?
        [[ $status == "$1" ]] || { echo "$level, ${limits[*]}: $2 exited with $status"; exit 1; }
    done
}

