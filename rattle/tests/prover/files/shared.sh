#!/bin/bash
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

# Two functions' closures may read one large constant, which is then among the items of both.
set -euo pipefail

work=$1
shift
logic=(--logic-hashes "$LOGIC_HASHES")
while (($#)); do
  logic+=(--logic "$1=$2")
  shift 2
done
mkdir -p "$work"

# step STEP CRATE ARGUMENT...
step() {
  "$RATTLE" "$1" --crate-name "$2" --library-crates core --threads 8 --output "$work/$2.$1" "${@:3}"
}

proving_step() {
  step "$@" "${logic[@]}" --checked-logic "$work/core.logic"
}

core=$(dirname "$0")/../../../library/core
step logic core "${logic[@]}"
step interface core "$core/src/lib.rt"
proving_step contracts core "$core/src/lib.rt" \
