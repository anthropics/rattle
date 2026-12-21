#!/bin/bash
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

# A theorem covers the files that only an expansion names, so an edit of one puts it out of date.
set -euo pipefail

work=$1
shift
logic=(--logic-hashes "$LOGIC_HASHES")
while (($#)); do
  logic+=(--logic "$1=$2")
  shift 2
done
mkdir -p "$work/top"

# step STEP ARGUMENT...
step() {
  "$RATTLE" "$1" --crate-name app --library-crates app --threads 8 --output "$work/app.$1" "${@:2}"
}

proving_step() {
  step "$@" "${logic[@]}" --checked-logic "$work/app.logic"
}
