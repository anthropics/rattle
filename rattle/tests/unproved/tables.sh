#!/bin/bash
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

# The linker reads a file 64 items at a time, and has to find a static's slots wherever that cuts.
set -euo pipefail

work=$1
mkdir -p "$work"
core=(--crate-name core --library-crates core "$(dirname "$0")/../../library/core/src/lib.rt")
"$RATTLE" interface "${core[@]}" --output "$work/core.rti" --codegen-output "$work/core.rtc"
"$RATTLE" bodies "${core[@]}" --output "$work/core.rtb"

for count in $(seq 64 127); do
