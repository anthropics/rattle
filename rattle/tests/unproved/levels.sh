#!/bin/bash
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

# O3 copies whole bodies, so a dev object below has to keep what only its own code names.
set -euo pipefail

work=$1
mkdir -p "$work"
core=(--crate-name core --library-crates core "$(dirname "$0")/../../library/core/src/lib.rt")
"$RATTLE" interface "${core[@]}" --output "$work/core.rti" --codegen-output "$work/core.rtc"
"$RATTLE" bodies "${core[@]}" --output "$work/core.rtb" --export-output "$work/core.rtg"
"$RATTLE" object --crate-name core --library-crates core --output "$work/core.rts" "$work/core.rtb"

cat > "$work/low.rt" << END
fn step(x: u8) -> u8 { x ^ 7 }
