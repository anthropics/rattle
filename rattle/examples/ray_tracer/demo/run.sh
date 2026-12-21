#!/bin/bash
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

# Takes demo and claim. Renders tiny pictures, and compares how bright they are.
set -euo pipefail
shopt -s inherit_errexit

# brightness: checks the size of a 16 by 9 picture, and prints the mean of its bytes.
brightness() {
  cat > "$TEST_TMPDIR/picture"
  [ "$(head -c 12 "$TEST_TMPDIR/picture")" = "P6 16 9 255" ]
  tail -c +13 "$TEST_TMPDIR/picture" | od -An -v -tu1 -w1 |
    awk '{ sum += $1 } END { if (NR != 432) exit 1; print int(sum / NR) }'
}
