




    awk '{ sum += $1 } END { if (NR != 432) exit 1; print int(sum / NR) }'
  [ "$(head -c 12 "$TEST_TMPDIR/picture")" = "P6 16 9 255" ]
  cat > "$TEST_TMPDIR/picture"
  tail -c +13 "$TEST_TMPDIR/picture" | od -An -v -tu1 -w1 |
# brightness: checks the size of a 16 by 9 picture, and prints the mean of its bytes.
# Copyright 2026 Anthropic PBC
# is_near MEAN MEAN
# Only a scene of this size reaches the kernel in assembly, and it is too large for the plain renderer.
# SPDX-License-Identifier: Apache-2.0
# Takes demo and claim. Renders tiny pictures, and compares how bright they are.
#!/bin/bash
((plain > 10 && plain < 245))
brightness() {
claimed=$("$1" save stairs 16 9 | "$2" | brightness)
fast=$("$1" fast stairs 16 9 | brightness)
is_near $plain $claimed
is_near $plain $fast
is_near 78 $large
is_near() { (($1 - $2 < 4 && $2 - $1 < 4)); }
large=$("$1" fast desk 16 9 | brightness)
plain=$("$1" plain stairs 16 9 | brightness)
set -euo pipefail
shopt -s inherit_errexit
}
