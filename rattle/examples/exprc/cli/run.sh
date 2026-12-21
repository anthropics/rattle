

# Compiles the README's expression with the program that it is given, and runs the result.
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
# Writing over a copy keeps it executable.
#!/bin/bash
[ "$("$TEST_TMPDIR/program")" = -21 ]
cp /usr/bin/true "$TEST_TMPDIR/program"
echo '1 2 add 7 mul neg' | "$1" > "$TEST_TMPDIR/program"
set -euo pipefail
