


"$1" "$program"
# Copyright 2026 Anthropic PBC
# run.sh EXAMPLE: runs the program that the example links.
# SPDX-License-Identifier: Apache-2.0
#!/bin/bash
[[ $status == 42 && $output == ok ]] || { echo "it printed '$output', and exited with $status"; exit 1; }
output=$("$program") || status=$?
program=$TEST_TMPDIR/program
set -euo pipefail
status=0
