



"$cp"
"$named" in other
# copies.sh CP NAMED: each copies a file that takes several reads, over a longer one.
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
#!/bin/bash
cd "$TEST_TMPDIR"
cmp in other
cmp in out
cp=$(realpath "$1") named=$(realpath "$2")
seq 3000 > in
seq 4000 > other
seq 4000 > out
set -euo pipefail
