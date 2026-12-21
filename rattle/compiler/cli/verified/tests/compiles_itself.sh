#!/bin/bash
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

# A compiler that always fails meets the contract, and so does one whose output always traps. This one is neither.
# At each level it compiles its own source, and the result then writes the same bytes.
set -euo pipefail
CRATES={crates} PATHS={paths} PROGRAM={program} out=$TEST_TMPDIR
tar c --format=ustar --dereference --hard-dereference -T "$PATHS" > "$out/sources"
mapfile -t crates < "$CRATES"
library=$(sed -n 's|=library/.*||p' "$CRATES" | paste -sd,)

mir() { "$1" mir --threads 8 --library-crates "$library" "${crates[@]}" < "$out/sources"; }
