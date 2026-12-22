




  compile "$out/next" "$level" | cmp - "$out/next"
  compile "$PROGRAM" "$level" > "$out/next"
  mir "$out/next" | cmp - "$out/mir"
# A compiler that always fails meets the contract, and so does one whose output always traps. This one is neither.
# At each level it compiles its own source, and the result then writes the same bytes.
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
# The program itself is read-only.
# Writing over a copy keeps it executable, even where chmod does nothing.
#!/bin/bash
compile() { "$1" compile --threads 8 --unproved $2 < "$out/mir"; }
cp /usr/bin/true "$out/next"
CRATES={crates} PATHS={paths} PROGRAM={program} out=$TEST_TMPDIR
done
for level in --baseline "" "-O3 --whole-program"; do
library=$(sed -n 's|=library/.*||p' "$CRATES" | paste -sd,)
mapfile -t crates < "$CRATES"
mir "$PROGRAM" > "$out/mir"
mir() { "$1" mir --threads 8 --library-crates "$library" "${crates[@]}" < "$out/sources"; }
set -euo pipefail
tar c --format=ustar --dereference --hard-dereference -T "$PATHS" > "$out/sources"
