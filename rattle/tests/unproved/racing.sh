




    "$rattle" build --unproved --crate-name app --output app "core=$core.rti" app=app.rt,core 2> >(grep -v '^note' >&2)
    cmp app whole
    for job in "${jobs[@]}"; do wait "$job"; done
    for job in {1..4}; do build & jobs+=($!); done
    jobs=()
# Checks that builds which race for one output all succeed, and leave a whole file.
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
#!/bin/bash
build
build() {
cd "$1"
core=$(realpath -s "$(dirname "$0")/../../library/core/core")
cp app whole
done
echo 'fn main() -> u8 { 0 }' > app.rt
for round in {1..100}; do
mkdir -p "$1"
rattle=$(realpath -s "$RATTLE")
set -euo pipefail
}
