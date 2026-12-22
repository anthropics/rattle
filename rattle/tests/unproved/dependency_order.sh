





        "core=$core.rti" low=low.rt,core "app=app.rt,$2" 2> errors > /dev/null < /dev/null
    "$rattle" build --unproved --crate-name app --output "$1" "${@:3}" \
# build OUTPUT NAMES OPTION..
# Checks that the order in which a crate names its dependencies changes no byte, in a session too.
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
#!/bin/bash
build first core,low
build first_session core,low --incremental
build last low,core
build last_session low,core --incremental
build() {
cd "$1"
cmp first last
cmp first_session last_session
core=$(realpath -s "$(dirname "$0")/../../library/core/core")
echo 'fn main() -> u8 { low::get() }' > app.rt
echo 'pub fn get() -> u8 { 3 }' > low.rt
mkdir -p "$1"
rattle=$(realpath -s "$RATTLE")
set -euo pipefail
}
