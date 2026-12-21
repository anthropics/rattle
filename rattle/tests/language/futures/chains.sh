



        echo 'fn main() -> u8 { 0 } async fn f0<T: Drop>(value: T) {}'
        for n in $(seq "$1"); do echo "async fn f$n<T: Drop>(value: T) { f$((n - 1))(value).await }"; done
    "$rattle" build --unproved --crate-name app --output app "core=$core" app=app.rt,core
    build 128 $order
    build 129 $order 2> errors && exit 1
    grep -q 'nests too deeply' errors
    {
    } | "$2" > app.rt
# build LENGTH ORDER
# Checks that the limit on a chain of generic awaits doesn't depend on the order of its functions.
# Copyright 2026 Anthropic PBC
# It takes core as Bazel built it, and runs no code that the compiler emits.
# SPDX-License-Identifier: Apache-2.0
#!/bin/bash
build() {
cd "$1"
core=$(realpath -s "$(dirname "$0")/../../../library/core/core.rti")
done
for order in cat tac; do
mkdir -p "$1"
rattle=$(realpath -s "$RATTLE")
set -euo pipefail
}
