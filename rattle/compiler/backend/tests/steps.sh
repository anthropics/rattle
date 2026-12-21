#!/bin/bash
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

# Checks the steps of a dev build. It runs no code that they emit.
set -euo pipefail

rattle=$(realpath -s "$RATTLE")
core=$(realpath -s "$(dirname "$0")/../../../library/core/src/lib.rt")
mkdir -p "$1"
cd "$1"

# step STEP CRATE ARGUMENT...
step() {
    "$rattle" "$1" --crate-name "$2" --library-crates core --output "$2.$1" "${@:3}"
}

# refuses MESSAGE STEP CRATE ARGUMENT...
refuses() {
    ! step "${@:2}" 2> errors && grep -qF "$1" errors || { echo "$2 should say: $1"; cat errors; exit 1; }
}

# specialize CRATE ARGUMENT...
specialize() {
    "$rattle" object --crate-name "$1" --output "$1.rts" "${@:2}"
}

# front CRATE ROOT DEPENDENCY...
front() {
    local name kind words=()
    for name in "${@:3}"; do
        words+=(--interface "$name.interface" --codegen-interface "$name.codegen-interface")
    done
    for kind in interface codegen-interface; do
        step $kind "$1" "${words[@]}" "$2"
    done
    step bodies "$1" --export-output "$1.rtg" "${words[@]}" "$2"
    step object "$1" --baseline "${words[@]}" "$2"
    step export "$1" "$1.bodies"
    cmp "$1.rtg" "$1.export"
}

# library FIELD_TYPE START
library() {
    cat > lib.rt << END
#[derive(Drop)]
pub struct Counted<T> { pub count: $1, pub value: T }

pub fn counted<T>(value: T) -> Counted<T> { Counted { count: start() as $1, value } }

fn start() -> u8 { $2 }
END
    front lib lib.rt core
}

echo 'fn main() -> u8 { lib::counted(7u8).value }' > app.rt
front core "$core"
library u16 1
front app app.rt core lib

# A dev build has notes only if it asks.
specialize core --notes core.bodies 2> note
grep -q 'no theorem covers' note
specialize core core.bodies 2> note
[[ ! -s note ]]

# O3 has them unasked, but for the library's own crates.
specialize lib -O3 lib.bodies core.bodies 2> note
grep -q 'no theorem covers' note
specialize core -O3 --library-crates core core.bodies 2> note
[[ ! -s note ]]
specialize core -O3 --library-crates core --notes core.bodies 2> note
grep -q 'is left to the baseline generator' note
specialize core core.bodies

specialize lib lib.bodies core.export
specialize app app.bodies core.export lib.export
step link app --unproved {core,lib,app}.rts

# No step on the way to a verdict takes fuel, but for the verdict itself.
refuses 'take `--fuel`' theorem app --fuel 1

# Each preset has its own options.
refuses 'found `-O2`' object app -O2 app.bodies
refuses 'only one of' object app -O3 --baseline app.bodies
refuses 'only a dev build' object app -O3 --fuel 1 app.bodies
refuses '`--whole-program` needs' object app --whole-program app.bodies
refuses '`--no-fallback` needs' object app --no-fallback app.bodies
refuses 'nor `--watch`' build app --unproved -O3 --incremental app=app.rt
refuses 'takes what `bodies` writes' object other app.rt

# One process gives the executable that the steps do, on any number of threads.
crates=("core=$core" lib=lib.rt,core app=app.rt,core,lib)
ln -s elsewhere app.link.0.partial  # a link there is passed over, and not followed
step link app --unproved {core,lib,app}.object
[ ! -e elsewhere ]
step build app --unproved --baseline "${crates[@]}" 2> note
grep -q 'no theorem covers' note
cmp app.link app.build

step build app --unproved "${crates[@]}"
