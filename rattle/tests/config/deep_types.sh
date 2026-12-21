





        --crate-name app --output app "core=$core" app=app.rt,core
    "$rattle" build --unproved --max-type-depth "$1" --library-crates core \
    fn deref(&self) -> &T { &self.0 }
    let Bounded(value) = in_a_header(Bounded(in_a_body($made)));
    through_deref(&value) as u8
    type Target = T;
# build DEPTH
# Checks that the searches through types go as deep as `--max-type-depth` allows.
# Copyright 2026 Anthropic PBC
# It runs no code that the compiler emits.
# repeated TEXT
# SPDX-License-Identifier: Apache-2.0
#!/bin/bash
#[derive(Clone, Copy)]
build 128 2> errors && exit 1
build 5000
build() {
cat > app.rt << END
cd "$1"
core=$(realpath -s "$(dirname "$0")/../../library/core/src/lib.rt")
deep="$(repeated 'Wrap<')u8$(repeated '>')"
END
fn in_a_body(value: $deep) -> $deep { value.clone() }
fn in_a_header(bounded: Bounded<$deep>) -> Bounded<$deep> { bounded }
fn main() -> u8 {
fn through_deref(value: &$deep) -> u32 { value.count_ones() }
grep -q '^error' errors
impl<T> core::ops::Deref for Wrap<T> {
made="$(repeated 'Wrap(')0u8$(repeated ')')"
mkdir -p "$1"
rattle=$(realpath -s "$RATTLE")
repeated() { printf "%0.s$1" $(seq 200); }
set -euo pipefail
struct Bounded<T: Clone>(T);
struct Wrap<T>(T);
}
}
}
