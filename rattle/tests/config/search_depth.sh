#!/bin/bash
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

# Checks that `--search-depth` decides only whether a crate compiles, and never its MIR.
# It runs no code that the compiler emits.
set -euo pipefail

rattle=$(realpath -s "$RATTLE")
core=$(realpath -s "$(dirname "$0")/../../library/core/src/lib.rt")
mkdir -p "$1"
cd "$1"
"$rattle" interface --library-crates core --crate-name core --output core.rti \
    --codegen-output core.rtc "$core"

# nested COUNT BEFORE INNER AFTER
nested() { printf "%0.s$2" $(seq "$1"); printf %s "$3"; printf "%0.s$4" $(seq "$1"); }

# chain TEXT, which names Level and the one Below
chain() {
    for level in $(seq 200); do
        sed "s/Level/Level$level/g; s/Below/Level$((level - 1))/g" <<< "$1"
    done
}

# mir DEPTH
mir() {
    "$rattle" mir --search-depth "$1" --crate-name app --output "$1.rtm" --interface core.rti \
        --codegen-interface core.rtc app.rt
}

# These take the rest of the crate on their input.
write() {
    cat > app.rt << END
use core::ops::Deref;
#[derive(Clone, Copy, Drop)]
struct To<T>(*const T);
fn twice<T>(_it: To<T>) -> To<(T, T)> { loop {} }
$(cat)
END
}

# refused_at DEPTH MESSAGE
refused_at() {
    ! mir "$1" 2> errors && grep -qF "error: $2" errors && ! grep ^error errors | grep -qvF "$2" ||
        { echo "at depth $1, this should be the only error: $2"; cut -c -200 errors app.rt; exit 1; }
}

# needs_more MESSAGE
needs_more() {
    write
    refused_at 128 "$1"
    mir 1000
    mir 2000
    cmp 1000.rtm 2000.rtm
}

needs_no_more() {
    write
    mir 128
    mir 1000
    cmp 128.rtm 1000.rtm
}

complex='a type or a bound here is circular, or too large or deep for `--search-depth`'
deep=$(nested 200 'To<' u8 '>')
large=$(nested 14 'twice(' byte ')')

# A search that only takes a type apart has no limit. These decide whether a value is copied.
needs_no_more <<< "fn pass(it: $deep) -> $deep { it }"
needs_no_more <<< "fn both(it: $deep) -> ($deep, $deep) { (it, it.clone()) }"

needs_no_more << END
trait Outer {}
trait Inner {}
impl<T: Inner> Outer for T {}
impl<T: Outer> Inner for To<T> {}
impl Inner for u8 {}
fn needs<T: Outer>() {}
fn call() { needs::<$deep>() }
END
needs_no_more <<< "fn bind(byte: To<u8>) { match $(nested 20 'twice(' byte ')') { it => { it; it; } } }"

# Whether a closure takes a value or borrows it.
needs_no_more <<< "fn pass(it: $deep) -> $deep { (|| it)() }"

# Whether a drop does nothing.
needs_no_more << END
#[derive(Drop)] struct Level0(u8);
$(chain '#[derive(Drop)] struct Level(Below);')
fn forget(it: Level200) {}
END
needs_no_more <<< "fn forget(byte: To<u8>) { $large; }"

# Whether a borrow is promoted.
needs_no_more << END
#[derive(Drop)] struct Holds<T>(Option<T>);
fn lend(_it: &$(nested 200 'Holds<' u8 '>')) {}
fn borrow() { lend(&Holds(None)) }
END

# Which witness an impl stores.
needs_no_more << END
trait Has { type Part: Drop; }
#[derive(Clone, Drop)] struct Plain;
impl Copy for Plain where $deep: Copy {}
impl Has for u8 { type Part = (Plain,); }
END

# Whether a header has an associated type or its value.
needs_no_more << END
trait Has { type Part; }
impl Has for u8 { type Part = u8; }
impl<T: Has> Has for To<T> { type Part = T::Part; }
fn take(_it: <$(nested 200 'To<' u8 '>') as Has>::Part) {}
END

needs_no_more << END
trait Has { type Part; }
trait Sub: Has {}
impl Has for fn(&u8) { type Part = u8; }
impl Sub for fn(&u8) {}
impl<T: Sub> Has for To<T> { type Part = T::Part; }
impl<T: Sub> Sub for To<T> {}
fn take(_it: &<$(nested 200 'To<' 'fn(&u8)' '>') as Has>::Part) {}
END

needs_no_more << END
trait Has { type Of<U>; }
impl Has for u8 { type Of<U> = U; }
impl<T: Has> Has for To<T> { type Of<U> = T::Of<U>; }
fn give() -> <$deep as Has>::Of<u8> { let it: <$deep as Has>::Of<u8> = 1; it }
