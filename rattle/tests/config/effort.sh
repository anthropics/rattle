#!/bin/bash
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

# Checks that each limit on the compiler's work can be raised, that its error names its option, and
# that raising it further changes nothing. It runs no code that the compiler emits.
set -euo pipefail

rattle=$(realpath -s "$RATTLE")
core=$(realpath -s "$(dirname "$0")/../../library/core/src/lib.rt")
logic=(--logic-hashes "$(realpath -s "$LOGIC_HASHES")")
work=$1
shift
while (($#)); do
    logic+=(--logic "$1=$(realpath -s "$2")")
    shift 2
done
mkdir -p "$work"
cd "$work"
"$rattle" interface --crate-name core --library-crates core --output core.rti --codegen-output core.rtc "$core"
"$rattle" mir --crate-name core --library-crates core --output core.rtm "$core"
"$rattle" logic --crate-name app --threads 8 --output logic "${logic[@]}"
logic+=(--checked-logic logic)

# each COUNT TEXT, which names This number and the Last one
each() { seq "$1" | awk -v text="$2" '{ it = text; gsub(/This/, $1, it); gsub(/Last/, $1 - 1, it); print it }'; }

# These take OUTPUT OPTION...
crate=app
mir() {
    "$rattle" mir --crate-name "$crate" --output "$@" --interface core.rti --codegen-interface core.rtc app.rt
}
theorem() {
    "$rattle" contracts --crate-name app --threads 8 --output contracts "${@:2}" "${logic[@]}" app.rt &&
        "$rattle" theorem --crate-name app --threads 8 --output "$@" "${logic[@]}" --contracts contracts app.rt
}
interpret() {
    mir app.rtm "${@:2}" && "$rattle" interpret --crate-name "$crate" --output "$@" core.rtm app.rtm &&
        grep -qx 'returned 7' "$1" || { cat "$1" >&2; return 1; }
}

# refuses STEP NAMED OPTION...
refuses() {
    ! "$1" refused "${@:3}" 2> errors && grep -qF -- "\`$2\`" errors ||
        { echo "$1 ${*:3} should name $2"; cut -c -200 errors; exit 1; }
}

# needs STEP OPTION ENOUGH OPTION...: the crate on the input needs more than the default.
needs() {
    cat > app.rt
    refuses "$1" "$2" "${@:4}"
    refuses "$1" "$2" "${@:4}" "$2" 0
    "$1" enough "${@:4}" "$2" "$3"
    "$1" most "${@:4}" "$2" 4294967295
    cmp enough most
}

needs mir --max-macro-depth 201 << END
macro_rules! m0 { () => { 7 }; }
$(each 200 'macro_rules! mThis { () => { mLast!() }; }')
fn seven() -> u8 { m200!() }
END
refuses mir --max-macro-depth --max-macro-depth 200

# Each round of expansion defines the macro for the next.
needs mir --max-macro-depth 200 << END
macro_rules! m0 { (\$name:ident) => { macro_rules! \$name { (\$next:ident) => { m0!(\$next); }; } }; }
$(each 200 'mLast!(mThis);' | tac)
END

needs mir --max-macro-steps 20000000 << END
macro_rules! double {
    ([] \$(\$it:tt)*) => { 7 };
    ([x \$(\$left:tt)*] \$(\$it:tt)*) => { double!([\$(\$left)*] \$(\$it)* \$(\$it)*) };
}
fn seven() -> u8 { double!([$(each 20 x)] a) }
END

needs mir --max-expanded-bytes 2000000000 << END
macro_rules! nothing { () => {}; }
$(seq 270000 | sed 's/.*/nothing!();/')
END

# The default allocator is expanded last, and counts too.
echo '#[macro_export] macro_rules! default_allocator { () => {}; }' > std.rt
"$rattle" interface --crate-name std --library-crates core,std --output std.rti --codegen-output std.rtc \
    --interface core.rti --codegen-interface core.rtc std.rt
echo 'fn main() {}' > app.rt
refuses mir --max-expanded-bytes --interface std.rti --codegen-interface std.rtc --max-expanded-bytes 0

supertraits="trait T0 { fn seven(&self) -> u8; } $(each 1100 'pub trait TThis: TLast {}')"
needs mir --max-implied-bounds 1101 << END
$supertraits
fn seven<T: T1100>(it: &T) -> u8 { it.seven() }
END

# Only the crate that has the trait needs the option.
echo "pub $supertraits" > below.rt
"$rattle" interface --crate-name below --output below.rti --codegen-output below.rtc --interface core.rti \
    --codegen-interface core.rtc --max-implied-bounds 1101 below.rt
echo 'use below::{T0, T1100}; fn seven<T: T1100>(it: &T) -> u8 { it.seven() }' > app.rt
mir above --interface below.rti --codegen-interface below.rtc --max-implied-bounds 0

# The bounds of associated types count only in a contract. antt can't check one past the default.
cat > app.rt << END
pub trait T0 {}
$(each 2 'pub trait TThis { type A: TLast; type B: TLast; }')
pub fn bounded<T: T2>() {}
END
refuses theorem --max-implied-bounds --max-implied-bounds 6
theorem enough --max-implied-bounds 7
theorem most
cmp enough most

# They also count in another crate's impl, whose lifetime a contract names.
cat app.rt - > below.rt << END
pub trait Lend { fn lend(&self) -> &u8; }
pub struct Over<T>(T, u8);
impl<T: T2> Lend for Over<T> { fn lend(&self) -> &u8 { &self.1 } }
impl T0 for u8 {}
$(each 2 'impl TThis for u8 { type A = u8; type B = u8; }')
pub trait Has { type Lender: Lend; }
END
"$rattle" interface --crate-name below --output below.rti --codegen-output below.rtc below.rt
"$rattle" contracts --crate-name below --threads 8 --output below.contracts "${logic[@]}" below.rt
below=(--interface below.rti --codegen-interface below.rtc --contracts below.contracts)
echo 'pub struct Own; impl below::Has for Own { type Lender = below::Over<u8>; }' > app.rt
refuses theorem --max-implied-bounds --max-implied-bounds 6 "${below[@]}"
theorem enough --max-implied-bounds 7 "${below[@]}"

# So do the impls that a body passes on, and those that an inherited total default rests on.
cat > app.rt << END
pub trait Has {}
