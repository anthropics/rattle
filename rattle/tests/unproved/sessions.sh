#!/bin/bash
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

# More edits than incremental.sh has: those that patch the executable, that touch the disk in odd ways,
# and that change a built crate's files. It runs the programs, so it needs a sandbox. Its last argument
# may be `--baseline`.
set -euo pipefail

rattle=$(realpath -s "$RATTLE")
core=$(realpath -s "$(dirname "$0")/../../library/core/core")
level=
[[ ${!#} != --baseline ]] || level=--baseline
mkdir -p "$1"
cd "$1"

# Builds a crate ahead of time, from this text.
build_low() {
    echo "$1" > low.rt
    local options=(--crate-name low --interface "$core.rti" --codegen-interface "$core.rtc" low.rt)
    "$rattle" interface --output low.rti --codegen-output low.rtc "${options[@]}"
    "$rattle" object --baseline --output low.rto "${options[@]}"
    "$rattle" bodies --output low.rtb "${options[@]}"
    "$rattle" export --crate-name low --output low.rtg low.rtb
    "$rattle" object --crate-name low --output low.rts low.rtb "$core.rtg"
}

crates=("core=$core.rti" low=low.rti,core app=app.rt,core,low)

status() {
    [[ -f $1 ]] || { echo none; return; }
    "./$1" && echo 0 || echo $?
}

# Takes the program's status, or `none` if the build should fail.
expect() {
    read -r answer <&"${COPROC[0]}"
    "$rattle" build --unproved $level --crate-name app --output fresh "${crates[@]}" 2> fresh.errors &&
        fresh=ok || fresh=failed
    diff fresh.errors errors
    found="$answer $(status app) $(status fresh)"
    [[ $found == "$fresh $1 $1" ]] || { echo "expected $fresh $1 $1, and found $found"; cat errors; exit 1; }
    : > errors
}

rebuild() {
    echo >&"${COPROC[1]}"
    expect "$1"
}

start() {
    echo 'fn main() -> u8 { 1 }' > app.rt
    coproc "$rattle" build --unproved $level --incremental --crate-name app --output app "${crates[@]}" 2>> errors
    expect 1
}

stop() {
    local input=${COPROC[1]} server=$COPROC_PID
    exec {input}>&-
    wait "$server"
}

# Waits through the builds that see only a part of the change.
reach() {
    until [[ $(status app) == "$1" ]]; do read -r -t 60 answer <&"${COPROC[0]}"; done
}

# program TEXT STATUS
program() {
    echo "#![dialect(Rust)] use core::hint::black_box; $1" > app.rt
    rebuild "$2"
}

# Writes a new file, and renames it over the old one, as many editors do.
save() {
    echo "$2" > saved
    mv saved "$1"
}

steps() {
    for ((step = 0; step < $1; step++)); do echo 'it = black_box(it) + 1;'; done
}

low='#[derive(Clone, Copy)] pub struct Cell { pub it: u8 } pub fn cell() -> Cell { Cell { it: 1 } }
    #[inline(never)] pub fn plain() -> u8 { 2 } pub fn generic<T>() -> u8 { 3 }'
build_low "$low"

# A function is over MAX_TAG_TESTS, so it isn't specialized. Its callers inline it, since its reads are dead.
# Takes its value, its callee's attribute, the body of `main` and the status.
tags() {
    program "#[repr(u32)] pub enum Wide { $(for n in {1..1000}; do echo "V$n = $((2 * n)),"; done) }
        #[inline] pub fn small(_: Wide, some: Option<u8>) -> u8 {
            if false { $(for _ in {1..200}; do echo 'if let None = some { return 0; }'; done) }
            leaf() + $1
        }
        $2 fn leaf() -> u8 { 0 }
        fn main() -> u8 { $3 }" $4
}
call='small(Wide::V1, None)'

# It gets its first caller. Each case has its own session, as a longer one would make all its code again.
start
tags 1 '' 0 0
tags 1 '' "$call" 1
tags 2 '' "$call" 2
stop

# One edit changes `main` and lets `leaf` be inlined, so `small` is then made again by itself.
start
tags 1 '#[inline(never)]' "$call" 1
tags 1 '' "$call + 10" 11
tags 2 '' "$call + 10" 12
stop

start

# A function outgrows its place, and shrinks again. Its callers and the pointers to it follow.
grown() {
    program "#[inline(never)] fn count() -> u8 { let mut it = 0; $(steps $1) it }
        static POINTER: fn() -> u8 = count;
        fn main() -> u8 { count() + black_box(POINTER)() }" $(($1 * 2))
}
grown 1
grown 100
grown 2

# Statics come, grow and go.
program 'static A: [u8; 2] = [1, 2]; fn main() -> u8 { black_box(&A)[1] }' 2
program 'static A: [u8; 9000] = [3; 9000]; static B: &str = "b";
    fn main() -> u8 { black_box(&A)[8999] + black_box(B).len() as u8 }' 4
program 'static B: &str = "longer"; fn main() -> u8 { black_box(B).len() as u8 }' 6

# A pointer in a static moves inside its target, and then goes.
