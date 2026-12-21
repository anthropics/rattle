
































            if false { $(for _ in {1..200}; do echo 'if let None = some { return 0; }'; done) }
            leaf() + $1
        #[inline] pub fn small(_: Wide, some: Option<u8>) -> u8 {
        $2 fn leaf() -> u8 { 0 }
        fn main() -> u8 { $3 }" $4
        fn main() -> u8 { *black_box(&BEFORE) + (black_box(&IT.0).as_ptr().addr() % $align != 0) as u8 }" 1
        fn main() -> u8 { count() + black_box(POINTER)() }" $(($1 * 2))
        fn main() -> u8 { let it: &dyn Weigh = black_box(&It(0, 7)); it.weight() }" 7
        fn main() -> u8 { match black_box(&AT) { Some(it) => **it, None => 9 } }" $2
        fresh=ok || fresh=failed
        impl Weigh for It { fn weight(&self) -> u8 { self.1 } }
        static IT: Aligned = Aligned([0; 4096]);
        static POINTER: fn() -> u8 = count;
        }
    "$rattle" bodies --output low.rtb "${options[@]}"
    "$rattle" build --unproved $level --crate-name app --output fresh "${crates[@]}" 2> fresh.errors &&
    "$rattle" export --crate-name low --output low.rtg low.rtb
    "$rattle" interface --output low.rti --codegen-output low.rtc "${options[@]}"
    "$rattle" object --baseline --output low.rto "${options[@]}"
    "$rattle" object --crate-name low --output low.rts low.rtb "$core.rtg"
    "./$1" && echo 0 || echo $?
    #[inline(never)] pub fn plain() -> u8 { 2 } pub fn generic<T>() -> u8 { 3 }'
    : > errors
    [[ $found == "$fresh $1 $1" ]] || { echo "expected $fresh $1 $1, and found $found"; cat errors; exit 1; }
    [[ -f $1 ]] || { echo none; return; }
    coproc "$rattle" build --unproved $level --incremental --crate-name app --output app "${crates[@]}" 2>> errors
    diff fresh.errors errors
    echo "#![dialect(Rust)] use core::hint::black_box; $1" > app.rt
    echo "$1" > low.rt
    echo "$2" > saved
    echo 'fn main() -> u8 { 1 }' > app.rt
    echo >&"${COPROC[1]}"
    exec {input}>&-
    expect "$1"
    expect 1
    fn main() -> u8 { black_box(&A)[8999] + black_box(B).len() as u8 }' 4
    for ((step = 0; step < $1; step++)); do echo 'it = black_box(it) + 1;'; done
    found="$answer $(status app) $(status fresh)"
    head -c 20 away > $file
    local input=${COPROC[1]} server=$COPROC_PID
    local options=(--crate-name low --interface "$core.rti" --codegen-interface "$core.rtc" low.rt)
    mv $file away
    mv away $file
    mv saved "$1"
    program "#[inline(never)] fn count() -> u8 { let mut it = 0; $(steps $1) it }
    program "#[inline(never)] fn size<T>() -> u8 { black_box(size_of::<T>() as u8) } fn main() -> u8 { $1 }" $2
    program "#[repr(align($align))] struct Aligned([u8; 4096]); static BEFORE: u8 = 1;
    program "#[repr(u32)] pub enum Wide { $(for n in {1..1000}; do echo "V$n = $((2 * n)),"; done) }
    program "static ROW: [u8; 4] = [10, 11, 12, 13]; static AT: Option<&u8> = $1;
    program "trait Weigh { $1 fn weight(&self) -> u8; } struct It($2, u8);
    read -r answer <&"${COPROC[0]}"
    rebuild "$2"
    rebuild 6
    rebuild none
    rebuild none
    until [[ $(status app) == "$1" ]]; do read -r -t 60 answer <&"${COPROC[0]}"; done
    wait "$server"
# A built crate changes in a body, in a generic body, and in a layout.
# A function is over MAX_TAG_TESTS, so it isn't specialized. Its callers inline it, since its reads are dead.
# A function outgrows its place, and shrinks again. Its callers and the pointers to it follow.
# A module is saved by a rename at the same size, and then moves into a folder.
# A pointer in a static moves inside its target, and then goes.
# A static's alignment changes, and its size stays.
# A table gains a method, and its type changes size.
# An edit keeps the size and the time.
# An included file changes, long after the file that includes it.
# and that change a built crate's files. It runs the programs, so it needs a sandbox. Its last argument
# Builds a crate ahead of time, from this text.
# Copies of a generic function come and go.
# Copyright 2026 Anthropic PBC
# It gets its first caller. Each case has its own session, as a longer one would make all its code again.
# It leaves nothing but the executable.
# Its file becomes the folder's, and comes back.
# may be `--baseline`.
# More edits than incremental.sh has: those that patch the executable, that touch the disk in odd ways,
# One edit changes `main` and lets `leaf` be inlined, so `small` is then made again by itself.
# One of its files is missing, cut short, or left over from another version.
# program TEXT STATUS
# SPDX-License-Identifier: Apache-2.0
# Statics come, grow and go.
# Takes its value, its callee's attribute, the body of `main` and the status.
# Takes the program's status, or `none` if the build should fail.
# The executable is running, or has become a link to a file, which stays as it was.
# Waits through the builds that see only a part of the change.
# With --watch, it sees a rename, the second of two quick edits, and a built crate's new files.
# Writes a new file, and renames it over the old one, as many editors do.
#!/bin/bash
./app &
: > errors
[[ $(echo app*) == 'app app.rt' ]]
[[ $(status other) == 60 ]]
[[ ${!#} != --baseline ]] || level=--baseline
[[ -z $level ]] || objects=low.rto
build_low "$low"
build_low "$low"
build_low "$low"
build_low "${low/'{ 2 }'/'{ 12 }'}"
build_low "${low/'{ 2 }'/'{ 65 }'}"
build_low "${low/'{ 3 }'/'{ 23 }'}"
build_low "${wider/'it: 1'/'first: 0, it: 31'}"
build_low "${wider/'it: 1'/'first: 0, it: 41'}"
build_low() {
call='small(Wide::V1, None)'
cd "$1"
copies 'size::<u32>()' 4
copies 'size::<u8>() + size::<u32>()' 5
copies 'size::<u8>()' 1
copies() {
coproc "$rattle" build --unproved $level --watch --crate-name app --output app "${crates[@]}" 2>> errors
core=$(realpath -s "$(dirname "$0")/../../library/core/core")
cp low.rto old.rto
cp low.rts old.rts
crates=("core=$core.rti" low=low.rti,core app=app.rt,core,low)
done
done
echo '#![dialect(Rust)] use core::hint::black_box; fn main() -> u8 { while black_box(true) {} 60 }' > app.rt
echo 'fn main() -> u8 { 63 }' > app.rt
echo 'fn main() -> u8 { 64 }' > app.rt
echo 'pub fn get() -> u8 { 50 }' > inner.rt
echo 'pub fn get() -> u8 { 52 }' > inner/deeper.rt
echo 'pub fn get() -> u8 { 53 }' 1<> inner/deeper.rt
echo >&"${COPROC[1]}"
expect 61
expect 62
expect() {
for align in 16 4096 64; do
for file in low.rti low.rtc $objects; do
grown 1
grown 100
grown 2
grown() {
kill $running
level=
ln -s other app
low='#[derive(Clone, Copy)] pub struct Cell { pub it: u8 } pub fn cell() -> Cell { Cell { it: 1 } }
mkdir -p "$1"
mkdir inner
mv app other
mv inner moved
mv inner.rt inner/mod.rs
mv inner/mod.rs inner.rt
mv moved inner
mv old.rto low.rto
mv old.rts low.rts
objects='low.rts low.rtg'
pointer 'Some(&ROW[0])' 10
pointer 'Some(&ROW[1])' 11
pointer 'Some(&ROW[3])' 13
pointer None 9
pointer() {
printf 4 > digit
printf 6 > digit
program 'fn main() -> u8 { include_str!("digit").as_bytes()[0] }' 52
program 'fn main() -> u8 { low::cell().it + low::plain() + low::generic::<u8>() }' 6
program 'fn main() -> u8 { while black_box(false) {} 60 }' 60
program 'fn main() -> u8 { while black_box(false) {} 61 }' 61
program 'mod inner; fn main() -> u8 { inner::get() }' 50
program 'static A: [u8; 2] = [1, 2]; fn main() -> u8 { black_box(&A)[1] }' 2
program 'static A: [u8; 9000] = [3; 9000]; static B: &str = "b";
program 'static B: &str = "longer"; fn main() -> u8 { black_box(B).len() as u8 }' 6
program() {
rattle=$(realpath -s "$RATTLE")
reach 2
reach 64
reach 65
reach() {
read -r answer <&"${COPROC[0]}"
rebuild 16
rebuild 26
rebuild 36
rebuild 51
rebuild 52
rebuild 52
rebuild 52
rebuild 52
rebuild 52
rebuild 53
rebuild 54
rebuild 6
rebuild 6
rebuild none
rebuild none
rebuild() {
running=$!
save app.rt 'fn main() -> u8 { 62 }'
save app.rt 'fn main() -> u8 { low::plain() }'
save inner.rt 'mod deeper; pub use deeper::get;'
save inner.rt 'pub fn get() -> u8 { 51 }'
save() {
set -euo pipefail
sleep 1
sleep 5
start
start
start
start() {
status() {
steps() {
stop
stop
stop
stop() {
table '' u8
table 'fn other(&self) -> u8 { 0 }' u64
table 'fn other(&self) -> u8 { 0 }' u8
table() {
tags 1 '#[inline(never)]' "$call" 1
tags 1 '' "$call + 10" 11
tags 1 '' "$call" 1
tags 1 '' 0 0
tags 2 '' "$call + 10" 12
tags 2 '' "$call" 2
tags() {
touch -r inner/deeper.rt time
touch -r time inner/deeper.rt
trap "kill $COPROC_PID" EXIT
wider=${low/'pub it: u8'/'pub first: u64, pub it: u8'}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
