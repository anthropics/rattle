












        "core=$core.rti" alloc=alloc.rt,core low=low.rs,core,alloc app=app.rt,core,alloc,low
    "$rattle" build --unproved $level --crate-name app --library-crates core,alloc "$@" \
    "./$1" && echo 0 || echo $?
    () => { mod __default_allocator { #[unsafe(defines(alloc::room))] fn room() -> u8 { 1 } } };
    : > errors
    [[ $found == "$fresh $1 $1" ]] || { echo "expected $fresh $1 $1, and found $found"; cat errors; exit 1; }
    [[ -e $1 ]] || { echo none; return; }
    build --output fresh 2> fresh.errors && fresh=ok || fresh=failed
    diff fresh.errors errors
    echo "${text/"$2"/"$3"}" > "$1"
    echo >&"${COPROC[1]}"
    expect "$4"
    found="$answer $(status app) $(status fresh)"
    pub safe fn hook() -> u8;
    pub safe fn room() -> u8;
    read -r answer <&"${COPROC[0]}"
    text=$(< "$1")
# A `main` gets the form of a program's, loses it, goes and comes back.
# A dependency gets a `main`, and so a second allocator.
# A second function comes to define the same, and then takes over.
# After each edit to a `main` or to what defines another crate's function, checks that an incremental
# build prints what a fresh one does. It runs the programs, so it needs a sandbox. Its last argument
# Copyright 2026 Anthropic PBC
# edit FILE OLD NEW STATUS
# It comes to define what the `main` brings.
# may be `--baseline`.
# SPDX-License-Identifier: Apache-2.0
# Takes the program's status, or `none` if the build should fail.
# What a `main` brings stands for the default allocator.
#!/bin/bash
#[inline(never)]
#[macro_export]
#[unsafe(defines(alloc::hook))]
[[ ${!#} != --baseline ]] || level=--baseline
build() {
cat > alloc.rt <<'END'
cat > app.rt <<'END'
cd "$1"
coproc build --incremental --output app 2>> errors
core=$(realpath -s "$(dirname "$0")/../../library/core/core")
echo 'pub fn get() -> u8 { alloc::both() } // more' > low.rs
edit app.rt $'#[unsafe(defines(alloc::hook))]\nfn first' 'fn first' 5
edit app.rt 'alloc::hook' 'alloc::room' none
edit app.rt 'alloc::room' 'alloc::hook' 5
edit app.rt 'fn main' 'fn start' none
edit app.rt 'fn second' '#[unsafe(defines(alloc::hook))] fn second' none
edit app.rt 'fn start' 'fn main' 3
edit app.rt 'main()' 'main(it: u8)' none
edit app.rt 'main(it: u8)' 'main()' 3
edit app.rt 'main(it: u8)' 'main()' 3
edit low.rs '// more' 'fn main() {}' none
edit low.rs 'fn main() {}' '' 5
edit() {
END
END
exec {input}>&-
expect none
expect() {
fn first() -> u8 { 2 }
fn main(it: u8) -> u8 { low::get() }
fn second() -> u8 { 4 }
input=${COPROC[1]}
level=
macro_rules! default_allocator {
mkdir -p "$1"
pub fn both() -> u8 { room() + hook() }
rattle=$(realpath -s "$RATTLE")
server=$COPROC_PID
set -euo pipefail
status() {
unsafe extern "Rattle" {
wait "$server"
}
}
}
}
}
}
