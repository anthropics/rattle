





























        step $kind "$1" "${words[@]}" "$2"
        words+=(--interface "$name.interface" --codegen-interface "$name.codegen-interface")
    ! step "${@:2}" 2> errors && grep -qF "$1" errors || { echo "$2 should say: $1"; cat errors; exit 1; }
    "$rattle" "$1" --crate-name "$2" --library-crates core --output "$2.$1" "${@:3}"
    "$rattle" object --crate-name "$1" --output "$1.rts" "${@:2}"
    cat > lib.rt << END
    cmp "$1.rtg" "$1.export"
    done
    done
    echo '#![dialect(Rust)] use core::hint::black_box;'
    echo '#[inline(never)] fn same<T>(it: T) -> T { it }'
    echo 'black_box(&it); }'
    echo 'fn main() { if black_box(false) { many(&LARGE); } }'
    echo 'fn many<T: Copy>(first: &T) { let mut it = *first;'
    echo 'static LARGE: [u8; 1 << 24] = [0; 1 << 24];'
    for _ in {1..140}; do echo 'let copy = same(it); it = *black_box(&copy);'; done
    for kind in interface codegen-interface; do
    for name in "${@:3}"; do
    front lib lib.rt core
    local name kind words=()
    refuses "$undefined" build calls --unproved ${level/=/ } core=core.rti hooks=hooks.rt,core calls=calls.rt,core,hooks
    step bodies "$1" --export-output "$1.rtg" "${words[@]}" "$2"
    step export "$1" "$1.bodies"
    step interpret app {core,app}.mir "$@"
    step mir app --interface core.interface --codegen-interface core.codegen-interface app.rs
    step object "$1" --baseline "${words[@]}" "$2"
! cmp -s first app.interpret || exit 1
"$rattle" interface --library-crates core --crate-name core --output other.interface other/lib.rt
# A copy whose frame is too large makes O3 try again with shared code.
# A dev build has notes only if it asks.
# An edit to a plain function's body stops at its own crate.
# An impl for one of core's types reaches a crate that doesn't depend on the impl's own.
# An interface leaves out core's items, so a dependent needs that very core.
# An object that relied on an old layout doesn't link.
# Checks the steps of a dev build. It runs no code that they emit.
# Copyright 2026 Anthropic PBC
# Each build names a function that no crate defines, whether a call or a static leads to it.
# Each preset has its own options.
# front CRATE ROOT DEPENDENCY...
# library FIELD_TYPE START
# No step on the way to a verdict takes fuel, but for the verdict itself.
# O3 gives one executable, from source or from built crates.
# O3 has them unasked, but for the library's own crates.
# One process gives the executable that the steps do, on any number of threads.
# refuses MESSAGE STEP CRATE ARGUMENT...
# SPDX-License-Identifier: Apache-2.0
# specialize CRATE ARGUMENT...
# step STEP CRATE ARGUMENT...
# The interpreter prints a panic's message, and a seed moves its addresses.
# The threads don't affect an object.
#!/bin/bash
#[derive(Drop)]
[ ! -e elsewhere ]
[[ ! -s note ]]
[[ ! -s note ]]
cd "$1"
cmp alone app.build
cmp alone core.rts
cmp app.link app.build
cmp app.link app.build
cmp before lib.export
cmp from_source app.build
cmp from_source app.build
core=$(realpath -s "$(dirname "$0")/../../../library/core/src/lib.rt")
cp -rL "$(dirname "$core")" other
cp core.bodies core.rtb
cp core.codegen-interface core.rtc
cp core.export core.rtg
cp core.interface core.rti
cp core.object core.rto
cp lib.bodies lib.rtb
cp lib.codegen-interface lib.rtc
cp lib.interface lib.rti
crates=("core=$core" lib=lib.rt,core app=app.rt,core,lib)
done
echo 'fn inverse(n: u8) -> u8 { 1 / n } fn main() -> u8 { inverse(0) }' > app.rs
echo 'fn main() -> u8 { hooks::hook(1) }' > calls.rt
echo 'fn main() -> u8 { let it = 0u8; ((&raw const it).addr() >> 12) as u8 }' > app.rs
echo 'fn main() -> u8 { lib::counted(7u8).value }' > app.rt
echo 'pub trait Weigh { fn weight(&self) -> u8; } impl<T> Weigh for Option<T> { fn weight(&self) -> u8 { 1 } }' > low.rt
echo 'pub use low::Weigh;' > middle.rt
echo 'static HOOK: fn(u8) -> u8 = hooks::hook; fn main() -> u8 { HOOK(hooks::seven()) }' > points.rt
echo 'unsafe extern "Rattle" { pub safe fn hook(x: u8) -> u8; } pub fn seven() -> u8 { 7 }' > hooks.rt
echo 'use middle::Weigh; fn main() -> u8 { Some(0u8).weight() }' > top.rt
END
fn start() -> u8 { $2 }
for level in --baseline --fuel=1 -O3; do
front app app.rt core lib
front calls calls.rt core hooks
front core "$core"
front hooks hooks.rt core
front() {
grep -q 'divide by zero' errors
grep -q 'is left to the baseline generator' note
grep -q 'no specialized copies' note
grep -q 'no theorem covers' note
grep -q 'no theorem covers' note
grep -q 'no theorem covers' note
interpret
interpret --seed 1
interpret 2> errors
interpret() {
library u16 1
library u16 2
library u32 2
library() {
ln -s elsewhere app.link.0.partial  # a link there is passed over, and not followed
mkdir -p "$1"
mv app.build alone
mv app.build from_source
mv app.interpret first
mv core.rts alone
mv lib.export before
pub fn counted<T>(value: T) -> Counted<T> { Counted { count: start() as $1, value } }
pub struct Counted<T> { pub count: $1, pub value: T }
rattle=$(realpath -s "$RATTLE")
refuses "$undefined" build points --unproved -O3 core=core.rti hooks=hooks.rt,core points=points.rt,core,hooks
refuses "$undefined" link calls --unproved calls.object
refuses '`--no-fallback` needs' object app --no-fallback app.bodies
refuses '`--whole-program` needs' object app --whole-program app.bodies
refuses 'another version of `lib`' link app --unproved {core,lib,app}.rts
refuses 'built against a `core`' mir app --interface lib.interface app.rt
refuses 'built against a `core`' mir app --interface other.interface --interface lib.interface app.rt
refuses 'found `-O2`' object app -O2 app.bodies
refuses 'has to come before' build app --unproved app=app.rt,core
refuses 'nor `--watch`' build app --unproved -O3 --incremental app=app.rt
refuses 'only `interpret`' mir app --seed 1 app.rs
refuses 'only a dev build' object app -O3 --fuel 1 app.bodies
refuses 'only one of' object app -O3 --baseline app.bodies
refuses 'take `--fuel`' theorem app --fuel 1
refuses 'takes what `bodies` writes' object other app.rt
refuses 'two crates are named' build app --unproved core=core.rti core=core.rti
refuses 'would overwrite an input' build app --unproved -O3 --output core.rtb core=core.rti
refuses() {
rm -f other/lib.rt
set -euo pipefail
specialize app app.bodies core.export lib.export
specialize core --notes core.bodies 2> note
specialize core --threads 8 core.bodies
specialize core -O3 --library-crates core --notes core.bodies 2> note
specialize core -O3 --library-crates core core.bodies 2> note
specialize core core.bodies
specialize core core.bodies 2> note
specialize lib -O3 lib.bodies core.bodies 2> note
specialize lib lib.bodies core.export
specialize lib lib.bodies core.export
specialize() {
step bodies copies --interface core.interface --codegen-interface core.codegen-interface copies.rt
step build app --unproved "${crates[@]}"
step build app --unproved --baseline "${crates[@]}" 2> note
step build app --unproved --baseline --threads 8 core=core.rti "${crates[@]:1}"
step build app --unproved --threads 8 "${crates[@]}"
step build app --unproved -O3 "${crates[@]}"
step build app --unproved -O3 core=core.rti "${crates[@]:1}"
step build app --unproved -O3 core=core.rti lib=lib.rti "${crates[@]:2}"
step build top --unproved core=core.rti low=low.rt,core middle=middle.rt,core,low top=top.rt,core,middle
step link app --unproved {core,lib,app}.object
step link app --unproved {core,lib,app}.rts
step mir core "$core"
step object calls -O3 --whole-program {calls,core,hooks}.bodies
step object copies -O3 copies.bodies core.export 2> note
step() {
undefined='no object defines `hooks::extern-hook`'
{
{ cat "$core" && echo 'pub fn added() {}'; } > other/lib.rt
}
}
}
}
}
}
} > copies.rt
