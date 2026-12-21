















    ! step "$2" app "${@:3}" 2> errors && grep -qF "$1" errors || { echo "$2 should say: $1"; cat errors; exit 1; }
    "$rattle" "$1" --crate-name "$2" --library-crates core --output "$2.$1" "${@:3}"
    *Guard(&variable).0
    [[ ! -e app.$2 ]]
    [[ -x app.$1 ]]
    fn drop(&mut self) {}
    let variable = 7;
    refuses "doesn't take" build --unproved $option "core=$core" app=app.rt,core
    refuses "isn't a crate of this build" build --unproved $option "core=$core" app=app.rt,core
    refuses 'crate' build --unproved "core=$core" "$name=app.rt,core" app=app.rt,core
    refuses 'in_a_body' build --unproved --threads $threads "core=$core" a=a.rt,core b=b.rt,core c=c.rt,core app=app.rt,core,a,b,c
    refuses 'InAnInterface' build --unproved --threads $threads "core=$core" b=b.rt,core c=c.rt,core a=a.rt,core app=app.rt,core,a,b,c
    refuses 'needs `--unproved`' "$@"
    refuses 'only a crate in `--library-crates`' build --unproved --library-crates other "$name=app.rt" app=app.rt,$name
    refuses 'only a crate in `--library-crates`' interface --library-crates other --crate-name $name app.rt
    step "$1" app --unproved "${@:2}"
"$rattle" --help 2> errors | grep -q '^usage'
# An option that would do nothing is refused.
# An output that names another file of the step is left alone.
# Before 2024 the guard outlasts the variable that it borrows.
# Checks that no step but the verdict writes an executable, unless it is given --unproved.
# Copyright 2026 Anthropic PBC
# needs_flag STEP ARGUMENT...
# No verdict rests on what an earlier build left in memory.
# Only the build says which crates are the library's.
# refuses MESSAGE STEP ARGUMENT...
# SPDX-License-Identifier: Apache-2.0
# step STEP CRATE ARGUMENT...
# The first crate with an error is the one that is reported, on any number of threads.
# The flag can't skip a verdict.
# The usage is no error, if it is asked for.
#!/bin/bash
[[ ! -s errors ]]
cat > late.rs << 'END'
cd "$1"
cmp core.rtc core.codegen-interface
core=$(realpath -s "$(dirname "$0")/../../library/core/src/lib.rt")
cp core.codegen-interface core.rtc
done
done
done
done
done
echo '#[lang = "prelude"] mod prelude {}' > prelude.rt
echo 'fn main() -> u8 { 7 }' > app.rt
echo 'mod missing;' > c.rt
echo 'pub fn f() -> u8 { in_a_body }' > a.rt
echo 'pub fn g() -> InAnInterface { 2 }' > b.rt
END
fn main() -> u8 {
for name in '' _ 1a self crate super extern; do
for name in core os access heap global alloc std; do
for option in '--feature ap/x' '--env ap/X=1' '--no-debug-assertions ap' '--edition ap/2021'; do
for option in --sliced '--axiom Prim.Axiom.lem' '--interface core.interface' '--antt Lib.antt=x'; do
for threads in 1 4; do
impl Drop for Guard<'_> {
mkdir -p "$1"
needs_flag build "core=$core" app=app.rt,core
needs_flag link {core,app}.object
needs_flag() {
rattle=$(realpath -s "$RATTLE")
refuses "doesn't live long enough" build --unproved --edition app/2021 "core=$core" app=late.rs,core
refuses "expected CRATE/YEAR" build --unproved --edition app/2016 "core=$core" app=app.rt,core
refuses 'both outputs' bodies --export-output app.rtg --output app.rtg app.rt
refuses 'both outputs' interface --codegen-output core.rtc --output core.rtc app.rt
refuses 'needs `--unproved`' build --incremental
refuses 'only a crate in `--library-crates`' interface prelude.rt
refuses 'takes `--incremental`' verdict --incremental
refuses 'takes `--unproved`' verdict --unproved
refuses 'would overwrite' bodies --interface app.rtg --export-output app.rtg app.rt
refuses 'would overwrite' interface --codegen-interface core.rtc --codegen-output core.rtc app.rt
refuses 'would overwrite' logic --logic-hashes core.rtc --output core.rtc
refuses 'would overwrite' object -O3 --profile core.rtc --output core.rtc app.rt
refuses() {
rm app.build
rm app.object
set -euo pipefail
step build late --unproved --edition late/2024 "core=$core" late=late.rs,core
step codegen-interface core "$core"
step interface core "$core"
step object app --baseline --interface core.interface --codegen-interface core.codegen-interface app.rt
step object core --baseline "$core"
step() {
struct Guard<'a>(&'a u8);
}
}
}
}
}
