































        --codegen-interface core.rtc app.rt
        sed "s/Level/Level$level/g; s/Below/Level$((level - 1))/g" <<< "$1"
        { echo "at depth $1, this should be the only error: $2"; cut -c -200 errors app.rt; exit 1; }
    ! mir "$1" 2> errors && grep -qF "error: $2" errors && ! grep ^error errors | grep -qvF "$2" ||
    "$rattle" mir --search-depth "$1" --crate-name app --output "$1.rtm" --interface core.rti \
    $(chain 'let mut Level = None; Below = next(Level);')
    --codegen-output core.rtc "$core"
    cat > app.rt << END
    cmp 1000.rtm 2000.rtm
    cmp 128.rtm 1000.rtm
    done
    for level in $(seq 200); do
    let (a, b) = (new(), new());
    let mut Level0 = None;
    Level200 = Some(1u8);
    mir 1000
    mir 1000
    mir 128
    mir 2000
    refused_at 128 "$1"
    refused_at 4294967295 'following `Deref` from this goes in a circle'
    same(a, $(nested 14 'twice(' b ')'));
    same(b, $large);
    write
    write
    write << END
"$rattle" interface --library-crates core --crate-name core --output core.rti \
# A bound that needs itself doesn't hold.
# A circle is found however far the search may go.
# A search that only takes a type apart has no limit. These decide whether a value is copied.
# A type is only copied after 200 steps to larger ones.
# A type that can't be dropped, whatever it holds.
# Bounds that are each settled by a later one.
# chain TEXT, which names Level and the one Below
# Chains of impls whose types don't grow.
# Checks that `--search-depth` decides only whether a crate compiles, and never its MIR.
# Copyright 2026 Anthropic PBC
# It runs no code that the compiler emits.
# mir DEPTH
# needs_more MESSAGE
# nested COUNT BEFORE INNER AFTER
# References, and pointers to their own arguments, are followed all the way.
# refused_at DEPTH MESSAGE
# Searches that grow. A generic body, such as clone's, asks whether its types are Copy.
# SPDX-License-Identifier: Apache-2.0
# These take the rest of the crate on their input.
# Visiting each node of these types would take too long.
# Whether a borrow is promoted.
# Whether a closure takes a value or borrows it.
# Whether a drop does nothing.
# Whether a header has an associated type or its value.
# Whether the expected type reaches a call's parameters.
# Whether this borrow is promoted doesn't rest on that search.
# Which field is read.
# Which method is called.
# Which witness an impl stores.
#!/bin/bash
#[derive(Clone, Copy)] struct Level0;
#[derive(Clone, Copy, Drop)]
#[derive(Clone, Drop)] struct Plain;
#[derive(Drop)] struct Far<T>(Option<T>);
#[derive(Drop)] struct Holds<T>(Option<T>);
#[derive(Drop)] struct Level0(u8);
$(cat)
$(chain '#[derive(Clone)] struct Level; impl Copy for Level where Below: Copy {}')
$(chain '#[derive(Drop)] struct Level(Below);')
$(chain 'struct Level(Below);')
$(chain 'struct Level; impl Deref for Level { type Target = Below; fn deref(&self) -> &Below { loop {} } }')
$(chain 'trait Level {} impl<T: Below> Level for T {}')
$(chain 'trait Level {} impl<T> Level for T where To<T>: Below {}')
cd "$1"
chain() {
circle='struct A<T>(T);
complex='a type or a bound here is circular, or too large or deep for `--search-depth`'
core=$(realpath -s "$(dirname "$0")/../../library/core/src/lib.rt")
deep=$(nested 200 'To<' u8 '>')
done
END
END
END
END
END
END
END
END
END
END
END
END
END
END
END
END
END
END
END
far="trait Level0 {} impl<T> Level0 for T {}
fn borrow() { lend(&Holds(None)) }
fn both(it: Level200) -> (Level200, Level200) { (it, it) }
fn call() { needs::<$deep>() }
fn call() { needs::<To<u8>>(); needs::<<u8 as Has>::Part>() }
fn call(byte: &mut u8) { take::<Large>(make::<Large, _>(byte)) }
fn call(byte: To<u8>) { $large.look() }
fn follow(it: &First) -> u8 { $use }
fn forget(it: Level200) {}
fn give() -> <$deep as Has>::Of<u8> { let it: <$deep as Has>::Of<u8> = 1; it }
fn infer() {
fn late(byte: To<&u8>) {
fn lend(_it: &$(nested 200 'Holds<' u8 '>')) {}
fn lend(it: &$deep) -> &u8 { it }
fn make<T, U>(it: U) -> (To<(T, T, T)>, U) { loop {} }
fn needs<T: Level200>() {}
fn needs<T: Outer>() {}
fn new<T>() -> To<T> { loop {} }
fn next<T: Next>(_it: Option<T>) -> Option<T::Output> { loop {} }
fn pass(it: Grows<u8>) -> Grows<u8> { it }
fn pass(it: Level200) -> Level200 { it }
fn read(it: &Grows<u8>) -> u8 { it.field }
fn read(it: &Level200) -> u8 { it.0 }
fn same<T>(_a: To<T>, _b: To<T>) { loop {} }
fn take(_it: &<$(nested 200 'To<' 'fn(&u8)' '>') as Has>::Part) {}
fn take(_it: <$(nested 200 'To<' u8 '>') as Has>::Part) {}
fn take<T>(it: (To<(T, T, T)>, &mut u8)) { loop {} }
fn twice<T>(_it: To<T>) -> To<(T, T)> { loop {} }
for use in 'it.method()' 'it.field' 'it[0]' 'it()' '*{ let byte: &u8 = it; byte }' '{ let all: &[u8] = it; 0 }'; do
grep -qx 'found 3 errors' errors
impl Copy for Plain where $deep: Copy {}
impl Deref for First { type Target = To<Second<u8>>; fn deref(&self) -> &To<Second<u8>> { loop {} } }
impl Has for fn(&u8) { type Part = u8; }
impl Has for u8 { type Of<U> = U; }
impl Has for u8 { type Part = (Plain,); }
impl Has for u8 { type Part = To<u8>; }
impl Has for u8 { type Part = u8; }
impl Inner for u8 {}
impl Level0 for To<u8> {}
impl Next for u8 { type Output = u8; }
impl Sub for fn(&u8) {}
impl<T: Copy + Level200> Copy for Far<T> {}"
impl<T: Copy> Copy for A<T> where B<T>: Copy {}
impl<T: Copy> Copy for B<T> where A<T>: Copy {}'
impl<T: Has> Has for To<T> { type Of<U> = T::Of<U>; }
impl<T: Has> Has for To<T> { type Part = T::Part; }
impl<T: Inner> Outer for T {}
impl<T: Outer> Inner for To<T> {}
impl<T: Sub> Has for To<T> { type Part = T::Part; }
impl<T: Sub> Sub for To<T> {}
impl<T> Clone for A<T> { fn clone(&self) -> Self { loop {} } }
impl<T> Clone for B<T> { fn clone(&self) -> Self { loop {} } }
impl<T> Clone for Far<T> { fn clone(&self) -> Self { loop {} } }
impl<T> Clone for Grows<T> { fn clone(&self) -> Self { loop {} } }
impl<T> Copy for Grows<T> where Grows<Grows<T>>: Copy {}
impl<T> Deref for Grows<T> { type Target = Grows<Grows<T>>; fn deref(&self) -> &Grows<Grows<T>> { loop {} } }
impl<T> Deref for Second<T> { type Target = First; fn deref(&self) -> &First { loop {} } }
impl<T> Deref for To<T> { type Target = T; fn deref(&self) -> &T { loop {} } }
impl<T> Deref for To<T> { type Target = T; fn deref(&self) -> &T { loop {} } }
impl<T> To<T> { fn look(&self) {} }
large=$(nested 14 'twice(' byte ')')
mir() {
mkdir -p "$1"
needs_more "$complex" <<< "$far fn pass(it: Far<u8>) -> Far<u8> { (|| it)() }"
needs_more() {
needs_no_more << END
needs_no_more << END
needs_no_more << END
needs_no_more << END
needs_no_more << END
needs_no_more << END
needs_no_more << END
needs_no_more << END
needs_no_more << END
needs_no_more << END
needs_no_more << END
needs_no_more << END
needs_no_more << END
needs_no_more << END
needs_no_more << END
needs_no_more <<< "$circle fn pass(it: A<u8>) -> A<u8> { it }"
needs_no_more <<< "$far fn lend(_it: &Far<u8>) {} fn borrow() { lend(&Far(None)) }"
needs_no_more <<< "$far trait Has { type Part: Drop; } impl Has for u8 { type Part = (Far<u8>,); }"
needs_no_more <<< "fn bind(byte: To<u8>) { match $(nested 20 'twice(' byte ')') { it => { it; it; } } }"
needs_no_more <<< "fn both(it: $deep) -> ($deep, $deep) { (it, it.clone()) }"
needs_no_more <<< "fn compare(a: $references, b: $references) -> bool { a == b }"
needs_no_more <<< "fn count(it: $references) -> u32 { it.count_ones() }"
needs_no_more <<< "fn forget(byte: To<u8>) { $large; }"
needs_no_more <<< "fn pass(it: $deep) -> $deep { (|| it)() }"
needs_no_more <<< "fn pass(it: $deep) -> $deep { it }"
needs_no_more() {
nested() { printf "%0.s$2" $(seq "$1"); printf %s "$3"; printf "%0.s$4" $(seq "$1"); }
rattle=$(realpath -s "$RATTLE")
references=$(nested 200 '&' u8 '')
refused_at 1000 "$complex"
refused_at 128 "$complex"
refused_at 128 "$complex"
refused_at 128 "$complex"
refused_at 4294967295 'this value may have been moved'
refused_at() {
set -euo pipefail
struct B<T>(T);
struct First;
struct Grows<T>(*const T);
struct Level0(u8);
struct Level0(u8);
struct Second<T>(T);
struct To<T>(*const T);
trait Has { type Of<U>; }
trait Has { type Part: Drop; }
trait Has { type Part: Level200; }
trait Has { type Part; }
trait Has { type Part; }
trait Inner {}
trait Level0 {}
trait Next { type Output; }
trait Outer {}
trait Sub: Has {}
type Large = $(nested 12 'Twice<' u8 '>');
type Twice<T> = (T, T);
use core::ops::Deref;
write << END
write << END
write <<< "$circle fn both(it: A<u8>) -> (A<u8>, A<u8>) { (it, it) }"
write <<< "fn lend<T>(_it: &T) {} fn call(byte: To<u8>) { lend(&$(nested 40 'twice(' byte ')')) }"
write <<< "fn pair(it: &u8) { $(nested 40 'match (it, it) { it => ' '{}' ' }') }"
write() {
}
}
}
}
}
}
}
}
