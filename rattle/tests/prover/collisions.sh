

























    cat "$work/errors"
    contracts+=(--contracts "$work/$name.contracts")
    echo "expected a collision in: $*"
    exit 1
    interfaces+=(--interface "$work/$name.interface")
    proving_step contracts "$1" "${source[@]}" "${contracts[@]}" &&
    proving_step theorem "$1" "${source[@]}" "${contracts[@]}" --contracts "$work/$1.contracts" ${only:-}
  $(find -L "$core/proofs" -path '*/proofs/Impls*.antt' -printf '--antt ../proofs/%P=%p\n')
  done
  echo "$2" > "$work/$1.rt"
  echo "mod m$i { mod inner { pub mod n$i$long {} } pub use self::inner::*; } use m$i::n$i$long;"
  echo "pub struct $1 { count: u8 } impl core::Model for $1 { ghost Value = { ℕ }; ghost $1 = { λ count. count }; }"
  fi
  for name in "${@:3}"; do
  if ! fails "$@" || ! grep -q "${words:-have the same hash}" "$work/errors"; then
  local interfaces=() contracts=() name
  local source=("${interfaces[@]}" "$work/$1.rt")
  proving_step verdict app --fuel 0 --no-fallback $(printf "$work/%s.theorem " "$@" app)
  step "$@" "${logic[@]}" --checked-logic "$work/core.logic"
  step interface "$1" "${source[@]}" &&
# A definition about each has the hash of one about main, which would be hidden with it.
# A name is looked for in each enum that a glob opens, and an import's in each module that re-exports one.
# Copyright 2026 Anthropic PBC
# Each odd name here is chosen so that two paths have the same hash. The program is then refused for that,
# Each type's id is 90, which is one of the logic's own types'.
# It has the id of a path that only the verdict's own step makes.
# It has the id of app::inner. Neither is an item, so only the ids that the theorems carry show that.
# It has the id of app::seven, which would count as having no statement and go unproved.
# It has the id of lib::f, whose summary it would replace.
# Its crossing has the id of KEY's value, and would be stated in its place. A program has no contracts step.
# Its impl has the id of the Drop impl that f's future doesn't have.
# or is proved as under any other name.
# prove CRATE SOURCE DEPENDENCY...
# So does this, in a crate with no main.
# SPDX-License-Identifier: Apache-2.0
# Takes a name, and prints a struct whose fields its contracts hide.
# The contracts have no value for PAIR. This static has that value's id, and would be stated in its place.
# The function has the id of the impl that `Shared` would have, if it listed `Send`.
# These have the id of app::main. Only the verdict sees the second.
# Those paths would fill the log of ids.
# verdict DEPENDENCY...
# What it returns has an impl with the id of that of app::one, and would make that one Loud.
#!/bin/bash
[[ ! -e $work/app.verdict ]]
cat > "$work/app.rt" << 'END'
const fn key() -> [u8; 3] { [1, 2, 3] }
const KEY: [u8; 3] = key();
core=$(dirname "$0")/../../library/core
done)"
END
extern "C" fn zBFDGHA7bBtwE9Z() {}
fn main() -> u8 ensures { result < length types.KEY } { 20 }
hidden() {
library=core
long=$(printf 'x%.0s' $(seq 1500))
main='fn main() -> u8 { 7 }'
only='--only f' prove lib 'pub fn f() {} mod m { fn zkr2x_2sk25R15() {} }'
prove app "$(hidden z406y4ylBEP4P) $(hidden z11igOoTjctsnN) $main" core
prove app "$main" lib
prove app "$main" lib
prove app "$main" lib
prove app "mod inner {} $main" lib
prove core '#[lang = "prelude"] pub mod prelude {} #[lang = "model"] pub trait Model {}'
prove lib "$(for i in $(seq 160); do
prove lib "$(for i in $(seq 160); do echo "pub enum E$i { V$i$long } pub use E$i::*;"; done)"
prove lib "mod m { $(hidden z9o0aqstyhiW3B) }" core
prove lib 'mod zEBEDEAB0fldpLr {}'
prove lib 'mod zIGIBCABk2qg1iR {}'
prove lib 'pub const PAIR: (u8, u8) = { let one = 1; (one, 2) };' core
prove lib 'pub fn f() {}'
prove lib 'struct za7oL9xkKJhlU(u8);'
prove lib 'use side::loud::Loud; fn zLIGACANVNMPix8() -> impl side::Other + side::Speak { 1u8 }' core side
prove other 'trait ze9ihx0mt83xv {}'
prove side 'pub trait Speak { ghost number: { ℕ }; } impl Speak for u8 { ghost number = { 1 }; }
prove() {
proving_step contracts core "$core/src/lib.rt" $(find -L "$core/specs" -name '*.antt' -printf '--antt %P=%p\n') \
proving_step typing lib "$work/lib.theorem"
proving_step() {
pub mod loud { pub impl super::Speak for u8 as Loud { ghost number = { 2 }; } }
pub trait Other {} impl Other for u8 {}' core
refused prove app "$main" lib
refused prove app 'fn g() { lib::f() }' lib other
refused prove app 'fn z3c2eY1Z37E559(x: u8) requires { x ≡ 1 } {}'
refused prove app 'pub fn one() -> impl side::Speak + Copy ensures { result-Speak.number ≡ 2 } { 1u8 }' core side lib
refused prove app 'pub fn seven() -> u8 ensures { result ≡ 7 } { 8 }' core lib
refused prove app 'pub fn zeisEzx42O4D3() { let _nothing = || (); }' core
refused prove app 'pub struct z96bo0Y5RJu5t(u8);' core
refused prove app 'static zCDCBCAZeEVGCaP: (u8, u8) = (9, 9); pub fn first() -> u8 ensures { result ≡ 9 } { lib::PAIR.0 }' core lib
refused prove app 'struct Linear; async fn pause() {} async fn f(it: Linear) { pause().await; let Linear = it; }
refused prove forged '#[rust_path = "code"] extern "Rust" { type Shared; }
refused proving_step theorem app --interface "$work/core.interface" "$work/app.rt" --contracts "$work/core.contracts"
refused proving_step verdict app "$work/lib.typing" "$work/app.theorem"
refused verdict lib
refused verdict lib
refused verdict lib
refused() {
source "$(dirname "$0")/steps.sh"
step interface core "$core/src/lib.rt"
step logic core "${logic[@]}"
struct Wrapped(Shared); unsafe impl Send for Wrapped {} fn mfimdaayHGWIlki() {}' core
trait T {} struct zzc67wCl5GsOw; impl T for zzc67wCl5GsOw {}' core
verdict core
verdict lib
verdict() {
}
}
}
}
}
