





































    'abbrev pub allowances {𝓁} : List (String × Allowance {𝓁})' 'allowances = [' "$@" ']' > "$work/table.antt"
    'from RattleDescriptions.Mode use Allowance, no_more, unrestricted' \
    'from RattleGenerated.Prelude.Allowed use calls_named' \
    cat "$work/errors"
    cat "$work/errors"
    contracts+=(--contracts "$work/$name.contracts")
    echo "expected an error with: $1"
    echo "expected no verdict with: $1"
    exit 1
    exit 1
    grep -qF -- "$words" "$work/errors" || { echo "expected: $words"; cat "$work/errors"; exit 1; }
    interfaces+=(--interface "$work/$name.interface")
    proving_step contracts "$1" "${source[@]}" "${contracts[@]}" ${specs:-} &&
    proving_step theorem "$1" "${source[@]}" "${contracts[@]}" --contracts "$work/$1.contracts" ${sliced:-} ${proofs:-} &&
    proving_step typing "$1" "${contracts[@]}" "$work/$1.theorem"
  "$defines { idle(0); 5 } asm fn idle(_x: u64) for \"x86-64-v3\" { specs.body } {}" low user gives
  "$own fn main() -> u8 { idle(0); user::take_from(&OWN) } asm fn idle(_x: u64) for \"x86-64-v3\" { specs.body } {}" low user
  'in `user`, `user::call`' 'uses `low::extern-f`'
  computes = record { floats_fit = omega; runs = λ _ _. returns (refl, tt, tt) };
  done
  done
  echo "${mark-#![total]} $2" > "$work/$1.rt"
  echo "expected a second body to be refused"
  echo "expected a sliced definition to be refused"
  exit 1
  exit 1
  fi
  fi
  for name in "${@:3}"; do
  for words in "${@:2}"; do
  if ! fails prove app "${@:2}" || ! grep -qF -- "$1" "$work/errors"; then
  if ! fails verdict $1; then
  is_allowed = tt;
  is_only = λ _ _ _ _. (refl, refl);
  is_valid = (tt, tt);
  left = tt;
  local interfaces=() contracts=() name
  local source=("${interfaces[@]}" "$work/$1.rt")
  printf '%s\n' 'from Prim.Native.String use String' 'from std.List use List, [], ◌∷◌' \
  prove app 'fn again(it: low::Held) -> low::Maybe { user::pass(it) } fn main() -> u8 { user::has() }' low user
  prove gives "$held" low
  prove user 'pub fn pass(it: low::Held) -> low::Maybe { low::wrap(it) }
  proving_step verdict app --fuel 0 --no-fallback $(printf "$work/%s.typing " "$@" app)
  refused 'low user' '`low::extern-Held`' 'no crate defines'
  result = tt;
  sliced=
  specs="--antt Lib.antt=$work/specs.antt" prove low 'unsafe extern "Rattle" { pub type Held; }
  step "$@" "${logic[@]}" --checked-logic "$work/core.logic"
  step interface "$1" "${source[@]}" &&
  step mir $name $(printf -- "--interface $work/%s.interface " low user | sed "s#--interface $work/$name.*##") "$work/$name.rt"
  verdict low user gives
# A crate calls a method that a library's impl inherits, while that library's upper layer waits for `g`.
# A crate that defines nothing is linked whole.
# A declaration claims nothing that its definition isn't asked to prove.
# A definition is named after the crate that declares it, and is in the module where it is written.
# A definition uses the layout of a type that its own crate declares.
# A program that passes its own impl to generic code needs no definition for the library's impl.
# A slice may go below one that the build lists first, and needs a definition only if it reaches the call.
# Copyright 2026 Anthropic PBC
# Each layer inherits a default, which has no MIR for its impl.
# Every crate knows a linked type's layout, and a program that uses it has to define the type once.
# Links crates that define what a crate below them declares, and checks what the verdict refuses.
# Nor does one with machine code.
# One definition calls a crate that calls another, and the two share a function.
# One that passes the library's impl does.
# prove CRATE SOURCE DEPENDENCY...
# refused DEPENDENCIES WORDS...
# So it is if a theorem leaves one of them out.
# SPDX-License-Identifier: Apache-2.0
# table LINE...
# The declaring crate calls one, which a library defines.
# The declaring crate's own callers need the type alive too.
# The defining crate's table of allowances covers its definitions, but for the allocator's.
# The definition calls machine code.
# Two definitions call an inherited method, which waits for a third.
# unprovable WORDS SOURCE DEPENDENCY...
# verdict DEPENDENCY...
#!/bin/bash
#[partial] pub safe fn more() spec { λ run. $triple × terminates run }; }"
#[unsafe(defines(low::f))] fn f() -> u8 { INNER.two() }
#[unsafe(defines(low::f))] fn f() -> u8 { IT.two() } #[unsafe(defines(other::f))] fn f() -> u8 { IT.two() }
#[unsafe(defines(low::f))] fn f() -> u8 { IT.two() } pub fn later() -> u8 { low::g() }' low shape
#[unsafe(defines(low::g))] fn g() -> u8 { 4 }' low shape both third
#[unsafe(defines(low::g))] fn g() -> u8 { IT.0 } fn main() -> u8 { user::call() & other::f() }' low user other
#[unsafe(defines(other::f))] fn f() -> u8 { match &NO { Maybe::No => 0, Maybe::Yes(_) => 1 } }' other
abbrev pub body : Body
body = record { code = [ ret ]; Claims = Unit }
both="$defines { low::own() & shared() } #[unsafe(defines(low::g))] fn g() -> u8"
cat > "$work/proofs.antt" <<'END'
cat > "$work/specs.antt" <<'END'
cp "$(dirname "$0")/../language/linked/low/specs/Lib.antt" "$work/specs.antt"
defines='fn main() -> u8 { user::call() } #[unsafe(defines(low::f))] fn f() -> u8'
done
done
echo 'pub mod Allows' > "$work/specs.antt"
END
END
enum Maybe { No, Yes(Held) } static NO: Maybe = Maybe::No;
fi
fi
fn main() -> u8 { user::call() & OUTER.two() }' low user gives
for name in low user gives app; do
for sliced in --sliced ''; do
from RattleAssembly.Body use Body
from RattleAssembly.Machine use returns
from RattleAssembly.Notation use ret
from RattleGenerated.Prelude use ThisTarget
from std.List use [], ◌∷◌
from std.Path use refl
held='#[unsafe(defines(low::Held))] type Held = u8;'
idle-asm-by_hand _ _ _ _ = record {
if ! fails prove gives '#[unsafe(defines(low::g))] fn g() -> u8 { 2 }' low || ! grep -q sliced "$work/errors"; then
if ! fails step interpret app "$work"/{low,user,gives,app}.mir || ! grep -q 'defined twice' "$work/errors"; then
impl Source for Usual { fn take(&self) -> u8 { low::f() } }
impl Two for Inner { fn one(&self) -> u8 { self.0 } }
impl Two for Outer { fn one(&self) -> u8 { self.0.two() } }
library=core,global
mark= prove app '#[unsafe(defines(claims::less))] fn f() { loop {} }' claims
mark= unprovable claims-extern-more-spec-by_hand '#[unsafe(defines(claims::more))] fn f() { loop {} }' claims
mod proofs ⦃this_target : ThisTarget⦄ where
own='struct Own(u8); impl user::Source for Own { fn take(&self) -> u8 { self.0 } } static OWN: Own = Own(7);'
proofs='--unproved-module m' prove app "$defines { 1 } mod m { $wrong }" low user other
proofs='--unproved-module m' prove skips 'mod m { #[unsafe(defines(low::g))] fn g() -> u8 { 5 } }' low
proofs='--unproved-module m' unprovable other-m-extern-zero "$defines { 1 } $wrong mod m { fn g() {} }" low user other
prove app "$both { shared() } fn shared() -> u8 { 4 }" low user
prove app "$both { shared() } fn shared() -> u8 { low::own() }" low user
prove app "$both { user::call() } fn shared() -> u8 { 4 }" low user
prove app "$defines { 1 } #[unsafe(defines(other::f))] fn f() -> u8 { 2 }" low user gives other
prove app "$defines { 3 } #[unsafe(defines(low::g))] fn g() -> u8 { 4 }" low user
prove app "$defines { helper::one() }" low user helper
prove app "$defines { low::own() }" low user gives
prove app "$defines { step() } fn step() -> u8 { user::call() }" low user gives
prove app "$defines { user::one() }" low user gives
prove app "$held fn main() -> u8 { other::f() }" other low
prove app "$held fn main() -> u8 { user::has() }" low user
prove app "$own fn main() -> u8 { user::take_from(&OWN) }" low user
prove app '#[unsafe(defines(quiet::f))] fn f() {} #[unsafe(defines(global::f))] fn g() {}' quiet global
prove app '#[unsafe(defines(writes::f))] fn f() {}' writes
prove app 'mod m { #[unsafe(defines(low::f))] fn f() -> u8 { 1 } }' low
prove app 'static IT: both::It = both::It(2); fn main() -> u8 { third::of(&IT) }
prove app 'static USUAL: user::Usual = user::Usual; fn main() -> u8 { user::take_from(&USUAL) }' low user
prove app 'trait Two { fn one(&self) -> u8; fn two(&self) -> u8 { self.one() } }
prove app 'trait Two { fn one(&self) -> u8; fn two(&self) -> u8 { self.one() } }
prove both 'use shape::Three; pub struct It(pub u8); impl Three for It { fn one(&self) -> u8 { self.0 } } static IT: It = It(1);
prove claims "unsafe extern \"Rattle\" { #[partial] pub safe fn less() spec { λ run. $triple };
prove gives '#[unsafe(defines(low::g))] fn g() -> u8 { 2 }' low
prove global 'unsafe extern "Rattle" { pub safe fn f(); }'
prove helper 'pub fn one() -> u8 { 1 }' low user
prove low 'unsafe extern "Rattle" { pub safe fn f() -> u8; pub safe fn g() -> u8; } pub fn own() -> u8 { g() }'
prove low 'unsafe extern "Rattle" { pub safe fn f() -> u8; pub safe fn g() -> u8; } pub fn own() -> u8 { g() }'
prove low 'unsafe extern "Rattle" { pub type Held; pub safe fn f() -> u8; } pub fn own() -> u8 { f() }'
prove low 'unsafe extern "Rattle" { pub type Held; pub safe fn f() -> u8; }'
prove other 'unsafe extern "Rattle" { pub safe fn f() -> u8; #[partial] pub safe fn endless(); }
prove other 'unsafe extern "Rattle" { pub safe fn f() -> u8; }'
prove quiet 'unsafe extern "Rattle" { pub safe fn f() spec { λ run. limited_to (λ _. no_effects) this-clauses run }; }'
prove shape 'pub trait Three { fn one(&self) -> u8; fn two(&self) -> u8 { self.one() } fn three(&self) -> u8 { self.one() } }'
prove third 'use shape::Three; pub fn of(it: &both::It) -> u8 { it.three() }' low shape both
prove user 'pub fn call() -> u8 { low::f() } pub fn one() -> u8 { 1 }' low
prove user 'pub fn call() -> u8 { low::f() }' low
prove user 'pub trait Source { fn take(&self) -> u8; } #[uses(low::Held)] pub struct Usual;
prove writes 'unsafe extern "Rattle" { pub safe fn f(); }'
prove() {
proving_step() {
pub enum Maybe { No, Yes(Held) } pub static NO: Maybe = Maybe::No; pub fn wrap(it: Held) -> Maybe { Maybe::Yes(it) }'
pub fn has() -> u8 { match &low::NO { low::Maybe::No => 0, low::Maybe::Yes(_) => 1 } }' low
pub fn take_from<A: Source>(from: &A) -> u8 { from.take() }' low
pub idle-asm-by_hand {𝓁} : assembly.idle {𝓁}
pub mod m { unsafe extern "Rattle" { pub safe fn zero() -> u8 ensures { result ≡ 0 }; } }'
refused 'low user gives' '`gives` and `app` both define `low::extern-g`'
refused 'low user gives' '`gives` and `app` both define `low::extern-Held`'
refused 'low user gives' 'in `app`, `low::extern-f`' 'uses `app::step`' 'uses `user::call`' \
refused 'low user gives' 'uses `user::one`' 'in `user`, `user::call`'
refused 'low user skips' '`skips` and `app` both define `low::extern-g`'
refused 'low user' '`low::extern-f`' 'no crate defines'
refused 'low user' '`low::extern-g`' 'no crate defines'
refused 'low user' 'in `app`, `low::extern-f`' 'in `app`, `low::extern-g`' 'in `user`, `user::call`'
refused 'low user' 'in `app`, `low::extern-g`' 'in `app`, `app::shared`' 'in `low`, `low::own`'
refused() {
sliced=
sliced=
sliced=--sliced
sliced=--sliced
source "$(dirname "$0")/steps.sh"
specs=
specs="--antt Lib.antt=$work/specs.antt --antt Allows.antt=$work/table.antt"
specs="--antt Lib.antt=$work/specs.antt" proofs="--antt Lib.antt=$work/proofs.antt" prove app \
specs="--antt Lib.antt=$work/specs.antt" proofs="--antt Lib.antt=$work/proofs.antt" prove app \
specs="--antt Lib.antt=$work/specs.antt" prove low 'pub mod m { unsafe extern "Rattle" { pub type Held; } } pub use m::Held;
static INNER: Inner = Inner(1); static OUTER: Outer = Outer(Inner(2));
step logic core "${logic[@]}"
struct Inner(u8); struct Outer(Inner);
struct It(u8); impl Two for It { fn one(&self) -> u8 { low::own() } } static IT: It = It(1);
table '  ("", calls_named [ "write" ]),'
table '  ("", no_more),'
table '  ("", no_more),' '  ("m", unrestricted),'
table '  ("m", no_more),'
table() {
triple='partial (λ _. any_effects) (λ _. ⊤) run (λ _ _. ⊤)'
unprovable 'limits this to `no_more`' "$defines { 1 }" low user
unprovable 'marked `total`' "$defines { 1 } #[unsafe(defines(other::endless))] fn endless() { loop {} }" low user other
unprovable 'no function to limit' 'mod m { #[unsafe(defines(global::f))] fn g() {} }' global
unprovable 'takes the place of' "unsafe extern \"Rattle\" { pub safe fn f() spec { λ run. $triple }; }"
unprovable() {
use Rattle.app.crate.assembly as assembly
verdict low shape both third
verdict low user
verdict low user
verdict low user
verdict low user
verdict low user
verdict low user gives
verdict low user gives
verdict low user gives
verdict low user gives other
verdict low user helper
verdict low user other
verdict other low
verdict() {
wrong='#[unsafe(defines(other::m::zero))] fn zero() -> u8 { 1 }'
}
}
}
}
}
}
}
