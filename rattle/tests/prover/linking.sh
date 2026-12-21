#!/bin/bash
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

# Links crates that define what a crate below them declares, and checks what the verdict refuses.
source "$(dirname "$0")/steps.sh"
library=core,global

proving_step() {
  step "$@" "${logic[@]}" --checked-logic "$work/core.logic"
}

# prove CRATE SOURCE DEPENDENCY...
prove() {
  local interfaces=() contracts=() name
  for name in "${@:3}"; do
    interfaces+=(--interface "$work/$name.interface")
    contracts+=(--contracts "$work/$name.contracts")
  done

  echo "${mark-#![total]} $2" > "$work/$1.rt"
  local source=("${interfaces[@]}" "$work/$1.rt")
  step interface "$1" "${source[@]}" &&
    proving_step contracts "$1" "${source[@]}" "${contracts[@]}" ${specs:-} &&
    proving_step theorem "$1" "${source[@]}" "${contracts[@]}" --contracts "$work/$1.contracts" ${sliced:-} ${proofs:-} &&
    proving_step typing "$1" "${contracts[@]}" "$work/$1.theorem"
}

# verdict DEPENDENCY...
verdict() {
  proving_step verdict app --fuel 0 --no-fallback $(printf "$work/%s.typing " "$@" app)
}

# refused DEPENDENCIES WORDS...
refused() {
  if ! fails verdict $1; then
    echo "expected no verdict with: $1"
    cat "$work/errors"
    exit 1
  fi
  for words in "${@:2}"; do
    grep -qF -- "$words" "$work/errors" || { echo "expected: $words"; cat "$work/errors"; exit 1; }
  done
}

step logic core "${logic[@]}"

prove low 'unsafe extern "Rattle" { pub safe fn f() -> u8; pub safe fn g() -> u8; } pub fn own() -> u8 { g() }'
prove user 'pub fn call() -> u8 { low::f() } pub fn one() -> u8 { 1 }' low
prove gives '#[unsafe(defines(low::g))] fn g() -> u8 { 2 }' low
defines='fn main() -> u8 { user::call() } #[unsafe(defines(low::f))] fn f() -> u8'

# The declaring crate calls one, which a library defines.
prove app "$defines { low::own() }" low user gives
verdict low user gives
refused 'low user' '`low::extern-g`' 'no crate defines'

prove app "$defines { step() } fn step() -> u8 { user::call() }" low user gives
refused 'low user gives' 'in `app`, `low::extern-f`' 'uses `app::step`' 'uses `user::call`' \
  'in `user`, `user::call`' 'uses `low::extern-f`'

# A crate that defines nothing is linked whole.
prove app "$defines { user::one() }" low user gives
refused 'low user gives' 'uses `user::one`' 'in `user`, `user::call`'

prove app "$defines { 3 } #[unsafe(defines(low::g))] fn g() -> u8 { 4 }" low user
verdict low user
refused 'low user gives' '`gives` and `app` both define `low::extern-g`'

# So it is if a theorem leaves one of them out.
proofs='--unproved-module m' prove skips 'mod m { #[unsafe(defines(low::g))] fn g() -> u8 { 5 } }' low
refused 'low user skips' '`skips` and `app` both define `low::extern-g`'

for name in low user gives app; do
  step mir $name $(printf -- "--interface $work/%s.interface " low user | sed "s#--interface $work/$name.*##") "$work/$name.rt"
done
if ! fails step interpret app "$work"/{low,user,gives,app}.mir || ! grep -q 'defined twice' "$work/errors"; then
  echo "expected a second body to be refused"
  exit 1
fi

# One definition calls a crate that calls another, and the two share a function.
both="$defines { low::own() & shared() } #[unsafe(defines(low::g))] fn g() -> u8"
prove app "$both { shared() } fn shared() -> u8 { 4 }" low user
verdict low user

prove app "$both { shared() } fn shared() -> u8 { low::own() }" low user
refused 'low user' 'in `app`, `low::extern-g`' 'in `app`, `app::shared`' 'in `low`, `low::own`'

prove app "$both { user::call() } fn shared() -> u8 { 4 }" low user
refused 'low user' 'in `app`, `low::extern-f`' 'in `app`, `low::extern-g`' 'in `user`, `user::call`'

# unprovable WORDS SOURCE DEPENDENCY...
unprovable() {
  if ! fails prove app "${@:2}" || ! grep -qF -- "$1" "$work/errors"; then
    echo "expected an error with: $1"
    cat "$work/errors"
    exit 1
  fi
}

# A definition is named after the crate that declares it, and is in the module where it is written.
prove other 'unsafe extern "Rattle" { pub safe fn f() -> u8; #[partial] pub safe fn endless(); }
pub mod m { unsafe extern "Rattle" { pub safe fn zero() -> u8 ensures { result ≡ 0 }; } }'
prove app "$defines { 1 } #[unsafe(defines(other::f))] fn f() -> u8 { 2 }" low user gives other
verdict low user gives other
wrong='#[unsafe(defines(other::m::zero))] fn zero() -> u8 { 1 }'
proofs='--unproved-module m' prove app "$defines { 1 } mod m { $wrong }" low user other
proofs='--unproved-module m' unprovable other-m-extern-zero "$defines { 1 } $wrong mod m { fn g() {} }" low user other
unprovable 'marked `total`' "$defines { 1 } #[unsafe(defines(other::endless))] fn endless() { loop {} }" low user other

# A declaration claims nothing that its definition isn't asked to prove.
triple='partial (λ _. any_effects) (λ _. ⊤) run (λ _ _. ⊤)'
prove claims "unsafe extern \"Rattle\" { #[partial] pub safe fn less() spec { λ run. $triple };
#[partial] pub safe fn more() spec { λ run. $triple × terminates run }; }"
mark= prove app '#[unsafe(defines(claims::less))] fn f() { loop {} }' claims
mark= unprovable claims-extern-more-spec-by_hand '#[unsafe(defines(claims::more))] fn f() { loop {} }' claims
unprovable 'takes the place of' "unsafe extern \"Rattle\" { pub safe fn f() spec { λ run. $triple }; }"

# The defining crate's table of allowances covers its definitions, but for the allocator's.
prove quiet 'unsafe extern "Rattle" { pub safe fn f() spec { λ run. limited_to (λ _. no_effects) this-clauses run }; }'
prove global 'unsafe extern "Rattle" { pub safe fn f(); }'
echo 'pub mod Allows' > "$work/specs.antt"
# table LINE...
table() {
  printf '%s\n' 'from Prim.Native.String use String' 'from std.List use List, [], ◌∷◌' \
    'from RattleDescriptions.Mode use Allowance, no_more, unrestricted' \
    'from RattleGenerated.Prelude.Allowed use calls_named' \
    'abbrev pub allowances {𝓁} : List (String × Allowance {𝓁})' 'allowances = [' "$@" ']' > "$work/table.antt"
}
specs="--antt Lib.antt=$work/specs.antt --antt Allows.antt=$work/table.antt"
table '  ("", no_more),'
