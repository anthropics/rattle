













    cat "$work/app.rt" "$work/errors"
    echo "expected the refusal: $1"
    exit 1
  ("run", no_more),
  echo "$1" > "$work/app.rt"
  echo "pub trait Score$1 { ghost value: { ℕ }; fn $2() -> u8 ensures { result ≡ value }; }"
  fi
  if ! fails "${@:2}" || ! grep -qF -- "$1" "$work/errors"; then
  prove "fn loud() {} $1" --spec "Lib.antt=$work/specs.antt" --spec "Allows.antt=$work/table.antt"
  proving_step theorem app "$work/app.rt" --antt "Lib.antt=$work/tactic.antt" "${@:2}"
  step "$@" "${logic[@]}" --checked-logic "$work/lib.logic" --untracked
# A function or a constant may have a type's or a trait's name. These check the clauses and the limit of
# A line of the table limits both.
# A variant can't pass for the number.
# Copyright 2026 Anthropic PBC
# It isn't taken for a closure, whose clauses aren't checked for a tuple of one, or for a body's item.
# Nor can a struct, if a clause could name the constant.
# Nor for a constant of its own type, or one whose name has a count.
# prove SOURCE ARGUMENT...
# refused MESSAGE COMMAND...
# SPDX-License-Identifier: Apache-2.0
# T-Score is the bound that the header writes.
# The same goes for another crate's trait.
# whichever comes second.
#!/bin/bash
]
abbrev pub allowances {𝓁} : List (String × Allowance {𝓁})
allowances = [
at_least_zero _ = omega
best='pub fn best<T: Score>() -> u8 ensures { result ≡ T-Score.value }'
cat > "$work/table.antt" << 'END'
cat > "$work/tactic.antt" << 'END'
echo "$traits" > "$work/lib.rt"
echo 'pub mod Allows' > "$work/specs.antt"
END
END
from Prim.Native.Nat use ℕ, ◌≤◌
from Prim.Native.String use String
from RattleDescriptions.Mode use Allowance, no_more
from std.List use List, [], ◌∷◌
lib=(--interface "$work/lib.interface" --contracts "$work/lib.contracts")
library=lib
limited 'pub trait run { fn one() {} } pub fn run() {}'
limited() {
prove "$traits $best { T::high() }"
prove "use lib::Score; $best { Score(); T::high() }" "${lib[@]}"
prove 'pub struct ONLY {} pub const ONLY: ONLY = ONLY {};'
prove 'type block = u8; unsafe extern "C" { pub safe fn block(); }'
prove() {
proving_step contracts lib "$work/lib.rt"
proving_step() {
pub at_least_zero : (n : ℕ) → 0 ≤ n
pub fn f() -> u8 ensures { result ≡ types.A-Constant } { 2 }'
pub fn f() ensures { types.A ≡ types.B → ⊥ } {}'
pub fn pick() -> Mode ensures { result ≡ types.SAFE } { Mode::SAFE }'
pub fn pick() -> Mode ensures { result ≡ types.SAFE } { Mode::SAFE }'
pub fn pick() -> Mode ensures { result ≡ types.SAFE } { Mode::SAFE }'
pub ruleset default_tactic = (at_least_zero)
refused 'both a variant and' prove 'pub enum Mode { A, B } pub const A: u8 = 1; pub const B: u8 = 1;
refused 'goal loud-effects' limited 'pub fn run() {} pub trait run { fn one() { loud() } }'
refused 'goal loud-effects' limited 'pub struct run { pub a: u8 } pub fn run() { loud() }'
refused 'goal loud-effects' limited 'pub trait run { fn one() {} } pub fn run() { loud() }'
refused 'has goals' prove "$traits $best { T::low() }"
refused 'has goals' prove "use lib::Score; $best { T::low() }" "${lib[@]}"
refused 'has no `A-Constant`' prove 'pub enum Mode { A } const A: u8 = 1; mod A { pub const Constant: u8 = 2; }
refused 'has this name in' prove 'pub enum Mode { A, B } trait A {} const A: u8 = 1; pub fn f() ensures { types.A ≡ types.B → ⊥ } {}'
refused 'has this name in' prove 'pub enum Mode { Off, SAFE } const SAFE: &Mode = &Mode::Off;
refused 'has this name in' prove 'pub enum Mode { Off, SAFE } pub const SAFE: Mode = Mode::Off;
refused 'has this name in' prove 'pub enum Mode { Off, SAFE } type SAFE = u8; pub const SAFE: Mode = Mode::Off;
refused 'has this name in' prove 'struct SAFE {} const SAFE: bool = false; pub fn f() ensures { types.SAFE } {}'
refused 'tuple of one' prove "type closure = u8; pub $single { t.0.0.1 }"
refused 'tuple of one' prove "type closure = u8; unsafe extern \"C\" { pub safe $single; }"
refused() {
score() {
single='fn closure(t: &(((u8, u8), u8),)) -> u8 ensures { result ≡ t.now.0.1 }'
source "$(dirname "$0")/steps.sh"
step interface lib "$work/lib.rt"
step logic lib "${logic[@]}"
traits="pub mod base { $(score '' low) } pub fn Score() {} $(score ': base::Score' high)"
}
}
}
}
}
