















    --antt "Lib.antt=$work/proofs.antt"
    below+=(--contracts "$work/$1/$name.contracts")
    cat "$work/errors"
    echo "expected the refusal: $1"
    exit 1
    fn secret() -> u8 ensures { 3 ≤ 4 } { 7 }'
    impl lib::Model for Holder { ghost Value = { ℕ }; ghost Holder = { λ count. count }; }
    source+=(--interface "$work/$1/$name.interface")
  "$RATTLE" "$2" --crate-name "$3" --library-crates lib --threads 8 --output "$work/$1/$3.$2" "${@:4}"
  cmp "$work"/{first,second}/"mid.$file"
  done
  echo "$2" > "$work/proofs.antt"
  echo "$3" > "$work/$1/$2.rt"
  echo "pub fn last() -> u8 requires { 1 ≤ $1 } { 7 }"
  echo 'a piece has something private'
  echo 'pub struct Holder { count: u8 }
  echo 'the edit changed nothing'
  exit 1
  exit 1
  fi
  for ((i = 0; i < 260; i++)); do echo "pub fn used$i() -> u8 requires { 1 ≤ 9 } { 7 }"; done
  for name in "${@:3}"; do
  if "${@:2}" 2> "$work/errors" || ! grep -qF -- "$1" "$work/errors"; then
  local name
  logic+=(--logic "$1=$2")
  name_inputs "$1" "$2" "${@:4}"
  name_inputs first "$1" "${@:3}"
  proving_step "$1" contracts "$2" "${source[@]}" "${below[@]}"
  proving_step first theorem "$1" "${source[@]}" "${below[@]}" --contracts "$work/first/$1.contracts" \
  shift 2
  source=("$work/$1/$2.rt") below=()
  state $build lib "$library"
  step "$1" interface "$2" "${source[@]}"
  step "$@" "${logic[@]}" --checked-logic "$work/first/lib.logic" --untracked
# A crate with so many contracts that they are checked in pieces hides and passes on what a small one does.
# A wrong clause is the only error of a step that states the crate as well.
# An edit to a contract changes nothing that a crate passes on without citing it.
# An item takes its level in either place.
# Copyright 2026 Anthropic PBC
# large BOUND, which the last function requires.
# Nothing private is in a piece, and an author can't name the pieces.
# prove CRATE PROOFS DEPENDENCY...
# refused MESSAGE COMMAND...
# Sets $source and $below, from BUILD CRATE DEPENDENCY...
# SPDX-License-Identifier: Apache-2.0
# state BUILD CRATE SOURCE DEPENDENCY...
# step BUILD STEP CRATE ARGUMENT...
#!/bin/bash
#[lang = "model"] pub trait Model {}'
$tactic" lib
done
done
done
fi
fi
for build in first second; do
for file in contracts{,.below,.layouts}; do
from Rattle.low.contracts use used1-Ghosts
from Rattle.low.crate.private use Holder-variants
from RattleAssertions.Assertion use Resources
from RattleOwnership.Setting use Setting
grep -qaE "Rattle-low-contracts-?'[.]piece'" "$work/first/low.contracts"
if cmp -s "$work"/{first,second}/low.contracts; then
if grep -qa -e 'secret-ensures' -e 'Holder-variants' "$work/first/low.contracts"; then
large 9 | sed 's/used7() -> u8 requires { 1 ≤ 9 }/used7() -> u8 requires { 1 ≤ Type }/' > "$work/second/low.rt"
large() {
library='#[lang = "prelude"] pub mod prelude {}
line='from RattleGenerated.Prelude use ThisTarget
logic=(--logic-hashes "$LOGIC_HASHES")
middle='pub fn keep(holder: low::Holder) -> low::Holder { holder }'
mkdir -p "$work"/{first,second}
mod proofs {𝓁} ⦃this_target : ThisTarget⦄ where'
mod proofs ⦃this_target : ThisTarget⦄ where
name_inputs second low lib
name_inputs() {
prove app '' lib mid
prove lib ''
prove low "from Rattle.low.crate.contracts use secret-ensures
prove mid "$line
prove mid '' lib low
prove() {
proving_step first verdict app --fuel 0 "$work"/first/{lib,low,mid,app}.theorem
proving_step() {
pub ruleset default_tactic = (small)'
pub small : 3 ≤ 4
refused "contracts'" prove mid "use Rattle-low-contracts' as pieces" lib low
refused "contracts'" prove mid "use Rattle.low.contracts' as pieces" lib low
refused "contracts-'" prove mid "use Rattle-low-contracts-' as pieces" lib low
refused 'found 1 error' proving_step second theorem low "${source[@]}" "${below[@]}"
refused '⦃the-Holder-read : Holder-read-Hidden {𝓁}⦄' prove mid 'from RattleGenerated.Prelude use ThisTarget
refused Holder-variants prove mid 'from Rattle.low.contracts use Holder-variants' lib low
refused secret-ensures prove mid 'from Rattle.low.contracts use secret-ensures' lib low
refused() {
same : used1-Ghosts {𝓁} → low.used1-Ghosts
same it = it" lib low
same it = it' lib low
same {𝓁} : ⦃R : Resources {𝓁}⦄ ⦃S : Setting {𝓁}⦄ → goals.keep {𝓁} → goals.keep {𝓁}
set -euo pipefail
shift
small = omega
state first app 'fn main() -> u8 { 7 } pub fn again(it: u8) -> u8 { it }' lib mid
state first low "$(large 9)" lib
state first mid "$middle" lib low
state second low "$(large 8)" lib
state second mid "$middle" lib low
state() {
step first logic lib "${logic[@]}"
step() {
tactic='from Prim.Native.Nat use ℕ, ◌≤◌
use Rattle.low.contracts {𝓁} as low
use Rattle.mid.crate.goals as goals
while (($#)); do
work=$1
}
}
}
}
}
}
}
