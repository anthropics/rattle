#!/bin/bash
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

# Only a generated proof checks a prove!, so one that it doesn't reach is refused.
source "$(dirname "$0")/steps.sh"
library=core

proving_step() {
  step "$@" "${logic[@]}" --checked-logic "$work/core.logic"
}

core=$(dirname "$0")/../../library/core
step logic core "${logic[@]}"
step interface core "$core/src/lib.rt"
proving_step contracts core "$core/src/lib.rt" $(find -L "$core/specs" -name '*.antt' -printf '--antt %P=%p\n') \
  $(find -L "$core/proofs" -path '*/proofs/Impls*.antt' -printf '--antt ../proofs/%P=%p\n')

# Takes a crate's source, words that its errors have, how many there are, and its files of proofs.
refused() {
  local files=()
  for file in "${@:4}"; do
    files+=(--antt "$file=$work/$file")
  done

  echo "$1" > "$work/app.rt"
  if ! fails proving_step theorem app --interface "$work/core.interface" --contracts "$work/core.contracts" \
    ${below:-} "${files[@]}" "$work/app.rt" ||
    ! grep -qF -- "$2" "$work/errors" || [ "$(grep -c 'error: ' "$work/errors")" != "$3" ]; then
    echo "expected $3 errors, with: $2"
    cat "$work/errors"
    exit 1
  fi
}

unchecked='none reaches this one'
false_claim='#[total] fn main() -> u8 { prove! { ⊥ }; 0 }'

# Either would see the parameter's bits.
refused 'pub fn f<const K: isize>() { prove! { 0 ≤ K }; }' 'names an `isize` const parameter' 1
refused 'pub fn f<const K: isize>() -> u8 { let g = |x: u8| -> u8 ensures { 0 ≤ K } { x }; g(0) }' \
  "can't name an \`isize\` const parameter" 1
refused 'pub struct S<const K: isize>; impl<const K: isize> S<K> { pub fn f() { prove! { 0 ≤ K }; } }' \
  'names an `isize` const parameter' 1

# A closure's inferred `post` leaves out its later strings.
arms=$(for index in $(seq 40); do echo "\"$index\" => $index,"; done)
refused "pub fn f(text: &str) -> u8 ensures { result ≡ 0 } { let g = |it: &str| match it { $arms _ => 0 }; g(text) }" \
  "its \`post\` can't state" 1

cat > "$work/Lib.antt" << 'END'
from RattleGenerated.Prelude use ThisTarget
mod proofs {𝓁} ⦃this_target : ThisTarget⦄ where
from Rattle.app.contracts {𝓁} use main-contract
use Rattle.app.crate.goals {𝓁} as goals
use Rattle.app.crate.src
from Rattle.core.specs.Lemmas.Steps.ByHand {𝓁} use plain_result
from RattleAssertions.Assertion {𝓁} use Resources
from RattleContracts.Steps use implementing
from RattleContracts.Steps {𝓁, 𝓁} use leaving
from RattleOwnership.Setting {𝓁} use Setting, the_declarations, the_lifetimes, the_machine, the_notes
from RattleSep.Statements.Copies {𝓁} use past_copies
from RattleSep.Statements.Known use nothing_known
from RattleSep.Statements.Steps {𝓁} use returning
from RattleSpecs.Contract {𝓁} use the_logic
from RattleSpecs.Proofs.SepScript {𝓁} use ◌>>◌
from RattleStatements.Proofs.Calls {𝓁} use goal_contract
from std.List use []
from std.Option use none
from std.Path use refl

mod _ ⦃R : Resources⦄ ⦃S : Setting⦄ where
  pub main-by_hand : goals.main
  main-by_hand G B g _ _ _ =
      implementing src.main [] (goal_contract main-contract none B g) nothing_known refl refl
        λ _ _ _ _ _. do
          past_copies refl
          returning refl
          leaving [] refl (plain_result G _ _ _ λ _. _)
END
refused "$false_claim" "$unchecked" 1 Lib.antt

# No file declares this proof under the name that it is exported as, so one is generated too.
sed 's/^mod proofs/mod Quiet/; s/main-by_hand/quiet/' "$work/Lib.antt" > "$work/Quiet.antt"
printf '%s\n' 'mod Quiet' 'pub from Rattle.app.crate.proofs.Quiet use quiet as main-by_hand' > "$work/Lib.antt"
refused "$false_claim" 'goal prove' 1 Lib.antt Quiet.antt

# The other error is that the block has no proof yet.
cat > "$work/Invariants.antt" << 'END'
from RattleGenerated.Prelude use ThisTarget
mod invariants ⦃this_target : ThisTarget⦄ where
from Rattle.app.crate.given use f-step-given
abbrev pub f-step {𝓁} : f-step-given {𝓁, _}
f-step = record { requires = λ _. Unit {0}; ensures = λ _ _. Unit {0} }
END
refused "fn f(n: u8) -> u8 { let mut m = 0; 'step: { prove! { ⊥ }; m = n; } m }" "$unchecked" 2 Invariants.antt

sed -i 's/use f-step-given/use f-given, f-step-given/' "$work/Invariants.antt"
cat >> "$work/Invariants.antt" << 'END'
abbrev pub f {𝓁} : f-given {𝓁, _}
f = record { claim = λ _. Unit {0}; claim-2 = λ _. Unit {0} }
END

# The second loop's invariant has the name that the third claim would have.
refused "fn f(n: u8) -> u8 {
  let mut m = 0;
  prove! { ⊤ };
  prove! { ⊤ };
  'step: { prove! { ⊥ }; m = n; }
  'claim: while m > 3 { m = 0; }
  'claim: while m > 3 { m = 0; }
  m
}" "$unchecked" 2 Invariants.antt

refused 'fn f() { return; prove! { ⊥ }; }' "$unchecked" 1

# This closure is elaborated once for each pattern, and its claim is an ordinary goal.
refused 'fn f(p: (u8, u8)) { match p { (1, x) | (x, 2) if (|| { prove! { ⊥ }; true })() => {} _ => {} } }' 'goal prove' 1

