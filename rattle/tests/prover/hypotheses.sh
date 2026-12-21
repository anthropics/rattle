















        record { owned = λ _ _. specs.ftrue; lent = λ _ _ _. specs.ftrue; pinned = None }
    ghost agrees = { true };
    ghost decode = { λ _ _. 0 };
    ghost definition = {
    ghost Value = { ℕ };
    };
  "$RATTLE" "$1" --crate-name lib --library-crates lib --threads 8 --output "$work/$1" "${logic[@]}" "${@:2}"
  --antt "Invariants.antt=$work/AppInvariants.antt"
  --checked-logic "$work/logic" --untracked "$work/app.rt" --interface "$work/interface" \
  --checked-logic "$work/logic" --untracked "$work/app.rt" --interface "$work/interface" \
  --contracts "$work/contracts" --antt "Lib.antt=$work/AppProofs.antt" --spec "Lib.antt=$work/AppSpecs.antt"
  --contracts "$work/contracts" --antt "Lib.antt=$work/AppProofs.antt" --spec "Lib.antt=$work/AppSpecs.antt" \
  echo "the tactic was given Token's law"
  exit 1
  logic+=(--logic "$1=$2")
  shift 2
"$RATTLE" interface --crate-name lib --library-crates lib --threads 8 --output "$work/interface" "$work/lib.rt"
"$RATTLE" theorem --crate-name app --library-crates lib --threads 8 --output "$work/app.theorem" "${logic[@]}" \
"$RATTLE" theorem --crate-name app --library-crates lib --threads 8 --output "$work/app.theorem" "${logic[@]}" \
# A lemma of its set may ask for the law.
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
# The lemma may be among the invariants, so that no other file names the law.
# The tactic isn't given the law of a type that neither its goal nor proofs/ mentions.
#!/bin/bash
#[lang = "owns"] pub unsafe trait Owns {}
#[lang = "prelude"] pub mod prelude {}
answers=$work/theorem.cache/Rattle-lib-crate-answers.oantt
by_its_law = refl
cat > "$work/AppProofs.antt" << 'END'
cat > "$work/AppProofs.antt" << 'END'
cat > "$work/lib.rt" << 'END'
cat > "$work/Proofs.antt" << 'END'
done
echo 'fn three() -> u8 ensures { result ≡ specs.n } { 3 } fn main() {}' > "$work/app.rt"
END
END
END
END
fi
from native.List use lengths
from native.List use lengths
from Rattle.app.crate.invariants {𝓁} use by_its_law
from Rattle.app.specs use n
from Rattle.lib.contracts {𝓁} use Token-agrees-Hidden
from RattleGenerated.Prelude use ThisTarget
from RattleGenerated.Prelude use ThisTarget
from RattleGenerated.Prelude use ThisTarget
from std.Path use refl, ◌≡◌
grep -q smaller-returns "$answers"
grep -q Token-agrees-Hidden "$work/contracts"
if grep -q Token-agrees-Hidden "$answers"; then
logic=(--logic-hashes "$LOGIC_HASHES")
mkdir -p "$work"
mod proofs {𝓁} ⦃this_target : ThisTarget⦄ where
mod proofs {𝓁} ⦃this_target : ThisTarget⦄ where
mod proofs {𝓁} ⦃this_target : ThisTarget⦄ where
printf 'from Prim.Native.Nat use ℕ\nunfoldable pub n : ℕ\nn = 3\n' > "$work/AppSpecs.antt"
printf 'mod specs {𝓁} where\npub from RattleOwnership.Formula use ftrue\n' > "$work/Specs.antt"
pub by_its_law : ⦃law : Token-agrees-Hidden⦄ → n ≡ 3
pub fn smaller(x: u8) requires { x < 3 } ensures { x < 4 } {}
pub from native.List use lengths as default_tactic
pub ruleset default_tactic = (lengths, by_its_law)
pub ruleset default_tactic = (lengths, by_its_law)
pub struct Token<T>(T);
pub Token-agrees-by_hand : goals.Token-agrees
sed 's/^mod proofs/mod invariants/; /default_tactic/d; /native.List/d' "$work/AppProofs.antt" > "$work/AppInvariants.antt"
set -euo pipefail
shift
source=(--checked-logic "$work/logic" "$work/lib.rt")
step contracts "${source[@]}" --antt "Lib.antt=$work/Specs.antt"
step logic
step theorem "${source[@]}" --contracts "$work/contracts" --antt "Lib.antt=$work/Proofs.antt"
step() {
Token-agrees-by_hand = grind
unfolding n
unsafe impl<T> Owns for Token<T> {
use Rattle.lib.crate.goals {𝓁} as goals
while (($#)); do
work=$1
}
}
