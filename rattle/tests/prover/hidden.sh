











    cat "$work/errors"
    echo "expected the refusal: $1"
    exit 1
    proving_step theorem lib --contracts "$work/lib.contracts"
  cat > "$work/invariants.antt" << END
  cat > "$work/lib.rt" << END
  cat > "$work/proofs.antt" << END
  fi
  if ! fails "${@:2}" || ! grep -qF -- "$1" "$work/errors"; then
  proving_step contracts lib --antt "Lib.antt=$work/specs.antt" &&
  proving_step theorem app "${below[@]}" --contracts "$work/app.contracts" --antt "Invariants.antt=$work/invariants.antt"
  proving_step theorem app "${below[@]}" --contracts "$work/app.contracts" --antt "Lib.antt=$work/proofs.antt"
  step "$@" "$work/$2.rt" "${logic[@]}" --checked-logic "$work/lib.logic" --untracked
# Copyright 2026 Anthropic PBC
# prove_app BINDERS, of a definition that cites a goal.
# prove_lib MEMBERS, of a token that a hidden type holds.
# prove_loop BINDERS, of an invariant that mentions no hidden type.
# refused MESSAGE COMMAND...
# SPDX-License-Identifier: Apache-2.0
# Three errors about hidden types reword antt's, so they depend on its words.
# Two variants can't share a model's function.
#!/bin/bash
#[lang = "model"] pub trait Model {}
#[lang = "model"] pub trait Model {}
#[lang = "owns"] pub unsafe trait Owns {}
#[lang = "prelude"] pub mod prelude {}
#[lang = "prelude"] pub mod prelude {}
abbrev pub owns_nothing {𝓁} : Definition {𝓁}
abbrev pub spin {𝓁} : $1 spin-given {𝓁, _}
below=(--interface "$work/lib.interface" --contracts "$work/lib.contracts")
binder='⦃the-Holder-read : Holder-read-Hidden {𝓁}⦄'
cat > "$work/lib.rt" << END
cat > "$work/specs.antt" << END
echo "pub fn spin() { 'forever: loop {} }" > "$work/app.rt"
echo 'pub fn keep(holder: lib::Holder) -> lib::Holder { holder }' > "$work/app.rt"
END
END
END
END
END
from Rattle.app.crate.given use spin-given
from Rattle.lib.contracts use Holder-read-Hidden
from Rattle.lib.contracts use Holder-read-Hidden
from RattleAssertions.Assertion use Resources
from RattleGenerated.Prelude use ThisTarget
from RattleGenerated.Prelude use ThisTarget
from RattleOwnership.Formula use Definition, ftrue
from RattleOwnership.Setting use Setting
from std.Option use none
impl Model for Holder { ghost Value = { ℕ }; ghost Holder = { λ token. token }; }
impl Model for Twins { ghost Value = { ℕ }; ghost make_given = { 1 }; }
library=lib
mod invariants ⦃this_target : ThisTarget⦄ where
mod proofs ⦃this_target : ThisTarget⦄ where
owns_nothing = record { owned = λ _ _. ftrue; lent = λ _ _ _. ftrue; pinned = none }
prove_app "$binder"
prove_app() {
prove_lib "$settled ghost reads_ends = { true };"
prove_lib 'ghost decode = { λ _. specs.number_of };'
prove_lib() {
prove_loop() {
proving_step contracts app "${below[@]}"
proving_step contracts app "${below[@]}"
proving_step contracts lib
proving_step() {
pub enum Twins { given, make_given }
pub from RattleOwnership.Model use number_of
pub struct Holder { token: Token }
pub struct Token;
refused "$binder" prove_app ''
refused "can't yet check" proving_step theorem lib --contracts "$work/lib.contracts"
refused '`spin` takes `Holder-read-Hidden`' prove_loop "$binder →"
refused 'add `ghost reads_ends' prove_lib "$settled"
refused() {
same it = it
same {𝓁} : $1 ⦃R : Resources {𝓁}⦄ ⦃S : Setting {𝓁}⦄ → goals.keep {𝓁} → goals.keep {𝓁}
settled='ghost decode = { λ ends model. specs.number_of (ends (specs.number_of model)) };'
source "$(dirname "$0")/steps.sh"
spin = record { forever = λ _. Unit {0} }
step interface lib "$work/lib.rt"
step logic lib "${logic[@]}"
unsafe impl<level l> Owns for Token logic l { ghost Value = { ℕ }; $1 ghost definition = { specs.owns_nothing }; }
use Rattle.app.crate.goals as goals
}
}
}
}
}
