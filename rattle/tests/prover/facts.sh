#!/bin/bash
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

# A type's `facts` are a goal of its own crate, and no two types' laws rest on each other.
source "$(dirname "$0")/steps.sh"

step() {
  "$RATTLE" "$1" --crate-name lib --library-crates lib --threads 8 --output "$work/lib.$1" "${@:2}"
}

proving_step() {
  step "$@" "$work/lib.rt" "${logic[@]}" --checked-logic "$work/lib.logic" --untracked
}

# prove FACT ANSWERS, for two types that hold each other and that nothing uses.
prove() {
  cat > "$work/lib.rt" << END
#[lang = "prelude"] pub mod prelude {}
#[lang = "model"] pub trait Model {}
pub struct One { pub other: *const Other }
pub struct Other { pub one: *const One }
impl Model for One { ghost Value = { ℕ }; ghost One = { λ _. 0 }; ghost facts = { λ n. $1 }; }
impl Model for Other { ghost Value = { ℕ }; ghost Other = { λ _. 0 }; ghost facts = { λ n. $1 }; }
END
  cat > "$work/proofs.antt" << END
from RattleGenerated.Prelude use ThisTarget
mod proofs ⦃this_target : ThisTarget⦄ where
use Rattle.lib.contracts as contracts
use Rattle.lib.crate.goals as goals
from RattleAssertions.Assertion use Resources
from RattleOwnership.Setting use Setting
from RattleTyping.Rules.StatedFacts use assumed_by, by_decoding
from std.Path use refl
mod _ {𝓁} ⦃R : Resources {𝓁}⦄ ⦃S : Setting {𝓁}⦄ where
$2
END
  proving_step contracts &&
    proving_step theorem --contracts "$work/lib.contracts" --antt "Lib.antt=$work/proofs.antt"
}
