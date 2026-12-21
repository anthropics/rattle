#!/bin/bash
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

# The tactic isn't given the law of a type that neither its goal nor proofs/ mentions.
set -euo pipefail

work=$1
shift
logic=(--logic-hashes "$LOGIC_HASHES")
while (($#)); do
  logic+=(--logic "$1=$2")
  shift 2
done
mkdir -p "$work"

step() {
  "$RATTLE" "$1" --crate-name lib --library-crates lib --threads 8 --output "$work/$1" "${logic[@]}" "${@:2}"
}

cat > "$work/lib.rt" << 'END'
#[lang = "prelude"] pub mod prelude {}
#[lang = "owns"] pub unsafe trait Owns {}

pub struct Token<T>(T);

unsafe impl<T> Owns for Token<T> {
    ghost Value = { ℕ };
    ghost decode = { λ _ _. 0 };
    ghost agrees = { true };
    ghost definition = {
        record { owned = λ _ _. specs.ftrue; lent = λ _ _ _. specs.ftrue; pinned = None }
    };
}

pub fn smaller(x: u8) requires { x < 3 } ensures { x < 4 } {}
END

printf 'mod specs {𝓁} where\npub from RattleOwnership.Formula use ftrue\n' > "$work/Specs.antt"
cat > "$work/Proofs.antt" << 'END'
from RattleGenerated.Prelude use ThisTarget
mod proofs {𝓁} ⦃this_target : ThisTarget⦄ where
use Rattle.lib.crate.goals {𝓁} as goals
pub from native.List use lengths as default_tactic

pub Token-agrees-by_hand : goals.Token-agrees
Token-agrees-by_hand = grind
END

