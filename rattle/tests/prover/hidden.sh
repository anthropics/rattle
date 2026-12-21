#!/bin/bash
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

# Three errors about hidden types reword antt's, so they depend on its words.
source "$(dirname "$0")/steps.sh"
library=lib

proving_step() {
  step "$@" "$work/$2.rt" "${logic[@]}" --checked-logic "$work/lib.logic" --untracked
}

# refused MESSAGE COMMAND...
refused() {
  if ! fails "${@:2}" || ! grep -qF -- "$1" "$work/errors"; then
    echo "expected the refusal: $1"
    cat "$work/errors"
    exit 1
  fi
}

cat > "$work/specs.antt" << END
from RattleOwnership.Formula use Definition, ftrue
from std.Option use none
pub from RattleOwnership.Model use number_of
abbrev pub owns_nothing {𝓁} : Definition {𝓁}
owns_nothing = record { owned = λ _ _. ftrue; lent = λ _ _ _. ftrue; pinned = none }
END

# prove_lib MEMBERS, of a token that a hidden type holds.
prove_lib() {
  cat > "$work/lib.rt" << END
#[lang = "prelude"] pub mod prelude {}
#[lang = "model"] pub trait Model {}
#[lang = "owns"] pub unsafe trait Owns {}
pub struct Token;
unsafe impl<level l> Owns for Token logic l { ghost Value = { ℕ }; $1 ghost definition = { specs.owns_nothing }; }
pub struct Holder { token: Token }
impl Model for Holder { ghost Value = { ℕ }; ghost Holder = { λ token. token }; }
END
  proving_step contracts lib --antt "Lib.antt=$work/specs.antt" &&
    proving_step theorem lib --contracts "$work/lib.contracts"
}

# prove_app BINDERS, of a definition that cites a goal.
prove_app() {
  cat > "$work/proofs.antt" << END
from RattleGenerated.Prelude use ThisTarget
mod proofs ⦃this_target : ThisTarget⦄ where
use Rattle.app.crate.goals as goals
