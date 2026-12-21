#!/bin/bash
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

# A crate's theorem may assume of another crate's static only what that crate proves.
source "$(dirname "$0")/../steps.sh"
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
mod specs {𝓁} where
from RattleOwnership.Formula {𝓁} use Definition, ftrue
from std.Option use none
abbrev pub owns_nothing : Definition
owns_nothing = record { owned = λ _ _. ftrue; lent = λ _ _ _. ftrue; pinned = none }
END

# state_lib LENGTH VISIBILITY [MORE_SOURCE]
state_lib() {
  cat > "$work/lib.rt" << END
#[lang = "prelude"] pub mod prelude {}
#[lang = "copy"] pub trait Copy {}
#[lang = "unsafe_cell"] pub struct UnsafeCell<T>(T);
#[lang = "owns"] pub unsafe trait Owns {}
pub struct Token(UnsafeCell<u8>);
unsafe impl<level l> Owns for Token logic l {
    ghost Value = { ℕ }; ghost decode = { λ _ _. 0 }; ghost definition = { specs.owns_nothing };
}
pub struct Impossible { pub value: u8, pub ghost never: { ⊥ } }
pub struct Table { pub token: Token, pub part: Impossible, pub bytes: [u8; $1] }
$2 static TABLE: Table = {
    let mut bytes = [0; $1];
    bytes[1] = 1;
    Table { token: Token(UnsafeCell(0)), part: Impossible { value: 200 }, bytes }
};
${3-}
END
  step interface lib "$work/lib.rt"
  step codegen-interface lib "$work/lib.rt"
