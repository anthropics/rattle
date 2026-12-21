#!/bin/bash
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

# A function or a constant may have a type's or a trait's name. These check the clauses and the limit of
# whichever comes second.
source "$(dirname "$0")/steps.sh"
library=lib

proving_step() {
  step "$@" "${logic[@]}" --checked-logic "$work/lib.logic" --untracked
}

# prove SOURCE ARGUMENT...
prove() {
  echo "$1" > "$work/app.rt"
  proving_step theorem app "$work/app.rt" --antt "Lib.antt=$work/tactic.antt" "${@:2}"
}

# refused MESSAGE COMMAND...
refused() {
  if ! fails "${@:2}" || ! grep -qF -- "$1" "$work/errors"; then
    echo "expected the refusal: $1"
    cat "$work/app.rt" "$work/errors"
    exit 1
  fi
}

step logic lib "${logic[@]}"
cat > "$work/tactic.antt" << 'END'
from Prim.Native.Nat use ℕ, ◌≤◌
pub at_least_zero : (n : ℕ) → 0 ≤ n
at_least_zero _ = omega
pub ruleset default_tactic = (at_least_zero)
END

# It isn't taken for a closure, whose clauses aren't checked for a tuple of one, or for a body's item.
single='fn closure(t: &(((u8, u8), u8),)) -> u8 ensures { result ≡ t.now.0.1 }'
refused 'tuple of one' prove "type closure = u8; unsafe extern \"C\" { pub safe $single; }"
refused 'tuple of one' prove "type closure = u8; pub $single { t.0.0.1 }"
prove 'type block = u8; unsafe extern "C" { pub safe fn block(); }'

# T-Score is the bound that the header writes.
score() {
  echo "pub trait Score$1 { ghost value: { ℕ }; fn $2() -> u8 ensures { result ≡ value }; }"
}
traits="pub mod base { $(score '' low) } pub fn Score() {} $(score ': base::Score' high)"
best='pub fn best<T: Score>() -> u8 ensures { result ≡ T-Score.value }'
prove "$traits $best { T::high() }"
