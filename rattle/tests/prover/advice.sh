#!/bin/bash
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

# Checks that an error advises only what applies, and that following its advice works.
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

# Takes a crate's source.
proofs=()
proved() {
  echo "$1" > "$work/app.rt"
  proving_step theorem app --interface "$work/core.interface" --contracts "$work/core.contracts" "${proofs[@]}" "$work/app.rt"
}

unexpected() {
  echo "expected $1"
  cat "$work/errors"
  exit 1
}

# Takes a crate's source, and then words that its errors have.
told() {
  fails proved "$1" || unexpected "a refusal of: $1"
  for words in "${@:2}"; do
    grep -qF -- "$words" "$work/errors" || unexpected "an error with: $words"
  done
}

but_not() {
  for words; do
    ! grep -qF -- "$words" "$work/errors" || unexpected "no error with: $words"
  done
}

# ---- A goal that needs a mark

cell='#[derive(Clone, Copy, PartialEq)] enum Cell { Wall, Open }
  #[never_panics] fn is_wall(it: Cell) -> bool { it == Cell::Wall }
  #[total] fn are_same(a: Option<Cell>, b: Option<Cell>) -> bool { a == b }'
