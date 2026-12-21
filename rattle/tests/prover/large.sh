#!/bin/bash
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

# No number in the logic stops a proof. These programs are wide or deep.
source "$(dirname "$0")/steps.sh"
size=260

# step STEP CRATE ARGUMENT...
step() {
  "$RATTLE" "$1" --crate-name "$2" --library-crates lib --threads 8 --output "$work/$2.$1" \
    --max-type-depth $((size + 2)) "${@:3}"
}

proving_step() {
  step "$@" "${logic[@]}" --checked-logic "$work/lib.logic"
}

repeated() {
  for ((i = 0; i < $2; i++)); do printf '%s' "$1"; done
}

# nested NAME COUNT POINTER declares `NAME0` and so on, each of which holds the one before.
nested() {
  echo "struct ${1}0(u8);"
  for ((i = 1; i <= $2; i++)); do echo "struct $1$i($3$1$((i - 1)));"; done
}

{
  echo '#[lang = "prelude"] pub mod prelude { pub use crate::{Copy, Sync}; }
    #[lang = "copy"] pub trait Copy {}
    #[lang = "sync"] pub unsafe trait Sync {}
    pub fn share<T: Sync>(_value: &T) {}'
  nested Inner $size ""
  for ((i = 0; i <= size; i++)); do echo "impl Copy for Inner$i {}"; done
  echo "pub struct Hidden(Inner$size); impl Copy for Hidden {}"
} > "$work/lib.rt"

step logic lib "${logic[@]}"
step interface lib "$work/lib.rt"
proving_step contracts lib "$work/lib.rt"

# Takes a crate's source, and then the theorem step's options.
prove() {
  local source=(--interface "$work/lib.interface" --contracts "$work/lib.contracts" "$work/app.rt")
  echo "$1" > "$work/app.rt"
  proving_step contracts app "${source[@]}"
  proving_step theorem app "${source[@]}" --contracts "$work/app.contracts" "${@:2}"
}

# Takes a crate's source, and words that its theorem's errors have.
told() {
  if ! fails prove "$1" || ! grep -qF "$2" "$work/errors"; then
    echo "expected an error with: $2"
    cat "$work/errors"
    exit 1
  fi
}

prove 'pub fn copy(it: &lib::Hidden) -> lib::Hidden { *it }'
if grep -qF Passed "$work/app.contracts"; then
  echo "a crate passed on the standard library's contracts"
