#!/bin/bash
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

# Checks how open goals are printed.
set -euo pipefail

work=$1
shift
logic=()
while (($#)); do
  logic+=(--logic "$1=$2")
  shift 2
done
mkdir -p "$work"

proofs=()
theorem() {
  "$RATTLE" theorem --crate-name app --library-crates app --threads 8 --output "$work/theorem" "${logic[@]}" \
    --logic-hashes "$LOGIC_HASHES" --untracked "${proofs[@]}" "$work/main.rt" 2> "$work/errors"
}

# Takes a crate's source, and then words that its theorem's errors have.
told() {
  echo "$1" > "$work/main.rt"
  theorem || true
  for words in "${@:2}"; do
    if ! grep -qF -- "$words" "$work/errors"; then
      echo "expected an error with: $words"
      cat "$work/errors"
      exit 1
    fi
  done
}

# A type's facts are in full only once, and an enum's show one variant.
told 'struct Size { width: u8, height: u16 } enum Step { Left(u8), Up(u16) } fn grow(size: &mut Size) {}
  fn f(size: &mut Size, step: &Step) ensures { size.new.width ≡ 0 } { grow(size); grow(size) }' \
  "size-height : args.size.old.height < (2 ^ 16)" \
  "this-field-0 < (2 ^ 8); .. }" \
  "ranges-returned-size : { size-width; size-height; }"

# Each way has its pattern, and leaves out what it shares with the way before.
told 'fn f(a: bool, b: bool, c: bool) -> u8 ensures { result ≡ 2 } { if a && b && c { 0 } else { 1 } }' \
  "| inl way" "| inr (inl way)" "| inr (inr way)" "as in the way before, through if-a"

told 'fn f(a: u32) -> usize { a as usize + 1 }' 'a `usize` may have 32 bits here'
