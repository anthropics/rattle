#!/bin/bash
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

# Contracts that have one bound cite one definition of what it says of a method, and still say the same.
set -euo pipefail

work=$1
shift
logic=(--logic-hashes "$LOGIC_HASHES")
while (($#)); do
  logic+=(--logic "$1=$2")
  shift 2
done
mkdir -p "$work"

# step STEP CRATE ARGUMENT...
step() {
  "$RATTLE" "$1" --crate-name "$2" --library-crates core --threads 8 --output "$work/$2.$1" "${@:3}"
}

proving_step() {
  step "$@" "${logic[@]}" --checked-logic "$work/core.logic" --untracked
}

core=$(dirname "$0")/../../../library/core
step logic core "${logic[@]}"
step interface core "$core/src/lib.rt"
proving_step contracts core "$core/src/lib.rt" \
  $(find -L "$core/specs" -name '*.antt' -printf '--antt %P=%p\n') \
  $(find -L "$core/proofs" -path '*/proofs/Impls*.antt' -printf '--antt ../proofs/%P=%p\n')

echo 'pub from native.List use lengths as default_tactic' > "$work/Lib.antt"

# write CLAUSE [ITEM]: more functions than one task states, and bounds in public, private and higher-ranked forms.
# The impl for `&S` says more of lifetimes in its bound than `count` does, so it can't cite the same.
write() {
  echo 'pub trait Small {
      ghost value: { Self → ℕ };
      fn get(&self) -> u8 ensures small { result < 10 } ensures same { result ≡ value self.now };
      fn pick<T>(&self, it: T) -> T ensures { result ≡ it } { it }
