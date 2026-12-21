#!/bin/bash
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

# A crate with so many contracts that they are checked in pieces hides and passes on what a small one does.
set -euo pipefail

work=$1
shift
logic=(--logic-hashes "$LOGIC_HASHES")
while (($#)); do
  logic+=(--logic "$1=$2")
  shift 2
done
mkdir -p "$work"/{first,second}

# step BUILD STEP CRATE ARGUMENT...
step() {
  "$RATTLE" "$2" --crate-name "$3" --library-crates lib --threads 8 --output "$work/$1/$3.$2" "${@:4}"
}

proving_step() {
  step "$@" "${logic[@]}" --checked-logic "$work/first/lib.logic" --untracked
}

# refused MESSAGE COMMAND...
refused() {
  if "${@:2}" 2> "$work/errors" || ! grep -qF -- "$1" "$work/errors"; then
    echo "expected the refusal: $1"
    cat "$work/errors"
    exit 1
  fi
}

# Sets $source and $below, from BUILD CRATE DEPENDENCY...
name_inputs() {
  local name
  source=("$work/$1/$2.rt") below=()
  for name in "${@:3}"; do
    source+=(--interface "$work/$1/$name.interface")
    below+=(--contracts "$work/$1/$name.contracts")
  done
}

# state BUILD CRATE SOURCE DEPENDENCY...
state() {
  echo "$3" > "$work/$1/$2.rt"
  name_inputs "$1" "$2" "${@:4}"
  step "$1" interface "$2" "${source[@]}"
  proving_step "$1" contracts "$2" "${source[@]}" "${below[@]}"
}

# prove CRATE PROOFS DEPENDENCY...
prove() {
  echo "$2" > "$work/proofs.antt"
  name_inputs first "$1" "${@:3}"
  proving_step first theorem "$1" "${source[@]}" "${below[@]}" --contracts "$work/first/$1.contracts" \
    --antt "Lib.antt=$work/proofs.antt"
}

# large BOUND, which the last function requires.
large() {
  echo 'pub struct Holder { count: u8 }
    impl lib::Model for Holder { ghost Value = { ℕ }; ghost Holder = { λ count. count }; }
    fn secret() -> u8 ensures { 3 ≤ 4 } { 7 }'
  for ((i = 0; i < 260; i++)); do echo "pub fn used$i() -> u8 requires { 1 ≤ 9 } { 7 }"; done
  echo "pub fn last() -> u8 requires { 1 ≤ $1 } { 7 }"
}
