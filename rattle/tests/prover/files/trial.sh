#!/bin/bash
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

# A trial reports what the theorem step does of the chosen functions, and leaves nothing that a verdict could take.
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
  "$RATTLE" "$1" --crate-name "$2" --library-crates low --threads 8 --output "$work/$2.$1" "${@:3}"
}

proving_step() {
  step "$@" "${logic[@]}" --checked-logic "$work/low.logic" --untracked
}

# share CRATE SOURCE DEPENDENCY...
share() {
  local source=("$work/$1.rt") below=() name
  echo "$2" > "$work/$1.rt"
  for name in "${@:3}"; do
    source+=(--interface "$work/$name.interface")
    below+=(--contracts "$work/$name.contracts")
  done
  step interface "$1" "${source[@]}"
  proving_step contracts "$1" "${source[@]}" "${below[@]}"
}

theorem() {
  proving_step theorem app "$work/app.rt" --antt "Lib.antt=$work/Lib.antt" \
    --interface "$work/low.interface" --contracts "$work/low.contracts" \
    --interface "$work/high.interface" --contracts "$work/high.contracts" "$@"
}

# refused MESSAGE COMMAND...
refused() {
  if "${@:2}" 2> "$work/errors" || ! grep -q -- "$1" "$work/errors"; then
    echo "expected an error with: $1"
    cat "$work/errors"
    exit 1
