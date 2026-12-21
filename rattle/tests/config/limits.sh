#!/bin/bash
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

# Builds and proves programs in each way, at type depths below and above the default. It runs the
# executables only if its last argument is `run`.
set -euo pipefail

rattle=$(realpath -s "$RATTLE")
here=$(realpath -s "$(dirname "$0")")
work=$1
logic=(--logic-hashes "$(realpath -s "$LOGIC_HASHES")")
shift
while (($# > 1)); do
  logic+=(--logic "$1=$(realpath -s "$2")")
  shift 2
done
runs=${1:-}
mkdir -p "$work"
cd "$work"

# step DEPTH STEP OUTPUT ARGUMENT...
step() {
  "$rattle" "$2" --crate-name app --threads 8 --max-type-depth "$1" --output "$3" "${@:4}"
}

# refuses MESSAGE DEPTH STEP ARGUMENT...
refuses() {
  ! step "$2" "$3" refused "${@:4}" 2> errors && grep -qF -- "$1" errors ||
    { echo "$3 at depth $2 should say: $1"; cat errors; exit 1; }
}

# exit_with STATUS PROGRAM...
exit_with() {
  [ "$runs" = run ] || return 0
  local program status
  for program in "${@:2}"; do
    status=0
    "$program" || status=$?
    [ $status = "$1" ] || { echo "$program exited with $status at depth $depth"; exit 1; }
  done
}

# A program that passes a value of this depth through generic code, and returns 7.
write_program() {
  local level
  echo 'fn pass<T>(value: T) -> T { value }'
  echo 'struct Level1 { inner: u8 }'
  for ((level = 2; level <= $1; level++)); do
    echo "struct Level$level { inner: Level$((level - 1)) }"
  done
  echo 'fn main() -> u8 { let inner = 7;'
  for ((level = 1; level <= $1; level++)); do
    echo "let inner = Level$level { inner };"
  done
  echo 'let inner = pass(inner);'
  for ((level = $1; level >= 1; level--)); do
    echo "let Level$level { inner } = inner;"
  done
