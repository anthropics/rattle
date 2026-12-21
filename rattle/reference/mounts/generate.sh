#!/bin/bash
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

# generate.sh [--check]: writes the crates' types and constants from the compiler's source, or only checks them.

set -euo pipefail
shopt -s inherit_errexit
cd "$(dirname "$0")"
mode=${1:-} limits=../../compiler/limits/src syntax=../../compiler/syntax/src
instruction=../../compiler/backend/x86/assembler/src/instruction.rt

# module FILE COMMAND...: the file has what the command prints, after any license header.
module() {
  local text
  text=$(printf -- '-- Written by generate.sh.\n\n'; "${@:2}")
  if [ "$mode" = --check ]; then
    diff <(sed -n '/^-- Written by/,$p' "$1") - <<< "$text" >&2 ||
      { echo "Run reference/mounts/generate.sh." >&2; exit 1; }
  else
    echo "$text" > "$1"
  fi
}

# constants FILE PREFIX NAME...
constants() {
  local name value
  echo 'from Prim.Native.Nat use ℕ'
  for name in "${@:3}"; do
    value=$(sed -En "s/u32::MAX/(1 << 32) - 1/; s/^pub.* const $name: \w+ = ([0-9<* ()-]+);$/\1/p" "$1" | grep .)
    printf '\nabbrev pub %s : ℕ\n%s = %d\n' "$2$name" "$2$name" $((value))
  done
}

# types FILE PREFIX NAMES: the enums and structs whose names match. Their fields are integers, or each other.
