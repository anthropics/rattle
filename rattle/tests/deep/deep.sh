#!/bin/bash
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

# Checks that no step runs out of stack on source that nests deeply. It runs no code that the compiler emits.
set -euo pipefail

rattle=$(realpath -s "$RATTLE")
here=$(realpath -s "$(dirname "$0")")
mkdir -p "$1"
cd "$1"
"$here/deep" . 20000

# step STEP CRATE EXTENSION ARGUMENT...
step() {
  "$rattle" "$1" --crate-name "$2" --library-crates core --output "$2.$3" \
    --max-type-depth 30000 --stack-size 100000000 "${@:4}"
}

# compile CRATE ARGUMENT...
compile() {
  step interface "$1" rti --codegen-output "$1.rtc" "${@:2}"
  step object "$1" rto --baseline "${@:2}"
  step mir "$1" rtm "${@:2}"
