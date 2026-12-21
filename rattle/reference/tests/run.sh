#!/bin/bash
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

# Checks each case against its "//=" lines. README.md says how to run this.

set -euo pipefail
: "${RUN_UNDER:?has to be a command that runs an unproved program}"
export LC_ALL=C ANTT=${ANTT:-antt} here
here=$(dirname "$(realpath "$0")")
scratch=$(mktemp -d)
trap 'rm -r "$scratch"' EXIT
cd "$scratch"

# The programs are the modules of one crate, whose main reads which of them to run.
programs=("$here"/programs/*/*.rt)
mkdir cases
{
  for i in "${!programs[@]}"; do
    sed -E "s/^fn main/pub fn main/; s/\\bcrate::/&case$i::/g; s/pub\\(crate\\)/pub(in crate::case$i)/g" \
      "${programs[i]}" > "cases/case$i.rt"
    for helper in $(sed -En 's/^mod (\w+);.*/\1/p' "${programs[i]}"); do
      install -D -m 644 "$here/helpers/$helper.rt" "cases/case$i/$helper.rt"
    done
    echo "mod case$i;"
  done
  echo 'fn main() -> u8 { let mut it = [255u8]; let _ = std::io::read(0, &mut it); match it[0] {'
  for i in "${!programs[@]}"; do echo "$i => case$i::main(),"; done
  echo '_ => 255 } }'
} > cases/main.rt

earlier=
for crate in core os access heap global alloc std; do
  echo "$crate $here/../../library/$crate/src/lib.rt$earlier"
  earlier+=" $crate"
done > crates
echo "declared $here/helpers/declared/lib.rt std" >> crates
echo "cases cases/main.rt os std declared" >> crates
WORK=$PWD/work "$here/../stage0/stage0.sh" --unproved crates program
