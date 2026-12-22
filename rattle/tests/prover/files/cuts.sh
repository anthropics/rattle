





  "$RATTLE" "$1" --crate-name "$2" --library-crates lib --threads 8 --output "$work/$2.$1" "${@:3}"
  echo "fn mix(a: u8, $(printf 'mut x%s: u8, ' {0..11})) -> u8 ensures { result < 256 } {"
  echo "x0 }"
  for i in {0..1999}; do echo "if a > $((i % 200)) { x$((i % 12)) = x$(((i + 1) % 12)) ^ a; }"; done
  logic+=(--logic "$1=$2")
  shift 2
  step "$@" "${logic[@]}" --checked-logic "$work/lib.logic" --untracked
# A function proves whose cuts are small, but too many for one definition.
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
# step STEP CRATE ARGUMENT...
#!/bin/bash
done
echo '#[lang = "prelude"] pub mod prelude {}' > "$work/lib.rt"
echo 'pub from native.List use lengths as default_tactic' > "$work/Lib.antt"
logic=(--logic-hashes "$LOGIC_HASHES")
mkdir -p "$work"
proving_step contracts app "${source[@]}"
proving_step contracts lib "$work/lib.rt"
proving_step theorem app "${source[@]}" --contracts "$work/app.contracts" --antt "Lib.antt=$work/Lib.antt"
proving_step() {
set -euo pipefail
shift
source=(--interface "$work/lib.interface" --contracts "$work/lib.contracts" "$work/app.rt")
step interface lib "$work/lib.rt"
step logic lib "${logic[@]}"
step() {
while (($#)); do
work=$1
{
}
}
} > "$work/app.rt"
