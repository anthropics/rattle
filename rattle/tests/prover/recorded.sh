#!/bin/bash
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

# Edits what a proof was made from, after its step has ended. The next step has to notice.
source "$(dirname "$0")/steps.sh"
library=core

prove() {
  step "$@" "${logic[@]}" --checked-logic "$work/core.logic"
}

verdict() {
  prove verdict app --fuel 0 --no-fallback "$work/app.theorem"
}

# refused TEXT COMMAND...
refused() {
  fails "${@:2}" && grep -q "$1" "$work/errors" ||
    { echo "expected an error with: $1"; cat "$work/errors"; exit 1; }
}

step logic core "${logic[@]}"

# A spec's file may have any name.
echo 'fn main() -> u8 { 7 }' > "$work/app.rt"
echo '-- none' > "$work/specs.txt"
prove contracts app --antt "Lib.antt=$work/specs.txt" "$work/app.rt"
prove theorem app --contracts "$work/app.contracts" "$work/app.rt"
verdict
echo >> "$work/specs.txt"
refused 'out of date, since .*specs.txt' verdict

# A file may leave itself out.
echo 'macro_rules! declare { () => { mod part; }; } declare!(); fn main() -> u8 { 7 }' > "$work/app.rs"
echo '#![cfg(test)]' > "$work/part.rs"
prove theorem app "$work/app.rs"
verdict
