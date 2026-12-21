





      --antt "Lib.antt=$here/proofs/Lib.antt" --only matching
    cat "$work/errors"
    echo "after $1, expected an error with: $2"
    exit 1
    proving_step theorem vectors "${source[@]}" --contracts "$work/vectors.contracts" \
  $(find -L "$core/proofs" -path '*/proofs/Impls*.antt' -printf '--antt ../proofs/%P=%p\n')
  fi
  if ! fails prove "$1" || ! grep -qF -- "$2" "$work/errors"; then
  local source=(--interface "$work/core.interface" --contracts "$work/core.contracts" "$work/main.rt")
  proving_step contracts vectors "${source[@]}" --antt "Lib.antt=$here/specs/Lib.antt" &&
  sed "$1" "$here/src/main.rt" > "$work/main.rt"
  step "$@" "${logic[@]}" --checked-logic "$work/core.logic"
# Copyright 2026 Anthropic PBC
# Proves `matching` after this edit to its source.
# SPDX-License-Identifier: Apache-2.0
# Takes an edit, and words that its errors have.
# The program is proved, and isn't with a wrong lane-wise contract or a wrong body.
#!/bin/bash
core=$here/../../../library/core
here=$(dirname "$0")
library=core
prove ''
prove() {
proving_step contracts core "$core/src/lib.rt" $(find -L "$core/specs" -name '*.antt' -printf '--antt %P=%p\n') \
proving_step() {
refused 's/16 ≤ length/15 ≤ length/' 'allowed'
refused 's/bytes.now i byte/bytes.now (15 - i) byte/' 'matching-returns'
refused 's/i < 16/i < 17/' 'matching-returns'
refused 's/simd_eq/simd_ne/' 'matching-returns'
refused() {
source "$(dirname "$0")/../steps.sh"
step interface core "$core/src/lib.rt"
step logic core "${logic[@]}"
}
}
}
