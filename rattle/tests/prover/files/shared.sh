








    --antt "Lib.antt=$work/Lib.antt"
    fn a() -> u32 { let f = |i: usize| T[i % 200]; f(0) }
    fn b() -> u32 $1 { let f = |i: usize| T[i % 200]; f(1) }" > "$work/app.rt"
  "$RATTLE" "$1" --crate-name "$2" --library-crates core --threads 8 --output "$work/$2.$1" "${@:3}"
  $(find -L "$core/proofs" -path '*/proofs/Impls*.antt' -printf '--antt ../proofs/%P=%p\n')
  $(find -L "$core/specs" -name '*.antt' -printf '--antt %P=%p\n') \
  echo "a false clause was proved"
  echo "const T: [u32; 200] = { let mut t = [0; 200]; let mut i = 0; while i < 200 { t[i] = 7; i += 1; } t };
  exit 1
  logic+=(--logic "$1=$2")
  proving_step theorem app "$work/app.rt" --interface "$work/core.interface" --contracts "$work/core.contracts" \
  pub fn c() -> u32 { let f = |i: usize| P[i % 200]; f(0) }' > "$work/own.rt"
  shift 2
  step "$@" "${logic[@]}" --checked-logic "$work/core.logic"
# A large public constant with a value is stated privately, where its own closure has to find it: in a
# Copyright 2026 Anthropic PBC
# program's one step, and in a library's two.
# prove CLAUSE
# SPDX-License-Identifier: Apache-2.0
# step STEP CRATE ARGUMENT...
# Two functions' closures may read one large constant, which is then among the items of both.
#!/bin/bash
below=("$work/own.rt" --interface "$work/core.interface" --contracts "$work/core.contracts")
core=$(dirname "$0")/../../../library/core
done
echo 'pub const P: [u32; 200] = { let _f = |i: u32| i; [7; 200] };
echo 'pub from native.List use lengths as default_tactic' > "$work/Lib.antt"
fi
if prove 'ensures { result ≡ 8 }' 2> /dev/null; then
logic=(--logic-hashes "$LOGIC_HASHES")
mkdir -p "$work"
prove ''
prove() {
proving_step contracts core "$core/src/lib.rt" \
proving_step contracts own "${below[@]}"
proving_step theorem own "${below[@]}" --antt "Lib.antt=$work/Lib.antt"
proving_step theorem own "${below[@]}" --contracts "$work/own.contracts" --antt "Lib.antt=$work/Lib.antt"
proving_step() {
set -euo pipefail
shift
step interface core "$core/src/lib.rt"
step logic core "${logic[@]}"
step() {
while (($#)); do
work=$1
}
}
}
