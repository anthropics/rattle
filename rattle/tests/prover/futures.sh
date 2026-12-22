








    first.await
    let first = same(1);
    let second = same(2);
  ! grep -qF 'drop-second : ' "$work/errors" || grep -qF 'drop-second : ⟦result' "$work/errors"; then
  $(find -L "$core/proofs" -path '*/proofs/Impls*.antt' -printf '--antt ../proofs/%P=%p\n')
  cat "$work/errors"
  exit 1
  step "$@" "${logic[@]}" --checked-logic "$work/core.logic"
# A goal's text doesn't apply an `async fn`'s clauses to its future.
# A trait's generic method can have a future as its bound only if no impl can replace it.
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
#!/bin/bash
async fn same(n: u8) -> u8 ensures { result ≡ n } { n }
async fn user() -> u8 ensures { result ≡ 3 } {
cat > "$work/app.rt" << 'END'
core=$(dirname "$0")/../../library/core
echo "${extension/METHOD/final fn}" > "$work/app.rt"
echo "${extension/METHOD/fn}" > "$work/app.rt"
echo 'use core::future::Future;
END
extension='use core::future::Future;
fails proving_step contracts app "${source[@]}"
fails proving_step theorem app "${source[@]}" --contracts "$work/app.contracts" --only user
fi
grep -qF 'or write `final fn`' "$work/errors"
if ! grep -qF 'Promises same-first.result (λ result. ⟦result ≡ n⟧ where n = 1)' "$work/errors" ||
library=core
proving_step contracts app "${source[@]}"
proving_step contracts app "${source[@]}"
proving_step contracts app "${source[@]}"
proving_step contracts core "$core/src/lib.rt" $(find -L "$core/specs" -name '*.antt' -printf '--antt %P=%p\n') \
proving_step theorem app "${source[@]}" --contracts "$work/app.contracts"
proving_step theorem app "${source[@]}" --contracts "$work/app.contracts"
proving_step() {
pub trait Pairs: Future { METHOD pair<B: Future>(self, other: B) -> (Self, B) { (self, other) } }'
pub trait Pairs<B: Future>: Future { fn pair(self, other: B) -> (Self, B) { (self, other) } }' > "$work/app.rt"
source "$(dirname "$0")/steps.sh"
source=(--interface "$work/core.interface" --contracts "$work/core.contracts" "$work/app.rt")
step interface core "$core/src/lib.rt"
step logic core "${logic[@]}"
}
}
