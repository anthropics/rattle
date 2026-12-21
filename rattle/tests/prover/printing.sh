















      cat "$work/errors"
      echo "expected an error with: $words"
      exit 1
    --logic-hashes "$LOGIC_HASHES" --untracked "${proofs[@]}" "$work/main.rt" 2> "$work/errors"
    fi
    if ! grep -qF -- "$words" "$work/errors"; then
  "$RATTLE" theorem --crate-name app --library-crates app --threads 8 --output "$work/theorem" "${logic[@]}" \
  "ranges-returned-size : { size-width; size-height; }"
  "size-height : args.size.old.height < (2 ^ 16)" \
  "this-field-0 < (2 ^ 8); .. }" \
  "| inl way" "| inr (inl way)" "| inr (inr way)" "as in the way before, through if-a"
  'the invariant of `Pair` is ⟦ordered : a ≤ b; small : b < 9⟧' 'the invariant of `Step` is ⟦gentle : by < 3⟧'
  done
  echo "$1" > "$work/main.rt"
  enum Step { Up { by: u8, ghost rises: { 0 < by } }, Down { by: u8, ghost gentle: { by < 3 } } }
  fn f(pair: &mut Pair) { pair.a = 5 } fn g() -> Step { Step::Down { by: 3 } }' \
  fn f(size: &mut Size, step: &Step) ensures { size.new.width ≡ 0 } { grow(size); grow(size) }' \
  fn f<T>(it: &Ring<T, 2>) -> usize { it.at } fn g<T>(it: &Ring<T, 3>) -> usize { it.at }' "found 1 error"
  for words in "${@:2}"; do
  logic+=(--logic "$1=$2")
  one : ℕ
  one = 1
  proofs+=(--antt "$2=$work/$2")
  sed -n "/$1.*like this:/,/ = /s/^      //p" "$work/errors" > "$work/$2"
  shift 2
  theorem || true
# ---- What an author can paste
# A type's facts are in full only once, and an enum's show one variant.
# An invariant's goal has its variant's ghost fields, after a write and where a value is built.
# Checks how open goals are printed.
# Copyright 2026 Anthropic PBC
# Each way has its pattern, and leaves out what it shares with the way before.
# SPDX-License-Identifier: Apache-2.0
# Takes a crate's source, and then words that its theorem's errors have.
# Writes the lines under these words to a file of proofs/.
#!/bin/bash
again : ℕ
again = one' > "$work/Lib.antt"
done
echo 'from Prim.Native.Nat use ℕ
logic=()
mkdir -p "$work"
mod _ {𝓁} where
paste_as "answer each goal" Lib.antt
paste_as "give those" Invariants.antt
paste_as "prove it" Invariants.antt
paste_as() {
proofs=()
proofs=()
proofs=()
proofs=()
proofs=(--antt "Lib.antt=$work/Lib.antt")
sed -i 's/^mod proofs /&{𝓁 ≥ 1} /; s/ {m 𝓁}//; s/{m, 𝓁}/{𝓁}/; s/generics ghosts //' "$work/Lib.antt"
sed -i 's/loop-a = \.\./loop-a = λ now. generics.T.Value/; s/= \.\./= λ now. now.a.now/' "$work/Invariants.antt"
set -euo pipefail
shift
source='#[total] fn f<T>(it: &T, a: &u8) { while *a > 9 {} }'
theorem || { cat "$work/errors"; exit 1; }
theorem || { cat "$work/errors"; exit 1; }
theorem() {
told "$source" "f-loop-a-measure generics is { args : { a : ℕ; }; it : generics.T.Value; a : ℕ; }"
told "$source" "in a loop's measure, a reference stands for what it points to"
told '#[total] fn f<T, const N: u8>(it: &T) { f::<T, N>(it) }' "f-size T N it = .."
told 'fn f() {}' 'cite it as `NAME {𝓁}`'
told 'fn f(a: &u8) -> u8 { *a / 2 + 1 }' "move it out of a module with a bound"
told 'fn f(a: bool, b: bool, c: bool) -> u8 ensures { result ≡ 2 } { if a && b && c { 0 } else { 1 } }' \
told 'fn f(a: u32) -> usize { a as usize + 1 }' 'a `usize` may have 32 bits here'
told 'fn f<level m, T>(it: &T, a: &u8) -> u8 ghost most: { ℕ } { *a / 2 + 1 }' "generics ghosts known"
told 'struct Pair { a: u8, b: u8, ghost ordered: { a ≤ b }, ghost small: { b < 9 } }
told 'struct Ring<T, const N: usize> { slots: [T; N], at: usize, ghost inside: { at < length slots } }
told 'struct Size { width: u8, height: u16 } enum Step { Left(u8), Up(u16) } fn grow(size: &mut Size) {}
told() {
while (($#)); do
work=$1
}
}
}
