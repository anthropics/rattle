










      fn get(&self) -> u8 ensures small { result < 10 } ensures same { result ≡ value self.now };
      fn pick<T>(&self, it: T) -> T ensures { result ≡ it } { it }
      fn private$i<T: Tiny<u8>>(t: &T) -> u8 ensures { result < 3 } { t.get($i) }"
      ghost value: { Self → ℕ };
    echo "not refused for its goal: $1"
    echo "pub fn public$i<T: Small>(t: &T) -> u8 ensures { result < 10 } { t.get() }
    exit 1
    impl<T, S: Items<T>> Items<T> for &S { fn items(&self) -> &[T] { S::items(&**self) } }
    pub fn count<T, S: Items<T>>(s: &S) -> usize { s.items().len() }
    pub fn ranked<T>(t: &T) -> u8 where for<'"'a> &'a"' T: Small ensures { result < 10 } { t.get() }'
    pub trait Items<T> { fn items(&self) -> &[T]; }
    trait Tiny<A> { fn get(&self, a: A) -> u8 ensures { result < 3 }; }
    }
  "$RATTLE" "$1" --crate-name "$2" --library-crates core --threads 8 --output "$work/$2.$1" "${@:3}"
  $(find -L "$core/proofs" -path '*/proofs/Impls*.antt' -printf '--antt ../proofs/%P=%p\n')
  $(find -L "$core/specs" -name '*.antt' -printf '--antt %P=%p\n') \
  done
  echo "pub fn last<T: Small, U: Small>(t: &T, u: &U) -> u8 $1 { t.pick(u).get() } ${2:-}"
  echo 'pub trait Small {
  fi
  for i in {0..149}; do
  if prove "$@" 2> "$work/errors" || ! grep -q '`last` has goals' "$work/errors"; then
  logic+=(--logic "$1=$2")
  proving_step contracts app "${below[@]}"
  proving_step theorem app "${below[@]}" --contracts "$work/app.contracts" --antt "Lib.antt=$work/Lib.antt"
  shift 2
  step "$@" "${logic[@]}" --checked-logic "$work/core.logic" --untracked
  write "$@" > "$work/app.rt"
# A generic method's default may panic, and nothing relates two bounds on one trait.
# Contracts that have one bound cite one definition of what it says of a method, and still say the same.
# Copyright 2026 Anthropic PBC
# No private function shows in the contracts, whatever its name.
# refused ARGUMENT..: the theorem step has to leave a goal of `last` open
# SPDX-License-Identifier: Apache-2.0
# step STEP CRATE ARGUMENT...
# The impl for `&S` says more of lifetimes in its bound than `count` does, so it can't cite the same.
# write CLAUSE [ITEM]: more functions than one task states, and bounds in public, private and higher-ranked forms.
#!/bin/bash
below=("$work/app.rt" --interface "$work/core.interface" --contracts "$work/core.contracts")
cmp "$work/app.contracts" "$work/first.contracts"
core=$(dirname "$0")/../../../library/core
cp "$work/app.contracts" "$work/first.contracts"
done
echo 'pub from native.List use lengths as default_tactic' > "$work/Lib.antt"
grep -aq 'crate-bound-[0-9]*-public' "$work/app.contracts"
logic=(--logic-hashes "$LOGIC_HASHES")
mkdir -p "$work"
prove 'ensures { result < 10 }'
prove 'ensures { result < 10 }' 'fn bound() {}'
prove 'ensures { result ≡ U-Small.value u.now }'
prove() {
proving_step contracts core "$core/src/lib.rt" \
proving_step() {
refused 'ensures { result < 3 }'
refused 'ensures { result ≡ T-Small.value t.now }'
refused 'panics_only_if { ⊥ }'
refused() {
set -euo pipefail
shift
step interface core "$core/src/lib.rt"
step logic core "${logic[@]}"
step() {
while (($#)); do
work=$1
write() {
}
}
}
}
}
