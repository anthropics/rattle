#!/bin/bash
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

# A verdict refuses a theorem that was proved over an older spec of a crate below it.
source "$(dirname "$0")/../steps.sh"
library=lib

proving_step() {
  step "$@" "${logic[@]}" --checked-logic "$work/lib.logic" --untracked
}

# Only its lemmas tell what an abstract definition is, and an interface has neither one's body.
write_specs() {
  local unfolding=$'\nunfolding Small'
  if [[ $kind == abbrev ]]; then unfolding=; fi
  cat > "$work/specs.antt" << END
from Prim.Native.Nat use ℕ, ◌≤◌

${kind/abstract/} pub Small : ℕ → Type 0
Small x = x ≤ $1

pub is_small : {x : ℕ} → x ≤ $1 → Small x$unfolding
is_small it = it

pub at_most_$1 : {x : ℕ} → Small x → x ≤ $1$unfolding
at_most_$1 it = it
END
  sed -i 's/^ pub/pub/' "$work/specs.antt"
}

# answer CRATE FUNCTION OWNER LEMMA TERM
answer() {
  cat > "$work/proofs.antt" << END
from RattleGenerated.Prelude use ThisTarget
mod proofs ⦃this_target : ThisTarget⦄ where
use Rattle.$1.crate.needs as needs
from Rattle.$3.specs use $4

pub $2-returns {𝓁} : needs.$2-returns-goal {𝓁}
$2-returns = λ known. $4 $5
END
}

# share CRATE SOURCE SPECS DEPENDENCY...
share() {
  local source=("$work/$1.rt") below=() name
  echo "$2" > "$work/$1.rt"
  for name in "${@:4}"; do
    source+=(--interface "$work/$name.interface")
    below+=(--contracts "$work/$name.contracts")
  done
  step interface "$1" "${source[@]}"
  proving_step contracts "$1" "${source[@]}" "${below[@]}" $3
  proving_step theorem "$1" "${source[@]}" "${below[@]}" --contracts "$work/$1.contracts" \
    --antt "Lib.antt=$work/proofs.antt" $sliced
}

# own CRATE LIMIT DEPENDENCY...
own() {
  local prelude=
  if [[ $1 == lib ]]; then prelude=$standard; fi
  write_specs "$2"
  answer "$1" small "$1" is_small omega
  share "$1" "$prelude pub fn small() -> u8 ensures { specs.Small result } { 7 }" \
    "--antt Lib.antt=$work/specs.antt" "${@:3}"
