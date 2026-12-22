















      answer app main lib at_most_9 known.small.ensures.value
      answer app main low at_most_9 known.small.ensures.value
      answer high small low at_most_9 known.small.ensures.value
      echo "$tactic" > "$work/proofs.antt"
      echo "$tactic" > "$work/proofs.antt"
      own lib 9
      own lib 99
      own low 9 lib
      own low 9 lib
      own low 99 lib
      own low 99 lib
      prove_app 'high::small()' lib high
      prove_app 'lib::small()' lib
      prove_app 'low::small()' lib low
      share high 'pub fn small() -> u8 ensures { result ≤ 9 } { low::small() }' '' lib low
      share lib "$standard" ''
      told '' lib
      told '' lib low
      told '' lib low high
      told 'one build' lib
      told 'one build' lib low
      told 'one build' lib low high
    "--antt Lib.antt=$work/specs.antt" "${@:3}"
    --antt "Lib.antt=$work/proofs.antt" $sliced
    [[ -z $message ]] && return
    below+=(--contracts "$work/$name.contracts")
    below+=(--interface "$work/$name.interface" --contracts "$work/$name.contracts")
    done
    for foreign in '' 'let _any = htonl(1);'; do
    message=${1:-no image}
    options=(--image "$work/no image" --axiom app)
    return
    source+=(--interface "$work/$name.interface")
  answer "$1" small "$1" is_small omega
  cat "$work/errors"
  cat > "$work/proofs.antt" << END
  cat > "$work/specs.antt" << END
  done
  done
  done
  echo "$2" > "$work/$1.rt"
  echo "$kind $sliced $foreign, over ${*:2}: expected: $message"
  echo "unsafe extern \"C\" { safe fn htonl(x: u32) -> u32; }
  elif [[ -n $message ]] && grep -qF -- "$message" "$work/errors"; then
  exit 1
  fi
  fi
  for name in "${@:2}" app; do theorems+=("$work/$name.theorem"); done
  for name in "${@:2}"; do
  for name in "${@:4}"; do
  for sliced in '' --sliced; do
  if [[ $1 == lib ]]; then prelude=$standard; fi
  if [[ $kind == abbrev ]]; then unfolding=; fi
  if [[ -n $foreign ]]; then
  if proving_step verdict app "${options[@]}" "${theorems[@]}" 2> "$work/errors"; then
  local below=() name
  local prelude=
  local source=("$work/$1.rt") below=() name
  local theorems=() options=() name message=$1
  local unfolding=$'\nunfolding Small'
  proving_step contracts "$1" "${source[@]}" "${below[@]}" $3
  proving_step theorem "$1" "${source[@]}" "${below[@]}" --contracts "$work/$1.contracts" \
  proving_step theorem app "$work/app.rt" "${below[@]}" --antt "Lib.antt=$work/proofs.antt"
  sed -i 's/^ pub/pub/' "$work/specs.antt"
  share "$1" "$prelude pub fn small() -> u8 ensures { specs.Small result } { 7 }" \
  step "$@" "${logic[@]}" --checked-logic "$work/lib.logic" --untracked
  step interface "$1" "${source[@]}"
  write_specs "$2"
# A foreign function needs a library that has this type.
# A verdict refuses a theorem that was proved over an older spec of a crate below it.
# answer CRATE FUNCTION OWNER LEMMA TERM
# Copyright 2026 Anthropic PBC
# Only its lemmas tell what an abstract definition is, and an interface has neither one's body.
# own CRATE LIMIT DEPENDENCY...
# prove_app CALL DEPENDENCY...
# share CRATE SOURCE SPECS DEPENDENCY...
# SPDX-License-Identifier: Apache-2.0
# told MESSAGE CRATE..., where no message means that antt accepts. A conditional verdict then misses its image.
#!/bin/bash
$2-returns = λ known. $4 $5
${kind/abstract/} pub Small : ℕ → Type 0
answer() {
at_most_$1 it = it
done
END
END
fn main() -> u8 ensures { result ≤ 9 } { $foreign $1 }" > "$work/app.rt"
for kind in abbrev abstract; do
from Prim.Native.Nat use ℕ, ◌≤◌
from Rattle.$3.specs use $4
from RattleGenerated.Prelude use ThisTarget
is_small it = it
library=lib
mod proofs ⦃this_target : ThisTarget⦄ where
own() {
prove_app() {
proving_step() {
pub $2-returns {𝓁} : needs.$2-returns-goal {𝓁}
pub at_most_$1 : {x : ℕ} → Small x → x ≤ $1$unfolding
pub is_small : {x : ℕ} → x ≤ $1 → Small x$unfolding
share() {
Small x = x ≤ $1
source "$(dirname "$0")/../steps.sh"
standard='#[lang = "prelude"] pub mod prelude {} #[lang = "option"] pub enum Option<T> { None, Some(T) }'
step logic lib "${logic[@]}"
tactic='pub from native.List use lengths as default_tactic'
told() {
use Rattle.$1.crate.needs as needs
write_specs() {
}
}
}
}
}
}
}
