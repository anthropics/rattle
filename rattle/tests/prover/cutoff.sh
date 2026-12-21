



















    --antt "Lib.antt=$(antt proofs "$tactic")"
    --antt "Lib.antt=$(antt specs "$4")" --antt "../proofs/Impls.antt=$(antt laws "$5")"
    below+=(--contracts "$work/$1/$name.contracts")
    cat "$work/errors"
    echo "expected the refusal: $1"
    exit 1
    source+=(--interface "$work/$1/$name.interface")
  "$RATTLE" "$2" --crate-name "$3" --library-crates lib --threads 8 --output "$work/$1/$3.$2" "${@:4}"
  --antt "../proofs/Impls.antt=$(antt laws $'axiom anything : 1 ≤ 9\n'"$(law anything)")"
  cmp "$work"/{first,second}/"lib.$file"
  done
  echo "$3" > "$work/$1/$2.rt"
  echo "$work/$1.antt"
  fi
  for name in "${@:3}"; do
  if ! fails "${@:2}" || ! grep -qF -- "$1" "$work/errors"; then
  local name
  name_inputs "$1" "$2" "${@:6}"
  name_inputs "$@"
  printf 'from Prim.Native.Nat use ℕ, ◌≤◌\n%s\n' "$2" > "$work/$1.antt"
  proving_step "$1" contracts "$2" "${source[@]}" "${below[@]}" \
  proving_step "$1" theorem "$2" "${source[@]}" "${below[@]}" --contracts "$work/$1/$2.contracts" \
  proving_step first verdict app --fuel 0 --no-fallback $(printf "$work/%s.theorem " "$@")
  source=("$work/$1/$2.rt") below=()
  step "$1" interface "$2" "${source[@]}"
  step "$@" "${logic[@]}" --checked-logic "$work/first/lib.logic" --untracked
  theorem "$1" "$2" "${@:6}"
# A new statement makes another build, even if the program doesn't use it.
# An antt file with this name, and this text after the usual imports.
# Copyright 2026 Anthropic PBC
# Editing a proof that a crate's contracts rest on changes nothing that another crate reads. In return, the
# Neither proof may rest on an axiom of its own.
# New proofs of the law and of the lemma, with a new helper. The program isn't proved again.
# prove BUILD CRATE SOURCE SPECS LAWS DEPENDENCY...
# refused MESSAGE COMMAND...
# Sets $source, from BUILD CRATE DEPENDENCY...
# SPDX-License-Identifier: Apache-2.0
# step BUILD STEP CRATE ARGUMENT...
# Takes theorems, each as BUILD/CRATE.
# The contracts step's records can't be another build's, or empty, or missing.
# theorem BUILD CRATE DEPENDENCY...
# Two lemmas, each proved from the other in some build.
# verdict has to refuse steps from two builds.
#!/bin/bash
: > "$records"
antt() {
at_least_zero _ = omega
cp "$work/third/lib.contracts.records" "$records"
done
for file in contracts{,.below,.layouts}; do
helper=$'helper : 1 ≤ 5\nhelper = omega\n'
impl Small for u8 {}'
law() { printf 'pub impl-Small-for-u8-is_small : 1 ≤ 9\nimpl-Small-for-u8-is_small = %s\n' "$1"; }
lemma() { printf 'pub lemma : 1 ≤ 2\nlemma = %s\n' "$1"; }
lemma_from() { printf 'from Rattle.%s.specs use lemma as other\n' "$1" && lemma other; }
library='#[lang = "prelude"] pub mod prelude {}
mkdir -p "$work"/{first,second,third}
name_inputs() {
program='fn seven<T: lib::Small>() -> u8 { 7 } fn main() -> u8 { seven::<u8>() }'
prove first app "$program" '' '' lib
prove first lib "$library" "$(lemma omega)" "$(law omega)"
prove first one '' "$(lemma omega)" '' lib
prove first other '' "$(lemma_from one)" '' lib one
prove second lib "$library" "$(lemma 'let h : 1 ≤ 2 = omega in h')" "$helper$(law 'omega only helper')"
prove second one '' "$(lemma_from other)" '' lib other
prove second other '' "$(lemma omega)" '' lib
prove third lib "$library" "$(lemma omega)"$'\npub more : 2 ≤ 3\nmore = omega' "$(law omega)"
prove() {
proving_step() {
pub ruleset default_tactic = (at_least_zero)'
pub trait Small { ghost is_small: { 1 ≤ 9 }; }
records=$work/second/lib.contracts.records
refused "$records" theorem second lib
refused 'one build' verdict first/lib second/one first/other first/app
refused 'one build' verdict second/lib first/app
refused 'one build' verdict third/lib first/app
refused axiom proving_step third contracts lib "$work/first/lib.rt" \
refused damaged theorem second lib
refused() {
rm "$records"
source "$(dirname "$0")/steps.sh"
step first logic lib "${logic[@]}"
step() {
tactic='pub at_least_zero : (n : ℕ) → 0 ≤ n
theorem second lib
theorem() {
verdict first/lib first/app
verdict first/{lib,one,other,app}
verdict second/lib first/app
verdict second/{lib,other,one} first/app
verdict() {
}
}
}
}
}
}
}
}
