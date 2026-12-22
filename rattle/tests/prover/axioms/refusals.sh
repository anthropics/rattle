



















    [ "$(sed -n "/^axiom $1, in /{n;p}" "$work/$list")" = "    $3" ]
    cat "$work/errors"
    contracts --axiom "$1"
    echo "expected the refusal: $1, from ${*:2}"
    exit 1
    refused "$below" program
    refused "$below" theorem
    refused "$used" contracts
    refused "$used" contracts "${ac[@]}"
    refused "as the logic step checked it" $name "${postulate[@]}"
    rm -rf "$work"/{lib.theorem,app.verdict}.cache
    write $proofs omega
  # Only the library's theorem has it, and the program needs nothing that uses it.
  $spoil "$work/lib.logic/Added.oantt"
  [ ! -e "$work/app.verdict" ]
  [[ ! -e $work/app.verdict && ! -e $work/app.verdict.axioms ]]
  contracts
  cp "$work/kept" "$work/lib.logic/Added.oantt"
  done
  done
  done
  fi
  for list in notes app.verdict.axioms; do
  for name in verdict theorem; do
  for proofs in "$2 omega" "omega $2"; do
  if ! fails "${@:2}" || ! grep -qF -- "$1" "$work/errors"; then
  local form=$'use Added\nfrom Prim.Native.Nat use ◌≤◌\npub %s : 1 ≤ 9\n%s = %s\n'
  local used="rests on the axiom \`$1\`" below="was made with the axiom \`$1\`" proofs
  printf "$form" helper{,} "$3" > "$work/proofs.antt"
  printf "$form" impl-Small-for-u8-is_small{,} "$2" > "$work/laws.antt"
  printf "$form" lemma{,} "$1" > "$work/specs.antt"
  program
  proving_step contracts lib "$work/lib.rt" --antt "Lib.antt=$work/specs.antt" --antt "../proofs/Impls.antt=$work/laws.antt" "$@"
  proving_step theorem app "$work/app.rt" --interface "$work/lib.interface" --contracts "$work/lib.contracts" "$@"
  proving_step theorem lib "$work/lib.rt" --contracts "$work/lib.contracts" --antt "Lib.antt=$work/proofs.antt" "$@"
  proving_step verdict app --fuel 0 "$work"/{lib,app}.theorem "$@"
  refused "$below" proving_step typing lib "$work/lib.theorem"
  refused "$below" verdict "${ac[@]}"
  refused "$used" theorem
  refused "the logic declares no axiom" theorem --axiom $name
  refused "the logic declares no axiom" verdict --axiom $name
  rm -rf "$work"/{lib.theorem,app.verdict}.cache
  step "$@" "${logic[@]}" --checked-logic "$work/lib.logic" --untracked
  theorem "${postulate[@]}"
  theorem --axiom "$1"
  verdict --axiom "$1" 2> "$work/notes"
  write omega omega "$2"
# A crate can't declare one, and a step can name only the logic's.
# A program that uses none of its logic's axioms has no list.
# A proof uses only the axioms that its step names, every step above has to name them, and the verdict lists them.
# A step takes an axiom's module only as the logic step left it.
# A verdict lists nothing that it can't state.
# check AXIOM PROOF STATEMENT. Each step keeps its cache, so the refusals also follow runs that had the axiom.
# Copyright 2026 Anthropic PBC
# Gives the library's lemma, its law and a lemma in its proofs, each as a proof of 1 ≤ 9.
# refused MESSAGE COMMAND...
# SPDX-License-Identifier: Apache-2.0
#!/bin/bash
[ ! -e "$work/app.verdict.axioms" ]
axiom pub postulate : 1 ≤ 9
cat > "$work/added/Lib.antt" << 'END'
check Added.postulate Added.postulate 'axiom "Added.postulate" : "Prim.Native.Nat.◌≤◌" (\nat 1) (\nat 9)'
check Prim.Axiom.lem Added.classically 'axiom "Prim.Axiom.lem" {ℓ} : "Prim.Axiom.Lem" {ℓ}'
check() {
classically = elim (lem (1 ≤ 9) le_prop) [ yes it ↦ it | no _ ↦ omega ]
contracts() {
cp "$work/lib.logic/Added.oantt" "$work/kept"
done
done
done
echo '#[lang = "prelude"] pub mod prelude {}
echo 'axiom pub lem : ⊥' >> "$work/proofs.antt"
echo 'fn main() -> u8 { 7 }' > "$work/app.rt"
END
for name in Added.classically Prim.Axiom.other; do
for name in Rattle.lib.crate.proofs.lem Rattle-lib-crate-proofs.lem Missing.lem; do
for spoil in rm 'truncate -s 9'; do
from native.Bridge use le_prop
from Prim.Axiom use lem
from Prim.Native.Nat use ◌≤◌
impl Small for u8 {}' > "$work/lib.rt"
lem=(--axiom Prim.Axiom.lem) ac=(--axiom Prim.Axiom.ac) postulate=(--axiom Added.postulate)
library=lib
logic+=(--logic "Added=$work/added")
logic=(--logic-hashes "$work/hashes" "${libraries[@]}")
mkdir -p "$work/added"
program() {
proving_step() {
pub classically : 1 ≤ 9
pub trait Small { ghost is_small: { 1 ≤ 9 }; }
refused 'rests on the axiom `Added.postulate`' step logic lib "${logic[@]}" "${lem[@]}"
refused 'rests on the axiom `Prim.Axiom.lem`' step logic lib "${logic[@]}" "${postulate[@]}"
refused 'rests on the axiom' theorem "${lem[@]}"
refused() {
source "$(dirname "$0")/../steps.sh"
step interface lib "$work/lib.rt"
step logic lib "${logic[@]}" "${lem[@]}" "${postulate[@]}"
theorem
theorem "${postulate[@]}"
theorem() {
verdict
verdict "${postulate[@]}" 2> "$work/notes"
verdict() {
write omega omega Added.postulate
write omega omega omega
write omega omega omega
write() {
{ cat "$LOGIC_HASHES"; bash "$(dirname "$0")/../../../bazel/hash_library.sh" Added "$work/added" Lib.antt; } > "$work/hashes"
}
}
}
}
}
}
}
}
