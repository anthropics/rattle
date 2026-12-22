






    cat "$work/errors"
    echo "$2" > "$work/${1//\//-}.antt"
    echo "expected an error in $1 with: $2"
    exit 1
    files+=(--antt "$1.antt=$work/${1//\//-}.antt")
    shift 2
  "$RATTLE" "$1" --crate-name app --library-crates app --threads 8 --output "$work/$1" "${logic[@]}" --untracked "${@:2}"
  A $'pub mod Inner\n'"$use.proofs.B" A/Inner '' B "$use.proofs.A.Inner"
  done
  fi
  if ! fails prove "${@:3}" || ! grep -qF "/$1.antt" "$work/errors" || ! grep -qF "$2" "$work/errors"; then
  local files=()
  prove Invariants "$use.proofs.$name" Lib "pub mod $name" "$name" ''
  step theorem --contracts "$work/contracts" "${files[@]}" "$work/lib.rt"
  while (($#)); do
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
# Takes each module of proofs/ and its text.
# Takes the file at fault, the words that the error has, and then those.
# The invariants may import a module of proofs/, unless it leads to a goal or back to them.
#!/bin/bash
both=$'pub mod A\npub mod B'
done
echo 'pub struct Unused;' > "$work/lib.rt"
for name in "Mid'dle" "End'"; do
prove Invariants "$use.proofs.A.Inner" Lib "$both" A $'pub mod Inner\n'"$use.needs" A/Inner "$use.proofs.B" B "$use.given"
prove Invariants "$use.proofs.A.Inner"$'\n'"$use.proofs.B" Lib "$both" A 'pub mod Inner' A/Inner '' B "$use.proofs.A"
prove() {
refused A 'cites no goal' Invariants "$use.proofs.A" Lib 'pub mod A' A "$use.invariants"
refused A-Inner 'cites no goal' Invariants "$use.proofs.A" Lib 'pub mod A' A 'pub mod Inner' A/Inner "$use.needs"
refused B 'cites no goal' Invariants "$use.proofs.A" Lib "$both" A "$use.proofs.B" B "$use.goals"
refused Invariants 'cites no goal' Invariants "$use.needs"
refused Invariants 'import each other' Invariants "$use.proofs.A" Lib "$both" \
refused Invariants 'is in none of them' Invariants "$use.proofs" Lib ''
refused() {
source "$(dirname "$0")/steps.sh"
step contracts "$work/lib.rt"
step() {
use='use Rattle.app.crate'
}
}
}
