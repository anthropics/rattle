#!/bin/bash
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

# A crate is proved for both widths, and no proof can pick one.
set -euo pipefail

work=$1
shift
logic=(--logic-hashes "$LOGIC_HASHES")
while (($#)); do
  logic+=(--logic "$1=$2")
  shift 2
done
mkdir -p "$work"

step() {
  "$RATTLE" "$1" --crate-name lib --library-crates lib --threads 8 --output "$work/lib.$1" "${@:2}"
}

proving_step() {
  step "$@" "$work/lib.rt" "${logic[@]}" --checked-logic "$work/lib.logic" --untracked
}

header='from RattleGenerated.Prelude use ThisTarget
mod proofs ⦃this_target : ThisTarget⦄ where'
imports='use Rattle.lib.crate.needs as needs
from RattleLanguage.Target use x86_64
use RattleStatements.ThisTarget as Stated
from std.Logic use inl, inr'
answer='pub add {𝓁} : needs.add-needs {𝓁}
add = record {
  overflow_add-result = λ known. omega only (known.requires, known.target-width)
}'

# prove BOUND HEADER ANSWER, for a sum that is below the bound.
prove() {
  cat > "$work/lib.rt" << END
#[lang = "prelude"] pub mod prelude {}
#[total] pub fn add(a: usize, b: usize) -> usize requires { a + b < $1 } { a + b }
