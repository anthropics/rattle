










    cat "$work/errors"
    echo "expected the refusal: $1"
    exit 1
    proving_step theorem --contracts "$work/lib.contracts" --antt "Lib.antt=$work/proofs.antt"
    | inl narrow ↦ omega only (known.requires, rw narrow at known.target-width)
    | inr wide ↦ omega only (known.requires, rw wide at known.target-width)
  "$RATTLE" "$1" --crate-name lib --library-crates lib --threads 8 --output "$work/lib.$1" "${@:2}"
  ]
  cat > "$work/lib.rt" << END
  fi
  if "${@:2}" 2> "$work/errors" || ! grep -qF -- "$1" "$work/errors"; then
  logic+=(--logic "$1=$2")
  overflow_add-result = λ known. elim Stated.usize_bits_cases [
  overflow_add-result = λ known. omega only (known.requires, known.target-width)
  printf '%s\n' "$2" "$imports" "$3" > "$work/proofs.antt"
  proving_step contracts &&
  refused 'a member for the width' prove '2 ^ usize_bits' "$header" "$answer"
  shift 2
  step "$@" "$work/lib.rt" "${logic[@]}" --checked-logic "$work/lib.logic" --untracked
# A crate is proved for both widths, and no proof can pick one.
# An answer for one target.
# Copyright 2026 Anthropic PBC
# prove BOUND HEADER ANSWER, for a sum that is below the bound.
# refused MESSAGE COMMAND...
# SPDX-License-Identifier: Apache-2.0
# The second bound is enough only at 64 bits.
#!/bin/bash
#[lang = "prelude"] pub mod prelude {}
#[total] pub fn add(a: usize, b: usize) -> usize requires { a + b < $1 } { a + b }
$answer"
${more:-}
add = record {
add = record {
answer='pub add {𝓁} : needs.add-needs {𝓁}
by_cases='pub add {𝓁} : needs.add-needs {𝓁}
done
END
from RattleLanguage.Target use x86_64
from std.Logic use inl, inr'
header='from RattleGenerated.Prelude use ThisTarget
imports='use Rattle.lib.crate.needs as needs
instance abbrev pub wide : ThisTarget
logic=(--logic-hashes "$LOGIC_HASHES")
mkdir -p "$work"
mod proofs ⦃this_target : ThisTarget⦄ where'
more='pub trait Wide { ghost is_wide: { usize_bits ≡ 64 }; }' \
prove '2 ^ 32' "$header" "$by_cases"
prove '2 ^ usize_bits' "$header" "$answer"
prove() {
proving_step() {
refused 'inl narrow' prove '2 ^ 64' "$header" "$by_cases"
refused 'start the file with these lines' prove '2 ^ usize_bits' '' "$answer"
refused 'this_target' prove '2 ^ usize_bits' '' "from RattleGenerated.Prelude use ThisTarget
refused() {
set -euo pipefail
shift
step logic "${logic[@]}"
step() {
use RattleStatements.ThisTarget as Stated
while (($#)); do
wide = record { target = x86_64 }
work=$1
}
}
}
}
}'
}'
