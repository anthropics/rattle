












    --contracts "$work/lib.contracts")
    bytes[1] = 1;
    cat "$work/errors"
    echo "expected the refusal: $1"
    exit 1
    ghost Value = { ℕ }; ghost decode = { λ _ _. 0 }; ghost definition = { specs.owns_nothing };
    let mut bytes = [0; $1];
    proving_step theorem app "${below[@]}" --contracts "$work/app.contracts" "$@"
    Table { token: Token(UnsafeCell(0)), part: Impossible { value: 200 }, bytes }
  cat > "$work/lib.rt" << END
  fi
  if ! fails "${@:2}" || ! grep -qF -- "$1" "$work/errors"; then
  local below=(--interface "$work/lib.interface" --codegen-interface "$work/lib.codegen-interface"
  proving_step contracts app "${below[@]}" &&
  proving_step contracts lib --antt "Lib.antt=$work/specs.antt"
  proving_step theorem lib --contracts "$work/lib.contracts" "${described[@]}"
  step "$@" "$work/$2.rt" "${logic[@]}" --checked-logic "$work/lib.logic" --untracked
  step codegen-interface lib "$work/lib.rt"
  step interface lib "$work/lib.rt"
# A crate's theorem may assume of another crate's static only what that crate proves.
# A trait's constant may point to one that changes, so other crates get nothing of it.
# Copyright 2026 Anthropic PBC
# It says that the static is a valid `Table`, though none is.
# Its own crate has to describe it at its written type.
# Its own crate leaves out a static of this size, so nothing shows its invariant.
# Nor may its own crate describe one that others can borrow.
# refused MESSAGE COMMAND...
# SPDX-License-Identifier: Apache-2.0
# state_lib LENGTH VISIBILITY [MORE_SOURCE]
# Takes the theorem step's options.
#!/bin/bash
#[lang = "copy"] pub trait Copy {}
#[lang = "owns"] pub unsafe trait Owns {}
#[lang = "prelude"] pub mod prelude {}
#[lang = "unsafe_cell"] pub struct UnsafeCell<T>(T);
$2 static TABLE: Table = {
${3-}
abbrev pub owns_nothing : Definition
abbrev pub TABLE : StaticItem
cat > "$work/Invariants.antt" << END
cat > "$work/specs.antt" << END
described=(--antt "Lib.antt=$work/Lib.antt" --antt "Invariants.antt=$work/Invariants.antt")
echo "pub fn part() -> &'static lib::Impossible { &lib::TABLE.part }" > "$work/app.rt"
echo 'mod proofs {𝓁} where' > "$work/Lib.antt"
echo 'pub fn part(table: &lib::Table) -> &lib::Impossible { &table.part }' > "$work/app.rt"
END
END
END
from Rattle.lib.mir use TABLE as its_mir
from RattleDescriptions.Crate {𝓁} use StaticItem
from RattleGenerated.Prelude use ThisTarget
from RattleOwnership.Formula {𝓁} use Definition, ftrue
from RattleOwnership.Model use nil
from std.Option use none
from std.Option use none
impl HasTable for u8 { const IT: &'static Table = &TABLE; }"
library=lib
mod invariants {𝓁} ⦃this_target : ThisTarget⦄ where
mod specs {𝓁} where
owns_nothing = record { owned = λ _ _. ftrue; lent = λ _ _ _. ftrue; pinned = none }
prove_app "${described[@]}"
prove_app() {
proving_step theorem lib --contracts "$work/lib.contracts"
proving_step() {
pub struct Impossible { pub value: u8, pub ghost never: { ⊥ } }
pub struct Table { pub token: Token, pub part: Impossible, pub bytes: [u8; $1] }
pub struct Token(UnsafeCell<u8>);
refused "can't describe it" proving_step theorem lib --contracts "$work/lib.contracts" "${described[@]}"
refused 'at the type that is written here' \
refused 'has no `TABLE`' prove_app "${described[@]}"
refused 'so long a string, constant or static' prove_app "${described[@]}"
refused() {
sed -i 's/types.Table-name/types.Token-name/; s/lib.mir/lib.crate.src/' "$work/Invariants.antt"
source "$(dirname "$0")/../steps.sh"
state_lib 2 ''
state_lib 2 '' "pub trait HasTable { const IT: &'static Table; }
state_lib 2 pub
state_lib 65537 pub
state_lib() {
step logic lib "${logic[@]}"
TABLE = record { mir = its_mir; type = λ _. types.Table-name; model = nil; value = none }
unsafe impl<level l> Owns for Token logic l {
use Rattle.lib.types {𝓁} as types
}
}
}
}
}
};
