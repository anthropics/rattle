







      by_decoding ⦃B = builtins⦄ λ _ _. omega
      let assumed = assumed_by runtime markers callees goals.$1-facts-uses hold contracts.$2 refl in
    cat "$work/errors"
    echo "expected the refusal: $1"
    exit 1
    proving_step theorem --contracts "$work/lib.contracts" --antt "Lib.antt=$work/proofs.antt"
  "$RATTLE" "$1" --crate-name lib --library-crates lib --threads 8 --output "$work/lib.$1" "${@:2}"
  $1-facts-by_hand runtime markers callees hold builtins _ _ _ _ _ =
  cat << END
  cat > "$work/lib.rt" << END
  cat > "$work/proofs.antt" << END
  fi
  if ! fails "${@:2}" || ! grep -qF -- "$1" "$work/errors"; then
  proving_step contracts &&
  proving_step contracts && proving_step theorem --contracts "$work/lib.contracts"
  pub $1-facts-by_hand : goals.$1-facts {𝓁}
  step "$@" "$work/lib.rt" "${logic[@]}" --checked-logic "$work/lib.logic" --untracked
# A model gives no values to a type that recurs through a reference. That error rewords another.
# A type's `facts` are a goal of its own crate, and no two types' laws rest on each other.
# answer TYPE USE, which looks that use up among what the law may assume.
# Copyright 2026 Anthropic PBC
# prove FACT ANSWERS, for two types that hold each other and that nothing uses.
# refused MESSAGE COMMAND...
# SPDX-License-Identifier: Apache-2.0
#!/bin/bash
#[lang = "model"] pub trait Model {}
#[lang = "model"] pub trait Model {}
#[lang = "prelude"] pub mod prelude {}
#[lang = "prelude"] pub mod prelude {}
$2
answer() {
apart=$(answer One Other-ownership; answer Other One-ownership)
cat > "$work/lib.rt" << END
END
END
END
END
from RattleAssertions.Assertion use Resources
from RattleGenerated.Prelude use ThisTarget
from RattleOwnership.Setting use Setting
from RattleTyping.Rules.StatedFacts use assumed_by, by_decoding
from std.Path use refl
impl Model for Chain { ghost Value = { ⊤ }; ghost Chain = { λ _. tt }; ghost any = { tt }; }
impl Model for One { ghost Value = { ℕ }; ghost One = { λ _. 0 }; ghost facts = { λ n. $1 }; }
impl Model for Other { ghost Value = { ℕ }; ghost Other = { λ _. 0 }; ghost facts = { λ n. $1 }; }
mod _ {𝓁} ⦃R : Resources {𝓁}⦄ ⦃S : Setting {𝓁}⦄ where
mod proofs ⦃this_target : ThisTarget⦄ where
prove 'n < 1' "$apart"
prove() {
prove_as_written() {
proving_step() {
pub struct Chain(Link<Chain>);
pub struct Link<T: 'static>(&'static T);
pub struct One { pub other: *const Other }
pub struct Other { pub one: *const One }
refused 'add `Other-facts-by_hand' prove 'n < 1' "$(answer One Other-ownership)"
refused 'none' prove 'n < 1' "$(answer One One-facts-use; answer Other One-ownership)"
refused 'none' prove 'n < 1' "$(answer One Other-facts-use; answer Other One-facts-use)"
refused 'omega' prove '0 < n' "$apart"
refused 'recur through `Link`' prove_as_written
refused() {
source "$(dirname "$0")/steps.sh"
step logic "${logic[@]}"
step() {
use Rattle.lib.contracts as contracts
use Rattle.lib.crate.goals as goals
}
}
}
}
}
}
