#!/bin/bash
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

# A ghost member that an impl leaves out comes from specs/Impls.antt or from proofs/Impls.antt.
source "$(dirname "$0")/steps.sh"
library=lib

proving_step() {
  step "$@" "${logic[@]}" --checked-logic "$work/lib.logic" --untracked
}

# An antt file of a crate, with this text after the usual imports.
antt() {
  printf 'from Prim.Native.Nat use ℕ, ◌≤◌\nfrom std.Bool use Bool, false, true\nfrom std.Path use refl, ◌≡◌\n%s\n' "$2" > "$work/$1.antt"
  echo "$work/$1.antt"
}

tactic='pub at_least_zero : (n : ℕ) → 0 ≤ n
at_least_zero _ = omega
pub ruleset default_tactic = (at_least_zero)'

# prove CRATE SOURCE MEMBERS ANSWERS DEPENDENCY..., with $specs in specs/Lib.antt.
prove() {
  local source=("$work/$1.rt") below=() name
  for name in "${@:5}"; do
    source+=(--interface "$work/$name.interface")
    below+=(--contracts "$work/$name.contracts")
  done

  echo "$2" > "$work/$1.rt"
  local files=(
    --antt "Lib.antt=$(antt "$1-specs" "${specs:-}")"
    --antt "Impls.antt=$(antt "$1-members" "$3")"
    --antt "../proofs/Impls.antt=$(antt "$1-answers" "$4")"
  )
  step interface "$1" "${source[@]}" &&
    proving_step contracts "$1" "${source[@]}" "${below[@]}" "${files[@]}" &&
    proving_step theorem "$1" "${source[@]}" "${below[@]}" --contracts "$work/$1.contracts" \
      --antt "Lib.antt=$(antt proofs "$tactic")"
}

# refused MESSAGE COMMAND...
refused() {
  if ! fails "${@:2}" || ! grep -qF -- "$1" "$work/errors"; then
    echo "expected the refusal: $1"
    cat "$work/errors"
    exit 1
  fi
}

# app SOURCE MEMBERS ANSWERS
app() {
  local it='from Rattle.app.types use It'
  prove app "use lib::*; pub struct It; $1" "$it"$'\n'"$2" "$it"$'\n'"$3" lib
}

step logic lib "${logic[@]}"
prove lib '#[lang = "prelude"] pub mod prelude {}
  pub trait Score {
      ghost value: { Self → ℕ };
      ghost is_small: { (x : Self) → value x ≤ 9 };
      fn score(&self) -> u8 ensures { result ≡ value self.now };
  }
  pub trait Guarded {
      ghost pre: { Self → Bool };
      ghost is_stable: { pre ≡ pre };
      fn run(&self) -> u8 requires { pre self.now ≡ true } ensures { result ≡ 1 };
  }
  pub trait Lenient {
      ghost pre: { Self → Type 0 } = { λ _. ⊤ };
      fn run(&self) -> u8 requires { pre self.now } ensures { result ≡ 1 };
  }
  pub trait Quiet {
      ghost shows: { Self → Type 0 } = { λ _. ⊤ };
      fn run(&self) ensures { shows self.now } {}
  }
  pub trait Roomy { ghost room: { Self → (n : ℕ) × (7 ≤ n) }; }
  pub trait Grows: Roomy { fn next(&self) -> u8 ensures { result ≤ (Self-Roomy.room self.now).0 }; }
  pub trait Two {
      ghost one: { Self → ℕ };
      ghost other: { Self → ℕ };
      fn run(&self) ensures { one self.now ≡ other self.now };
  }
  pub trait Rated { ghost rate: { Self → ℕ }; }' '' ''

# member WORDS TRAIT NAME TYPE BODY
member() { printf '%s impl-%s-for-It-%s : It → %s\nimpl-%s-for-It-%s _ = %s\n' "$1" "$2" "$3" "$4" "$2" "$3" "$5"; }

# The second space gets an answer past the hint about abbreviations, so that only antt can refuse it.
picked() { member 'abbrev  pub' "$@"; }

score='impl Score for It { fn score(&self) -> u8 { 7 } }'
value() { member 'abbrev pub' Score value ℕ "$1"; }
law() { member pub Score is_small "$1 ≤ 9" omega; }

# Each missing member is named, even though nothing uses the impl.
refused 'owes `Score`'"'"'s `value: Self → ℕ`' app "$score" '' ''
grep -qF 'export `impl-Score-for-It-is_small` from' "$work/errors"
refused 'move it to specs/Impls.antt' app "$score" '' "$(value 7; law 7)"

# A comment declares nothing, and only the source and the specs can make a private constant visible.
app "$score" "$(value 7)" "$(law 7)
-- abbrev pub impl-Score-for-It-is_small : an earlier try"
app "$score" "pub from Prim.Native.Nat use suc -- and not impl-Score-for-It-other
$(value 7)" "$(law 7)"
specs='{- No It-first_value -} -- or It-first_values' app '' '' ''
refused 'SECRET' app 'const SECRET: u8 = 7;' '' 'from Rattle.app.types use SECRET'
app 'const SECRET: u8 = 7;' 'from Rattle.app.types use SECRET' 'from Rattle.app.types use SECRET'

# A false law, a true one that isn't the trait's, and a function that the method doesn't compute.
refused 'omega' app "$score" "$(value 10)" "$(law 10)"
refused 'expected type' app "$score" "$(value 10)" "$(law 7)"
refused 'goal' app "$score" "$(value 8)" "$(law 8)"

# An answer can't rest on the contracts that it fills, and no spec or clause can name one.
refused 'contracts' app "$score" "$(value 7)" "from Rattle.app.contracts use impl-Score-for-It-members
$(law 7)"
seven=$'abbrev pub seven : ℕ\nseven = 7\n'
specs='from Rattle.app.crate.impl_proofs use seven' refused 'impl_proofs' app "$score" "$(value 7)" "$seven$(law 7)"
refused 'impl_proofs' app "$score" "from Rattle.app.crate.impl_proofs use seven
$(value seven)" "$seven$(law 7)"
refused 'Rattle' app "$score pub fn f() -> u8 ensures { result ≡ Rattle.app.crate.impl_proofs.seven } { 7 }" \
  "$(value 7)" "$seven$(law 7)"

# Each of these proves if a spec gives the member, and not if a proof does.
guarded='impl Guarded for It { ghost is_stable = { specs.same }; fn run(&self) -> u8 { 2 } }'
same=$'pub same : {A : Type 0} {x : A} → x ≡ x\nsame = refl'
specs=$same app "$guarded" "$(picked Guarded pre Bool false)" ''
specs=$same refused 'goal' app "$guarded" '' "$(picked Guarded pre Bool false)"

grows='impl Roomy for It {} impl Grows for It { fn next(&self) -> u8 { 255 } }'
room=$(picked Roomy room '(n : ℕ) × (7 ≤ n)' '(999, omega)')
app "$grows" "$room" ''
refused 'goal' app "$grows" '' "$room"

both=$(picked Two one ℕ 0; picked Two other ℕ 0)
app 'impl Two for It { fn run(&self) {} }' "$both" ''
refused 'goal' app 'impl Two for It { fn run(&self) {} }' '' "$both"

# A spec that isn't found doesn't let a proof's function stand in, and one that is found wins.
specs="from Rattle.app.types use It
$(value 8)" refused 'expected type' app "$score" '' "$(picked Score value ℕ 7; law 7)"
refused 'goal' app "$score" "$(value 8)" "$(picked Score value ℕ 7; law 8)"

# Neither an answer's type nor an instance in proofs/ fills an argument of a ghost line.
open='impl Guarded for It { ghost pre = { specs.always }; fn run(&self) -> u8 { 2 } }'
stable='abbrev pub no : It → Bool
no _ = false
pub impl-Guarded-for-It-is_stable : no ≡ no
