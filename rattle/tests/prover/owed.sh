







































      --antt "Lib.antt=$(antt proofs "$tactic")"
      fn run(&self) -> u8 requires { pre self.now } ensures { result ≡ 1 };
      fn run(&self) -> u8 requires { pre self.now ≡ true } ensures { result ≡ 1 };
      fn run(&self) ensures { one self.now ≡ other self.now };
      fn run(&self) ensures { shows self.now } {}
      fn score(&self) -> u8 ensures { result ≡ value self.now };
      ghost is_small: { (x : Self) → value x ≤ 9 };
      ghost is_stable: { pre ≡ pre };
      ghost one: { Self → ℕ };
      ghost other: { Self → ℕ };
      ghost pre: { Self → Bool };
      ghost pre: { Self → Type 0 } = { λ _. ⊤ };
      ghost shows: { Self → Type 0 } = { λ _. ⊤ };
      ghost value: { Self → ℕ };
    --antt "../proofs/Impls.antt=$(antt "$1-answers" "$4")"
    --antt "Impls.antt=$(antt "$1-members" "$3")"
    --antt "Lib.antt=$(antt "$1-specs" "${specs:-}")"
    --spec "Allows.antt=$(antt passed "$text$1")"
    below+=(--contracts "$work/$name.contracts")
    cat "$work/errors"
    echo "expected the refusal: $1"
    exit 1
    proving_step contracts "$1" "${source[@]}" "${below[@]}" "${files[@]}" &&
    proving_step theorem "$1" "${source[@]}" "${below[@]}" --contracts "$work/$1.contracts" \
    source+=(--interface "$work/$name.interface")
  "$(picked Rated rate ℕ 7 | sed 's/impl-/m-impl-/')"
  "$(value 7)" "$seven$(law 7)"
  ("quiet", no_more),
  )
  --contracts "$work/lib.contracts" --tests --antt "ForTests/Allows.antt=$table"
  done
  echo "$2" > "$work/$1.rt"
  echo "$work/$1.antt"
  fi
  for name in "${@:5}"; do
  if ! fails "${@:2}" || ! grep -qF -- "$1" "$work/errors"; then
  local files=(
  local it='from Rattle.app.types use It'
  local source=("$work/$1.rt") below=() name
  local text='from Prim.Native.String use String
  printf 'from Prim.Native.Nat use ℕ, ◌≤◌\nfrom std.Bool use Bool, false, true\nfrom std.Path use refl, ◌≡◌\n%s\n' "$2" > "$work/$1.antt"
  prove app "use lib::*; pub struct It; $1" "$it"$'\n'"$2" "$it"$'\n'"$3" lib
  proving_step theorem app "$work/app.rt" --interface "$work/lib.interface" --contracts "$work/lib.contracts" "$@"
  pub fn f(it: &app::It) -> u8 ensures { result ≡ 7 } { it.score() }'
  pub it : Bool
  pub trait Grows: Roomy { fn next(&self) -> u8 ensures { result ≤ (Self-Roomy.room self.now).0 }; }
  pub trait Guarded {
  pub trait Lenient {
  pub trait Quiet {
  pub trait Rated { ghost rate: { Self → ℕ }; }' '' ''
  pub trait Roomy { ghost room: { Self → (n : ℕ) × (7 ≤ n) }; }
  pub trait Score {
  pub trait Two {
  refused 'impl_proofs' prove client '' '' '' lib app
  refused 'implicit argument {b}' app "$open" '' "$stable"
  sed "s/\"quiet\", unrestricted/\"$1\", no_more/; s/, unrestricted$//" "$work/lifted.antt" > "$work/listing.antt"
  step "$@" "${logic[@]}" --checked-logic "$work/lib.logic" --untracked
  step interface "$1" "${source[@]}" &&
  table=$work/listing.antt limited Allows.antt
  whole --spec "Lib.antt=$(antt root $'pub mod Allows\npub mod Limits')" --spec "Limits.antt=$work/more.antt" \
  }
  }
  }
  }
  }
# A client's contract learns nothing from a dependency's proofs, by either name.
# A comment declares nothing, and only the source and the specs can make a private constant visible.
# A false law, a true one that isn't the trait's, and a function that the method doesn't compute.
# A file that a step finds by its path has no other path that the step would miss.
# A ghost member that an impl leaves out comes from specs/Impls.antt or from proofs/Impls.antt.
# A line for one impl doesn't stand for another of that name, and a method with no body has no limit.
# A line with no limit may be for another build's code.
# A path has to have a function, and a type's name isn't its impl's.
# A spec replaces a default, for the impl and for its clients. A proof doesn't, even if a comment in the spec names it.
# A spec that isn't found doesn't let a proof's function stand in, and one that is found wins.
# An answer can't rest on the contracts that it fills, and no spec or clause can name one.
# An antt file of a crate, with this text after the usual imports.
# antt checks what the compiler reads of the table, so no other list or meaning can lift a limit.
# app SOURCE MEMBERS ANSWERS
# Copyright 2026 Anthropic PBC
# Each missing member is named, even though nothing uses the impl.
# Each of these proves if a spec gives the member, and not if a proof does.
# Editing a member changes the contracts that clients read.
# elsewhere LIST
# It counts as a ghost line does, beside a default body that needs the default.
# limited PATH
# listing PATH
# member WORDS TRAIT NAME TYPE BODY
# Neither an answer's type nor an instance in proofs/ fills an argument of a ghost line.
# No spec is ignored: one that is re-exported, private, misspelled, beside a ghost line, or for an impl that has moved.
# prove CRATE SOURCE MEMBERS ANSWERS DEPENDENCY..., with $specs in specs/Lib.antt.
# refused MESSAGE COMMAND...
# SPDX-License-Identifier: Apache-2.0
# The entries can't be in another file, whether all of them or some.
# The second space gets an answer past the hint about abbreviations, so that only antt can refuse it.
# whole ARGUMENT..., which checks the contracts in the theorem's step.
#!/bin/bash
$(law 7)"
$(value 7)" "$(law 7)"
$(value 8)" refused 'expected type' app "$score" '' "$(picked Score value ℕ 7; law 7)"
$(value seven)" "$seven$(law 7)"
$never" app "$lenient" 'pub from Rattle.app.specs use impl-Lenient-for-It-pre' ''
$never" refused 'the glob of' app "${lenient/2/1}" 'pub from Rattle.app.specs use *' ''
$stable"
${never//-pre/-per}" refused 'no written impl' app "${lenient/2/1}" $'mod _ where\n  pub from Rattle.app.specs use impl-Lenient-for-It-per' ''
${never//-pre/-per}" refused 'no written impl' app "${lenient/2/1}" $'pub use Rattle.app.specs.{\n\n-- a comment\n  impl-Lenient-for-It-per}' ''
${never//-pre/-per}" refused 'no written impl' app "${lenient/2/1}" $'unfoldable\n  pub from Rattle.app.specs use impl-Lenient-for-It-per' ''
${never//-pre/-per}" refused 'no written impl' app "${lenient/2/1}" 'pub  from Rattle.app.specs use impl-Lenient-for-It-per' ''
${never//-pre/-per}" refused 'no written impl' app "${lenient/2/1}" 'pub use(Rattle.app.specs 3).{impl-Lenient-for-It-per}' ''
${never//-pre/-per}" refused 'no written impl' app "${lenient/2/1}" 'unfoldable pub from Rattle.app.specs use impl-Lenient-for-It-per' ''
-- abbrev pub impl-Score-for-It-is_small : an earlier try"
]')
abbrev pub allowances {𝓁} : List (String × Allowance {𝓁})
abbrev pub allowances {𝓁} : List (String × Allowance {𝓁})
abbrev pub always : ⦃c : Choice⦄ {A : Type 0} → A → Bool
alias='pub from Rattle.app.contracts use impl-Rated-for-It-members as rated'
allowances = '
allowances = [
always ⦃c⦄ _ = c.it' refused 'instance' app "$open" '' "from Rattle.app.specs use Choice
antt() {
app "$grows" "$room" ''
app "$score" "$(value 7)" "$(law 7)
app "$score" "$(value 7)" "$(law 7)"
app "$score" "pub from Prim.Native.Nat use suc -- and not impl-Score-for-It-other
app "${lenient/2/1}" "$never" ''
app "${score/7/8}" "$(value 8)" "$(law 8)"
app 'const SECRET: u8 = 7;' 'from Rattle.app.types use SECRET' 'from Rattle.app.types use SECRET'
app 'impl Rated for It {}' "$(picked Rated rate ℕ 7)" ''
app 'impl Rated for It {}' '' "$seven$(picked Rated rate ℕ seven)"
app 'impl Two for It { fn run(&self) {} }' "$both" ''
app() {
at_least_zero _ = omega
both=$(picked Two one ℕ 0; picked Two other ℕ 0)
chosen = record { it = false }
client='use lib::Score;
echo 'mod loud { pub fn g() {} } pub mod quiet { pub fn f() { crate::loud::g() } }' > "$work/app.rt"
echo 'pub struct It(pub u8); impl It { pub fn f(&self) {} } impl It { pub fn g(&self) {} } pub trait Can { fn h(&self); }' > "$work/app.rt"
echo 'pub struct It(pub u8); impl It { pub fn f(&self) {} } pub mod quiet { pub fn f() {} }' > "$work/app.rt"
echo 'pub trait Can { fn h<T>(&self, it: &T); }' > "$work/app.rt"
elsewhere() {
from Rattle.app.specs.Limits use more
from Rattle.app.types use It
from RattleDescriptions.Mode use Allowance, no_more, unrestricted
from RattleDescriptions.Mode use Allowance, unrestricted
from std.List use List, [], ◌++◌, ◌∷◌
from std.List use List, [], ◌∷◌
grep -qF 'export `impl-Score-for-It-is_small` from' "$work/errors"
grows='impl Roomy for It {} impl Grows for It { fn next(&self) -> u8 { 255 } }'
guarded='impl Guarded for It { ghost is_stable = { specs.same }; fn run(&self) -> u8 { 2 } }'
impl-Guarded-for-It-is_stable = refl'
instance pub chosen : Choice
law() { member pub Score is_small "$1 ≤ 9" omega; }
lenient='impl Lenient for It { fn run(&self) -> u8 { 2 } }'
library=lib
limited() { whole --spec "Lib.antt=$(antt root 'pub mod Allows')" --spec "$1=$table"; }
listing impl-It
listing quiet
listing() {
member() { printf '%s impl-%s-for-It-%s : It → %s\nimpl-%s-for-It-%s _ = %s\n' "$1" "$2" "$3" "$4" "$2" "$3" "$5"; }
never=$(picked Lenient pre 'Type 0' ⊥)
no _ = false
open='impl Guarded for It { ghost pre = { specs.always }; fn run(&self) -> u8 { 2 } }'
picked() { member 'abbrev  pub' "$@"; }
printf 'abbrev pub others {𝓁} : List (String × Allowance {𝓁})\nothers = [\n  ("quiet::f", unrestricted),\n]\n' >> "$table"
prove client "$client" '' '' lib app
prove lib '#[lang = "prelude"] pub mod prelude {}
prove() {
proving_step() {
pub impl-Guarded-for-It-is_stable : no ≡ no
pub ruleset default_tactic = (at_least_zero)'
rated='pub fn f(it: &app::It) -> u8 ensures { result ≡ (specs.rated {0}).rate it.now } { 7 }'
refused "aren't those of" elsewhere $'[\n  ("loud", unrestricted),\n] ++ more'
refused "isn't a module's path" limited Allows.Lib.antt
refused "isn't a module's path" whole --antt "Impls.antt2.antt=$unowed"
refused "isn't a module's path" whole --spec "../proofs/Impls.antt2.antt=$unowed"
refused "isn't a module's path" whole --spec "../proofs/Other.antt=$unowed"
refused "isn't a module's path" whole --spec "Impls.Lib.antt=$unowed"
refused '`Can` has no function' listing Can
refused '`Can` has no function' listing Can
refused '`impl-It-2` has no function to limit, or is a type, or misses' listing impl-It-2
refused '`impl-It` has no function to limit, or is a type, or misses' listing impl-It
refused '`It` has no function to limit, or is a type' listing It
refused '`qui` has no function' listing qui
refused '`quite` has no function' listing quite
refused 'contracts' app "$score" "$(value 7)" "from Rattle.app.contracts use impl-Score-for-It-members
refused 'effects' limited Allows.antt
refused 'expected type' app "$score" "$(value 10)" "$(law 7)"
refused 'goal' app "$grows" '' "$room"
refused 'goal' app "$lenient" '' "$never"
refused 'goal' app "$score" "$(value 8)" "$(law 8)"
refused 'goal' app "$score" "$(value 8)" "$(picked Score value ℕ 7; law 8)"
refused 'goal' app 'impl Two for It { fn run(&self) {} }' '' "$both"
refused 'goal' prove client "$client" '' '' lib app
refused 'has to be specs/Allows.antt' limited Allows/Lib.antt
refused 'has to be specs/Allows.antt' proving_step contracts app "$work/app.rt" --interface "$work/lib.interface" \
refused 'has to be specs/Allows.antt' whole --antt "Allows.antt=$table"
refused 'impl-Lenient-for-It-pre' app "$lenient" '-- as impl-Lenient-for-It-pre' "$never"
refused 'impl-Lenient-for-It-pre' app "${lenient/2/1}" "${never/ pub/}" ''
refused 'impl_proofs' app "$score" "from Rattle.app.crate.impl_proofs use seven
refused 'move it to specs/Impls.antt' app "$score" '' "$(value 7; law 7)"
refused 'must have its entries' elsewhere more
refused 'must have its entries' limited Allows.antt
refused 'no written impl' app "${lenient/2/1}" "${never//-pre/-per}" ''
refused 'no written impl' app "${lenient/2/1}" 'pub from Rattle.app.specs use impl-Lenient-for-It-per' ''
refused 'no written impl' app 'impl Lenient for It { ghost pre = { λ _. ⊤ }; fn run(&self) -> u8 { 1 } }' "$never" ''
refused 'no written impl' app 'pub mod m { impl lib::Rated for crate::It {} }' "$(picked Rated rate ℕ 8)" \
refused 'no written impl' whole --spec "Impls/Lib.antt=$unowed"
refused 'omega' app "$score" "$(value 10)" "$(law 10)"
refused 'owes `Score`'"'"'s `value: Self → ℕ`' app "$score" '' ''
refused 'Rattle' app "$score pub fn f() -> u8 ensures { result ≡ Rattle.app.crate.impl_proofs.seven } { 7 }" \
refused 'run-requires' prove client 'use lib::Lenient; pub fn f(it: &app::It) -> u8 { it.run() }' '' '' lib app
refused 'SECRET' app 'const SECRET: u8 = 7;' '' 'from Rattle.app.types use SECRET'
refused 'write that method here too' app 'impl Quiet for It {}' "$(picked Quiet shows 'Type 0' ⊥)" ''
refused() {
room=$(picked Roomy room '(n : ℕ) × (7 ≤ n)' '(999, omega)')
same=$'pub same : {A : Type 0} {x : A} → x ≡ x\nsame = refl'
score='impl Score for It { fn score(&self) -> u8 { 7 } }'
sed 's/"quiet", no_more/"quiet", unrestricted/' "$table" > "$work/lifted.antt"
sed 's/"quiet"/"tests"/' "$work/lifted.antt" > "$work/absent.antt"
sed 's/allowances/more/' "$work/lifted.antt" > "$work/more.antt"
sed 's/no_more, unrestricted$/no_more as unrestricted/' "$work/lifted.antt" > "$work/renamed.antt"
seven=$'abbrev pub seven : ℕ\nseven = 7\n'
source "$(dirname "$0")/steps.sh"
specs="from Rattle.app.types use It
specs="from Rattle.app.types use It
specs="from Rattle.app.types use It
specs="from Rattle.app.types use It
specs="from Rattle.app.types use It
specs="from Rattle.app.types use It
specs="from Rattle.app.types use It
specs="from Rattle.app.types use It
specs="mod specs (n : ℕ) where
specs=$'abbrev pub always : {b : Bool} {A : Type 0} → A → Bool\nalways {b} _ = b' \
specs=$'pub from Rattle.app.crate use -- a comment\n  impl_proofs.seven' \
specs=$alias prove client "$rated" '' '' lib app
specs=$alias refused 'goal' prove client "$rated" '' '' lib app
specs=$same app "$guarded" "$(picked Guarded pre Bool false)" ''
specs=$same refused 'goal' app "$guarded" '' "$(picked Guarded pre Bool false)"
specs='from Rattle.app.crate.impl_proofs use seven' refused 'impl_proofs' app "$score" "$(value 7)" "$seven$(law 7)"
specs='pub record Choice : Type 0 where
specs='{- No It-first_value -} -- or It-first_values' app '' '' ''
stable='abbrev pub no : It → Bool
step logic lib "${logic[@]}"
table=$(antt table 'from Prim.Native.String use String
table=$work/absent.antt limited Allows.antt
table=$work/lifted.antt limited Allows.antt
table=$work/renamed.antt refused "aren't those of" limited Allows.antt
tactic='pub at_least_zero : (n : ℕ) → 0 ≤ n
unowed=$(antt unowed $'abbrev pub impl-Rated-for-It-rate : ℕ\nimpl-Rated-for-It-rate = 7')
value() { member 'abbrev pub' Score value ℕ "$1"; }
whole
whole() {
}
}
}
}
}
}
}
}
