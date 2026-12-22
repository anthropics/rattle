












    #[total] fn again(&self) -> u8 { self.give() }
    fn give(&self) -> u8;
    fn touch(&self) ensures { gives self.now } {}
    ghost gives: { Self → Type l } = { λ _. Unit {l} };
    let Own = own;
    let own = Own;
    let status = through(&&true) & through(&own) & known(&own);
    own.touch();
    status
  proving_step theorem lib $sliced --contracts "$work/lib.contracts" "${proofs[@]}" "$work/lib.rt"
  proving_step verdict app "$work"/{lib,app}.theorem
  step "$@" "${logic[@]}" --checked-logic "$work/lib.logic" --untracked
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
# Verdicts for impls that inherit a default body, from their own crate or another, sliced or whole.
#!/bin/bash
#[lang = "prelude"] pub mod prelude {}
#[total] fn known(it: &Own) -> u8 { true.again(); it.again() }
app=(--interface "$work/lib.interface" --codegen-interface "$work/lib.codegen-interface" "$work/app.rt")
cat > "$work/app.rt" << 'END'
cat > "$work/lib.rt" << 'END'
done
echo 'pub from native.List use lengths as default_tactic' > "$work/Lib.antt"
END
END
fn main() -> u8 {
fn through<T: Give>(it: &T) -> u8 { it.again() }
for sliced in "" --sliced; do
impl Give for bool { #[total] fn give(&self) -> u8 { 1 } }
impl Give for Own { #[total] fn give(&self) -> u8 { 7 } }
impl Large for Own {}
impl<T: Give> Give for &T { fn give(&self) -> u8 { T::again(*self) } }
library=lib
proofs=(--antt "Lib.antt=$work/Lib.antt")
proving_step contracts lib "$work/lib.rt"
proving_step theorem app --contracts "$work/lib.contracts" "${proofs[@]}" "${app[@]}"
proving_step() {
pub struct Own;
pub trait Give {
pub trait Large<level l> logic l {
source "$(dirname "$0")/steps.sh"
step codegen-interface lib "$work/lib.rt"
step interface lib "$work/lib.rt"
step logic lib "${logic[@]}"
use lib::{Give, Large};
}
}
}
}
