#!/bin/bash
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

# Verdicts for impls that inherit a default body, from their own crate or another, sliced or whole.
source "$(dirname "$0")/steps.sh"
library=lib

proving_step() {
  step "$@" "${logic[@]}" --checked-logic "$work/lib.logic" --untracked
}

cat > "$work/lib.rt" << 'END'
#[lang = "prelude"] pub mod prelude {}

pub trait Give {
    fn give(&self) -> u8;
    #[total] fn again(&self) -> u8 { self.give() }
}

impl Give for bool { #[total] fn give(&self) -> u8 { 1 } }
impl<T: Give> Give for &T { fn give(&self) -> u8 { T::again(*self) } }

pub trait Large<level l> logic l {
    ghost gives: { Self → Type l } = { λ _. Unit {l} };
    fn touch(&self) ensures { gives self.now } {}
}
END

cat > "$work/app.rt" << 'END'
use lib::{Give, Large};
