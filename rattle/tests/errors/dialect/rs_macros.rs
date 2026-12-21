




    ($attribute:meta) => { mod inner { #![$attribute] } };
    () => { #[cfg_attr(all(), partial)] fn f() {} };
// A macro can't write into this file what the file itself can't have.
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
macro_rules! marks {
macro_rules! picks {
marks!();
picks!(dialect(Rattle));
}
}
