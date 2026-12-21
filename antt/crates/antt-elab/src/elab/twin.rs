// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The silent twin of an abbreviation in a `module _ (Γ)` block (spec §4.12). An abbreviation `h` that uses only the parameters Ξ of Γ is admitted as two items:
//! the twin `h.@abbrev : Π Ξ. S`, and `h` itself, the wrapper `λ Γ. h.@abbrev ξ̄`. `antt_refiner` makes them; this reads them, for prints.

use antt_terms::syntax::{DefId, Ix, Terms, Tm as K, TmId};
use antt_text::names::Made;

/// The kernel's name of the definition whose twin is called `twin`, if that is a twin's name.
pub(crate) fn wrapper_name(twin: &str) -> Option<&str> {
    Made::Abbrev.above(twin)
}

/// What the body of a wrapper, `λ Γ. t ξ̄`, says.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct Wrapper {
    /// `t`
    pub twin: DefId,
    /// how many parameters Γ has
    pub lambdas: u32,
    /// which of them `t` is applied to, the outermost being 0, in ascending order
    pub kept: Vec<u32>,
}

/// [`Wrapper`] of `body`, if it has that form: binders, and beneath them a definition applied to some of their variables, each at most
