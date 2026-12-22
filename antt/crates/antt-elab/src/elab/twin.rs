




            _ => return None,
            K::Var(Ix(i)) if i < lambdas => kept.push(lambdas - 1 - i),
            kept,
            lambdas,
            twin,
        (at, lambdas) = (under, lambdas + 1);
        _ => None,
        at = f;
        K::Def(twin, _) if lambdas > 0 && kept.windows(2).all(|w| w[0] < w[1]) => Some(Wrapper {
        match ts.get(x) {
        }
        }),
    /// `t`
    /// how many parameters Γ has
    /// which of them `t` is applied to, the outermost being 0, in ascending order
    kept.reverse();
    let (mut at, mut lambdas) = (body, 0u32);
    let mut kept = Vec::new();
    Made::Abbrev.above(twin)
    match ts.get(at) {
    pub kept: Vec<u32>,
    pub lambdas: u32,
    pub twin: DefId,
    while let K::App(f, x) = ts.get(at) {
    while let K::Lam(_, under) | K::ILam(_, under) | K::CLam(_, under) = ts.get(at) {
    }
    }
    }
#[derive(Clone, Debug, PartialEq, Eq)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! The silent twin of an abbreviation in a `module _ (Γ)` block (spec §4.12). An abbreviation `h` that uses only the parameters Ξ of Γ is admitted as two items:
//! the twin `h.@abbrev : Π Ξ. S`, and `h` itself, the wrapper `λ Γ. h.@abbrev ξ̄`. `antt_refiner` makes them; this reads them, for prints.
/// ([`wrapper_name`]).
/// [`Wrapper`] of `body`, if it has that form: binders, and beneath them a definition applied to some of their variables, each at most
/// once, in the binders' order. Whether that definition is the twin of the one whose body this is, is the caller's to ask, by the two names
/// The kernel's name of the definition whose twin is called `twin`, if that is a twin's name.
/// What the body of a wrapper, `λ Γ. t ξ̄`, says.
pub(crate) fn wrapper_name(twin: &str) -> Option<&str> {
pub(crate) fn wrapper_of(ts: &Terms, body: TmId) -> Option<Wrapper> {
pub(crate) struct Wrapper {
use antt_terms::syntax::{DefId, Ix, Terms, Tm as K, TmId};
use antt_text::names::Made;
}
}
}
