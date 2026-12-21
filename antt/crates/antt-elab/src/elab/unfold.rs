// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The constants that `unfold ḡ in e` is lifted to (spec §4.15), as prints and reports know them.

use antt_terms::syntax::{DefId, Terms, Tm as K, TmId};

use super::error::ElabError;

/// A constant that the run has put, or its holder.
#[derive(Clone, Debug)]
pub(crate) struct Plan {
    /// its id
    pub entry: DefId,
    /// its kernel name
    pub name: String,
    pub ty: TmId,
    /// none: a sealed constant
    pub body: Option<TmId>,
}

/// The whole names of the definitions that must unfold for a form's constant of type `ty` to compute: one for each symbol of its face that does not `hold`. `name`: a symbol's.
pub(crate) fn waits_for(
    ts: &Terms,
    ty: TmId,
    hold: &dyn Fn(DefId) -> bool,
    name: &dyn Fn(DefId) -> Option<std::sync::Arc<str>>,
) -> Vec<String> {
    let K::SubTy(_, psi, _) = ts.get(ty) else {
        return Vec::new();
    };
    let symbols = super::symbols_of(ts, psi).into_iter().flatten();
    let first = |s| (antt_text::names::names_for_a_symbol(&name(s)?).into_iter()).next();
    symbols.filter(|s| !hold(*s)).filter_map(first).collect()
}

/// For a sealed constant `whole` of type `ty` with no symbol of its own, as an `abbrev` with an `unfolding` line has none: for each symbol of its face that does not `hold`, what
/// `may_be_named` gives for the first definition that shares the symbol and gets an answer. `None` if `whole` has a symbol of its own, or if a symbol gets no answer. `name` gives a symbol's kernel name.
