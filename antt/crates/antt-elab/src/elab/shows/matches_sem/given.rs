







                both.map(|t| crate::elab::termmap::shifted(ts, t, more, depth - over)),
                more,
            (
            )
        Hypotheses { told, levels }
        let (_, over, pairs) = &self.told;
        let here = |&(both, more): &AsACall| {
        let i = i.checked_sub(innermost).ok_or(())?;
        Ok::<_, ()>(ts.add(K::Var(Ix(i + bound))))
        pairs.iter().map(here).collect()
        self.told.0
        };
    /// Each hypothesis at any arguments, the longest application first, at a place of `depth` variables.
    /// the function's level, and the pairs over so many variables
    /// The level at which the function in hand has its variable. Where none was bound for it, another binder stands there.
    /// the levels of those that no pattern names
    let moved = ts.rebuild_free_vars(t, &mut |ts, _, i, bound| {
    moved.ok()
    pub(crate) fn as_calls(&self, ts: &Terms, depth: u32) -> Vec<AsACall> {
    pub(crate) fn as_told(levels: Vec<u32>, told: (Lvl, u32, Vec<AsACall>)) -> Hypotheses {
    pub(crate) fn function(&self) -> Lvl {
    pub(crate) levels: Vec<u32>,
    told: (Lvl, u32, Vec<AsACall>),
    }
    }
    }
    });
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! What an induction hypothesis gives, as a call (the matches specification, 20.7a). No text can name a hypothesis of a function by clauses, and each is the value of a call.
/// `t` moved out of its `innermost` variables, if it names none of them.
/// A term that holds a hypothesis and the call that it is the value of: two terms over the place's variables and so many more.
/// The hypotheses that stand at a leaf, or where a match is refused, with the call that each is.
impl Hypotheses {
pub(crate) fn outside(ts: &Terms, t: TmId, innermost: u32) -> Option<TmId> {
pub(crate) struct Hypotheses {
pub(crate) type AsACall = ([TmId; 2], u32);
use antt_terms::syntax::{Ix, Terms, Tm as K, TmId};
use crate::elab::shows::kcx::*;
}
}
}
