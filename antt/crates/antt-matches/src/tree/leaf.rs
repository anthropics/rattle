// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A leaf (4.4, 9.7).

use super::Alive;
use crate::deriv::LeafAt;
use crate::elim;
use crate::lower;
use crate::sem::{Asked, Leaf, LeafName, Premise, Rule, Sem, Tm, Typed};
use crate::split;
use crate::state::{Entry, State};
use crate::statement;

use crate::text::{Function, Unserved};
use crate::why::Made;

/// The leaf of the one clause alive (9.7). Its body is handed to the elaborator, to be checked against
/// G "in the context of Γ and Δ, each pattern variable standing for its slot's value (3.5)". The term
/// is the body's; where 3.8's rider brought Δᵍ in, the body is checked against `Π Δᵍ. G`, and the
/// term is `the (Π Δᵍ. G) e Δᵍ` (15.4).
///
/// **A leaf is closed before the tree goes on:** [`Sem::body`] answers only once nothing of the body
/// is left open.
pub(super) fn leaf<S: Sem>(
    s: &mut S,
    f: &Function<S::T>,
    st: State<S::T>,
    one: &Alive<S::T>,
    unserved: &Unserved,
) -> Made<S, Tm<S>> {
    let at = super::clause(f, one.clause).at;
    let goal = Typed {
        value: st.goal,
        ty: st.goal,
    };
    // What the lowering emits for the leaf is told under its rule.
    let lowering = Asked::new(Rule::Lowering, Premise::Emission);
    // Δᵍ in the order in which it was brought in, which is the order of the type that was left (15.4). Δ's own order
    // can be another: a split puts what stays of Δ₂ before what it binds again.
    let mut brought_in: Vec<Entry<S::T>> = st
        .delta
        .iter()
        .filter(|e| split::brought_in(e))
        .cloned()
        .collect();
    brought_in.sort_by_key(Entry::brought_in);
    // There is no construction for a Π's value (19.4), so `Π Δᵍ. G` is written as a term and evaluated.
    let stated = st.asked(
        lower::left_type(s, st.goal, &brought_in),
        s,
        lowering,
        &[goal],
        at,
    )?;
    let against = match &stated {
        Some(ty) => {
            let value = s.eval(ty);
            st.asked(value, s, lowering, &[goal], at)?
        }
        None => st.goal,
