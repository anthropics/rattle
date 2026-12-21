



                Entry::Cube(cube) => left_out.extend(cube.dims.iter().map(|dim| dim.0)),
                other => left_out.push(other.key()),
            .collect(),
            .filter_map(Entry::as_cube)
            .flat_map(|cube| cube.faces.iter().map(|face| (face.face, face.value)))
            catches: one.catches(&st.label, slot),
            hypothesis: false,
            let value = s.eval(ty);
            match entry {
            name,
            own: st.label.row(slot).own,
            st.asked(value, s, lowering, &[goal], at)?
            ty,
            value,
            }
        &[goal],
        .cloned()
        .collect();
        .collect();
        .delta
        .filter(|e| split::brought_in(e))
        .filter_map(|&(at, slot)| Some((at, st.label.row(slot).own?)))
        .iter()
        against,
        at,
        blanks,
        boundary,
        brought_in,
        clause: one.clause,
        clause: one.clause,
        covers,
        for entry in &brought_in {
        left_out,
        let (value, ty) = st.carried(st.label.read(s, slot), s, at)?;
        live: st.live(),
        lower::left_type(s, st.goal, &brought_in),
        lowering,
        names,
        names.push(LeafName {
        nodes: st.handle(s),
        None => (st.delta.iter())
        None => st.goal,
        s,
        Some(_) => Vec::new(),
        Some(ty) => {
        ty: st.goal,
        value: st.goal,
        }
        }
        });
    )?;
    // (With the body's reading go the checks of the clause: 20.7, section 13.)
    // 12.4: the hypotheses that a case names. Under a written motive each is the kernel's hypothesis;
    // 20.7a, 1: a body that is read against `Π Δᵍ. G` binds Δᵍ's names itself, so a goal in it lists each of them once, under the name that the body's text gave it.
    // applied to Δᵍ, not of the body as written (15.4, 16.6 (b)): none is shown to it.
    // can be another: a split puts what stays of Δ₂ before what it binds again.
    // otherwise each is a recursive call, which `ends` serves or refuses before the body is read.
    // There is no construction for a Π's value (19.4), so `Π Δᵍ. G` is written as a term and evaluated.
    // What the lowering emits for the leaf is told under its rule.
    // Where 3.8's rider brought Δᵍ in, the body is read against `Π Δᵍ. G`, and the cubes' faces are faces of the body
    // Δᵍ in the order in which it was brought in, which is the order of the type that was left (15.4). Δ's own order
    brought_in.sort_by_key(Entry::brought_in);
    f: &Function<S::T>,
    for &(name, slot) in &one.names {
    if stated.is_some() {
    let (calls, covers) = one.ends(s, (f, &st), unserved, Rule::Leaf)?;
    let against = match &stated {
    let at = super::clause(f, one.clause).at;
    let blanks = (one.blanks.iter())
    let body = statement::body(s, f, &st, one, leaf)?;
    let boundary = match stated {
    let goal = Typed {
    let leaf = Leaf {
    let lowering = Asked::new(Rule::Lowering, Premise::Emission);
    let mut brought_in: Vec<Entry<S::T>> = st
    let mut left_out = st.left_out();
    let mut names: Vec<LeafName<S::T>> = Vec::with_capacity(one.names.len());
    let record = LeafAt {
    let stated = st.asked(
    let term = lower::leaf(s, &record, stated, body);
    names.extend(calls);
    names.extend(st.carried(elim::hypotheses(s, &st, one), s, at)?);
    Ok(st.asked(term, s, lowering, &[goal], at)?)
    one: &Alive<S::T>,
    s: &mut S,
    st: State<S::T>,
    unserved: &Unserved,
    }
    }
    };
    };
    };
    };
    };
) -> Made<S, Tm<S>> {
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! A leaf (4.4, 9.7).
///
/// **A leaf is closed before the tree goes on:** [`Sem::body`] answers only once nothing of the body
/// G "in the context of Γ and Δ, each pattern variable standing for its slot's value (3.5)". The term
/// is left open.
/// is the body's; where 3.8's rider brought Δᵍ in, the body is checked against `Π Δᵍ. G`, and the
/// term is `the (Π Δᵍ. G) e Δᵍ` (15.4).
/// The leaf of the one clause alive (9.7). Its body is handed to the elaborator, to be checked against
pub(super) fn leaf<S: Sem>(
use crate::deriv::LeafAt;
use crate::elim;
use crate::lower;
use crate::sem::{Asked, Leaf, LeafName, Premise, Rule, Sem, Tm, Typed};
use crate::split;
use crate::state::{Entry, State};
use crate::statement;
use crate::text::{Function, Unserved};
use crate::why::Made;
use super::Alive;
}
