// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The record of one variable's projections is shown as that variable, for print alone.

use super::seen::Seen;
use super::termmap::{self, Answered};
use super::unify::ByNumber;
pub(crate) use crate::elab::shown_as_variables::*;
use crate::elab::shows::kcx::*;
use crate::fillings::tree::{TreeDigest, Walk, unrenamed};
use crate::hash::{Map, Set};
use antt_terms::syntax::{Ix, Terms, Tm, TmId};

/// The two terms that a refusal holds against each other, with `f r` for `f record { x = r.x; … }` if `f r` stands in one of them too. Then `r` has the type that the literal stands at, so
/// the two are equal by η, and the prints do not seem to differ there. No step is counted.
pub(super) fn spelled_alike(
    ts: &Terms,
    stack: antt_terms::StackBudget,
    mut sides: [TmId; 2],
) -> [TmId; 2] {
    use super::termmap::{Uncounted, map_nodes_of_a_graph};
    let (mut trees, s) = (
        Walk::over(ts, &ByNumber, &unrenamed),
        &mut Uncounted::in_a_task(stack),
    );
    // (a call's later literal fits once its earlier ones have given way)
    for _ in 0..MOST_LITERALS_IN_A_CALL {
        let (mut calls, before) = (Set::<(u32, _)>::default(), sides);
        let one = some_argument_projects(ts, &sides);
        for side in sides.into_iter().filter(|_| one) {
            map_nodes_of_a_graph(ts, s, side, false, &mut |_, under, node| {
                if let Tm::App(..) = ts.get(node) {
                    calls.insert((under, trees.term(node)));
                }
                None
            });
        }
        if !one {
            break;
        }
        sides = sides.map(|side| {
            map_nodes_of_a_graph(ts, s, side, false, &mut |s, under, node| {
                let Tm::App(f, literal) = ts.get(node) else {
                    return None;
                };
                let same = &mut |_: &mut _, a, b| trees.term(a) == trees.term(b);
                let call = ts.add(Tm::App(
                    f,
                    super::what_it_projects(ts, s, same, &mut |_, t| t, |_, _| true, literal)?,
                ));
                // (a variable that the term itself binds may have another type in the other place)
                let mut outer = true;
                super::derived::free_levels(ts, call, under, &mut |_| outer = false);
                (outer && calls.contains(&(under, trees.term(call)))).then_some(call)
            })
        });
        if sides == before {
            break;
        }
    }
    sides
}

/// For a hover's type, which holds the literals themselves: an argument `record { f = r.f; … }` of a definition or type former is shown as `r`, a variable of the context or a
/// field of one, if the type of `r` and the declared type are one tree. It asks the kernel for the type of `r`.
pub(super) struct Hovered<'a> {
    seen: Seen<'a>,
    /// the type of `r`, read back within [`MOST_NODES_OF_A_TYPE`] steps
    type_of: &'a dyn Fn(&mut Reader<'_, '_>, TmId) -> Option<TmId>,
    answered: Answered,
    trees: Walk<'a>,
    /// of a literal: `r`
    projects: Map<TmId, Option<TmId>>,
    /// of an `r` under so many binders: its type there
    types: Map<(TreeDigest, u32), Option<TreeDigest>>,
    /// how many more declared types may pass [`MOST_NODES_OF_A_TYPE`] before no more are looked at
    may_give_up: u32,
}

/// The most nodes that are visited to put a call's arguments into a declared type (an argument is a graph, and is applied there as a tree), and the most steps for reading the type of `r`.
pub(super) const MOST_NODES_OF_A_TYPE: u64 = 1024;

impl<'a> Hovered<'a> {
    pub(super) fn new(
        seen: Seen<'a>,
        type_of: &'a dyn Fn(&mut Reader<'_, '_>, TmId) -> Option<TmId>,
    ) -> Self {
        Hovered {
            seen,
            type_of,
            answered: Answered::default(),
            trees: Walk::over(seen.terms(), &ByNumber, &unrenamed),
            projects: Map::default(),
            types: Map::default(),
            may_give_up: 16,
        }
    }

    /// `t`, a graph under so many binders beneath the context, by the rule.
    pub(super) fn shown(&mut self, st: &mut Reader<'_, '_>, t: TmId, under: u32) -> TmId {
        st.probe_stack();
        if let Some(shown) = self.answered.get(&(t, under)) {
            return *shown;
        }
        let ts = self.seen.terms();
        let mut shown = termmap::map_nodes(ts, st, t, under, false, &mut |st, under, part| {
