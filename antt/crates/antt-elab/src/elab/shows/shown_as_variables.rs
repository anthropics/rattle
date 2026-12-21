












                    calls.insert((under, trees.term(node)));
                    f,
                    return None;
                    super::what_it_projects(ts, s, same, &mut |_, t| t, |_, _| true, literal)?,
                (outer && calls.contains(&(under, trees.term(call)))).then_some(call)
                ));
                // (a variable that the term itself binds may have another type in the other place)
                if let Tm::App(..) = ts.get(node) {
                let call = ts.add(Tm::App(
                let mut outer = true;
                let same = &mut |_: &mut _, a, b| trees.term(a) == trees.term(b);
                let Tm::App(f, literal) = ts.get(node) else {
                None
                return None;
                super::derived::free_levels(ts, call, under, &mut |_| outer = false);
                }
                };
            && let Some(r) = self.in_place_of(st, (f, literal), under)
            (labels.into_iter().rev()).fold(x, |of, label| ts.add(Tm::Proj(of, label)))
            (part != t).then(|| self.shown(st, part, under))
            _ => None,
            answered: Answered::default(),
            args.push(u);
            break;
            break;
            head = g;
            labels.push(label);
            let declared = termmap::at_levels(ts, s, declared, &levels);
            let Tm::Pi(_, _, rest) = ts.get(ty) else {
            let ty = self.shown(st, ty, 0);
            let ty = termmap::shift_a_graph(ts, st, ty, under);
            let x = ts.add(Tm::Var(Ix(x)));
            map_nodes_of_a_graph(ts, s, side, false, &mut |_, under, node| {
            map_nodes_of_a_graph(ts, s, side, false, &mut |s, under, node| {
            may_give_up: 16,
            of = inner;
            projects: Map::default(),
            return *known;
            return *shown;
            return None;
            seen,
            self.may_give_up = left;
            self.trees.term(ty)
            shown = ts.add(Tm::App(f, r));
            super::what_it_projects(ts, st, same, &mut |_, t| t, is_a_path, literal)
            termmap::instantiate_a_graph(ts, s, declared, &args, &mut Answered::default())
            Tm::Var(x) => x.0.checked_sub(under),
            trees: Walk::over(seen.terms(), &ByNumber, &unrenamed),
            ty = rest;
            type_of,
            types: Map::default(),
            })
            });
            };
        &mut self,
        &mut Uncounted::in_a_task(stack),
        (f, literal): (TmId, TmId),
        (self.trees.term(declared?) == its).then_some(r)
        args.reverse();
        begins_with_a_projection(ts, literal).then_some(())?;
        for _ in &args {
        for side in sides.into_iter().filter(|_| one) {
        Hovered {
        if !one {
        if declared.is_none() {
        if let Some(known) = self.types.get(&key) {
        if let Some(shown) = self.answered.get(&(t, under)) {
        if let Tm::App(f, literal) = ts.get(shown)
        if sides == before {
        let (mut calls, before) = (Set::<(u32, _)>::default(), sides);
        let (mut head, mut args) = (f, Vec::new());
        let (mut of, mut labels) = (r, Vec::new());
        let (mut ty, levels) = declared_type(self.seen, head)?;
        let (ts, key) = (self.seen.terms(), (self.trees.term(r), under));
        let (ts, trees) = (self.seen.terms(), &mut self.trees);
        let declared = termmap::visiting_at_most(self.seen.stack(), MOST_NODES_OF_A_TYPE, |s| {
        let its = self.type_under(st, r, under)?;
        let left = self.may_give_up.checked_sub(1)?;
        let levels = Vec::from_iter((0..levels.len()).map(|k| ts.level_arg(levels, k)));
        let mut shown = termmap::map_nodes(ts, st, t, under, false, &mut |st, under, part| {
        let one = some_argument_projects(ts, &sides);
        let outside = x.map(|x| {
        let r = (*(self.projects.entry(literal)).or_insert_with(|| {
        let same = &mut |_: &mut _, a, b| trees.term(a) == trees.term(b);
        let Tm::Pi(_, declared, _) = ts.get(ty) else {
        let ts = self.seen.terms();
        let ty = outside.and_then(|r| (self.type_of)(st, r)).map(|ty| {
        let x = match ts.get(of) {
        one |= matches!(node, Tm::App(_, argument) if begins_with_a_projection(ts, argument));
        seen: Seen<'a>,
        self.answered.insert((t, under), shown);
        self.types.insert(key, None);
        self.types.insert(key, ty);
        shown
        sides = sides.map(|side| {
        st.probe_stack();
        st: &mut Reader<'_, '_>,
        t = of;
        ty
        type_of: &'a dyn Fn(&mut Reader<'_, '_>, TmId) -> Option<TmId>,
        under: u32,
        Walk::over(ts, &ByNumber, &unrenamed),
        while let Tm::App(g, u) = ts.get(head) {
        while let Tm::Proj(inner, label) = ts.get(of) {
        {
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }))?;
        });
        });
        });
        });
        });
        };
        };
    ) -> Option<TmId> {
    ) -> Self {
    );
    // (a call's later literal fits once its earlier ones have given way)
    /// `t`, a graph under so many binders beneath the context, by the rule.
    /// how many more declared types may pass [`MOST_NODES_OF_A_TYPE`] before no more are looked at
    /// of a literal: `r`
    /// of an `r` under so many binders: its type there
    /// the type of `r`, read back within [`MOST_NODES_OF_A_TYPE`] steps
    /// The type of `r`, which stands under so many binders, if it is a variable of the context or a field of one.
    /// What is shown for `literal`, the argument of `f`, if the rule applies.
    answered: Answered,
    fn in_place_of(
    fn type_under(&mut self, st: &mut Reader<'_, '_>, r: TmId, under: u32) -> Option<TreeDigest> {
    for _ in 0..MOST_LITERALS_IN_A_CALL {
    let (mut trees, s) = (
    let mut one = false;
    matches!(ts.get(t), Tm::Rec(fields) if !fields.is_empty() && matches!(ts.get(ts.field(fields, 0).1), Tm::Proj(..) | Tm::Rec(_) | Tm::Lam(..)))
    matches!(ts.get(t), Tm::Var(_))
    may_give_up: u32,
    mut sides: [TmId; 2],
    one
    projects: Map<TmId, Option<TmId>>,
    pub(super) fn new(
    pub(super) fn shown(&mut self, st: &mut Reader<'_, '_>, t: TmId, under: u32) -> TmId {
    seen: Seen<'a>,
    sides
    stack: antt_terms::StackBudget,
    trees: Walk<'a>,
    ts.for_each_reachable(terms, |_, node| {
    ts: &Terms,
    type_of: &'a dyn Fn(&mut Reader<'_, '_>, TmId) -> Option<TmId>,
    types: Map<(TreeDigest, u32), Option<TreeDigest>>,
    use super::termmap::{Uncounted, map_nodes_of_a_graph};
    while let Tm::Proj(of, _) = ts.get(t) {
    }
    }
    }
    }
    }
    }
    });
) -> [TmId; 2] {
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! The record of one variable's projections is shown as that variable, for print alone.
/// field of one, if the type of `r` and the declared type are one tree. It asks the kernel for the type of `r`.
/// For a hover's type, which holds the literals themselves: an argument `record { f = r.f; … }` of a definition or type former is shown as `r`, a variable of the context or a
/// The most nodes that are visited to put a call's arguments into a declared type (an argument is a graph, and is applied there as a tree), and the most steps for reading the type of `r`.
/// The most passes that [`spelled_alike`] makes over both terms. Each takes one literal from a call, so a ninth stays as it is.
/// the two are equal by η, and the prints do not seem to differ there. No step is counted.
/// The two terms that a refusal holds against each other, with `f r` for `f record { x = r.x; … }` if `f r` stands in one of them too. Then `r` has the type that the literal stands at, so
/// Whether `t` is a record literal whose first field may be a projection.
/// Whether `t` is a variable or a field of one.
/// Whether such a literal is an argument somewhere in `terms`. No step is counted.
const MOST_LITERALS_IN_A_CALL: usize = 8;
fn begins_with_a_projection(ts: &Terms, t: TmId) -> bool {
fn is_a_path(ts: &Terms, mut t: TmId) -> bool {
impl<'a> Hovered<'a> {
pub(crate) use crate::elab::shown_as_variables::*;
pub(super) const MOST_NODES_OF_A_TYPE: u64 = 1024;
pub(super) fn some_argument_projects(ts: &Terms, terms: &[TmId]) -> bool {
pub(super) fn spelled_alike(
pub(super) struct Hovered<'a> {
use antt_terms::syntax::{Ix, Terms, Tm, TmId};
use crate::elab::shows::kcx::*;
use crate::fillings::tree::{TreeDigest, Walk, unrenamed};
use crate::hash::{Map, Set};
use super::seen::Seen;
use super::termmap::{self, Answered};
use super::unify::ByNumber;
}
}
}
}
}
}
