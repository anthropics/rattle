




                    return Some(m.shifted(t, more, under));
                    values.len() as u32 - 1
                    values.push(v);
                if let Node::Var(_) = m.node(t) {
                let from = todo.len();
                let k = numbers.get(&(t, depth + under))?;
                numbers.entry(it).or_insert_with(|| {
                self.m.holds_beside(2 * size_of_val(&it));
                self.m.meter.walk(1);
                Some(m.out().var(under + more - k))
                todo.extend(terms.kids(it.0).map(|(t, more)| (t, it.1 + more)));
                todo[from..].reverse();
                }
                });
            && !m.terms.mentions(t, 0, cx.depth - depth)
            && (v.flags() & ATOMS == 0 || m.atoms_in(v).into_iter().all(|x| outer(m, x)))
            && cx.held() == self.cx.held()
            && m.reach(v, known) <= depth
            0 => body,
            _ => self.m.rewrite(body, &mut |m, t, under| {
            if let Some(&v) = self.unchanged.get(&it) {
            }
            } else if seen.insert(it) {
            }),
        &mut self,
        (t, v): (Tm, Val),
        // (each such part becomes a variable, which is bound inside `x`; a variable stays itself)
        cx: Cx,
        known: &mut Reach,
        let (m, depth) = (&mut *self.m, self.cx.depth);
        let (more, depth) = (numbers.len() as u32, self.cx.depth + 1);
        let (terms, mut values, mut numbers) = (self.m.terms, vec![x], Map::default());
        let any = !self.unchanged.is_empty() && !terms.hole(body);
        let body = match more {
        let mut seen = Set::default();
        let mut todo = Vec::from_iter(any.then_some((body, self.cx.depth + 1)));
        let outer = |m: &antt_values::Machine, x| matches!(m.view(x), View::Dim(l) | View::CofVar(l) if l < depth);
        m.is_made_from(cx, self.cx)
        self.m.eval_with(self.cx.env, &values, body)
        while let Some(it) = todo.pop().filter(|_| numbers.len() < MOST) {
        }
        };
    ) -> bool {
    /// `cx` is made from the call's context, and neither `t`, a term of `cx`, nor its value `v` names what `cx` has bound since.
    /// that it computed (`unchanged`), so that the next search does not pay for them again.
    /// The body that a search gave, with `x` for its one variable beyond the call's context. Parts that a search left alone keep the values
    pub fn left(&mut self, body: Tm, x: Val) -> Val {
    pub(crate) fn holds_in_the_call(
    }
    }
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! What a search has left alone keeps its value for the next.
/// At most so many values are taken over into one body.
const MOST: usize = 32;
impl Tc<'_, '_> {
use antt_values::value::ATOMS;
use antt_values::{Cx, Map, Node, Reach, Set, Tm, Val, View};
use crate::Tc;
}
