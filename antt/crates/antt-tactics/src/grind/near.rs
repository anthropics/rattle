






                    _ => true,
                    function && !matches!(self.head(kids[0]), Head::Elim(_) | Head::Proj(_));
                    Head::Elim(_) => self.kid(u, 0) == m,
                    Head::Proj(_) => up,
                _ => todo.extend(self.inner(it)),
                continue;
                let (head, kids) = (self.head(m), self.kids(m));
                let down = kids.iter().skip(function.into());
                let function =
                let function = head == Head::App && self.head(kids[0]) != Head::App;
                let whole = |&u: &N| match self.head(u) {
                of[m.0 as usize] = d;
                orders.entry(self.root(a)).or_default().push(b);
                orders.entry(self.root(b)).or_default().push(a);
                Says::Le(a, b) | Says::Eq(a, b) => all.extend([a, b]),
                Says::Opaque => all.push(self.type_term(it)),
                todo.extend(down.map(|&k| (k, d + 1, !matches!(head, Head::Proj(_)))));
                todo.extend(self.users_of(m).filter(whole).map(|u| (u, d + 1, true)));
                };
            at += 1;
            for m in self.class(n) {
            from: Some(goal),
            if let Says::Le(a, b) = self.says(self.facts.all[k].says) {
            if of[n.0 as usize] != FAR || d > 0 && self.form(n).is_some_and(constant) {
            left -= 1;
            let beside = orders.get(&self.root(n)).into_iter().flatten();
            let constant = |it| self.fields(it).is_empty() || self.is_a_former(it);
            match self.says(it) {
            of,
            read,
            self.walk_from(from);
            todo.extend(beside.map(|&m| (m, d + 1, true)));
            }
            }
            }
            }
        // (many lengths equal one numeral, which tells nothing of which list to take apart)
        all
        all.min().unwrap_or(FAR)
        first.retain(|&n| !goal.1 || self.numeral(n).is_none());
        for k in 0..self.facts.all.len() {
        if it.from != Some(from) || of.iter().any(|n| n.0 as usize >= it.read) {
        let (it, from) = (&self.distances, (goal.part, self.way.stage.0 == UNROLLS));
        let (mut todo, mut all, mut left) = (vec![it], Vec::new(), 64);
        let (mut todo, mut at) = (Vec::from_iter(first.into_iter().map(|n| (n, 0, true))), 0);
        let all = of.iter().map(|n| self.distances.of[n.0 as usize]);
        let mut first = self.sides_named(goal.0);
        let mut of = vec![FAR; self.terms.len()];
        let mut orders = Map::<N, Vec<N>>::default();
        let read = of.len();
        self.distances = Distances {
        self.toil((todo.len() + self.facts.all.len() + of.len() / 256) as u64);
        while let Some(&(n, d, up)) = todo.get(at) {
        while let Some(it) = todo.pop().filter(|_| left > 0) {
        }
        }
        }
        }
        };
    /// A constant, a type, a function's name and a record that has both as fields are no connection.
    /// how many terms had been read
    /// The least of these terms' distances.
    /// the part of the goal, and whether recursions were being unrolled
    /// The sides of the orders and equations inside the statement, and the types known only as a whole.
    fn walk_from(&mut self, goal: (St, bool)) {
    from: Option<(St, bool)>,
    of: Vec<u32>,
    pub fn distance(&mut self, goal: Goal, of: &[N]) -> u32 {
    pub fn sides_named(&mut self, it: St) -> Vec<N> {
    read: usize,
    }
    }
    }
#[derive(Default)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! How directly a term connects to the goal: through equal terms, parts and wholes, and the two sides of an order.
/// The distance of a term that has no connection.
/// The distances as of the last walk from the goal.
impl Search<'_, '_, '_> {
pub const FAR: u32 = u32::MAX;
pub struct Distances {
use antt_values::Map;
use super::says::{Says, St};
use super::search::{Goal, UNROLLS};
use super::Search;
use super::terms::{Head, N};
}
}
