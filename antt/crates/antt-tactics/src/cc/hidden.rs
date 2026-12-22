






                continue;
                form != n && (record || self.hides_one_of(form, named))
                gained = true;
                let [a, b] = anew.map(|t| tc.m.eval_in(cx.env, t));
                let old = put.iter().find(|[old, _]| m.shift(*old, under) == it);
                let record = matches!(self.s.graph[form].shape, Shape::Rec(_));
                made => made.flatten().flatten(),
                old.map(|[_, new]| m.shift(*new, under))
                self.computes(a, b);
                self.s.graph.at_two_types.push(pair);
                served.extend(self.opened(n));
                Some(None) => break,
                tc.m.conv_ty(cx.depth as usize, a, b)
            (typed(tc, anew[0]) && typed(tc, anew[1])) && {
            .hides
            .is_some_and(|it| closed || it & named != 0)
            gained |= made.is_some();
            if alike && hide && self.on_share(Bound::ConstructorsPutIn, work) == Some(true) {
            if made.is_some() || served.contains(&n) {
            if s.classes.same(a, b) {
            let (s, types) = (&self.s, pair.map(|it| self.s.graph[it].of.expect("a type")));
            let [a, b] = pair;
            let alike = s.graph[a].term == s.graph[b].term;
            let call = matches!(self.tc.m.node(terms.head_of(it.term)), Node::Def(..));
            let due = !served.contains(&n) && call && it.whole && it.normal.is_some_and(shows);
            let hide = types.iter().any(|&it| self.hides_one_of(it, named));
            let it = &self.s.graph[n];
            let made = match due.then(|| self.on_share(Bound::ConstructorsPutIn, work)) {
            let shows = |form: Id| {
            let typed = |tc: &mut Tc, t: Tm| tc.sort(cx, t).is_ok();
            let work = |cc: &mut Self| cc.one_when_written_anew(types, put);
            let work = |cc: &mut Self| cc.put_into_any(n, &mut done);
            return false;
            return false;
            self.tc.m.rewrite(t, &mut |m, it, under| {
            }
            }
            }
            }
            } else {
            })
            };
            };
        // (the forms of a call that was written anew come again from what was written)
        for &n in all {
        for pair in std::mem::take(&mut self.s.graph.at_two_types) {
        gained
        gained || self.joins_at_types_written_anew(&put, named)
        if anew == types || !self.s.tried_types.insert(anew) {
        if put.is_empty() {
        let (graph, terms) = (&self.s.graph, self.tc.m.terms);
        let (mut done, mut served, mut gained) = (Map::default(), Set::default(), false);
        let anew = types.map(|t| {
        let cx = self.cx;
        let masks = put.iter().map(|&n| terms.mask(self.s.graph[n].term));
        let mut gained = false;
        let named = masks.fold((0, false), |all, it| (all.0 | it, all.1 || it == 0));
        let named = terms.mask(types[0]) | terms.mask(types[1]);
        let new = |&n: &Id| Some([n, self.put_for(n)?].map(|it| graph[it].term));
        let one = |tc: &mut Tc| {
        let put = all.iter().copied().filter(|&n| self.put_for(n).is_some());
        let put = Vec::from_iter(put);
        let put = Vec::from_iter(put.iter().filter(there).filter_map(new).take(IN_A_TYPE));
        let terms = self.tc.m.terms;
        let there = |n: &&Id| terms.mask(graph[**n].term) & !named == 0;
        let types = types.map(|it| graph[it].term);
        self.s.graph[n]
        self.tc.a_look(SMALL, one) == Some(true)
        }
        }
        }
        }
        });
        };
    /// Like terms are one if their types are, once constructors are put in. No step of a proof stands for that: the term is the same.
    /// Whether that gave something new.
    /// Whether the term's place hides one of these terms, as far as their variables tell.
    fn hides_one_of(&self, n: Id, (named, closed): (u64, bool)) -> bool {
    fn joins_at_types_written_anew(&mut self, put: &[Id], named: (u64, bool)) -> bool {
    fn one_when_written_anew(&mut self, types: [Id; 2], put: &[Id]) -> bool {
    pub fn puts_in_hiding(&mut self, all: &[Id]) -> bool {
    }
    }
    }
    }
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! Congruence does not reach under a binder, into a type former or into a form of the cube. A call whose form hides an argument there
//! is written anew with constructors in place, and so are two types that keep like terms apart.
/// For how many terms constructors are put into one type.
const IN_A_TYPE: usize = 16;
impl Cc<'_, '_, '_> {
use antt_values::{Map, Node, Set, Tm};
use crate::Tc;
use super::Cc;
use super::graph::{Id, Shape};
use super::shares::{Bound, SMALL};
}
