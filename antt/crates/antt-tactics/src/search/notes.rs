










                        let body = self.moved(tc, home, body, args.len() as u32);
                        let f = self.moved(tc, home, f, 0);
                        tc.app(f, &args)
                        tc.m.put_for(body, depth + self.over.len() as u32, &args)
                    Head::Body(body) => {
                    Head::Function(f, _) => {
                    None => tc.m.quote_at(cx, it.val, it.ty),
                    Some(level) => tc.var(cx, level),
                    }
                    }
                (path.iter()).fold(root, |of, &label| tc.mk(Node::Proj(of, label)))
                idle.push(k);
                let args = Vec::from_iter(args.iter().map(|&it| self.of(tc, rules, home, it)));
                let body = self.of(tc, rules, *inner, (*body, *ty));
                let root = self.of(tc, rules, home, (*root, Val::NONE));
                let t = tc.m.quote_at(cx, proof.val, ty);
                let term = match it.variable {
                let text = self.list.unmarked(it.entry?);
                let x = tc.var(cx, level);
                listed.push(Part::List(vec![Part::Tm(cx, term), Part::Text(text)]));
                match *head {
                return self.moved(tc, cx, t, 0);
                return self.moved(tc, cx, x, 0);
                tc.m.out().lam(*name, Binder::Term, body)
                under = tc.m.assume(under, it.ty).0;
                }
                };
            ("by", Part::Word(by)),
            ("listed", Part::List(listed)),
            ("over", over),
            ("proof", Part::Tm(cx, whole)),
            ("reach", Part::List(reach.collect())),
            ("signature", Part::Flag(self.tc.stands.signature)),
            (self.tc).note(at, "idle-entry", vec![("entries", Part::List(entries))]);
            (self.tc).note(at, "stands-where-others-may-unfold", Vec::new());
            By::Given(k) => return self.given(tc, cx, k),
            By::Made(k) => k,
            By::Value => {
            By::Variable(level) => {
            for it in over.iter().map(|&k| &rules.has.givens[k]) {
            if list.listed[k].by.is_none() && !served.entries.contains(&k) && !idle.contains(&k) {
            let (mut under, mut listed) = (cx, Vec::new());
            let (over, known) = (&over[..], Map::default());
            let entries = idle.iter().map(|&k| list.listed[k].written()).collect();
            let shown = Shown { over, known }.of(tc, rules, cx, (proof, goal));
            Making::Applied((_, depth), ..) | Making::Constant((_, depth), _) => *depth,
            Making::Applied((head, _), args, _) => {
            Making::Constant((term, _), _) => self.moved(tc, home, *term, 0),
            Making::Field(..) => tc.cx.depth,
            Making::Field(root, path) => {
            Making::Under(inner, ..) => inner.depth - 1,
            Making::Under(inner, name, body, ty) => {
            self.has_served(found);
            self.shows(found, whole);
            Some((Part::Tm(under, shown), listed))
            }
            }
            }
            }
            }
            }
            }
        &mut self,
        (proof, ty): (Proof, Val),
        (self.rules.has.facts.iter()).for_each(|it| it.fitted.set(false));
        (self.tc).note(self.tc.at, "search-proof-is-read-by-others", fields);
        (served.entries).extend(used.iter().filter_map(|&k| has.givens[k].entry));
        // (it was made in `cx` or in a context around it)
        ];
        cx: Cx,
        for k in facts.chain(list.givens.iter().filter_map(|it| it.entry)) {
        if !idle.is_empty() && !served.all {
        if found.1 != "ItsParts" {
        if self.tc.read_by_others() {
        let (cx, goal, rules) = (self.tc.cx, self.tc.goal, &self.rules);
        let (has, served) = (&self.rules.has, &mut self.rules.search.served);
        let (list, served, mut idle) = (self.list, &self.rules.search.served, Vec::new());
        let (over, listed) = (written.flatten()).unwrap_or((Part::Tm(cx, whole), Vec::new()));
        let above = (self.over.len() - 1 - place) as u32;
        let at = self.tc.at;
        let depth = match &state.makings[k] {
        let entered = cx.depth - tc.cx.depth;
        let facts = list.facts.iter().map(|it| it.of.entry);
        let fields = vec![
        let fitted = has.facts.iter().filter(|it| it.fitted.get());
        let home = tc.m.outer(cx, depth);
        let k = match proof.by {
        let known = self.known.get(&k).copied();
        let over = rules.search.used_by(proof.by);
        let place = self.over.iter().position(|&it| it == k).expect("used");
        let reach = self.tc.written.iter().map(|&l| Part::Number(l.into()));
        let shown = known.unwrap_or_else(|| match &state.makings[k] {
        let state = &rules.search;
        let used = self.rules.search.used_by(proof.by);
        let written = self.tc.for_a_note(ONE_LOOK, |tc| {
        rules: &crate::rules::Rules,
        self.known.insert(k, shown);
        served.all |= matches!(by, "Omega" | "Grind");
        served.entries.extend(fitted.map(|it| it.of.entry));
        tc.m.deeper();
        tc.m.out().var(above + cx.depth - tc.cx.depth)
        tc.m.shift(shown, cx.depth - depth)
        tc.m.shifted(t, self.over.len() as u32, entered + under)
        tc: &mut crate::Tc,
        }
        }
        }
        }
        } else if self.tc.stands.unfoldable {
        });
        });
        };
        };
    ) -> Tm {
    /// `omega` or `grind` gave a proof, and does not tell what it used
    /// A term of `cx` and `under` more variables, with room made for the givens.
    /// Notes what has served for a goal that is proved otherwise than by its parts.
    /// What has fitted so far does not count for the part that is searched next.
    all: bool,
    fn given(&self, tc: &mut crate::Tc, cx: Cx, k: usize) -> Tm {
    fn moved(&self, tc: &mut crate::Tc, cx: Cx, t: Tm, under: u32) -> Tm {
    fn of(
    fn shows(&mut self, (proof, by): Found, whole: Tm) {
    known: Map<usize, Tm>,
    over: &'s [usize],
    pub entries: Vec<usize>,
    pub fn begins_a_part(&mut self) {
    pub fn has_served(&mut self, (proof, by): Found) {
    pub fn notes(&mut self, found: Found, whole: Tm) {
    }
    }
    }
    }
    }
    }
    }
#[derive(Default)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! The notes of a call that has found a proof: what was idle, and the term where others read it.
/// A proof as its reader could write it: under the call's context, a variable for each of these givens, and the binders that were entered.
/// What has served at the goals that are proved.
impl Call<'_, '_, '_> {
impl Shown<'_> {
pub(super) struct Served {
struct Shown<'s> {
use antt_values::{Binder, Cx, Map, Node, Tm, Val};
use crate::no::Part;
use super::course::{Call, Found};
use super::proof::{By, Head, Making, Proof};
use super::seeker::ONE_LOOK;
}
}
}
}
