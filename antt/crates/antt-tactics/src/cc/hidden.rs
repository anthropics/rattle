// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Congruence does not reach under a binder, into a type former or into a form of the cube. A call whose form hides an argument there
//! is written anew with constructors in place, and so are two types that keep like terms apart.

use super::Cc;
use super::graph::{Id, Shape};
use super::shares::{Bound, SMALL};
use crate::Tc;
use antt_values::{Map, Node, Set, Tm};

/// For how many terms constructors are put into one type.
const IN_A_TYPE: usize = 16;

impl Cc<'_, '_, '_> {
    /// Whether the term's place hides one of these terms, as far as their variables tell.
    fn hides_one_of(&self, n: Id, (named, closed): (u64, bool)) -> bool {
        self.s.graph[n]
            .hides
            .is_some_and(|it| closed || it & named != 0)
    }

    /// Whether that gave something new.
    pub fn puts_in_hiding(&mut self, all: &[Id]) -> bool {
        let terms = self.tc.m.terms;
        let put = all.iter().copied().filter(|&n| self.put_for(n).is_some());
        let put = Vec::from_iter(put);
        let masks = put.iter().map(|&n| terms.mask(self.s.graph[n].term));
        let named = masks.fold((0, false), |all, it| (all.0 | it, all.1 || it == 0));
        if put.is_empty() {
            return false;
        }
        // (the forms of a call that was written anew come again from what was written)
        let (mut done, mut served, mut gained) = (Map::default(), Set::default(), false);
        for &n in all {
            let it = &self.s.graph[n];
            let call = matches!(self.tc.m.node(terms.head_of(it.term)), Node::Def(..));
            let shows = |form: Id| {
                let record = matches!(self.s.graph[form].shape, Shape::Rec(_));
                form != n && (record || self.hides_one_of(form, named))
            };
            let due = !served.contains(&n) && call && it.whole && it.normal.is_some_and(shows);
            let work = |cc: &mut Self| cc.put_into_any(n, &mut done);
            let made = match due.then(|| self.on_share(Bound::ConstructorsPutIn, work)) {
                Some(None) => break,
                made => made.flatten().flatten(),
            };
            gained |= made.is_some();
            if made.is_some() || served.contains(&n) {
                served.extend(self.opened(n));
            }
        }
