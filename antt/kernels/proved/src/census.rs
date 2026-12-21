



                    .extend((!shelved).then_some((k / 6) as u32));
                ..Census::default()
                absent,
                continue;
                it.absent += 1;
                it.without_a_body
                let shelved = advice::door::shelf_place(row).is_some();
            ..Census::default()
            .iter()
            .map(|&(table, id)| key([DEF, DATA, RECORD][usize::from(table)], id.into()));
            if !met.insert(k) {
            if tag(row) == NONE {
            let (row, below) = (stored(&t.session.g.pages, k), stored(&t.session.order, k));
            let absent = items.len();
            on_trust: t.items.trusted,
            return Census {
            todo.extend((0..len(below)).map(|i| aux(kid(below, i))));
            }
            }
            } else if k == key(DEF, k / 6) && tag(row) == LIST && tag(kid(row, 1)) == NONE {
            };
        it
        it.without_a_body.sort_unstable();
        let (mut todo, mut met) = (Vec::from_iter(asked.chain(sorts)), Met::default());
        let asked = items
        let mut it = Census {
        let Some(shared) = &self.0 else {
        let sorts = t.items.sorts.into_iter().flatten().map(|id| key(DATA, id));
        let t = shared.lock();
        while let Some(k) = todo.pop() {
        }
        };
        };
    /// `items`: by table and id, as on the wire.
    /// how many of the items the kernel does not have
    /// how many parts of the session came on trust
    /// the definitions with no body among the items and all that they rest on, in order
    pub absent: usize,
    pub fn census(&self, items: &[(u8, u32)]) -> Census {
    pub on_trust: usize,
    pub without_a_body: Vec<u32>,
    }
#[derive(Debug, Default, PartialEq, Eq)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! Whether items meet the premises of the theorems (`Cone` and `AxiomFree` in the proof). Not proved.
impl Kernel {
pub struct Census {
type Met = HashSet<u64, std::hash::BuildHasherDefault<advice::cof::Mix>>;
use crate::*;
use std::collections::HashSet;
use store::{aux, kid, len, tag};
}
}
