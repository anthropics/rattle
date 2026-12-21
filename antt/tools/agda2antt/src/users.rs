// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Which entries mention which definitions.
//!
//! A pass that moves or takes apart one function's arguments must visit every call of it. Asking
//! here for the entries that mention it costs less than walking the whole library once for each
//! function, which costs the number of functions times the number of entries.

use std::collections::{HashMap, HashSet};

use std::rc::Rc;

use crate::emit::Library;
use crate::syntax::{Arg, Clause, Defn, Entry, Pattern, QName, Sort, Term};

type Args = [Arg<Rc<Term>>];

#[derive(Default)]
pub struct Users {
    /// for each name, the entries with a Term::Def of it in their type or clauses
    of: HashMap<QName, HashSet<QName>>,
    /// for each entry, what it mentioned when it was last read
    read: HashMap<QName, HashSet<QName>>,
}

impl Users {
    pub fn of_library(lib: &Library) -> Users {
        let mut users = Users::default();
        for q in lib.entries.keys() {
            users.refresh(lib, q);
        }
        users
    }

    /// Call after entry q was written, added or removed: reads it again, or forgets it if gone.
    pub fn refresh(&mut self, lib: &Library, q: &QName) {
        if let Some(old) = self.read.remove(q) {
            for g in old {
                if let Some(users) = self.of.get_mut(&g) {
                    users.remove(q);
                }
            }
        }
        let Some(e) = lib.entries.get(q) else {
            return;
        };
        let mut heads = HashSet::new();
        heads_of_entry(e, &mut heads);
        for g in &heads {
            self.of.entry(g.clone()).or_default().insert(q.clone());
        }
        self.read.insert(q.clone(), heads);
    }

    /// Does entry f mention g?
    pub fn mentions(&self, f: &QName, g: &QName) -> bool {
        self.read.get(f).is_some_and(|heads| heads.contains(g))
    }

    /// What entry f mentions, in no order.
    pub fn mentioned_by(&self, f: &QName) -> impl Iterator<Item = &QName> {
        self.read.get(f).into_iter().flatten()
    }

    /// The entries that mention g (g itself among them if it does), in no order.
    pub fn any_order(&self, g: &QName) -> Vec<QName> {
        self.of
            .get(g)
            .map(|users| users.iter().cloned().collect())
            .unwrap_or_default()
    }

    /// The entries of the library's order that mention g, in that order.
    pub fn in_order(&self, lib: &Library, g: &QName) -> Vec<QName> {
        match self.of.get(g) {
            Some(users) => lib
                .order
                .iter()
                .filter(|q| users.contains(*q))
                .cloned()
                .collect(),
            None => Vec::new(),
        }
    }
}

/// Every name at the head of a Term::Def in an entry: in its type and, for a function, in its
/// clauses' telescopes, dot patterns and bodies. Constructors and projection patterns do not count.
