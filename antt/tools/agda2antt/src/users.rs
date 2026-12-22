

















                    users.remove(q);
                .clone()
                .cloned()
                .collect(),
                .filter(|q| users.contains(*q))
                .find(|q| &*q.text == text)
                .iter()
                .iter()
                .order
                .unwrap_or_else(|| panic!("no entry {text}"))
                if let Some(users) = self.of.get_mut(&g) {
                out.insert(f.clone());
                }
            .collect();
            .get(g)
            .iter()
            .map(|q| lib.order.iter().position(|o| o == q).unwrap())
            .map(|users| users.iter().cloned().collect())
            .unwrap_or_default()
            _ => {}
            args(xs, out);
            args(xs, out);
            clauses.iter().for_each(|c| heads_of_clause(c, out));
            for g in old {
            heads_of_term(&a.value, out);
            heads_of_term(b, out);
            if !out.contains(f) {
            lib.order
            None => Vec::new(),
            Pattern::Con(_, ps) => ps.iter().for_each(|a| pattern(&a.value, out)),
            Pattern::Dot(t) => heads_of_term(t, out),
            return;
            self.of.entry(g.clone()).or_default().insert(q.clone());
            Some(users) => lib
            users.refresh(lib, q);
            }
            }
        // v is 'get b0' at the type ℕ
        // v is given b0's entry, which mentions neither get nor b0
        assert!(!users.any_order(&b0).contains(&v));
        assert!(!users.any_order(&get).contains(&v));
        assert!(lib.order.iter().all(|g| !users.any_order(g).contains(&v)));
        assert!(places.windows(2).all(|w| w[0] < w[1]));
        assert!(users.in_order(&lib, &b0).contains(&v));
        assert!(users.in_order(&lib, &get).contains(&v));
        cs.iter().for_each(|c| heads_of_clause(c, out));
        for g in &heads {
        for q in lib.entries.keys() {
        heads_of_entry(e, &mut heads);
        heads_of_term(b, out);
        if let Some(old) = self.read.remove(q) {
        let b0 = named(&lib, "UseInnerOpen.b0");
        let get = named(&lib, "Boxes.Box.get");
        let listed = users.in_order(&lib, &get);
        let mut heads = HashSet::new();
        let mut lib = Library::parse(DUMP).unwrap();
        let mut users = Users::default();
        let mut users = Users::of_library(&lib);
        let named = |lib: &Library, text: &str| -> QName {
        let other = lib.entries[&b0].clone();
        let places: Vec<usize> = listed
        let Some(e) = lib.entries.get(q) else {
        let v = named(&lib, "UseInnerOpen.v");
        lib.entries.insert(v.clone(), other);
        lib.entries.remove(&v);
        match p {
        match self.of.get(g) {
        self.of
        self.read.get(f).into_iter().flatten()
        self.read.get(f).is_some_and(|heads| heads.contains(g))
        self.read.insert(q.clone(), heads);
        Term::Def(f, xs) => {
        Term::Lam(_, _, b) => heads_of_term(b, out),
        Term::PatLam(clauses, xs) => {
        Term::Pi(a, _, b) => {
        Term::Sort(_) | Term::Lit(_) | Term::Unknown => {}
        Term::Sort(Sort::Set(l) | Sort::Prop(l)) => heads_of_term(l, out),
        Term::Var(_, xs) | Term::Con(_, xs) | Term::Meta(_, xs) => args(xs, out),
        users
        users.refresh(&lib, &v);
        users.refresh(&lib, &v);
        xs.iter().for_each(|a| heads_of_term(&a.value, out));
        }
        }
        }
        }
        }
        }
        }
        }
        };
        };
    #[test]
    /// Call after entry q was written, added or removed: reads it again, or forgets it if gone.
    /// Does entry f mention g?
    /// for each entry, what it mentioned when it was last read
    /// for each name, the entries with a Term::Def of it in their type or clauses
    /// The entries of the library's order that mention g, in that order.
    /// The entries that mention g (g itself among them if it does), in no order.
    /// What entry f mentions, in no order.
    c.pats.iter().for_each(|p| pattern(&p.value, out));
    c.tel.iter().for_each(|b| heads_of_term(&b.ty, out));
    const DUMP: &str = include_str!("../fixtures/copies/dumps/UseInnerOpen.dump");
    fn an_entry_written_again_is_listed_under_what_it_mentions_now() {
    fn pattern(p: &Pattern, out: &mut HashSet<QName>) {
    heads_of_term(&e.ty, out);
    if let Defn::Function(cs) = &e.defn {
    if let Some(b) = &c.body {
    let args = |xs: &Args, out: &mut HashSet<QName>| {
    match t {
    of: HashMap<QName, HashSet<QName>>,
    pub fn any_order(&self, g: &QName) -> Vec<QName> {
    pub fn in_order(&self, lib: &Library, g: &QName) -> Vec<QName> {
    pub fn mentioned_by(&self, f: &QName) -> impl Iterator<Item = &QName> {
    pub fn mentions(&self, f: &QName, g: &QName) -> bool {
    pub fn of_library(lib: &Library) -> Users {
    pub fn refresh(&mut self, lib: &Library, q: &QName) {
    read: HashMap<QName, HashSet<QName>>,
    use super::*;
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
    };
#[cfg(test)]
#[derive(Default)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//!
//! A pass that moves or takes apart one function's arguments must visit every call of it. Asking
//! function, which costs the number of functions times the number of entries.
//! here for the entries that mention it costs less than walking the whole library once for each
//! Which entries mention which definitions.
/// clauses' telescopes, dot patterns and bodies. Constructors and projection patterns do not count.
/// Every name at the head of a Term::Def in an entry: in its type and, for a function, in its
fn heads_of_clause(c: &Clause, out: &mut HashSet<QName>) {
impl Users {
mod tests {
pub struct Users {
pub(crate) fn heads_of_entry(e: &Entry, out: &mut HashSet<QName>) {
pub(crate) fn heads_of_term(t: &Term, out: &mut HashSet<QName>) {
type Args = [Arg<Rc<Term>>];
use crate::emit::Library;
use crate::syntax::{Arg, Clause, Defn, Entry, Pattern, QName, Sort, Term};
use std::collections::{HashMap, HashSet};
use std::rc::Rc;
}
}
}
}
}
}
