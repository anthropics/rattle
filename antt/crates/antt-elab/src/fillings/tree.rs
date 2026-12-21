// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Whether two kernel items are the same tree, however each shares its subterms.
//!
//! The items' content hashes say it of whole items (`antt_text::digest::hash_term`), by a walk of their
//! own for each root. Here each node has a digest, worked out once for all the terms that hold it.
//! Printed text can say too, but is exponentially long where a term shares much.
//!
//! A [`TreeDigest`] is SHA-256 of a node's record in that module's encoding (a tag for its form, its
//! indices, field names, levels and literals, the NAMES of the items it refers to, no binder's name)
//! with each child's digest where that module writes the child's stream. Short of a collision, two
//! terms have one digest exactly if they are the same tree up to binders' names, in whichever
//! sessions they stand. A name says nothing of what the item named is: compare that item too.
//!
//! A record that left something out would make two different items read the same. So each record and
//! each item's message has one writer here, and `tree/tests.rs` reads what the same writers write as
//! that module's streams, back-references and all, and holds that to its digests.
//!
//! No recursion and no budget, but in [`Walk::definition_as_meant`]: time and memory are linear in nodes that the session already holds.

use crate::elab::termmap::{self, Steps as _};
use crate::hash::{Map, Set};
use antt_terms::data::{DataDecl, Face};
use antt_terms::globals::{Def, DefBody};
use antt_terms::level::Level;
use antt_terms::record::RecordDecl;
use antt_terms::syntax::{Args, DefId, Fields, LevelArgs, Terms, Tm, TmId};
use antt_terms::{Globals, StackBudget};
use antt_text::digest::RefNames;
use antt_text::hash::{Digest, Sha256};
use std::borrow::Cow;

#[cfg(test)]
#[allow(
    clippy::disallowed_methods,
    clippy::disallowed_fields,
    reason = "a test reads what it likes"
)]
mod tests;

/// The digest of a term, or of an item, as a tree (see the module). Not one of the hashes of `antt_text::digest`,
/// which are of other bytes: the type keeps the two apart.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct TreeDigest(Digest);

/// The name under which a reference to a DEFINITION is read, given its kernel name. (Sorts,
/// constructors, records and fields are read under their own.) For the auxiliaries that the
/// elaborator numbers by metavariable (`f.@12`), whose numbers any edit moves.
///
/// It must send no two definitions of a session to one name, or references to the two read alike.
pub type Renaming<'a> = dyn for<'n> Fn(&'n str) -> Cow<'n, str> + 'a;

/// The [`Renaming`] that leaves every name as it is.
pub fn unrenamed(name: &str) -> Cow<'_, str> {
    Cow::Borrowed(name)
}

/// The tree digests of one session's terms under one renaming, each node's worked out once.
pub struct Walk<'a> {
    source: Source<'a>,
    /// the digest of every node met so far
    known: Map<TmId, TreeDigest>,
}

impl<'a> Walk<'a> {
    pub fn new(g: &'a Globals, rename: &'a Renaming<'a>) -> Walk<'a> {
        Walk::over(g.terms(), g, rename)
    }

    /// [`Walk::new`] for any arena and any way of naming what its terms refer to.
    pub fn over(ts: &'a Terms, names: &'a dyn RefNames, rename: &'a Renaming<'a>) -> Walk<'a> {
        Walk {
            source: Source { ts, names, rename },
            known: Map::new(),
        }
    }

    /// [`Walk::over`], going on from what an earlier walk over the same arena, names and renaming had worked out
    /// ([`Walk::into_known`]).
    pub fn resumed(
        ts: &'a Terms,
        names: &'a dyn RefNames,
        rename: &'a Renaming<'a>,
        known: Map<TmId, TreeDigest>,
    ) -> Walk<'a> {
        Walk {
            source: Source { ts, names, rename },
            known,
        }
    }

    /// The digest of every node met so far, for [`Walk::resumed`].
    pub fn into_known(self) -> Map<TmId, TreeDigest> {
        self.known
    }

    /// A record type's fields: how many, and each one's name and type.
    pub fn fields(&mut self, fs: Fields) -> TreeDigest {
        let mut m = Parts::default();
        m.fields(self.source.ts, fs);
        self.message(&m)
    }

    /// The digest of the term at `root`.
    pub fn term(&mut self, root: TmId) -> TreeDigest {
        let mut record = Parts::default();
        // No recursion: a term is as deep as its source nests. The last entry is hashed once all its
        // children are; until then they are put after it.
        let mut todo = vec![root];
        while let Some(&t) = todo.last() {
            if self.known.contains_key(&t) {
                todo.pop();
                continue;
            }
            record.clear();
            self.source.node(t, &mut record);
            let before = todo.len();
            todo.extend(record.terms().filter(|k| !self.known.contains_key(k)));
            if todo.len() == before {
                self.known.insert(t, record.digest(&self.known));
                todo.pop();
            }
        }
        self.known[&root]
    }

    /// A definition: its level arity, its type, and its body or that it has none. Not its name.
    pub fn definition(&mut self, d: &Def) -> TreeDigest {
        let mut m = Parts::default();
        def_interface(d, &mut m);
        def_body(d, &mut m);
        self.message(&m)
    }

    /// [`Self::definition`], but for what turns on whether antt found a term or read it: a `let`'s value counts as its variable, there with its own `let`s put in, an ascription as its term, a system
    /// whose rows, but for `[ ]`, are one term as that term (not a boundary), a system in a row as its own row at that face, `r = r` as `⊤`, `0 = 1` as `⊥`, `r = s` as `s = r`, `(let x = a in f) b` as `let x = a in f b`, an ascribed λ at arguments that it names as its body with these put in, and a definition among `values` as its value.
    /// It recurses, and a part under several `let`s is gone into under each; where that takes too long, all counts as it stands.
    pub fn definition_as_meant(
        &mut self,
        d: &Def,
        values: &Map<DefId, TmId>,
        stack: StackBudget,
    ) -> TreeDigest {
        let (ts, mut m) = (self.source.ts, Parts::default());
        def_interface(d, &mut m);
        def_body(d, &mut m);
        let roots = Vec::from_iter(m.terms());
        let (mut any, mut nodes) = (false, 1024);
        ts.for_each_reachable(&roots, |_, node| {
            any |= matches!(
                node,
                Tm::Let(..) | Tm::The(..) | Tm::Sys(_) | Tm::CofTop | Tm::CofBot | Tm::CofEq(..)
            ) || matches!(node, Tm::Def(d, _) if values.contains_key(&d));
            nodes += 1;
        });
        let all = |steps: &mut _| {
            let mut through = ThroughLets {
                source: self.source,
                values,
                steps,
                rows: vec![(0, Stands::Bound(0))],
                numbers: Map::new(),
                loose: Map::new(),
                put_in: false,
                named: Set::new(),
                known: Map::new(),
            };
            Vec::from_iter(roots.iter().map(|&t| through.term(t, (0, 0))))
        };
        let all = |_: &mut _| termmap::visiting_at_most(stack, 64 * nodes, all);
        match any.then(|| termmap::outside_a_task(stack, all)) {
            Some(Ok(Some(all))) => m.digest_of(&all),
            _ => self.message(&m),
        }
    }

    /// A data declaration: all that its content hash (`antt_text::digest`) covers.
    pub fn data(&mut self, d: &DataDecl) -> TreeDigest {
        let mut m = Parts::default();
        data(d, &mut m);
        self.message(&m)
    }

    /// A record declaration: all that its content hash covers.
    pub fn record(&mut self, r: &RecordDecl) -> TreeDigest {
        let mut m = Parts::default();
        record(self.source.ts, r, &mut m);
        self.message(&m)
    }

    /// The digest of an item's message, its roots' digests at their places.
    fn message(&mut self, m: &Parts) -> TreeDigest {
        for root in m.terms() {
            self.term(root);
        }
        m.digest(&self.known)
    }
}

/// What the variables around a term stand for: the number of the innermost one's row.
type Around = u32;

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum Stands {
    /// how many variables are bound outside it, those of `let`s apart
    Bound(u32),
    Value(TmId, Around),
    /// with the body of its λ
    Argument(TmId, Around, TmId),
}

/// Digests of terms in which the variable of a `let` is its value.
struct ThroughLets<'a, 's> {
    source: Source<'a>,
    values: &'s Map<DefId, TmId>,
    steps: &'s mut termmap::Bounded,
    /// each with the one further out; the first stands for none
    rows: Vec<(Around, Stands)>,
    numbers: Map<(Around, Stands), Around>,
    /// one more than the greatest free index
    loose: Map<TmId, u32>,
    /// the walk is in a value that stands for its variable
    put_in: bool,
    /// the rows that a variable has named
    named: Set<Around>,
    known: Map<(TmId, Around, u32, bool), TreeDigest>,
}

impl ThroughLets<'_, '_> {
    /// How many variables the node binds over its part of that number.
    fn over(&self, t: TmId, k: usize) -> u32 {
        match self.source.ts.get(t) {
            Tm::Let(..) => u32::from(k == 2),
            Tm::Pi(..) | Tm::LamP(..) => u32::from(k == 1),
            Tm::RecTy(_) => k as u32,
            Tm::Lam(..) | Tm::Bind(..) | Tm::ILam(..) | Tm::CLam(..) => 1,
            Tm::Ext(..) | Tm::ExtLam(..) => 1,
            _ => 0,
        }
    }

    fn loose(&mut self, t: TmId) -> u32 {
        if let Tm::Var(i) = self.source.ts.get(t) {
            return i.0 + 1;
        }
        if let Some(&known) = self.loose.get(&t) {
            return known;
        }
        self.steps.probe();
        let mut record = Parts::default();
        self.source.node(t, &mut record);
        let each = |(k, part)| self.loose(part).saturating_sub(self.over(t, k));
        let most = record.terms().enumerate().map(each).max().unwrap_or(0);
        self.loose.insert(t, most);
        most
    }

    fn under(&mut self, around: Around, it: Stands) -> Around {
        let rows = &mut self.rows;
        *self.numbers.entry((around, it)).or_insert_with(|| {
            rows.push((around, it));
            rows.len() as u32 - 1
        })
    }

    /// Of the application `t`, with `f` for its function and the argument `x` put under the `let`s of `f`.
    fn applied(&mut self, (t, f): (TmId, TmId), at: (Around, u32), x: TreeDigest) -> TreeDigest {
        self.steps.step();
        let mut record = Parts::default();
        let Tm::Let(_, ty, value, body) = self.source.ts.get(f) else {
            self.source.node(t, &mut record);
            return record.digest_of(&[self.term(f, at), x]);
        };
        let inner = (self.under(at.0, Stands::Value(value, at.0)), at.1);
        if self.put_in {
            return self.applied((t, body), inner, x);
        }
        self.source.node(f, &mut record);
        let [ty, value] = [ty, value].map(|it| self.term(it, at));
        record.digest_of(&[ty, value, self.applied((t, body), inner, x)])
    }

    /// What the definition `t` counts as, at its levels.
    fn value_of(&mut self, t: TmId) -> Option<TmId> {
        let ts = self.source.ts;
        let Tm::Def(d, levels) = ts.get(t) else {
            return None;
        };
        let value = *self.values.get(&d)?;
        let levels = Vec::from_iter((0..levels.len()).map(|k| ts.level_arg(levels, k)));
        Some(termmap::at_levels(ts, self.steps, value, &levels))
    }

    /// Of a λ at no more arguments than it binds: an ascribed one that names them all, or a definition's value.
    fn reduced(&mut self, mut t: TmId, (around, depth): (Around, u32)) -> Option<TreeDigest> {
        let (ts, mut arguments) = (self.source.ts, Vec::new());
        while let Tm::App(f, x) = ts.get(t) {
            arguments.push(x);
            t = f;
        }
        let (mut body, ascribed) = match ts.get(t) {
            Tm::The(_, body) => (body, true),
            _ => (self.value_of(t)?, false),
        };
        let (mut inner, mut rows) = (around, Vec::new());
        for x in arguments.into_iter().rev() {
            let Tm::Lam(_, rest) = ts.get(body) else {
                return None;
            };
            (body, inner) = (rest, self.under(inner, Stands::Argument(x, around, rest)));
            rows.push(inner);
        }
        rows.retain(|_| ascribed);
        (0..rows.len() as u32)
            .all(|k| self.writes(body, k))
            .then_some(())?;
        let digest = self.term(body, (inner, depth));
        rows.iter()
            .all(|it| self.named.contains(it))
            .then_some(digest)
    }

    /// Whether the variable of that index stands in `t`.
    fn writes(&mut self, t: TmId, index: u32) -> bool {
        let (mut todo, mut seen) = (vec![(t, index)], Set::new());
        while let Some((t, index)) = todo.pop() {
            if self.loose(t) > index && seen.insert((t, index)) {
                self.steps.step();
                if matches!(self.source.ts.get(t), Tm::Var(i) if i.0 == index) {
                    return true;
                }
                self.source.ts.push_children_under(t, index, &mut todo);
            }
        }
        false
    }

    fn stands(&mut self, i: u32, around: Around) -> Stands {
        let row = (0..i).fold(around, |at, _| self.rows[at as usize].0);
        self.named.insert(row);
        self.rows[row as usize].1
    }

    /// Of a system whose rows are one term, but for those that are `[ ]`.
    fn the_one_row(&mut self, t: TmId, at: (Around, u32)) -> Option<TreeDigest> {
        let ts = self.source.ts;
        let Tm::Sys(rows) = ts.get(t) else {
            return None;
        };
        let holds = |k: &usize| !matches!(ts.get(ts.arg(rows, *k)), Tm::Sys(it) if it.is_empty());
        let mut each = ((1..rows.len()).step_by(2).filter(holds))
            .map(|k| self.row(ts.arg(rows, k - 1), ts.arg(rows, k), at));
        let first = each.next()?;
        each.all(|it| it == first).then_some(first)
    }

    /// Of the row `t` at `face`.
    fn row(&mut self, face: TmId, t: TmId, at: (Around, u32)) -> TreeDigest {
        self.steps.step();
        let ts = self.source.ts;
        if let Tm::Sys(_) = ts.get(t) {
            let again = |it: &(TmId, TmId)| self.term(it.0, at) == self.term(face, at);
            if let Some((_, row)) = ts.sys_parts(t).into_iter().find(again) {
                return self.row(face, row, at);
            }
        }
        (self.the_one_row(t, at)).unwrap_or_else(|| self.term(t, at))
    }

    fn term(&mut self, t: TmId, (around, depth): (Around, u32)) -> TreeDigest {
        let (around, depth) = if self.loose(t) == 0 {
            (0, 0)
        } else {
            (around, depth)
        };
        if let Some(&known) = self.known.get(&(t, around, depth, self.put_in)) {
            return known;
        }
        self.steps.step();
        let ts = self.source.ts;
        let (node, mut record, mut parts) = (ts.get(t), Parts::default(), Vec::new());
        match node {
            Tm::Var(i) => match self.stands(i.0, around) {
                Stands::Argument(x, there, _) => return self.term(x, (there, depth)),
                Stands::Value(value, there) => {
                    let before = std::mem::replace(&mut self.put_in, true);
                    let digest = self.term(value, (there, depth));
                    self.put_in = before;
                    return digest;
                }
                Stands::Bound(outside) => {
                    record.u8(1);
                    record.u32(depth - 1 - outside);
                }
            },
            Tm::The(_, it) => return self.term(it, (around, depth)),
            Tm::Let(_, _, value, body) if self.put_in => {
                let inner = self.under(around, Stands::Value(value, around));
                return self.term(body, (inner, depth));
            }
