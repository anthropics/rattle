// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The `let`s of a context that a reading writes by their variables.

use super::calls::Asked;
use super::read::{At, Frame, How, Q, Reader, Spine, Unfolding};
use super::simplified::{STATEMENT_STEPS, words};
use crate::hash::Map;
use antt_terms::syntax::{Ix, Name, Tm, TmId};
use antt_text::readback::Stands;
use antt_values::{Kind, Scope, Tag, Val, View};
use std::cell::RefCell;

/// About a line.
const LONG_VALUE: usize = 32;
const FIELDS_DEEP: usize = 3;
const MOST_PARTS: usize = 4096;

/// The level of a `let`, and the fields that lead to a part of its value.
type PartOfALet = (u32, Vec<Name>);

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum Listed {
    Value(Val),
    /// a digest of the spine that a `let`'s value is: what begins with it is written from the variable, `p.n` for `(f x).n`
    Spine(u64),
}

/// A mention of a `let` is the cell that it put into the environment, or what that came to. A value that is listed stands only where the variable could, at its type.
#[derive(Default)]
pub(crate) struct Lets {
    listed: Map<Listed, Vec<PartOfALet>>,
    by_level: Vec<Vec<Listed>>,
    spines: usize,
    fields_met: Vec<usize>,
    /// the cells that are named under no binder of the form, if at all
    at_the_root: Map<Val, bool>,
    /// of a value that can stand at several types, that of its variable
    types: Map<Val, Val>,
}

impl Lets {
    fn add(&mut self, key: Listed, part: PartOfALet) {
        let level = part.0 as usize;
        if self.by_level.len() <= level {
            self.by_level.resize_with(level + 1, Vec::new);
        }
        self.spines += usize::from(matches!(key, Listed::Spine(_)));
        self.by_level[level].push(key);
        self.listed.entry(key).or_default().push(part);
    }

    fn list(&mut self, v: Val, part: PartOfALet) {
        if v.tag() > Tag::Lit {
            self.add(Listed::Value(v), part);
        }
    }

    pub(super) fn list_at(&mut self, v: Val, ty: Option<Val>, part: PartOfALet) {
        ty.inspect(|&ty| _ = self.types.entry(v).or_insert(ty));
        self.list(v, part);
    }

    /// Drops the `let`s at this level and above.
    pub(crate) fn leave_from(&mut self, level: u32) {
        let from = self.by_level.len().min(level as usize);
        self.fields_met.truncate(level as usize);
        for key in self.by_level.drain(from..).flatten() {
            self.spines -= usize::from(matches!(key, Listed::Spine(_)));
            if let Some(parts) = self.listed.get_mut(&key) {
                parts.retain(|part| part.0 < level);
                if parts.is_empty() {
                    self.listed.remove(&key);
                }
            }
        }
    }

    pub(crate) fn is_empty(&self) -> bool {
        self.listed.is_empty()
    }
}

/// The `let`s that one reading names: those of whose levels `fit` says yes.
#[derive(Clone, Copy)]
pub(crate) struct LetsHere<'a> {
    pub(crate) lets: &'a Lets,
    pub(crate) fit: &'a dyn Fn(u32) -> bool,
}

impl<'a> LetsHere<'a> {
    fn all(lets: &'a Lets) -> Self {
        LetsHere {
            lets,
            fit: &|_| true,
        }
    }

    /// A name goes before a projection, and an outer `let` before an inner one.
    fn under(&self, key: Listed) -> Option<&'a PartOfALet> {
        let fitting = (self.lets.listed.get(&key)?.iter()).filter(|part| (self.fit)(part.0));
        fitting.min_by_key(|(x, fields)| (fields.len(), *x))
    }
}

/// The variables whose mentions a reading leaves to its caller.
pub(crate) struct ByPlaces<'a> {
    pub(crate) levels: std::ops::Range<u32>,
    /// whether two types are one, each a graph over the given number of variables
    pub(crate) alike: &'a dyn Fn([TmId; 2], u32) -> bool,
    /// What is written for a mention, given the variable's level, the number of variables around the mention, and whether its place asks for the variable's own type. That is not found
    /// where the place tells no type, or the variable is applied, projected from or matched on.
    pub(crate) written: &'a dyn Fn(u32, u32, bool) -> TmId,
}

/// What a reading knows of its context's variables beyond their levels.
#[derive(Clone, Copy)]
pub(crate) enum Variables<'a> {
    OfLets(LetsHere<'a>),
    ByPlaces(&'a ByPlaces<'a>),
}

/// The written `let`s that a computed form may show by name.
pub(crate) struct LetsShown<'a> {
    lets: &'a Lets,
    /// for a line or a field, in which a `let` that computes to more than [`LONG_VALUE`] words keeps its name
    in_a_list: bool,
    /// Whether the name is shown. `None` while that value is read.
    named: RefCell<Map<PartOfALet, Option<bool>>>,
}

impl<'a> LetsShown<'a> {
    pub(crate) fn new(lets: &'a Lets, in_a_list: bool) -> Self {
        let named = Default::default();
        LetsShown {
            lets,
            in_a_list,
            named,
        }
    }
}

type Reads<'a, 'r, 'h> = dyn Fn(&mut Reader<'r, 'h>, Q, How<'_>) -> TmId + 'a;

impl<'r, 'h> Reader<'r, 'h> {
    /// One digest for each beginning of a spine. Values with one digest are taken for one.
    fn digests(&self, s: &Spine) -> Vec<u64> {
        use std::hash::{Hash, Hasher};
        let mut so_far = antt_terms::store::FixedHasher::default();
        match self.reference(s.head) {
            Some((d, lv)) => (d, lv.levels()).hash(&mut so_far),
            None => s.head.hash(&mut so_far),
        }
        let with = |frame: &Frame| {
            match *frame {
                Frame::App(x) => x.hash(&mut so_far),
                Frame::Proj(f) => (1u8, f).hash(&mut so_far),
                Frame::ExtApp(it) | Frame::Elim(it) => {
                    (2u8, self.m.aux(it), self.m.parts(it).from(1).to_vec()).hash(&mut so_far);
                }
            }
            so_far.finish()
        };
        s.frames.iter().map(with).collect()
    }

    /// The `let`s at these levels, each brought to a head form, with their parts.
    pub(crate) fn lets_at(&mut self, env: Scope, levels: &[u32]) -> Option<Lets> {
        let mut lets = Lets::default();
        for &level in levels {
            let v = self.m.at_level(env, level);
            let early = self.as_computed(v, drop) == v;
            self.list_a_let(&mut lets, (level, v), [true; 3]);
            // (what can stand for something else is named only where it was read before it was computed)
            let head_form = Listed::Value(self.force(v).v);
            if !lets.listed.contains_key(&head_form) && self.m.kind_of(v) == Some(Kind::Thunk) {
                lets.at_the_root.insert(v, early);
            }
        }
        (!lets.is_empty()).then_some(lets)
    }

    /// Lists the entry `v` of the `let` at `level` as far as it has been computed; with `computes`, up to its head form. With `parts`, the fields of its record and what begins with its
    /// value are written from the variable too; with `data`, the constructor that it comes to.
    pub(crate) fn list_a_let(
        &mut self,
        lets: &mut Lets,
        (level, v): (u32, Val),
        [computes, parts, data]: [bool; 3],
    ) {
        let mut todo = std::collections::VecDeque::from([(v, Vec::new())]);
        lets.fields_met.resize(
            level as usize + 1,
            lets.fields_met.last().copied().unwrap_or(0),
        );
        while let Some((v, fields)) = todo.pop_front() {
            self.step();
            let head_form = (computes && fields.is_empty()).then(|| self.force(v).v);
            let so_far = self.as_computed(v, |it| lets.list(it, (level, fields.clone())));
            let v = head_form.unwrap_or(so_far);
            let spine = (v.neutral() && v.tag() != Tag::Cell).then(|| self.spine(v));
            // (not what can stand for something else, or at another type)
            let its_own = match (self.m.view(v), &spine) {
