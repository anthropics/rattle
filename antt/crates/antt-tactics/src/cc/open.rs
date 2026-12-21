// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Entries that leave something open. A term in sight that a side fits gives an instance, which is an equation like any other.
//! Nothing is solved until the goal's sides are joined.

use super::graph::{Id, Shape};
use super::laws::Not;
use super::means::{Came, MANNERS};
use super::proof::{Manner, Proof};
use super::shares::SMALL;
use super::told::{not_determined, quoted};
use super::{By, Cc, equation};
use crate::added::*;
use crate::list::{Entry, Is, Opened};
use crate::matcher::{Binds, Frame, Heads, HeldBack, Key, Last, LooksUp, Vars, lasts_may_fit};
use crate::motive::Pattern;
use crate::no::{Class, Part};
use crate::rw::open::{Open, settle};
use crate::{No, Res, Tc};
use antt_tree::call::For;
use antt_tree::finding::Kind;
use antt_values::{Binder, BlankId, FIRST_BLANK, Node, Set, Tm, Val};
use std::rc::Rc;

/// How many instances of one entry are taken.
pub const AT_MOST: usize = 16;
/// The steps for reading under binders and for looking instance arguments up.
const FOR_THE_WIDE_LOOK: u64 = 500_000;

/// An entry that waits.
pub struct Waits {
    entry: usize,
    /// all that its term leaves open, and those of them that a term may show
    open: Vec<Open>,
    pattern: Pattern,
    /// those that its type names: an instance has to show them all
    wanted: (Vec<Key>, Vec<u32>),
    /// no check or comparison waits in it, and it names no level that is open outside
    may_be_copied: bool,
    sides: Vec<Side>,
    /// its type, and that of its sides
    stated: Val,
    ty: Val,
}

/// A side that is a pattern.
struct Side {
    val: Val,
    heads: Option<Heads>,
    /// It is a call of a local definition, whose code may have copies: it comes last.
    local: bool,
}

#[derive(Clone)]
struct Instance {
    equation: u32,
    notes: Binds,
    /// the entry's type there
    stated: Val,
}

#[derive(Clone, Default)]
pub struct Instances {
    /// of each entry that waits, and whether more fitted than were taken
    found: Vec<(Vec<Instance>, bool)>,
    /// how many terms have been looked at, and those at which a short look was broken off
    sought: usize,
    put_off: Vec<Id>,
}

/// The entry, with the checks run that need not wait.
pub fn opened(tc: &mut Tc, it: &Entry) -> Res<Opened> {
    let entry = match &it.is {
        Is::Name(heads) => (heads.first()).and_then(|head| tc.named_opened(it.text, head)),
        Is::Where(_, Some(read)) | Is::Where(read, None) | Is::Term(read) => Some(tc.opened(read)),
    };
    let unusable = || No::new(Kind::DependsOnUnadmitted, Class::EntryUnusable, "", it.at);
    let mut entry = entry.ok_or_else(unusable)?;
    tc.give_units();
    // (no term shows what a text that has not been checked stands for)
    let shown = tc.open_blanks(entry.ty);
    let unchecked = |it: &(BlankId, For)| it.1 == For::Check && shown.contains(&it.0);
    settle(tc, &entry, entry.blanks.iter().any(unchecked))?;
    entry.ty = tc.determined(tc.cx, entry.ty).unwrap_or(entry.ty);
    Ok(entry)
}

impl Cc<'_, '_, '_> {
    fn not_determined(
        &mut self,
        entry: usize,
        what: &'static str,
        open: Result<BlankId, u32>,
    ) -> Box<No> {
        let it = &self.entries[entry];
        let at = self.tc.tree.at(it.text);
        not_determined(at, what, Part::Tm(self.tc.cx, it.term)).about(open)
    }

    /// Whether the entry, an equation with these ends, leaves something open. It is noted if so.
    pub fn waits(&mut self, entry: usize, (ends, ty): ([Val; 2], Val)) -> Res<bool> {
        if self.tc.m.open_blanks() == [0; 2] {
            return Ok(false);
        }
        let (it, tc) = (self.entries[entry].clone(), &mut *self.tc);
        let open = tc.left_open(it.term, &it, &[ends[0], ends[1], ty]);
        let sought = Vec::from_iter(
            open.iter()
                .copied()
                .filter(|it| it.stands != For::Recursion),
        );
        let mut pattern = tc.pattern_of(&sought, it.term);
        for p in it
            .levels
            .iter()
            .filter_map(|&l| Some(tc.m.terms.atom(l)?.0))
        {
            if tc.m.level_is_open(p) && !pattern.levels.contains(&p) {
                pattern.levels.push(p);
            }
        }
        if open.is_empty() && pattern.levels.is_empty() {
            let mut written = Vec::new();
            tc.m.every_open_in_term(it.term, &mut Set::default(), &mut written);
            if let Some(own) = (it.blanks.iter()).find(|it| written.contains(&Ok(it.0))) {
                return Err(self.not_determined(entry, "AnEntry", Ok(own.0)));
            }
            let Some(outside) = tc.first_open(tc.cx, it.ty) else {
                return Ok(false);
            };
            let (at, shown) = (tc.tree.at(it.text), Part::Val(tc.cx, it.ty));
            return Err(not_determined(at, "AnEntry", shown).about(outside));
        }
        let mut named = Vec::new();
        tc.m.every_open(it.ty, &mut Set::default(), &mut named);
        let keys = sought.iter().filter(|it| named.contains(&Ok(it.blank)));
        let levels = pattern.levels.iter().filter(|&&p| named.contains(&Err(p)));
        let wanted = (
            keys.map(|it| it.var.key).collect(),
            levels.copied().collect(),
        );
        let mut sides = Vec::new();
        for val in ends {
            let folded = tc.fold_calls(val);
            let bare = tc.spine(folded).is_some_and(|it| {
                let applied = |it: &Frame| matches!(it, Frame::App(_) | Frame::ExtApp(_));
                let key = tc.key_of(it.head);
                pattern.terms.iter().any(|it| Some(it.key) == key) && it.frames.iter().all(applied)
            });
            if !bare {
                let local = tc.called(folded).is_some_and(|d| tc.locals.contains(&d));
                let heads = tc.heads_within(Some(&pattern.terms), val);
                sides.push(Side { val, heads, local });
            }
        }
        let argument = |it: &Open| !matches!(it.stands, For::Check | For::Guard);
        let own = |&p: &u32| !(FIRST_BLANK..FIRST_BLANK + tc.outside.1).contains(&p);
        let may_be_copied = open.iter().all(argument) && pattern.levels.iter().all(own);
        let stated = it.ty;
        self.waiting.push(Rc::new(Waits {
            entry,
            open,
            pattern,
            wanted,
            may_be_copied,
            sides,
            stated,
            ty,
        }));
        self.s.instances.found.push(Default::default());
        Ok(true)
    }

    pub fn an_entry_waits(&self) -> bool {
        !self.waiting.is_empty()
    }

    pub fn has_waited(&self, entry: usize) -> bool {
        self.waiting.iter().any(|it| it.entry == entry)
    }

    pub fn an_entry_has_no_instance(&self) -> bool {
        self.s.instances.found.iter().any(|it| it.0.is_empty())
    }

    /// Those that still wait, each with its number.
    fn unsolved(&self) -> Vec<(usize, Rc<Waits>)> {
        let all = self.waiting.iter().cloned().enumerate();
        all.filter(|it| it.1.first_open(self.tc).is_some())
            .collect()
    }

    pub fn instances(&self) -> usize {
        self.s.instances.found.iter().map(|it| it.0.len()).sum()
    }

    /// The terms in sight from this one on, with the types of those that do not tell them.
    fn places(&mut self, from: usize) -> Vec<Id> {
        let mut n = from;
        while n < self.s.graph.len() {
            if !self.s.graph[Id(n as u32)].tells {
                self.type_of(Id(n as u32));
            }
            n += 1;
        }
        self.s.graph.ids().skip(from).collect()
    }

    /// Seeks instances among the terms that are new. Whether the sides are joined.
    pub fn seeks_instances(&mut self) -> bool {
        if !self.an_entry_waits() {
            return false;
        }
        let short = self.shares.small || self.s.instances.sought == 0;
        let mut places = self.places(self.s.instances.sought);
        self.s.instances.sought = self.s.graph.len();
        if !short {
            places.append(&mut self.s.instances.put_off);
            places.sort_unstable();
            places.dedup();
        }
        for (w, it) in self.unsolved() {
            for &n in &places {
                for side in it.sides.iter().filter(|it| !it.local) {
                    if self.s.instances.found[w].1 || !self.may_fit(side, n) {
                        continue;
                    }
                    let (cx, place) = (self.cx, self.place(n));
                    let vars = Vars::new(&it.pattern.terms, &it.pattern.levels, true);
                    let look = |tc: &mut Tc| {
                        let notes = tc.candidate(cx, vars, (side.val, it.ty), place)?;
                        it.borne_out(tc, cx, (side, place), notes)
                    };
                    match self.tc.a_look(if short { SMALL } else { u64::MAX }, look) {
                        Some(found) => _ = found.map(|found| self.has_an_instance(w, found)),
                        None => self.s.instances.put_off.push(n),
                    }
                }
            }
        }
        self.close()
    }

    fn place(&mut self, n: Id) -> (Val, Option<Val>) {
        let ty = self.ty(n);
        (self.val(n), (ty != Val::DEAD).then_some(ty))
    }

    /// A term that may still compute is held against a side that has a call of the same definition; what it comes to is in sight once it has been computed.
    fn may_fit(&mut self, side: &Side, n: Id) -> bool {
        let Some(heads) = &side.heads else {
            return true;
        };
        let fits_all = matches!(heads.last, Last::Any | Last::NoPattern);
        if let Shape::Con(c) = self.s.graph[n].shape {
            return !fits_all && lasts_may_fit(heads.last, Last::Con(c));
        }
        let v = self.val(n);
        if let Some(d) = self.tc.called(v) {
            return heads.defs.contains(&d) || heads.last == Last::UnderAProjection;
        }
        let place = self.tc.heads(None, v);
        let shared = place.defs.iter().any(|d| heads.defs.contains(d));
        heads.as_many_arguments(&place)
            && (shared || !fits_all && lasts_may_fit(heads.last, place.last))
    }

    /// Takes it for an equation, if it is new.
    fn has_an_instance(&mut self, w: usize, (notes, stated): (Binds, Val)) {
        let (it, cx) = (self.waiting[w].clone(), self.cx);
        let Some((ends, ty)) = equation(self.tc, cx, stated) else {
            return;
        };
        let written = ends.map(|it| self.written(it, ty));
        let (s, term) = (&mut self.s, self.entries[it.entry].term);
        let known = |it: &Instance| {
            s.equations[it.equation as usize]
                .sides
                .map(|n| s.graph[n].term)
                == written
        };
        if s.instances.found[w].0.iter().any(known) {
            return;
        }
        if s.instances.found[w].0.len() == AT_MOST {
            s.instances.found[w].1 = true;
            return;
        }
        let (copy, equation) = (self.copy(&it, &notes), self.s.equations.len() as u32);
        let by = By::Instance {
            entry: it.entry,
            copied: copy.is_some(),
        };
        let term = copy.unwrap_or_else(|| self.tc.m.shift(term, cx.depth - self.tc.cx.depth));
        // (it serves only where what was there before does not)
        self.s.classes.close(&self.s.graph);
        self.takes(term, (ends, ty), by);
        let new = Instance {
            equation,
            notes,
            stated,
        };
        self.s.instances.found[w].0.push(new);
    }

    /// The entry's term with the notes put in, if that leaves nothing open.
    fn copy(&mut self, it: &Waits, notes: &Binds) -> Option<Tm> {
        let (cx, outer, tc) = (self.cx, self.tc.cx, &mut *self.tc);
        (it.may_be_copied && notes.has_each_of(&it.pattern.levels)).then_some(())?;
        let mut found = Vec::new();
        for it in &it.open {
            found.push((it.blank, it.var.own, tc.reading(cx, notes.of(it.var.key)?)?));
        }
        let term = tc.m.zonk(outer, self.entries[it.entry].term);
        let term = tc.m.shift(term, cx.depth - outer.depth);
        let term = tc.m.rewrite(term, &mut |m, t, under| {
            let Node::Blank(b) = m.node(t) else {
                return (!m.terms.hole(t)).then_some(t);
            };
            let &(_, own, note) = found.iter().find(|it| it.0 == b)?;
            let note = m.shift(note, under + own);
            Some(m.out().lams(own, note))
        });
        let term = tc.with_levels(term, &notes.levels);
        let whole = tc.m.later_in(cx.env, term);
        (!tc.is_open(cx, whole)).then_some(term)
