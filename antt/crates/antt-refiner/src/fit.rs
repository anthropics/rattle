// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A call's telescope, and the match of its texts against types in hand: what the match forces is taken before a blank is made.
//!
//! The match refuses nothing. Where it cannot tell, it stops, blanks are made, and the unifier decides.

use crate::levels::UNMADE;
use crate::unify::Pair;
use crate::wait::Role;
use crate::{Cx, El, Out};
use antt_tree::Place;
use antt_tree::finding::{BlankOrigin, Thing};
use antt_tree::syntax::TmId;
use antt_values::level::{FIRST_BLANK, MAX_WRITTEN, MOST_PARAMETERS};
use antt_values::term::LEVEL;
use antt_values::view::Sort;
use antt_values::{
    BitSet, BlankId, ConId, DefId, Lenv, Level, Levels, Name, Node, Open, Scope, Tag, Tm, Val, View,
};

/// After so many failed matches in one call, failures are remembered.
const MISSES: i32 = 64;
/// The table is emptied at this size.
const KEPT_MISSES: usize = 1 << 17;
/// How often the type in hand is unfolded to reach the head that the text has.
const LAYERS: u32 = 16;

/// What stands at a place of the telescope.
#[derive(Clone, Copy)]
pub enum At {
    /// an implicit argument that is left out
    Omitted(Name),
    /// a part of the type that a constructor states
    Stated,
    Instance(Name),
    /// an instance argument for which the match has found what the types say
    Said(Name),
    /// a written `_`
    Blank(TmId),
    Text(TmId),
    /// a term in hand and its type
    Have(Out, Val),
    /// a text that was inferred: its type has still to meet the domain
    Owed(TmId, Out, Val),
    /// at the end of the spine: with the implicit place for whose sake it is put in
    Proof(Option<crate::skeleton::Implicit>),
    /// the match has found its value
    Found,
    Done(Tm),
}

#[derive(Clone, Copy)]
pub struct Slot {
    pub dom: Tm,
    pub is: At,
    /// the application up to the argument that is written here or next
    pub at: Place,
    /// the argument is given by its binder's name
    pub by_name: bool,
    /// it was found applied, or where unfolding would meet it so, and is written so
    pub applied: bool,
    /// of one that was found: the name that is left out, or the `_`
    pub was: Option<Result<Name, TmId>>,
    /// of an instance: a place that its type names, which was not known when it was last asked for
    pub lacks: Option<u32>,
}

/// The level arguments of a constant.
#[derive(Clone, Copy)]
pub struct LevelArgs {
    /// in place of one that is not known stands a level that nothing reads
    pub all: Levels,
    /// how many of the last ones the text leaves out
    pub left_out: u32,
    /// some parameter has a bound
    pub bounded: bool,
    /// they are those of a definition that is derived for the call's head
    pub derived: bool,
}

/// A telescope, as far as the text shows its binders. Its values lie in the run's list from `base` on.
pub struct Call {
    pub base: usize,
    /// where its slots begin in the run's list
    pub first: usize,
    pub len: usize,
    pub cod: Tm,
    /// holds len − 1 − p if the value at place p is not known
    pub unknown: BitSet,
    /// holds len − 1 − p if a later type names place p
    pub named: BitSet,
    /// the places at which an instance may be owed
    pub instances: BitSet,
    /// the places at which what stands may name a binder that a section or a short constructor takes after it
    pub sees: BitSet,
    pub levels: LevelArgs,
    /// the level arguments that are not known yet
    pub open: BitSet,
    /// where the run's list has them, if some are not known
    pub found: std::ops::Range<usize>,
    /// what the texts are read under; `stale`: a level has been found since
    pub scope: Scope,
    pub stale: bool,
    /// the level arguments that the text leaves out, and whether a blank has been made for one
    pub left_out: (BitSet, bool),
    /// how many places and levels have become known
    pub known: u32,
    /// rises when a level, or a place that a type names, gets a value
    pub tells: u32,
    /// what a walk to the goal needs, as in `named`; and the places whose domains have been read for that
    pub walked: Option<(BitSet, BitSet)>,
    /// the places for which a question has needed an unknown, each after those that its type names; and the levels
    pub stand_ins: (Vec<(usize, BlankId)>, BitSet),
    /// failed matches, counted up to `MISSES`; negative while remembering is off
    pub misses: i32,
    pub head: Thing,
    pub head_at: Place,
    /// how many blanks and level blanks there were before it
    pub born: [u32; 2],
    pub con: Option<ConId>,
    /// it is short of fields, and so a function
    pub short: bool,
    /// the kernel finds the result's type from the term, as far as it is compared with a goal
    pub states: bool,
    /// how many places the parameters of the blocks around take
    pub blocks: u32,
}

impl Call {
    /// The index of place p under all places, and the place of an index.
    #[inline]
    pub fn index(&self, p: usize) -> usize {
        self.len - 1 - p
    }

    #[inline]
    pub fn is_known(&self, p: usize) -> bool {
        !self.unknown.has(self.index(p))
    }

    #[inline]
    pub fn is_named(&self, p: usize) -> bool {
        self.named.has(self.index(p))
    }
}

/// Where a text stands: under so many places, and so many binders of its own, which it does not name. The match opens no binder.
#[derive(Clone, Copy)]
struct Under(usize, u32);

impl<'h> El<'_, 'h> {
    pub fn slot(&self, c: &Call, p: usize) -> Slot {
        self.calls.slots[c.first + p]
    }

    pub fn slot_is(&mut self, c: &Call, p: usize, is: At) {
        self.calls.slots[c.first + p].is = is;
    }

    pub fn value_at(&self, c: &Call, p: usize) -> Val {
        self.calls.values[c.base + p]
    }

    pub fn know(&mut self, c: &mut Call, p: usize, v: Val) {
        if v != Val::NONE {
            self.calls.values[c.base + p] = v;
        }
        c.unknown.remove(c.index(p));
        c.known += 1;
        c.tells += u32::from(c.is_named(p));
    }

    /// The level parameters that a text names.
    fn levels_in(&mut self, t: Tm) -> BitSet {
        let terms = self.m.terms;
        if terms.flags(t) & LEVEL == 0 {
            return BitSet::NONE;
        }
        if let Some(known) = self.calls.levels_in.get(&t) {
            return known.clone();
        }
        self.m.meter.probe();
        let all = |ls: &[Level]| {
            let named = ls.iter().flat_map(|&l| terms.level_pairs(l));
            let parameters = named.filter(|it| it.0 < MOST_PARAMETERS);
            BitSet::from_iter(parameters.map(|it| it.0 as usize))
        };
        let found = match terms.node(t) {
            Node::Type(l) => all(&[l]),
            Node::Def(_, ls)
            | Node::Data(_, _, ls)
            | Node::Elim(_, _, ls, ..)
            | Node::PathCon(_, ls)
            | Node::Record(_, ls) => all(terms.levels(ls)),
            Node::Moved(inner, at) => {
                (at.iter()).fold(self.levels_in(inner), |m, &a| m.or(&self.levels_in(a)))
            }
            _ => (terms.kids(t)).fold(BitSet::NONE, |m, k| m.or(&self.levels_in(k.0))),
        };
        self.m.meter.walk(found.words() as u64 - 1);
        self.calls.levels_in.insert(t, found.clone());
        found
    }

    /// The unknown levels that a text of the call names.
    #[inline(always)]
    pub fn open_levels(&mut self, c: &Call, t: Tm) -> BitSet {
        if c.open.is_empty() || self.m.terms.flags(t) & LEVEL == 0 {
            BitSet::NONE
        } else if c.found.len() == 1 {
            c.open.clone()
        } else {
            c.open.and(&self.levels_in(t))
        }
    }

    /// The unknown places that a text under the first `k` places names, as indices there.
    #[inline(always)]
    pub fn unknown_in(&mut self, c: &Call, k: usize, t: Tm) -> BitSet {
        self.m.variables_among_from(t, 0, &c.unknown, c.len - k)
    }

    /// Whether the text names an unknown place.
    #[inline(always)]
    pub fn lacks_a_place(&mut self, c: &Call, k: usize, t: Tm) -> bool {
        self.m.names_among_from(t, 0, &c.unknown, c.len - k)
    }

    /// Adds the places that a text under the first `k` of `len` places names, as indices under all.
    #[inline(always)]
    pub fn note_places(&mut self, [k, len]: [usize; 2], t: Tm, to: &mut BitSet) {
        to.add_up(&self.m.variables_below(t, k), len - k);
    }

    /// Whether a text under the first `k` places names something unknown.
    #[inline]
    pub fn lacks(&mut self, c: &Call, k: usize, t: Tm) -> bool {
        self.lacks_under(c, Under(k, 0), t)
    }

    #[inline(always)]
    fn lacks_under(&mut self, c: &Call, Under(k, d): Under, t: Tm) -> bool {
        self.m.names_among_from(t, d, &c.unknown, c.len - k)
            || !c.open.is_empty()
                && self.m.terms.flags(t) & LEVEL != 0
                && (c.found.len() == 1 || self.names_an_open_level(c, t))
    }

    fn names_an_open_level(&mut self, c: &Call, t: Tm) -> bool {
        match self.calls.levels_in.get(&t) {
            Some(known) => c.open.meets(known),
            None => c.open.meets(&self.levels_in(t)),
        }
    }

    /// The level arguments.
    pub fn instance(&mut self, c: &mut Call) -> Lenv {
        if std::mem::take(&mut c.stale) {
            let levels = self.m.levels(&self.calls.levels[c.found.clone()]);
            c.scope.lv = Lenv::new(levels, c.scope.lv.held());
        }
        c.scope.lv
    }

    fn read_under(&mut self, c: &mut Call, Under(k, d): Under, t: Tm) -> Val {
        self.instance(c);
        // (the call's values are the last of the list, and what stands for its own binders is not read)
        let end = c.base + k + d as usize;
        if self.calls.values.len() < end {
            self.calls.values.resize(end, Val::STAR);
        }
        self.m
            .eval_with(c.scope, &self.calls.values[c.base..end], t)
    }

    /// The value of a text under the first `k` places, which names nothing unknown.
    pub fn read(&mut self, c: &mut Call, k: usize, t: Tm) -> Val {
        self.read_under(c, Under(k, 0), t)
    }

    /// The type `t`, under the first `k` places, against the type `v`. `true`: they are equal.
    pub fn fit(&mut self, cx: Cx, c: &mut Call, k: usize, t: Tm, v: Val) -> bool {
        self.fits(cx, c, Under(k, 0), t, v, false)
    }

    /// A declared type that lacks levels alone, against a type that is not computed: equal types lie in one universe, which may tell them
    /// all.
    fn by_universes(&mut self, cx: Cx, c: &mut Call, u: Under, t: Tm, v: Val) -> bool {
        let (l, ls) = match self.m.terms.node(self.m.terms.head_of(t)) {
            _ if self.m.names_among_from(t, u.1, &c.unknown, c.len - u.0) => return false,
            Node::Data(d, _, ls) => (self.m.data(d).universe, ls),
            Node::Record(r, ls) => (self.m.record(r).universe, ls),
            _ => return false,
        };
        // (for words, a type that is soon computed speaks for itself)
        if self.wording && (self.m.within(4096, |m| m.force(v))).is_some_and(|it| !it.neutral()) {
            return false;
        }
        let l = self.m.level_in(Lenv::new(ls, Default::default()), l);
        match self.m.sort_of(cx.depth(), v) {
            Sort::Kan(theirs) => self.level_fits(c, l, theirs) && !self.lacks_under(c, u, t),
            _ => false,
        }
    }

    /// `typed`: the two are known to have one type. Else they are types.
    fn fits(&mut self, cx: Cx, c: &mut Call, u: Under, t: Tm, v: Val, typed: bool) -> bool {
        self.m.meter.probe();
        if !self.lacks_under(c, u, t) {
            let own = self.read_under(c, u, t);
            return own == v || self.m.open(own) == self.m.open(v);
        }
        if c.misses < MISSES {
            let held = self.fits_anew(cx, c, u, t, v, typed);
            c.misses += i32::from(!held);
            if c.misses == MISSES {
                self.calls.missed.clear();
            }
            return held;
        }
        self.fits_as_before(cx, c, u, t, v, typed)
    }

    #[cold]
    fn fits_as_before(
        &mut self,
        cx: Cx,
        c: &mut Call,
        u: Under,
        t: Tm,
        v: Val,
        typed: bool,
    ) -> bool {
        // (a failure holds until a place, level or blank changes)
        let [places, levels] = [&c.unknown, &c.open].map(|it| it.len() as u32);
        let now = [c.known, self.m.moves(), places, levels];
        let key = ([c.base, u.0], u.1, t, v, typed);
        if self.calls.missed.get(&key) == Some(&now) {
            self.m.deeper();
            self.calls.met_again += 1;
            return false;
        }
        let held = self.fits_anew(cx, c, u, t, v, typed);
        if !held {
            let (all, most) = (&mut self.calls.missed, &mut self.calls.most_missed);
            if all.len() == KEPT_MISSES {
                all.clear();
                // (few hits: remember nothing for a while)
                if std::mem::take(&mut self.calls.met_again) < KEPT_MISSES / 16 {
                    c.misses = -32 * KEPT_MISSES as i32;
                }
            }
            all.insert(key, now);
            if all.len() > *most {
                *most = all.len();
                self.m.holds_beside(3 * size_of_val(&(key, now)));
            }
        }
        held
    }

    fn fits_anew(&mut self, cx: Cx, c: &mut Call, u: Under, t: Tm, v: Val, typed: bool) -> bool {
        self.m.deeper();
        let (terms, v) = (self.m.terms, self.m.open(v));
        let (head, ref args) = terms.applied(t);
        match terms.node(head) {
            Node::Var(x) if args.is_empty() => {
                self.assign(cx, c, u.0 - 1 - (x - u.1) as usize, v, typed)
            }
            Node::Def(d, ls) => self.fits_call(cx, c, u, d, ls, args, v, typed),
            Node::Data(..) | Node::Record(..) if v.waits() && self.by_universes(cx, c, u, t, v) => {
                false
            }
            Node::Data(d, sort, ls) => {
                let v = self.m.former(v);
                match self.m.view(v) {
                    View::Data(e, s, lv, parts) if (e, s, parts.len()) == (d, sort, args.len()) => {
                        let tele = self.m.type_of_reference(head);
                        self.levels_fit(c, ls, lv.levels(), None)
                            && self.places_fit(cx, c, u, tele, args, v, None)
                    }
                    _ => false,
                }
            }
            Node::Record(r, ls) => {
                let v = self.m.former(v);
                match self.m.view(v) {
                    View::Record(e, lv, parts) if (e, parts.len()) == (r, args.len()) => {
                        let tele = self.m.type_of_reference(head);
                        self.levels_fit(c, ls, lv.levels(), None)
                            && self.places_fit(cx, c, u, tele, args, v, None)
                    }
                    _ => false,
                }
            }
            _ if !args.is_empty() => self.fits_spine(cx, c, u, head, args, v, typed),
            Node::Type(l) => {
                let v = self.m.former(v);
                matches!(self.m.view(v), View::Type(theirs) if self.level_fits(c, l, theirs))
            }
            Node::Pi(a, b) => {
                let v = self.m.former(v);
                let faceless = |t| !matches!(terms.node(t), Node::PrfSort(_) | Node::CofSort);
                match self.m.view(v) {
                    View::Pi(x, y) if faceless(a) && faceless(x) => {
                        self.telescope_fits(cx, c, u, &[a, b], v, &[x, y])
                    }
                    _ => false,
                }
            }
            Node::RecTy(labels, fields) => {
                let v = self.m.former(v);
                match self.m.view(v) {
                    View::RecTy(own, theirs) if own == labels => {
                        self.telescope_fits(cx, c, u, fields, v, theirs)
                    }
                    _ => false,
                }
            }
            Node::Ext(n, family, faces) => {
                let v = self.m.former(v);
                matches!(self.m.view(v), View::Ext(m, _, theirs) if (m, theirs.len()) == (n, faces.len()))
                    && self.cube_fits(cx, c, u, (family, faces), v)
            }
            Node::Con(con, fields) => {
                let v = self.m.force(v);
                match self.m.as_con(v) {
