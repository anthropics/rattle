// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Values back to terms, with calls left folded: the read-back, which under a renaming is also the inversion of a blank's
//! environment. Closures are read by substitution into their texts, and text that does not move is used again.

use crate::bitset::BitSet;
use crate::cof::Subst;
use crate::cube::FIELDS;
use crate::globals::{ConId, DataId, DefId, RecId};
use crate::hash::{Map, Set};
use crate::hold::Held as Holds;
use crate::limit::{Limit, limit};
use crate::machine::{Exact, FEW, Machine, OPENED, READ};
use crate::scope::{Cx, Entry, Scope};
use crate::term::{
    Binder, BlankId, Builder, DIM, LEVEL, Level, Levels, Name, Node, Terms, Tm, tag,
};
use crate::value::*;
use crate::view::View;

/// How the variables of a value are written.
#[derive(Clone)]
pub struct Ren {
    /// the values of the context that is read from; its variables below `prefix`, which is no more than `src`, stand for themselves
    pub env: Val,
    pub prefix: u32,
    /// its lets, as `Cx::lets`: below `prefix` their values are written as their variables
    pub lets: Val,
    /// the context whose lets these are; `lets` may be a part of them
    pub home: Cx,
    /// no let is named: a blank stands for the value of a large one until the term is finished
    pub bare: bool,
    /// other levels, with what they become
    pub extra: Sent,
    /// fields of variables that count as variables, with the level that they become
    pub fields: Vec<(Val, u32)>,
    /// levels from `src` on are bound in the reading, and become those from `dst` on
    pub src: u32,
    pub dst: u32,
    /// the blank that is being solved
    pub occurs: Option<BlankId>,
    /// A call whose arguments have no reading is opened, as long as `Machine::openings` lasts. What it drops is not read, and
    /// what does not offend is computed only where no call around may drop it.
    pub opens: bool,
    /// also where the offense lies under an open blank
    pub opens_all: bool,
    /// what offends at a type with one element is written as that element
    pub elements: bool,
    /// a dimension that has no place is noted, and the reading goes on: `Machine::dimensions_met`
    pub notes: bool,
    /// an eliminator that a function's call has left is written as the call
    pub calls: bool,
    pub way: Way,
    /// the definitions whose calls `Way::Normal` computes too
    pub through: Vec<DefId>,
    /// `Way::Normal` computes nothing that is closed, and coercions and compositions in data types, or where a function or record is taken apart
    pub at_data: bool,
    /// but for what is closed
    pub closed_too: bool,
    /// the guards at which the reading stops; none: at all. The others are noted: `Machine::guards_met`.
    pub bars: Option<Vec<BlankId>>,
    /// the renaming's number in the tables (no binder's): `Machine::stamp`, or 0 of a context's own
    pub stamp: u32,
    /// the number of this way of reading, if what it finds holds in each context that begins with the variables that are named; else 0
    pub anywhere: u32,
}

/// Where variables go, by their levels, with the binder whose variable is meant: see `Machine::send`.
#[derive(Clone, Default)]
pub struct Sent(Map<u32, (u32, Option<u32>)>);

impl Sent {
    /// Sends the variable that the renaming's environment has at level `l`, or any variable of that level if it has none. Gives where it
    /// went before.
    pub fn level(&mut self, l: u32, to: u32) -> Option<u32> {
        self.0.insert(l, (to, None)).map(|it| it.0)
    }

    pub fn get(&self, l: u32) -> Option<u32> {
        self.0.get(&l).map(|it| it.0)
    }

    pub fn remove(&mut self, l: u32) -> Option<u32> {
        self.0.remove(&l).map(|it| it.0)
    }

    pub fn retain(&mut self, f: impl Fn(u32) -> bool) {
        self.0.retain(|_, it| f(it.0));
    }

    pub fn sorted(&self) -> Vec<(u32, u32)> {
        Vec::from_iter(self.0.sorted().into_iter().map(|it| (*it.0, it.1.0)))
    }
}

impl Extend<(u32, u32)> for Sent {
    fn extend<T: IntoIterator<Item = (u32, u32)>>(&mut self, all: T) {
        all.into_iter().for_each(|(l, to)| _ = self.level(l, to));
    }
}

impl FromIterator<(u32, u32)> for Sent {
    fn from_iter<T: IntoIterator<Item = (u32, u32)>>(all: T) -> Sent {
        let mut it = Sent::default();
        it.extend(all);
        it
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Way {
    Inner,
    /// what names nothing that offends is not written: the term tells only that there is one
    Scan,
    /// definitions stay folded, and all else is computed
    Normal,
}

impl Ren {
    /// The renaming that writes a context's values in that context.
    pub fn own(cx: Cx) -> Ren {
        Ren {
            env: cx.env.list,
            prefix: cx.depth,
            lets: cx.lets,
            home: cx,
            bare: false,
            extra: Sent::default(),
            fields: Vec::new(),
            src: cx.depth,
            dst: cx.depth,
            occurs: None,
            opens: false,
            opens_all: false,
            elements: false,
            notes: false,
            calls: true,
            way: Way::Inner,
            through: Vec::new(),
            at_data: false,
            closed_too: false,
            bars: None,
            stamp: 0,
            anywhere: 0,
        }
    }

    /// The same for a term that is to hold wherever the bound variables are given.
    pub fn bare(cx: Cx) -> Ren {
        let bare = cx.lets != Val::NONE;
        Ren {
            bare,
            ..Ren::own(cx)
        }
    }

    /// The context for which it was made.
    pub fn home(&self) -> Cx {
        self.home
    }

    /// The context's own texts read as themselves.
    fn takes_texts(&self) -> bool {
        !self.bare && self.lets == self.home.all_lets()
    }

    #[inline]
    pub fn level(&self, l: u32) -> Option<u32> {
        if l < self.prefix {
            Some(l)
        } else if let Some(to) = self.extra.get(l) {
            Some(to)
        } else {
            l.checked_sub(self.src).map(|l| l + self.dst)
        }
    }

    /// The same where the reading has bound the levels from `src` to `d`.
    #[inline]
    fn below(&self, l: u32, d: u32) -> Option<u32> {
        self.level(l)
            .filter(|_| l < d || self.extra.get(l).is_some())
    }

    /// The depth of the term where that of the values is `d`.
    #[inline]
    fn depth(&self, d: u32) -> u32 {
        d - self.src + self.dst
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Why {
    /// a variable of any class that the renaming does not take
    Scope,
    /// the blank that is being solved
    Occurs,
    /// a blank that guards a value
    Guard,
    /// no opening was left
    Bound,
    /// a value that has no term without its type
    Untyped,
}

/// Why a value has no reading.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Stop {
    pub why: Why,
    /// the way to it: `Machine::path`
    way: u32,
}

pub type Read = Result<Tm, Stop>;
type Stays = fn(&Terms, Tm, u32) -> bool;
type Rewrites<'f, 'h> = dyn FnMut(&mut Machine<'h>, Tm, u32) -> Option<Tm> + 'f;

#[derive(Default)]
pub struct Reading {
    /// by value, renaming and depth
    values: Exact<3>,
    texts: Exact<5>,
    finished: Exact<4>,
    /// for each binder over the part that is being filled in: whether it is a let, and a name for those so far
    pub(crate) over: Vec<(bool, u64)>,
    moved: Exact<2>,
    /// what `offends` found
    offending: Exact<2>,
    /// the values under renamings that have a stamp
    renamed: Exact<3>,
    /// those under `Ren::anywhere`, each with its depth, and then with the entries that it may name
    pub(crate) anywhere: Exact<3>,
    /// by their places in the heap, the values that were read so
    once: BitSet,
    /// one of them is being read again
    again: bool,
    /// what `turned` has made of their parts
    turned: Exact<2>,
    /// the values of lets, with their levels
    lets: Exact<1>,
    /// lists of types that were found to be of the same variables
    pub(crate) fronts: Exact<2>,
    /// of a value, first entries of a context that give all that it holds
    pub(crate) within: Exact<1>,
    /// Terms are read for a reader: closed lets keep their names, and what a let has come to, and the fields of its record, are written
    /// from it.
    shows: bool,
    parts: Map<Val, (Val, Option<Name>)>,
    /// records, each with the variable or field of one that it is by η
    wholes: Map<Val, Val>,
    spare: Vec<Exact<1>>,
    pub(crate) memos: Vec<Exact<2>>,
    stamps: u32,
    /// the stamps for `names_what_is_dead`, by the entries up to the last that is dead
    strictly: Exact<1>,
    openings: u32,
    /// the innermost call that has been put for cases, and is being read
    named: Option<Val>,
    /// how many folded calls the value in hand is an argument of
    calls: u32,
    guards: Vec<BlankId>,
    dimensions: Vec<u32>,
    /// how often a reading met what is written otherwise in another place
    local: u32,
    /// how often a blank was found at the end of a path
    ends: u32,
    /// a value, the link further in, why, and an open blank whose solution may take the offense away
    ways: Vec<(Val, u32, Why, Option<BlankId>)>,
    stack: Vec<Tm>,
    binders: Vec<Val>,
    /// of wide texts that are being read, the variables around them that do not read as themselves
    moving: Vec<BitSet>,
    /// the faces under which the text in hand stands, and the first of them that was put into a value
    faces: Vec<Face>,
    leaned: usize,
    /// those below are of a reading that waits for this one, or have been put into the value in hand
    floor: usize,
    /// solved blanks are written as blanks (share.rs); the blanks by their solutions, but for the one in hand
    pub(crate) folds: bool,
    /// so are those of `term_for`
    pub(crate) names_stay: bool,
    /// the text outlives the trial in hand, so that it takes none of the trial's blanks for a value
    pub(crate) lasts: bool,
    /// how often a finished term has met a blank that may yet be given up
    pub(crate) tried: u32,
    /// no text with a blank is taken as it stands
    afresh: bool,
    pub(crate) solutions: Exact<1>,
    pub(crate) listed: usize,
    /// the functions that this task has opened, with their bodies, by the cases that these bind
    functions: Map<Tm, Vec<(DefId, Tm)>>,
    /// whether such a function takes what some cases hold
    taken: Exact<3>,
    /// by the definitions that hold their bodies, the sealed names that were opened, and whether those take a proof
    sealed: Map<DefId, (DefId, bool)>,
    opened: Set<DefId>,
    pub(crate) but: Val,
    /// the type of the value that is read next, if that is in hand
    pub(crate) of: Val,
    pub(crate) seen: Set<Tm>,
}

/// A cofibration, or its text under `binders` from one place to another; with the mark, the dimension that is 0.
#[derive(Clone, Copy)]
enum Face {
    Known(Val),
    Text(Scope, usize, usize, Tm, bool),
}

/// The face under which child `k` stands, whether it is a dimension that is 0, and how many of the node's binders are over it.
pub fn face_over(terms: &Terms, t: Tm, k: usize) -> Option<(Tm, bool, usize)> {
    use tag::*;
    let kids = terms.children(t);
    Some(match terms.tag(t) {
        SYS if k % 2 == 1 => (kids[k - 1], false, 0),
        LAMP if k == 1 => (kids[0], false, 0),
        PI if k == 1 && terms.tag(kids[0]) == PRFTYPE => (terms.children(kids[0])[0], false, 0),
        SUBTY if k == 2 => (kids[1], false, 0),
        EXT if k >= 2 && k.is_multiple_of(2) => {
            (kids[k - 1], false, terms.kids(t).next()?.1 as usize)
        }
        HCOM | CAP if k >= 4 && k % 2 == 1 => (kids[k - 1], false, 0),
        BOX if k >= 4 && k % 3 != 1 => (kids[k - (k - 1) % 3], false, 0),
        VTY | VPROJ | VIN if matches!(k, 1 | 3) => (kids[0], true, 0),
        VIN if k == 4 => (kids[0], true, 0),
        _ => return None,
    })
}

/// Some closed node of the sort of child `k`, if that is a dimension or a cofibration.
fn atom_at(of: u8, k: usize) -> Option<Node<'static>> {
    use tag::*;
    let dimension = match of {
        COE | FCOE | TCOE | HCOM | CAP | BOX if k < 2 => true,
        VTY | VPROJ | VIN if k == 0 => true,
        EXTAPP if k > 0 => true,
        COFEQ => true,
        HCOM | CAP if k >= 4 && k.is_multiple_of(2) => false,
        BOX if k >= 4 && k % 3 == 1 => false,
        SYS if k.is_multiple_of(2) => false,
        EXT | SUBTY if k % 2 == 1 => false,
        PRFTYPE | LAMP if k == 0 => false,
        COFAND | COFOR => false,
        _ => return None,
    };
    Some(if dimension { Node::Zero } else { Node::Bot })
}

pub(crate) type Mark = ([usize; 5], [usize; 2], (usize, Val), Option<Val>);

impl Reading {
    pub(crate) fn reset(&mut self) {
        self.forget_texts();
        self.over.clear();
        self.moved.clear();
        self.offending.clear();
        self.lets.clear();
        self.fronts.clear();
        self.within.clear();
        self.parts.clear();
        self.wholes.clear();
        self.shows = false;
        self.ways.clear();
        self.guards.clear();
        (self.openings, self.leaned) = (0, usize::MAX);
        self.cut_to(Mark::default());
        self.ways.shrink_to(FEW);
        self.stack.shrink_to(FEW);
        self.binders.shrink_to(FEW);
        self.faces.shrink_to(FEW);
        self.seen.shrink_to(FEW);
        self.stamps = 0;
        self.strictly.clear();
        (self.but, self.of, self.lasts) = (Val::NONE, Val::NONE, false);
        self.solutions.clear();
        self.listed = 0;
        self.functions.clear();
        self.taken.clear();
        self.sealed.clear();
        self.opened.clear();
    }

    /// What is being read may be written otherwise in another place, or later.
    fn is_local(&mut self, is: bool) {
        self.local = self.local.wrapping_add(is.into());
    }

    fn by(&mut self, depth: u64) -> &mut Exact<3> {
        match depth >> 32 & 3 {
            2 => &mut self.renamed,
            _ => &mut self.values,
        }
    }

    pub(crate) fn forget_texts(&mut self) {
        self.values.clear();
        self.renamed.clear();
        self.anywhere.clear();
        self.once = BitSet::NONE;
        self.turned.clear();
        self.texts.clear();
        self.finished.clear();
    }

    pub(crate) fn words(&self) -> usize {
        let tables = self.values.words() + self.texts.words() + self.moved.words();
        let tables = tables + self.finished.words() + self.within.words() + self.anywhere.words();
        let tables = tables + self.turned.words() + self.once.words() + self.offending.words();
        tables + self.lets.words() + 3 * self.ways.len()
    }

    /// How many readings of values are remembered.
    pub(crate) fn readings(&self) -> usize {
        self.values.len()
    }

    pub(crate) fn mark(&self) -> Mark {
        let ways =
            usize::from(self.folds) | usize::from(self.afresh) << 1 | usize::from(self.lasts) << 2;
        let ways = ways | usize::from(self.names_stay) << 3 | usize::from(self.again) << 4;
        let ways = ways | (self.calls as usize) << 5;
        let lists = [
            self.stack.len(),
            self.binders.len(),
            self.faces.len(),
            self.over.len(),
            self.moving.len(),
        ];
        let rest = (self.leaned, self.but);
        (lists, [self.floor, ways], rest, self.named)
    }

    /// After an unwinding.
    pub(crate) fn stopped(&mut self, at: Mark) {
        self.cut_to(at);
        (self.leaned, self.but) = at.2;
    }

    #[cold]
    fn cut_moving_to(&mut self, len: usize) {
        self.moving.truncate(len);
    }

    #[inline]
    pub(crate) fn cut_to(&mut self, (lists, [floor, ways], _, named): Mark) {
        let [stack, binders, faces, over, moving] = lists;
        self.over.truncate(over);
        if self.moving.len() > moving {
            self.cut_moving_to(moving);
        }
        self.floor = floor;
        (self.folds, self.afresh, self.lasts) = (ways & 1 == 1, ways & 2 == 2, ways & 4 == 4);
        (self.names_stay, self.again) = (ways & 8 == 8, ways & 16 == 16);
        (self.of, self.named, self.calls) = (Val::NONE, named, (ways >> 5) as u32);
        self.stack.truncate(stack);
        self.binders.truncate(binders);
        self.faces.truncate(faces);
    }
}

/// In a key: no eliminator is written as a call; matches are left as they stand.
const LETTER: u64 = 3 << 37;
/// The work that it may take to see that a function takes some values.
const TYPES: u64 = 1 << 12;
const FAILED: u64 = 1 << 32;
/// In what is kept: it may be written otherwise at another depth.
const LOCAL: u64 = 1 << 63;
/// From this weight on a text's reading is remembered.
const SHARED: u8 = if crate::share::ALWAYS { 3 } else { 40 };
/// Lets are put in around so many others at most: each moves all that stands in it.
const NESTED_LETS: u64 = 16;
/// No term that is written by levels is so deep.
const BOUND: u32 = 1 << 20;

/// Of the variables around a text, those that read as themselves.
#[derive(Clone, Copy)]
enum Same {
    /// a context's own text is read there
    All,
    But(u64),
    /// but those at this place of `Reading::moving`
    ButMany(usize),
    None,
}

impl<'h> Machine<'h> {
    /// A number for a new renaming; also after a change to one.
    pub fn stamp(&mut self) -> u32 {
        self.reading.stamps += 1;
        self.reading.stamps
    }

    /// Between readings: what was found under earlier renamings need not be kept.
    pub fn forget_renamings(&mut self) {
        if self.reading.renamed.len() + self.reading.offending.len() > 1 << 15 {
            self.reading.renamed.clear();
            self.reading.offending.clear();
        }
    }

    /// How many more calls readings may open.
    pub fn openings(&mut self) -> &mut u32 {
        &mut self.reading.openings
    }

    pub fn dimensions_met(&mut self) -> Vec<u32> {
        std::mem::take(&mut self.reading.dimensions)
    }

    pub fn ends_read(&self) -> u32 {
        self.reading.ends
    }

    /// The guards that readings have gone past since the last call.
    pub fn guards_met(&mut self) -> Vec<BlankId> {
        std::mem::take(&mut self.reading.guards)
    }

    /// The values that the reading went through, the outermost first: neutrals, calls, blanks, cofibrations, forms of the
    /// cube, and `STAR` for a face; the last is what offends.
    pub fn path(&self, stop: Stop) -> impl Iterator<Item = Val> {
        let next = |&at: &u32| Some(self.reading.ways[at as usize].1).filter(|&at| at != u32::MAX);
        std::iter::successors(Some(stop.way), next).map(|at| self.reading.ways[at as usize].0)
    }

    /// The innermost open blank on the way in whose environment the offense lies, or on which a value there is stuck.
    pub fn flexible(&self, stop: Stop) -> Option<BlankId> {
        self.reading.ways[stop.way as usize].3
    }

    fn stop(&mut self, why: Why, what: Val, blank: Option<BlankId>) -> Stop {
        self.reading.is_local(why != Why::Untyped);
        self.reading.ways.push((what, u32::MAX, why, blank));
        let way = self.reading.ways.len() as u32 - 1;
        Stop { why, way }
    }

    fn through(&mut self, v: Val, stop: Stop, blank: Option<BlankId>) -> Stop {
        let blank = self.flexible(stop).or(blank);
        self.reading.ways.push((v, stop.way, stop.why, blank));
        let way = self.reading.ways.len() as u32 - 1;
        Stop { way, ..stop }
    }

    pub(crate) fn is_let(&mut self, v: Val, level: u32) {
        let mut of = v;
        while of.tag() == Tag::Ne && self.kind(of) == Kind::Proj {
            of = self.part(of, 0);
        }
        if v.tag() >= Tag::Lit && of.tag() != Tag::Var {
            self.reading.lets.put([v.0], u64::from(level) + 1);
        }
    }

    /// From now on terms are read for a person (`Reading::shows`).
    pub fn read_to_show(&mut self) {
        self.reading.values.clear();
        self.reading.texts.clear();
        self.reading.shows = true;
    }

    /// The record, which may keep its type, is `whole` by η, and is read so from now on.
    pub fn is_shown_as(&mut self, record: Val, whole: Val) {
        let fields = self.force(record);
        self.reading.wholes.insert(fields, whole);
        self.reading.anywhere.clear();
        if self.keeps_its_type(record) {
            self.set_cell(record, whole);
        }
    }

    pub fn shown_for(&self, record: Val) -> Option<Val> {
        self.reading.wholes.get(&record).copied()
    }

    /// The parts of a let's value, as far as it is computed.
    pub fn list_parts(&mut self, whole: Val) {
        let mut todo = vec![(whole, 0)];
        while let Some((of, deep)) = todo.pop() {
            let mut v = of;
            while v.tag() == Tag::Cell && self.cell(v) != Val::NONE {
                v = self.cell(v);
                if v.tag() > Tag::Rec && v.tag() != Tag::Var && !self.is_an_atom(v) {
                    self.reading.parts.entry(v).or_insert((of, None));
                }
            }
            if let (View::Rec(labels, all), ..3) = (self.view(v), deep) {
                for (&label, x) in self.terms.labels(labels).iter().zip(all.iter()) {
                    if x.tag() > Tag::Lit && x.tag() != Tag::Var && !self.is_an_atom(x) {
                        self.reading.parts.entry(x).or_insert((of, Some(label)));
                        todo.push((x, deep + 1));
                    }
                }
            }
        }
    }

    fn as_a_part(&mut self, r: &Ren, v: Val, d: u32) -> Option<Tm> {
        self.meter.probe();
        let (whole, label) = *self.reading.parts.get(&v)?;
        let of = match self.as_variable(r, whole) {
            Some(level) => self.out().var(r.depth(d) - 1 - level),
            None => self.as_a_part(r, whole, d)?,
        };
        Some(label.map_or(of, |it| self.out().mk(Node::Proj(of, it))))
    }

    /// A let whose value was the blank `head` has the value `v` now.
    pub(crate) fn let_is_solved(&mut self, head: Val, v: Val) {
        if let n @ 1.. = self.reading.lets.get([head.0])
            && self.tells_its_type(v)
        {
            self.is_let(v, n as u32 - 1);
        }
    }

    /// The reading of a value of this context.
    pub fn quote(&mut self, cx: Cx, v: Val) -> Tm {
        self.quote_at(cx, v, Val::NONE)
    }

    /// The same where the type is in hand, which a few values need.
    pub fn quote_at(&mut self, cx: Cx, v: Val, ty: Val) -> Tm {
        // (a solution's term may name any let of its context)
        if cx.lets != cx.all_lets() {
            let t = (self.read_at(&Ren::own(cx), v, ty, cx.depth))
                .unwrap_or_else(|stop| self.has_no_term(stop));
            self.audit_reading("a quotation", &Ren::own(cx), t, [v, ty]);
            return self.as_computed(t);
        }
        let t = self.folded_reading(&Ren::own(cx), v, ty);
        let t = self.as_computed(t);
        if self.reading.folds {
            t
        } else {
            self.zonk(cx, t)
        }
    }

    #[cold]
    fn has_no_term(&self, stop: Stop) -> ! {
        let way = Vec::from_iter(self.path(stop).map(|v| self.kind_of(v).ok_or(v.as_imm())));
        panic!(
            "a value has no term in its own context: {:?}, by {way:?}",
            stop.why
        )
    }

    /// The same where large solutions are left as their blanks.
    pub(crate) fn folded_reading(&mut self, r: &Ren, v: Val, ty: Val) -> Tm {
        let before = self.reading.mark();
        (self.reading.folds, self.reading.floor, self.reading.calls) = (true, before.0[2], 0);
        self.reading.of = if v.tag() == Tag::Con { ty } else { Val::NONE };
        let read = self.read_at(r, v, ty, r.src);
        self.reading.cut_to(before);
        let t = read.unwrap_or_else(|stop| self.has_no_term(stop));
        self.audit_reading("a folded reading", r, t, [v, ty]);
        if self.terms.hole(t) && r.stamp == 0 && !r.bare {
            self.hold(Holds::Read(r.home, t, [v, ty]));
        }
        t
    }

    /// A term of this context with no let named, and what takes a solved blank apart computed.
    pub(crate) fn read_afresh(&mut self, cx: Cx, t: Tm, ty: Val) -> Tm {
        let (v, afresh) = (
            self.later_in(cx.env, t),
            std::mem::replace(&mut self.reading.afresh, true),
        );
        let new = self.folded_reading(&Ren::bare(cx), v, ty);
        self.reading.afresh = afresh;
        new
    }

    /// A term of this context with all that has been solved put in.
    pub fn zonk(&mut self, cx: Cx, t: Tm) -> Tm {
        assert!(
            self.terms.fits(t, cx.depth),
            "a term names a variable that its context lacks"
        );
        if !self.terms.hole(t) {
            return t;
        }
        let folds = std::mem::replace(&mut self.reading.folds, false);
        let first = !std::mem::replace(&mut self.audit.finishing, true);
        let new = self.fill_in(&Ren::own(cx), t, 0, false);
        (self.reading.folds, self.audit.finishing) = (folds, !first);
        let both = |m: &mut Self| {
            let cx = m.revived(cx);
            [new, t].map(|t| m.later_in(cx.env, t))
        };
        self.audit("a finished term", cx.depth, Val::NONE, both, &[new, t]);
        if first {
            self.hold(Holds::Finished(cx, new, t));
        }
        new
    }

    /// The same, but for what `term_for` has named.
    pub fn zonk_but_names(&mut self, cx: Cx, t: Tm) -> Tm {
        let outer = std::mem::replace(&mut self.reading.names_stay, true);
        let new = self.zonk(cx, t);
        self.reading.names_stay = outer;
        new
    }

    /// The blank whose solution the value is, if it was made in this context.
    fn as_solution(&mut self, r: &Ren, v: Val, of: Val, d: u32) -> Option<Tm> {
        let id = self.solved_by(v)?;
        (!self.reading.lasts || self.is_frozen(id) || self.row(id).of_a_let).then_some(())?;
        let typed = self.tells_its_type(v)
            || self.shows_its_type(v)
            || of != Val::NONE && self.force(of) == self.force(self.row(id).ty);
        // (a text that is read again names no blank that it did not: that one may name it)
        (typed && v != self.reading.but && !self.row(id).busy && !self.reading.afresh)
            .then(|| self.by_its_term(r, id, d))?
    }

    pub(crate) fn is_a_let(&self, v: Val) -> bool {
        self.reading.lets.get([v.0]) != 0
    }

    /// The value of the let that has come to what is stuck, which is read as its name.
    pub fn as_its_let(&mut self, cx: Cx, v: Val) -> Val {
        let lets = (v.tag() == Tag::Ne && cx.lets != Val::NONE).then(|| self.count(cx.lets));
        self.meter.walk(lets.unwrap_or(0).into());
        let came = |&it: &Val| it.tag() == Tag::Cell && self.cell(it) == v && self.is_a_let(it);
        let all = (0..lets.unwrap_or(0))
            .rev()
            .map(|l| self.at_level(cx.env, l));
        all.into_iter().find(came).unwrap_or(v)
    }

    /// A solution with this text is written by its blank as long as that may be.
    pub(crate) fn is_large(&self, t: Tm) -> bool {
        self.terms.hole(t) || self.is_heavy(t)
    }

    pub fn is_heavy(&self, t: Tm) -> bool {
        self.terms.weight(t) > SHARED
    }

    /// Of a function that keeps its type, at arguments: the two.
    pub(crate) fn as_applied(&self, v: Val) -> Option<(Val, Run<'h>)> {
        (v.tag() == Tag::Cell && self.kind(v) == Kind::Put && self.aux(v) == 0).then_some(())?;
        Some((self.part(v, 0), self.parts(v).from(1))).filter(|it| self.keeps_its_type(it.0))
    }

    /// Notes the cases that the body of a function binds under its parameters.
    pub(crate) fn may_recur(&mut self, d: DefId, body: Tm) {
        if body != Tm(0)
            && let Some((holder, star)) = crate::shape::referent(self.terms, body)
            && self.is_sealed(d)
            && let Some((holder, ls)) = self.terms.def(holder)
            && self.are_themselves(ls)
        {
            self.reading.sealed.insert(holder, (d, star));
        }
        if body != Tm(0)
            && let Node::Let(_, cases, _) = self.node(self.terms.lams(body).1)
            && self.terms.cases(cases).is_some()
        {
            let mut alike = self.reading.functions.remove(&cases).unwrap_or_default();
            if alike.iter().all(|it| it.0 != d) {
                alike.push((d, body));
                alike.sort_by_key(|it| self.rank(it.0));
            }
            self.reading.functions.insert(cases, alike);
        }
    }

    /// Its cases are not written as its call.
    pub fn stays_open(&mut self, d: DefId) {
        self.reading.opened.insert(d);
    }

    /// The function takes these arguments, as far as they tell their types, and its faces hold; with `all`, each has to tell.
    fn takes_these(&mut self, d: DefId, lv: Lenv, args: &[Val], all: bool, depth: u32) -> bool {
        let mut ty = self.def_type(d, lv);
        args.iter().all(|&x| {
            let (pi, v) = (self.force(ty), self.open(x));
            let dom = self.pi_dom(pi);
            let its = v.neutral().then(|| self.type_of(v).some()).flatten();
            let takes = match (self.view(dom), its) {
                (View::ProofSort(face), _) => face == Val::TOP,
                (_, Some(its)) => self.conv_ty(depth as usize, its, dom),
                _ => !all || x == Val::STAR,
            };
            if takes {
                ty = self.pi_cod(pi, x);
            }
            takes
        })
    }

    /// An eliminator at the cases of a function, as the call of that function: of those that are written alike, the earliest
    /// that takes what the cases hold.
    fn as_its_call(&mut self, r: &Ren, v: Val, depth: u32) -> Option<Val> {
        r.calls.then_some(())?;
        let on = if self.kind(v) == Kind::App {
            self.open(self.part(v, 0))
        } else {
            v
        };
        let View::Elim(sort, _, cases, _) = self.view(on) else {
            return None;
        };
        let text = (self.kind(cases) == Kind::Cases).then(|| self.text_in(cases))?;
        // (the hypothesis for a field of another sort has the same cases)
        (self.terms.cases(text)?.0 == sort).then_some(())?;
        self.reading.is_local(true);
        let alike = self.reading.functions.get(&text)?.clone();
        let first = self.type_text(alike[0].0);
        let all = alike.iter().any(|it| self.type_text(it.0) != first);
        // (levels that stand for themselves do not tell how many they are)
        let given = match Lenv::of(self.part(cases, 0)).levels() {
            own if self.are_themselves(own) => alike.iter().map(|it| self.levels_of(it.0)).min()?,
            some => self.terms.levels(some).len() as u32,
        };
        (alike.into_iter()).find_map(|it| {
            (self.levels_of(it.0) == given).then_some(())?;
            self.as_a_call_of(r, v, it, (all, depth))
        })
    }

    fn as_a_call_of(
        &mut self,
        r: &Ren,
        v: Val,
        (d, body): (DefId, Tm),
        (told, depth): (bool, u32),
    ) -> Option<Val> {
        let (elim, rest) = match self.view(v) {
            View::App(f, args) => (self.open(f), args),
            _ => (v, Run::EMPTY),
        };
        let View::Elim(_, on, cases, indices) = self.view(elim) else {
            return None;
        };
        let (text, terms) = (self.text_in(cases), self.terms);
        (!self.reading.opened.contains(&d)).then_some(())?;
        let (params, inner) = terms.lams(body);
        let Node::Let(_, _, inner) = terms.node(inner) else {
            unreachable!()
        };
        let (columns, inner) = terms.lams(inner);
        let (f, places) = terms.app(inner)?;
        (terms.var(f) == Some(columns)).then_some(())?;
        let mut all = Vec::from_iter((0..params).rev().map(|x| self.held_at(cases, x)));
        if let Node::Lam(Binder::Proof(_), _) = terms.node(body) {
            all[0] = Val::STAR;
        }
        all.resize((params + columns) as usize, Val::NONE);
        let mut given = indices.iter().chain([on]).chain(rest.iter());
        for (k, &place) in places.iter().enumerate() {
            let x = terms.var(place).filter(|&x| x < columns)?;
            match given.next() {
                Some(v) => all[(params + columns - 1 - x) as usize] = v,
                None => (x as usize == places.len() - 1 - k && all.pop() == Some(Val::NONE))
                    .then_some(())?,
            }
        }
        (!all.contains(&Val::NONE)).then_some(())?;
        let (mut lv, levels) = (Lenv::of(self.part(cases, 0)), self.levels_of(d));
        if levels > 0 && self.are_themselves(lv.levels()) {
            (terms.flags(text) & LEVEL != 0).then_some(())?;
            lv = Lenv::new(self.out().identity(levels), lv.held());
        }
        // (the symbols that hold where the text will stand; what is closed is read once for all places)
        let held = match r.occurs {
            _ if v.flags() & (OPEN | META) == 0 => crate::held::Held::NONE,
            Some(id) => self.row(id).cx.held(),
            None => r.home.held(),
        };
        let there = Lenv::new(lv.levels(), held);
        let takes = |m: &mut Self| m.takes_these(d, there, &all[..params as usize], told, depth);
        let key = [
            cases.0,
            there.word().0,
            u64::from(d.0) << 1 | u64::from(told),
        ];
        let now = (1 + u64::from(cases.meta()) * u64::from(self.blanks.moves)) << 1;
        if self.reading.taken.get(key) & !1 != now {
            let found = self.within(TYPES, takes) == Some(true);
            self.reading.taken.put(key, now | u64::from(found));
        }
        (self.reading.taken.get(key) & 1 == 1).then_some(())?;
        all.extend(given);
        let Some(&(name, star)) = self.reading.sealed.get(&d) else {
            return (self.may_be_named(d)).then(|| self.call_value(d, lv, &all));
        };
        // (a sealed name says the same only where the blank sees through it)
        let face = self.face_of(name);
        let seen = r.occurs.is_some() && self.includes(held, face);
        (seen && self.may_be_named(name)).then_some(())?;
        Some(self.call_value(name, there, &all[star.into()..]))
    }

    /// It is the value of the `n`th entry of a context.
    pub(crate) fn is_the_let(&self, v: Val, n: u32) -> bool {
        self.reading.lets.get([v.0]) == n.into()
    }

    /// A term of this context with the values of the lets that it names.
    pub fn without_lets(&mut self, cx: Cx, t: Tm) -> Tm {
        let mut written = match self.terms.rooted(t) {
            true => self.written(t, false),
            false => self.free(t, false),
        };
        let is_let = |m: &Self, l| m.entry_at(cx, l) == Entry::Let;
        if !written.any(|x| is_let(self, cx.depth - 1 - x)) {
            // (a blank may share a let for a variable of its own)
            let shares = cx.lets != Val::NONE && self.terms.rooted(t);
            let named = shares.then(|| self.levels_named(t, cx.depth, true));
            if !named.into_iter().flatten().any(|l| is_let(self, l)) {
                return t;
            }
        }
        let r = Ren::bare(cx);
        let (before, of) = (self.reading.mark(), self.reading.of);
        (self.reading.folds, self.reading.floor, self.reading.calls) = (true, before.0[2], 0);
        let read = self.read_text(&r, cx.env, t, cx.depth);
        self.reading.cut_to(before);
        self.reading.of = of;
        let new = read.unwrap_or_else(|stop| self.has_no_term(stop));
        let both = |m: &mut Self| [new, t].map(|t| m.later_in(cx.env, t));
        self.audit(
            "a term without its lets",
            cx.depth,
            Val::NONE,
            both,
            &[new, t],
        );
        new
    }

    /// Of a solution: it names neither the blank that is solved nor a guard.
    pub fn is_clear(&mut self, r: &Ren, v: Val) -> bool {
        r.occurs
            .is_none_or(|it| self.in_no_solution(it) || !self.names_open(Some((it, r.stamp)), v))
    }

    fn node_is_clear(&mut self, r: &Ren, id: BlankId) -> bool {
        r.occurs.is_none_or(|it| {
            self.in_no_solution(it) || !self.solution_names_open(Some((it, r.stamp)), id)
        })
    }

    /// The same of a value that is no solution yet: it may hold the blank where its texts do not look.
    pub fn may_be_kept(&mut self, r: &Ren, v: Val) -> bool {
        self.names_open(None, v);
        self.is_clear(r, v)
    }

    /// Where blanks are written for their solutions: the values, with the types of those that do not tell them.
    fn read_typed(
        &mut self,
        r: &Ren,
        run: Run<'h>,
        d: u32,
        ty: &dyn Fn(&mut Self, usize) -> Val,
    ) -> Result<usize, Stop> {
        let base = self.reading.stack.len();
        for (k, x) in run.iter().enumerate() {
            let opened = self.open(x);
            let untold = opened.tag() == Tag::Con && !self.shows_its_type(opened);
            let of = if untold { ty(self, k) } else { Val::NONE };
            self.reading.of = of;
            let read = self.read_back(r, if of == Val::NONE { x } else { opened }, d);
            self.reading.of = Val::NONE;
            let t = read.inspect_err(|_| self.reading.stack.truncate(base))?;
            self.reading.stack.push(t);
        }
        Ok(base)
    }

    /// A solution by its term, or by its blank if it is large, where the blank's context is a part of the one that is read from.
    fn by_its_term(&mut self, r: &Ren, id: BlankId, d: u32) -> Option<Tm> {
        let home = self.row(id).cx;
        let folds = r.occurs.is_some() || self.reading.folds && r.stamp == 0;
        (folds && self.is_read_at_home(r, home)).then_some(())?;
        (self.solution(id).is_some() && self.node_is_clear(r, id)).then_some(())?;
        let (t, skip) = (self.bare(id).text(), r.depth(d) - home.depth);
        if !self.is_large(t) {
            return Some(self.shift(t, skip));
        }
        Some(self.node_at(id, home.depth, r.depth(d), &[]))
    }

    fn is_read_at_home(&self, r: &Ren, home: Cx) -> bool {
        home.depth <= r.prefix
            && self.cut(r.env, home.depth) == home.env.list
            && home.held() == r.home.held()
    }

    /// The levels of an open blank's context whose entries in its value `v` have no reading.
    pub fn unread(&mut self, r: &Ren, v: Val) -> Vec<u32> {
        let d = r.src + (1 << 20);
        let at = self.place_of(v).list;
        let from = self.count(self.common(self.cut(r.env, r.prefix), at));
        let all = self.placed(BlankId(self.aux(v)), at, from).into_iter();
        let unread = |&(_, x): &(u32, Val)| x != Val::DEAD && self.read_back(r, x, d).is_err();
        all.filter(unread).map(|it| it.0).collect()
    }

    #[inline]
    pub fn read(&mut self, r: &Ren, v: Val) -> Read {
        let t = self.read_back(r, v, r.src)?;
        self.audit_reading("a reading", r, t, [v, Val::NONE]);
        Ok(t)
    }

    /// It holds a variable that is not the context's. A yes may say too much.
    pub(crate) fn strays(&mut self, cx: Cx, v: Val) -> bool {
        (self.front_for(&Ren::own(cx), v, cx.depth, &mut Map::default())).is_none()
    }

    /// How many of the context's first entries give all that it holds. A solution holds only what its place gives, so none is gone
    /// into, and the answer holds wherever these entries are the first.
    fn front_for(
        &mut self,
        r: &Ren,
        v: Val,
        d: u32,
        lined: &mut Map<(Val, u32), u32>,
    ) -> Option<u32> {
        self.meter.probe();
        if v.flags() & (OPEN | ATOMS) == 0 {
            return Some(0);
        }
        if let View::Var(l) | View::Dim(l) | View::CofVar(l) = self.view(v) {
            // (a variable of a number that no context has is taken for no other)
            let apart = v.tag() == Tag::Var && l >= 1 << 20;
            let own = apart || self.goes_to(r, v, l, d).is_some();
            return own.then_some(if l < r.src { l + 1 } else { 0 });
        }
        if v.tag() <= Tag::Lit {
            return Some(0);
        }
        let known = self.reading.within.get([v.0]);
        let first = Val(known & !1);
        if known != 0 && self.cut(r.env, self.count(first)) == first {
            return Some(self.count(first));
        }
        if d > r.src
            && let Some(&known) = lined.get(&(v, d))
        {
            return Some(known);
        }
        self.deeper();
        let from = |m: &Self, list| m.count(m.common(r.env, list));
        let (mut front, mut under) = (0, d);
        let all = match self.kind(v) {
            Kind::Blank => {
                let (id, list) = (BlankId(self.aux(v)), self.part(v, 0));
                let list = self.cut(list, self.row(id).cx.depth);
                front = from(self, list);
                let mut all = self.placed(id, list, front);
                if !all.is_empty() && self.solution(id).is_some() {
                    let named = self.may_name(id);
                    all.retain(|it| named(it.0));
                }
                Vec::from_iter(all.into_iter().map(|it| it.1))
            }
            Kind::Link => {
                front = from(self, v);
                self.entries_from(v, front)
            }
            Kind::Moved => vec![self.open(v)],
            Kind::DimClo => {
                under += 1;
                vec![self.inst_dim_clo(v, Val::dim(d))]
            }
            _ => Vec::from_iter(self.parts(v).iter()),
        };
        for x in all {
            front = front.max(self.front_for(r, x, under, lined)?);
        }
        // (under a line it may hold the line's dimension)
        if d == r.src || v.flags() & ATOMS == 0 {
            let list = self.cut(r.env, front);
            self.reading.within.put([v.0], list.0 | 1);
        } else {
            lined.insert((v, d), front);
        }
        Some(front)
    }

    /// As it stands, it names a variable that the renaming does not take, the blank that is solved, or a guard that bars the way.
    /// No call is computed and nothing is written. A yes may say too much.
    pub fn offends(&mut self, r: &Ren, v: Val, d: u32) -> bool {
        self.meter.probe();
        if v.flags() & (OPEN | ATOMS | META) == 0 || self.as_variable(r, v).is_some() {
            return false;
        }
        if let View::Var(l) | View::Dim(l) | View::CofVar(l) = self.view(v) {
            return self.goes_to(r, v, l, d).is_none();
        }
        if v.tag() <= Tag::Lit {
            return false;
        }
        assert!(r.stamp != 0);
        self.offends_once([v.0, r.stamp.into()], v.meta(), |m| {
            if let Some((id, at)) = m.away(v) {
                let t = m.bare(id).text();
                return m.through_solution((2, id), false, |m| m.text_offends(r, at, 0, t, d));
            }
            // (a solution names what its blank's context holds: a chain of them is not walked at each link)
            let solved = match m.view(v) {
                View::Blank(id, at) if m.row(id).cx.env == at => Some(id),
                _ => m.solved_by(v),
            };
            if let Some((home, it)) = solved.and_then(|id| Some((m.row(id).cx, m.solution(id)?)))
                && home.depth <= r.prefix
                && m.cut(r.env, home.depth) == home.env.list
                && r.occurs.is_some()
                && m.is_clear(r, it)
            {
                return false;
            }
            let (now, kind, parts) = (m.peek(v), m.kind(v), m.parts(v));
            match kind {
                Kind::Blank if now != v => {
                    m.through_solution((2, BlankId(m.aux(v))), false, |m| m.offends(r, now, d))
                }
                _ if now != v => m.offends(r, now, d),
                Kind::Blank => {
                    let (id, from) = (
                        BlankId(m.aux(v)),
                        m.common(m.cut(r.env, r.prefix), parts.get(0)),
                    );
                    m.bars(r, id)
                        || m.lacks_all_from(r, v).is_some()
                        || (m.placed(id, parts.get(0), m.count(from)).iter())
                            .any(|x| m.offends(r, x.1, d))
                }
                Kind::Link => {
                    let from = m.count(m.common(m.cut(r.env, r.prefix), v));
                    let all = m.entries_from(v, from);
                    // (the value of a solution may hold the list in which the blank is the value of a let)
                    all.into_iter().any(|x| match m.view(x) {
                        View::Blank(id, at) if m.solution(id).is_some() => {
                            let (t, list) = (m.bare(id).text(), m.cut(at.list, m.row(id).cx.depth));
                            m.text_offends(r, Scope { list, ..at }, 0, t, d)
                        }
                        _ => m.offends(r, x, d),
                    })
                }
                Kind::Moved => {
                    let now = m.open(v);
                    m.offends(r, now, d)
                }
                Kind::DimClo => {
                    let body = m.inst_dim_clo(v, Val::dim(d));
                    m.offends(r, body, d + 1)
                }
                Kind::Put if m.aux(v) == crate::scope::TYPED => {
                    let [it, ty] = [0, 1].map(|k| parts.get(k));
                    let written = matches!(m.kind_of(it), Some(Kind::VIn | Kind::Box));
                    let bare = written && m.part(it, 3) == Val::NONE;
                    m.offends(r, it, d) || bare && m.offends(r, ty, d)
                }
                _ => {
                    m.is_closure(v) && m.is_barred(r, m.text_in(v))
                        || parts.iter().any(|x| m.offends(r, x, d))
                }
            }
        })
    }

    fn offends_once(
        &mut self,
        key: [u64; 2],
        open: bool,
        f: impl FnOnce(&mut Self) -> bool,
    ) -> bool {
        let now = if open { self.blanks.moves + 1 } else { 0 };
        let now = u64::from(now) << 2 | 2;
        match self.reading.offending.get(key) {
            known if known & !1 == now => known & 1 == 1,
            _ => {
                self.deeper();
                let (it, whole) = self.all_the_way(f);
                if it || whole {
                    self.reading.offending.put(key, now | u64::from(it));
                }
                it
            }
        }
    }

    fn bars(&self, r: &Ren, id: BlankId) -> bool {
        Some(id) == r.occurs
            || self.row(id).guard
                && r.occurs.is_some()
                && r.bars.as_ref().is_none_or(|bars| bars.contains(&id))
    }

    /// Such a blank stands in the text.
    fn is_barred(&mut self, r: &Ren, t: Tm) -> bool {
        self.meter.probe();
        self.terms.hole(t)
            && self.offends_once([u64::from(t.0) << 1 | 1, r.stamp.into()], true, |m| {
                let own = match m.node(t) {
                    Node::Blank(id) if m.solution(id).is_none() => m.bars(r, id),
                    Node::Blank(id) => {
                        let t = m.bare(id).text();
                        m.through_solution((2, id), false, |m| m.is_barred(r, t))
                    }
                    Node::Moved(inner, _) => m.is_barred(r, inner),
                    _ => false,
                };
                own || (m.terms.children(t).iter()).any(|&c| m.is_barred(r, c))
            })
    }

    /// The same as `offends` of a text under `k` variables beyond those of `at`.
    fn text_offends(&mut self, r: &Ren, at: Scope, k: u32, t: Tm, d: u32) -> bool {
        self.meter.probe();
        if self.is_barred(r, t) {
            return true;
        }
        if self.terms.rooted(t) {
            return self.offends(r, at.list, d);
        }
        // (by its parts, since they are asked next)
        if self.terms.flags(t) & crate::term::FUZZY != 0 {
            let it = self.mk_tuple([at.list, Val::nat(t.0.into()), Val::nat(k.into())]);
            return self.offends_once([it.0, r.stamp.into()], it.meta(), |m| {
                (m.terms.kids(t)).any(|(part, more)| m.text_offends(r, at, k + more, part, d))
            });
        }
        let mut outer = self.free(t, false).filter_map(|x| x.checked_sub(k));
        outer.any(|x| self.offends(r, self.at_index(at, x), d))
    }

    /// The kernel infers its type.
    pub fn infers(&self, mut t: Tm) -> bool {
        loop {
            t = match self.node(t) {
                Node::Let(_, _, body) | Node::Both(body, _) | Node::Moved(body, _) => body,
                Node::Lam(..) | Node::Con(..) | Node::Rec(..) | Node::ExtLam(_) => return false,
                Node::InS(_) | Node::Sys(_) | Node::VIn(_) | Node::Box(..) => return false,
                _ => return true,
            }
        }
    }

    /// The head of a reference or a declared constant at arguments.
    pub fn constant_node(&mut self, v: Val) -> Tm {
        let (id, ls, sort) = (self.aux(v), self.levels_at(v), |m: &Self| {
            (m.part(v, 1).0 >> 1) as u32
        });
        match self.kind(v) {
            Kind::Data | Kind::DataPart => self.reference(Node::Data(DataId(id), sort(self), ls)),
            Kind::ElimPart => self.elim_node(DataId(id), sort(self), ls),
            Kind::Record | Kind::RecordPart => self.reference(Node::Record(RecId(id), ls)),
            Kind::PathCon | Kind::PathConPart => self.reference(Node::PathCon(ConId(id), ls)),
            Kind::Rigid | Kind::Call | Kind::Op => self.reference(Node::Def(DefId(id), ls)),
            _ => unreachable!("a value of another kind"),
        }
    }

    fn universe_node(&mut self, l: Level) -> Tm {
        let l = self.solved_level(l);
        self.out().mk(Node::Type(l))
    }

    /// The values, read onto the stack.
    fn read_run(&mut self, r: &Ren, run: Run<'h>, d: u32) -> Result<usize, Stop> {
        let base = self.reading.stack.len();
        for x in run.iter() {
            match self.read_back(r, x, d) {
                Ok(t) => self.reading.stack.push(t),
                Err(stop) => {
                    self.reading.stack.truncate(base);
                    return Err(stop);
                }
            }
        }
        Ok(base)
    }

    /// The same former over what `f` makes of each child and the number of variables that it stands under.
    pub(crate) fn over_kids(
        &mut self,
        t: Tm,
        mut f: impl FnMut(&mut Self, Tm, u32) -> Option<Tm>,
    ) -> Option<Tm> {
        let from = self.reading.stack.len();
        for (c, more) in self.terms.kids(t) {
            let Some(c) = f(self, c, more) else {
                self.reading.stack.truncate(from);
                return None;
            };
            self.reading.stack.push(c);
        }
        Some(self.of_stack(from, |out, kids| out.remake(t, kids)))
    }

    fn of_stack(&mut self, base: usize, make: impl FnOnce(&mut Builder, &[Tm]) -> Tm) -> Tm {
        let t = make(
            &mut self.terms.build(&mut self.pen),
            &self.reading.stack[base..],
        );
        self.reading.stack.truncate(base);
        t
    }

    pub(crate) fn lasting_over(&mut self, t: Tm, mut f: impl FnMut(&mut Self, Tm) -> Tm) -> Tm {
        let from = self.reading.stack.len();
        for &c in self.terms.children(t) {
            let c = f(self, c);
            self.reading.stack.push(c);
        }
        let new = (self.terms.build(&mut self.lasting)).remake(t, &self.reading.stack[from..]);
        self.reading.stack.truncate(from);
        new
    }

    fn read_applied(&mut self, r: &Ren, head: Tm, args: Run<'h>, d: u32) -> Read {
        let base = self.read_run(r, args, d)?;
        Ok(self.of_stack(base, |out, args| out.app(head, args)))
    }

    /// The arguments of `v`, an application or a constant at arguments, after its head.
    fn read_call(&mut self, r: &Ren, v: Val, head: Tm, args: Run<'h>, d: u32) -> Read {
        let at = |m: &mut Self, k| {
            let ty = m.function(v).0;
            m.along(ty, args.to(k), true)
        };
        let much = self.reading.folds && self.reading.readings() >= crate::share::MUCH;
        let read = match much {
            true => (self.read_typed(r, args, d, &at))
                .map(|base| self.of_stack(base, |out, args| out.app(head, args))),
            false => self.read_applied(r, head, args, d),
        };
        match read {
            Err(stop) if stop.why == Why::Untyped || r.elements => {
                let args = self.read_each(r, args, d, &at)?;
                Ok(self.out().app(head, &args))
            }
            read => read,
        }
    }

    fn read_each(
        &mut self,
        r: &Ren,
        all: Run<'h>,
        d: u32,
        ty: &dyn Fn(&mut Self, usize) -> Val,
    ) -> Result<Vec<Tm>, Stop> {
        let one = |(k, x)| match self.read_back(r, x, d) {
            Err(stop) if stop.why == Why::Untyped => {
                let ty = ty(self, k);
                self.read_at(r, x, ty, d)
            }
            Err(stop) if r.elements => {
                let ty = ty(self, k);
                self.element_for(r, x, ty, d).ok_or(stop)
            }
            read => read,
        };
        all.iter().enumerate().map(one).collect()
    }

    /// The value as a term, by its type where it has no reading without.
    pub fn read_at(&mut self, r: &Ren, v: Val, ty: Val, d: u32) -> Read {
        self.meter.probe();
        // (what a vin or a box carries may name more than its type does)
        let carries = matches!(self.kind_of(v), Some(Kind::VIn | Kind::Box));
        let stop = match self.read_back(r, v, d) {
            Err(stop) if stop.why == Why::Untyped || carries && ty != Val::NONE => stop,
            read => return read,
        };
        self.deeper();
        let (v, ty) = (self.to_call(v), self.force(ty));
        let entry = |which, all: Run<'h>| {
            move |m: &mut Self, k| m.entry_type(ty, which, k, |_, j| all.get(j))
        };
        let node = match (self.view(v), self.view(ty)) {
            _ if v.waits() => {
                let next = self.step(v);
                return self.read_at(r, next, ty, d);
            }
            (_, View::Pi(..)) if !v.neutral() => {
                let dom = self.pi_dom(ty);
                if let View::ProofSort(face) = self.view(dom) {
                    let (written, mut rows) = (self.read_back(r, face, d)?, Vec::new());
                    for s in self.clauses(face) {
                        let [v, ty] = [v, ty].map(|it| self.subst(it, s));
                        let (at, cod) = (self.app(v, Val::STAR), self.pi_cod(ty, Val::STAR));
                        let clause = self.clause(s);
                        let clause = self.read_back(r, clause, d + 1)?;
                        rows.push([clause, self.read_at(r, at, cod, d + 1)?]);
                    }
                    let body = match rows[..] {
                        [[_, one]] => one,
                        _ => self.out().mk(Node::Sys(&rows)),
                    };
                    return Ok(self.out().mk(Node::Lam(Binder::Proof(written), body)));
                }
                let (class, x) = self.read_variable(d, dom);
                let (at, cod) = (self.app(v, x), self.pi_cod(ty, x));
                let binder = match class {
                    Entry::Dim => Binder::Dim,
                    Entry::Cof => Binder::Cof,
                    _ => Binder::Term,
                };
                Node::Lam(binder, self.read_at(r, at, cod, d + 1)?)
            }
            (View::Rec(labels, all), View::RecTy(..) | View::Record(..)) => {
                let all = self.read_each(r, all, d, &entry(FIELDS, all))?;
                return Ok(self.out().mk(Node::Rec(labels, &all)));
            }
            (View::Con(c, all), View::Data(..)) => {
                let all = self.read_each(r, all, d, &entry(self.con_ref(c).at, all))?;
                return Ok(self.out().mk(Node::Con(c, &all)));
            }
            (View::InS(x), View::Sub(a, ..)) => Node::InS(self.read_at(r, x, a, d)?),
            (View::ExtLam(_), View::Ext(n, ..)) => {
                let dims = self.run_of(&Vec::from_iter((d..d + n).map(Val::dim)));
                let (at, family) = (self.ext_app(v, dims, ty), self.family(ty, dims));
                let body = self.read_at(r, at, family, d + n)?;
                return Ok((0..n).fold(body, |t, _| self.out().mk(Node::ExtLam(t))));
            }
            (View::Cube(Kind::VIn), View::Cube(Kind::V)) => {
                let (p, face) = (self.parts(v), self.cof_eq(self.part(v, 0), Val::ZERO));
                let [i, a, b, e] = self.read_v(r, self.parts(ty), d)?;
                let u = match self.read_partial(r, face, p.get(1), d) {
                    Err(stop) if stop.why == Why::Untyped => self.read_side(r, face, [v, ty], d),
                    read => read,
                }?;
                Node::VIn([
                    i,
                    a,
                    b,
                    e,
                    u,
                    self.read_at(r, p.get(2), self.part(ty, 2), d)?,
                ])
            }
            (View::Cube(Kind::Box), View::Cube(Kind::HComType)) => {
                let (p, q) = (self.parts(v), self.parts(ty));
                let [from, to, a] = self.read_all(r, [q.get(0), q.get(1), q.get(3)], d)?;
                let (cap, mut sides) = (self.read_at(r, p.get(2), q.get(3), d)?, Vec::new());
                for (k, [face, line]) in self.read_tubes(r, q.from(4), d)?.into_iter().enumerate() {
                    let side = self.read_side(r, q.get(4 + 2 * k), [v, ty], d)?;
                    sides.push([face, line, side]);
                }
                let names = self.tube_names(q.from(4));
                return Ok((self.out()).named(Node::Box([from, to, a, cap], &sides), &names));
            }
            _ => return Err(stop),
        };
        Ok(self.out().mk(node))
    }

    /// The value, whose variables are below `d`, as a term.
    pub fn read_back(&mut self, r: &Ren, v: Val, d: u32) -> Read {
        let node = match self.view(v) {
            View::Nat(n) => return Ok(self.nat_node(n)),
            View::Var(l) | View::Dim(l) | View::CofVar(l) => match self.goes_to(r, v, l, d) {
                Some(to) => return Ok(self.out().var(r.depth(d) - 1 - to)),
                None => return self.out_of_scope(r, v, d),
            },
            View::Zero => Node::Zero,
            View::One => Node::One,
            View::Star => Node::Star,
            View::Nothing => return Err(self.stop(Why::Untyped, v, None)),
            View::Interval => Node::Interval,
            View::CofSort => Node::CofSort,
            View::Top => Node::Top,
            View::Bot => Node::Bot,
            View::Symbol(p) => Node::Sym(p),
            View::Char(c) => Node::Char(char::from_u32(c).expect("a character")),
            View::Type(l) => return Ok(self.universe_node(l)),
            View::Con(c, fields) if fields.is_empty() => Node::Con(c, &[]),
            View::Rigid(f, _, args) | View::Call(f, _, args)
                if args.is_empty() && !(v.waits() && r.through.contains(&f)) =>
            {
                return Ok(self.constant_node(v));
            }
            view => return self.read_once(r, v, view, d),
        };
        Ok(self.out().mk(node))
    }

    /// From now on this variable, and no other of its level, goes to that level. Gives where it went before.
    pub fn send(&self, r: &mut Ren, x: Val, to: u32) -> Option<u32> {
        let (View::Var(l) | View::Dim(l) | View::CofVar(l)) = self.view(x) else {
            return None;
        };
        let binder = (x.tag() == Tag::Var).then(|| self.binder_of(x));
        r.extra.0.insert(l, (to, binder)).map(|it| it.0)
    }

    /// The level at which a variable is written, if it is.
    fn goes_to(&self, r: &Ren, v: Val, l: u32, d: u32) -> Option<u32> {
        // (with no context and all in hand, or for a person, by its level)
        let all = self.reading.shows || r.env == Val::NONE && r.prefix == r.src && r.src > 0;
        let shown = all && l >= OPENED && r.extra.get(l).is_none();
        let l = if shown { self.level_of_atom(l) } else { l };
        let to = (r.below(l, d)).filter(|_| !self.is_hidden(r, v, l))?;
        if l < r.prefix || self.reading.shows || v.tag() != Tag::Var {
            return Some(to);
        }
        let own = || {
            let there =
                (l < self.count(r.env)).then(|| self.last(self.cut(r.env, l + 1), l + 1))?;
            matches!(self.view(there), View::Var(k) if k == l).then(|| self.binder_of(there))
        };
        let binder = match r.extra.0.get(&l) {
            Some(it) => it.1.or_else(own),
            None => Some(READ),
        };
        binder
            .is_none_or(|it| it == self.binder_of(v))
            .then_some(to)
    }

    /// At this level the context that is read from has something else than `v`: a let's value, what a face has fixed, another binder's
    /// variable or a dead entry.
    fn is_hidden(&self, r: &Ren, v: Val, l: u32) -> bool {
        // (a person is shown the name that the level has)
        let asked = r.occurs.is_some() || !self.reading.shows;
        asked && l < r.prefix.min(self.count(r.env)) && {
            let there = self.last(self.cut(r.env, l + 1), l + 1);
            let same = || v.tag() == Tag::Var && self.binder_of(there) == self.binder_of(v);
            // (a match may have said what it is)
            let said = || {
                let may = !r.bare && r.occurs.is_none() && v.tag() == Tag::Var && l < r.home.depth;
                may && self.last(self.cut(r.home.born, l + 1), l + 1) == self.part(v, 1)
            };
            there != v && !matches!(self.view(there), View::Var(k) if k == l && same()) && !said()
        }
    }

    /// In 32 bits; 0 of the empty one.
    fn list_number(&self, list: Val) -> u64 {
        let at = if list == Val::NONE {
            0
        } else {
            1 + list.payload()
        };
        u32::try_from(at)
            .expect("a list lies past 32 bits of the heap")
            .into()
    }

    /// What names the renaming, for a value or text with these flags.
    fn key(&self, r: &Ren, flags: u64, d: u32) -> [u64; 2] {
        assert!(
            r.prefix <= r.src,
            "a renaming keeps more variables than it has"
        );
        assert!(r.stamp != 0 || r.src == r.dst && r.src == r.prefix && r.occurs.is_none());
        // (how a value is written turns on what is assumed where it is read)
        let held = u64::from(r.home.held().0) << 32;
        let env = self.list_number(r.env) | held;
        let [a, b] = match r.stamp {
            _ if flags & (OPEN | ATOMS | META) == 0
                && r.way != Way::Normal
                && !self.reading.shows =>
            {
                [held, 0]
            }
            0 if r.bare => [env, u64::from(d) | 1 << 36],
            0 if r.takes_texts() => [env, u64::from(d) | 1 << 32],
            0 => [
                env,
                u64::from(d) | 3 << 32 | u64::from(1 + self.count(r.lets)) << 40,
            ],
            stamp => [stamp.into(), u64::from(d) | 2 << 32],
        };
        let left = u64::from(!r.calls) | u64::from(self.leaves_matches) << 1;
        [a, b | left << 37]
    }

    /// A reading that names a blank, and a failure, hold until something is solved.
    fn kept(&self, read: Read) -> u64 {
        let now = u64::from(self.blanks.moves + 1) << 33;
        match read {
            Ok(t) if self.terms.hole(t) => now | u64::from(t.0),
            Ok(t) => t.0.into(),
            Err(stop) if stop.why == Why::Untyped => now | FAILED | u64::from(stop.way),
            Err(stop) => now | FAILED | LOCAL | u64::from(stop.way),
        }
    }

    pub(crate) fn finished(&mut self, key: [u64; 4]) -> Option<Tm> {
        let kept = self.reading.finished.get(key);
        let t = self.recalled(kept)?.ok()?;
        self.reading.tried += u32::from(kept >> 33 != 0);
        Some(t)
    }

    /// `tried`: it rests on what a trial has made, and may be given up with that.
    pub(crate) fn keep_finished(&mut self, key: [u64; 4], t: Tm, tried: bool) {
        let now = (u64::from(self.blanks.moves + 1) << 33) * u64::from(tried);
        let kept = self.kept(Ok(t)) | now;
        self.reading.finished.put(key, kept);
    }

    fn recalled(&mut self, kept: u64) -> Option<Read> {
        self.reading.is_local(kept >= LOCAL);
        let kept = if cfg!(antt_plain_way) {
            0
        } else {
            kept % LOCAL
        };
        let good = kept != 0 && (kept >> 33 == 0 || kept >> 33 == u64::from(self.blanks.moves + 1));
        good.then(|| match kept & FAILED {
            0 => Ok(Tm(kept as u32)),
            _ => Err(Stop {
                why: self.reading.ways[kept as u32 as usize].2,
                way: kept as u32,
            }),
        })
    }

    fn read_once(&mut self, r: &Ren, v: Val, view: View<'h>, d: u32) -> Read {
        self.meter.probe();
        match self.as_variable(r, v) {
            Some(level) if r.bare && level < r.prefix => self.name_the_let(r.home, level, v),
            Some(level) => return Ok(self.out().var(r.depth(d) - 1 - level)),
            None => {}
        }
        if self.reading.shows
            && !r.bare
            && let Some(t) = self.as_a_part(r, v, d)
        {
            return Ok(t);
        }
        if v.tag() == Tag::Rec
            && let Some(&whole) = self.reading.wholes.get(&v)
            && let Ok(t) = self.read_back(r, whole, d)
        {
            return Ok(t);
        }
        if r.at_data && !r.closed_too && v.flags() & (OPEN | ATOMS | META) == 0 {
            return self.read_back(&Ren::own(r.home), v, d);
        }
        if r.way == Way::Scan && !self.offends(r, v, d) {
            return Ok(self.out().mk(Node::Star));
        }
        let of = std::mem::replace(&mut self.reading.of, Val::NONE);
        if (self.reading.folds || r.occurs.is_some())
            && let Some(t) = self.as_solution(r, v, of, d)
        {
            return Ok(t);
        }
        // (what is kept of it may be recalled under a face, where it reads otherwise)
        self.reading.is_local(v.flags() & ATOMS != 0);
        let [mut a, mut b] = self.key(r, v.flags(), d);
        let renamed = b & !LETTER != 0;
        let own = r.stamp == 0 && renamed;
        b |= u64::from(self.reading.folds && renamed) << 34;
        b |= u64::from(self.reading.afresh && renamed) << 39;
        b |= u64::from(self.reading.lasts && renamed) << 62;
        b |= u64::from(r.opens && self.reading.calls > 0 && renamed) << 35;
        if of != Val::NONE && own && v.tag() == Tag::Con {
            let parts = [Val::nat(a >> 32), Val::nat(a as u32 as u64), of];
            (a, b, self.reading.of) = (self.mk_tuple(parts).0, b | 1 << 63, of);
        }
        let known = self.reading.by(b).get([v.0, a, b]);
        if let Some(known) = self.recalled(known) {
            self.reading.of = Val::NONE;
            return known;
        }
        // (a face may be put into what holds a dimension, and under one an eliminator is run otherwise)
        let anywhere = r.anywhere != 0 && renamed && v.flags() & ATOMS == 0;
        let anywhere = anywhere && self.reading.faces.is_empty() && !self.reading.shows;
        let anywhere = anywhere.then_some([v.0, r.anywhere.into(), b | u64::from(u32::MAX)]);
        let moved = anywhere.and_then(|key| self.read_elsewhere(r, key, d));
        if let Some(t) = moved.filter(|_| !cfg!(antt_audit_read_back)) {
            self.reading.by(b).put([v.0, a, b], t.0.into());
            return Ok(t);
        }
        self.deeper();
        self.meter.enters();
        let outer = std::mem::replace(&mut self.reading.leaned, usize::MAX);
        let (local, inside) = (self.reading.local, self.reading.again);
        // (a value is kept from its second reading on, but not inside another that is read again)
        let again = anywhere.is_some() && self.reading.once.has(v.payload());
        if anywhere.is_some() {
            self.reading.once.add(v.payload());
        }
        self.reading.again |= again;
        let read = match v.neutral() {
            true => self.read_neutral(r, v, d),
            false => (self.read_object(r, v, view, d)).map_err(|stop| match view {
                View::Eq(..) | View::And(..) | View::Or(..) => self.through(v, stop, None),
                View::ExtLam(_) | View::PathCon(..) | View::Cube(_) => self.through(v, stop, None),
                _ => stop,
            }),
        };
        self.meter.leaves();
        self.reading.again = inside;
        assert!(
            moved.is_none_or(|t| read == Ok(t)),
            "a reading turns on its place"
        );
        if self.holds_anywhere(outer) && !read.is_err_and(|stop| stop.why == Why::Bound) {
            let here = renamed && (r.anywhere == 0 || self.was_local(local, v.flags()));
            let kept = self.kept(read);
            (self.reading.by(b)).put([v.0, a, b], kept | (LOCAL * u64::from(here)));
            if let (Some(key), Ok(t), false) = (anywhere, read, here)
                && (again && !inside && !self.terms.hole(t))
            {
                let front = self.front_named(r, d - self.terms.least(t).min(d));
                (self.reading.anywhere).put(key, u64::from(d) << 32 | u64::from(t.0));
                (self.reading.anywhere).put([key[0], key[1], key[2] - 1], front);
            }
        }
        if !renamed {
            self.reading.local = local;
        }
        read
    }

    /// What was read since the count was `since` may turn on its place, or on a type that is found later.
    fn was_local(&self, since: u32, flags: u64) -> bool {
        let later = self.blanks.hidden && flags & META != 0;
        self.reading.local != since || !self.reading.faces.is_empty() || later
    }

    /// The entries of the context that is read from, as far as they are below this level.
    fn front_named(&self, r: &Ren, level: u32) -> u64 {
        let [env, born] = [r.env, r.home.born].map(|it| self.list_number(self.cut(it, level)));
        (env << 32 | born) + 1
    }

    /// What was read at another depth, or in another context with the variables that it names, as it is written here.
    fn read_elsewhere(&mut self, r: &Ren, key: [u64; 3], d: u32) -> Option<Tm> {
        let kept = self.reading.anywhere.get(key);
        (kept != 0 && !cfg!(antt_plain_way)).then_some(())?;
        let (t, then) = (Tm(kept as u32), (kept >> 32) as u32);
        let named = then - self.terms.least(t).min(then);
        let front = self.reading.anywhere.get([key[0], key[1], key[2] - 1]);
        (named <= d && front == self.front_named(r, named)).then_some(())?;
        if d == then {
            return Some(t);
        }
