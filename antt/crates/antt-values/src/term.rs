// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Terms: one store for all threads. What is loaded is hash-consed in one table, and what a task makes in a table of its own.
//!
//! A node is three words (tag, flags and length; bound and weight; the lower half of the mask of its free variables), then
//! its operands, then the upper half if that is not zero by the bound. Before it lies a cell for the first node that has it
//! for its youngest child, which is found there and in no table.

use crate::globals::{ConId, DataId, DefId, RecId, SymId};
use crate::level::FIRST_BLANK;
use crate::limit::{Limit, limit};
use crate::raw::{Apart, Chunk, LONGEST, Table, Words, as_words, words_as, zeroed};
use std::borrow::Cow;
use std::sync::atomic::{AtomicU64, AtomicUsize, Ordering::*};
use std::sync::{Arc, Mutex, MutexGuard, PoisonError, RwLock, RwLockReadGuard};

macro_rules! ids {
    ($($(#[$doc:meta])* $name:ident),*) => { $(
        $(#[$doc])*
        #[derive(Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord, Debug, Default)]
        #[repr(transparent)]
        pub struct $name(pub u32);
    )* };
}
pub(crate) use ids;
ids!(
    Tm,
    /// An interned string: a label, an item's name, or a text literal.
    Name,
    /// An interned level (level.rs).
    Level,
    /// An interned list of levels.
    Levels,
    /// An interned list of names.
    Labels,
    /// An interned list of words, for whoever wants one id for it in all threads.
    List,
    /// A blank of the task in hand.
    BlankId
);

impl Levels {
    pub const NONE: Levels = Levels(0);

    /// The list is known to be the first parameters in order: such lists fill the first chunk of the store.
    pub fn stand_for_themselves(self) -> bool {
        self.0 < 1 << 10
    }
}

/// Numerals below this are [`Node::Nat`], the others [`Node::Big`].
pub const SMALL: u64 = 1 << 59;
/// An application has at most this many arguments, or, of an eliminator, its parameters, motives and methods; only with
/// that many is it the head of another.
pub const MAX_ARGS: usize = 64;

/// The text holds a former of the cube (a dimension, a face, a Kan operation, an extension type, a subtype or a system).
pub const DIM: u8 = 1;
/// The text names a symbol or an item, but for the built-in definitions.
pub const SYM: u8 = 2;
/// The text names a level parameter.
pub const LEVEL: u8 = 4;
/// The mask may hold variables that do not occur, and those past it are not listed.
pub const FUZZY: u8 = 8;
/// Told to a builder: a level blank stands in the node.
const HOLE: u8 = 16;
/// In a node's second word: it holds a blank; it shares its environment with one.
const HAS_BLANK: u32 = 1 << 31;
const ROOTED: u32 = 1 << 30;

/// What a λ binds.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Binder {
    Term,
    Dim,
    Cof,
    Proof(Tm),
}

/// A node as it is read and made. ↑: under one more variable. Variables of all classes share one numbering.
#[derive(Clone, Copy, Debug)]
pub enum Node<'a> {
    Var(u32),
    Def(DefId, Levels),
    /// type, value, body ↑
    Let(Tm, Tm, Tm),
    /// type, term
    The(Tm, Tm),
    Type(Level),
    /// domain, codomain ↑
    Pi(Tm, Tm),
    /// body ↑; [`Terms::lams`] sees through a run of them
    Lam(Binder, Tm),
    App(Tm, &'a [Tm]),
    /// field k is under the k earlier ones
    RecTy(Labels, &'a [Tm]),
    Rec(Labels, &'a [Tm]),
    Proj(Tm, Name),
    Data(DataId, u32, Levels),
    /// declaration, sort, levels, and how many parameters, motives and methods it takes, and how many indices
    Elim(DataId, u32, Levels, u32, u32),
    Con(ConId, &'a [Tm]),
    PathCon(ConId, Levels),
    Record(RecId, Levels),
    Nat(u64),
    /// the digits in base 2³², the least first, the last not zero
    Big(&'a [u32]),
    Char(char),
    Str(Name),
    Interval,
    Zero,
    One,
    CofSort,
    Eq(Tm, Tm),
    And(Tm, Tm),
    Or(Tm, Tm),
    Top,
    Bot,
    Sym(SymId),
    PrfSort(Tm),
    Star,
    /// the number of dimensions, and under them the family and the faces [φ, u]
    Ext(u32, Tm, &'a [[Tm; 2]]),
    /// body ↑
    ExtLam(Tm),
    ExtApp(Tm, &'a [Tm]),
    /// A, φ, u
    Sub(Tm, Tm, Tm),
    InS(Tm),
    OutS(Tm),
    Sys(&'a [[Tm; 2]]),
    /// r, s, line ↑, term
    Coe([Tm; 4]),
    FCoe([Tm; 4]),
    /// r, s, line ↑ (a sort at its parameters), term; indices
    TCoe([Tm; 4], &'a [Tm]),
    /// r, s, A, cap; tubes [φ, u ↑]
    HCom([Tm; 4], &'a [[Tm; 2]]),
    /// r, s, A, term; tubes [φ, B ↑]
    Cap([Tm; 4], &'a [[Tm; 2]]),
    /// r, s, A, cap; sides [φ, B ↑, u]
    Box([Tm; 4], &'a [[Tm; 3]]),
    /// r, A, B, e
    V([Tm; 4]),
    /// r, A, B, e, u, v
    VIn([Tm; 6]),
    /// r, A, B, e, t
    VProj([Tm; 5]),
    // The kernel gets none of these.
    /// the term in the environment made of these, outermost first
    Moved(Tm, &'a [Tm]),
    /// a partial element whose proof takes no index
    Delay(Tm),
    /// evaluated when its head form is needed
    Later(Tm),
    /// an operation of kan.rs on the values of these
    Prim(u32, &'a [Tm]),
    /// It is the first in all but that the second goes with it.
    Both(Tm, Tm),
    /// A blank at a place (place.rs), of which the children are what is written out.
    Blank(BlankId),
    /// A child of a blank's node: it gives nothing for so many levels. It has no value, and goes on the wire as stars.
    Nothing(u32),
}

/// The tags of nodes: those of the wire, then the store's own.
pub mod tag {
    macro_rules! tags { ($($name:ident),*) => { #[allow(clippy::upper_case_acronyms, clippy::enum_variant_names)] enum T { $($name),* } $(pub const $name: u8 = T::$name as u8;)* } }
    tags!(
        VAR, DEF, LET, THE, TYPE, PI, LAM, APP, RECTY, REC, PROJ, DATATY, CON, ELIM, PATHCON,
        RECORDTY, ITYPE, I0, I1, COFTYPE, COFEQ, COFAND, COFOR, COFTOP, COFBOT, PRFTYPE, PRF, BIND,
        ILAM, CLAM, LAMP, EXT, EXTBODY, EXTLAM, EXTAPP, SUBTY, INS, OUTS, SYS, COE, FCOE, TCOE,
        HCOM, VTY, VIN, VPROJ, BOX, CAP, LIT, COFSYM, SPEC, NAT, BIG, CHAR, STR, MOVED, DELAY,
        LATER, PRIM, LIST, BYTES, MAX, BLANK, BOTH
    );
}
use tag::*;

/// How many operands at the front are no children.
#[inline(always)]
fn plain(tag: u8, len: usize) -> usize {
    match tag {
        LAM | ILAM | CLAM | LAMP | BLANK => 3,
        EXT => 2,
        RECTY | REC | PROJ | CON | MOVED | PRIM | PI | LET => 1,
        EXTLAM | COE | FCOE | TCOE | HCOM | CAP | BOX => 1,
        LIST | VAR | DEF | TYPE | DATATY | ELIM | PATHCON | RECORDTY | NAT | BIG | CHAR | STR
        | COFSYM | BYTES | MAX | BIND => len,
        _ => 0,
    }
}

/// How many more variables are bound over child `k`.
#[inline(always)]
fn binds(tag: u8, first: u32, k: usize) -> u32 {
    match tag {
        LAM | ILAM | CLAM | EXTLAM => 1,
        PI | LAMP => u32::from(k == 1),
        LET | COE | FCOE | TCOE => u32::from(k == 2),
        RECTY => k as u32,
        EXT => first,
        HCOM | CAP => u32::from(k >= 4 && k % 2 == 1),
        BOX => u32::from(k >= 4 && k % 3 == 2),
        _ => 0,
    }
}

const HEAD: usize = 3;
/// Only a text or a numeral has so many operands.
const SHORT: usize = 1 << 22;
pub const DEEP: u64 = 1 << 63;
/// A node lists its variables from 63 on behind its operands, if they are no more than this.
const MAX_FAR: usize = 128;
const DOORS: usize = 32;
/// Places that a builder reserves in the table at a time.
const BATCH: usize = 1 << 10;

pub struct Terms {
    words: Words,
    /// rows of a node's hash above its id; one table behind several locks, so that threads do not meet at one
    table: [Apart<RwLock<Arc<Table<AtomicU64>>>>; DOORS],
    pens: AtomicUsize,
    /// the words that were given out for what lasts
    lasting: AtomicUsize,
    /// places of the table that are taken or reserved
    taken: Apart<AtomicUsize>,
    vars: [Tm; 512],
    /// the room for drafts of pens that are gone
    idle: Mutex<Vec<Chunk>>,
}

/// One step of a node's hash, from its tag over its operands.
#[inline(always)]
fn step(h: u32, x: u32) -> u32 {
    let z = h.wrapping_mul(0x9E37_79B1).wrapping_add(x);
    let z = (z ^ z >> 16).wrapping_mul(0x85EB_CA6B);
    z ^ z >> 13
}

/// Where the search for a node begins.
#[inline(always)]
fn row(hash: u32, table: &[AtomicU64]) -> usize {
    ((u64::from(hash) * table.len() as u64) >> 32) as usize
}

/// The operands of a name's node.
fn spelled(bytes: &[u8]) -> impl Iterator<Item = u32> {
    let (whole, rest) = bytes.as_chunks();
    let last = rest.iter().rev().fold(0, |w, &b| w << 8 | u32::from(b));
    let words = whole.iter().map(|&c| u32::from_le_bytes(c));
    [bytes.len() as u32].into_iter().chain(words).chain([last])
}

impl Terms {
    /// With room for so many words.
    pub(crate) fn new(words: usize) -> Terms {
        let table = Arc::new(zeroed(8 * BATCH).unwrap_or_else(|| limit(Limit::Memory)));
        let mut terms = Terms {
            pens: AtomicUsize::new(0),
            lasting: AtomicUsize::new(0),
            words: Words::new(words),
            table: std::array::from_fn(|_| Apart(RwLock::new(table.clone()))),
            taken: Apart(AtomicUsize::new(0)),
            vars: [Tm(0); 512],
            idle: Mutex::default(),
        };
        // a pen of their own, which no other list is written with
        let pen = &mut Pen::default();
        assert!((1..=24).all(|n| terms.build(pen).identity(n).stand_for_themselves()));
        terms.vars = std::array::from_fn(|ix| terms.build(pen).var(ix as u32));
        terms
    }

    pub fn lasting(&self) -> usize {
        self.lasting.load(Relaxed)
    }

    #[inline(always)]
    fn head(&self, t: u32) -> u32 {
        self.words.word(t as usize)
    }

    #[inline(always)]
    fn ops(&self, t: u32) -> &[u32] {
        self.words
            .get(t as usize + HEAD, (self.head(t) >> 10) as usize)
    }

    /// The operands of any node. The head has no room for the length of a long text or numeral: the rest is in its weight.
    fn all_ops(&self, t: u32) -> &[u32] {
        let (head, at) = (self.head(t), t as usize);
        let more = match head as u8 & 63 {
            BIG | BYTES => (self.words.word(at + 1) as usize & 255) - 1,
            _ => 0,
        };
        (self.words).get(at + HEAD, more * SHORT + (head >> 10) as usize)
    }

    /// It is the node of this tag and these operands.
    #[inline(always)]
    fn is(&self, t: u32, tag: u8, ops: &[u32]) -> bool {
        self.head(t) & !(15 << 6) == u32::from(tag) | (ops.len() as u32) << 10
            && (!matches!(tag, BIG | BYTES) || self.all_ops(t).len() == ops.len())
            && (self.words.get(t as usize + HEAD, ops.len()).iter().zip(ops)).all(|(a, b)| a == b)
    }

    /// What a reference at these levels is told.
    #[inline(always)]
    fn open(&self, ls: Levels) -> u8 {
        let named = |&l: &Level| self.level_scope(l) > 0;
        match ls {
            Levels::NONE => 0,
            _ if self.hole(Tm(ls.0)) => LEVEL | HOLE,
            _ => u8::from(self.levels(ls).iter().any(named)) * LEVEL,
        }
    }

    /// [`DIM`], [`SYM`], [`LEVEL`].
    #[inline(always)]
    pub fn flags(&self, t: Tm) -> u8 {
        (self.head(t.0) >> 6) as u8 & 15
    }

    /// Bit i: the variable i occurs, i < 63. Bit 63: a later one does. Of a [`FUZZY`] node it may have more bits.
    #[inline(always)]
    pub fn mask(&self, t: Tm) -> u64 {
        let [a, b, low] = self.words.three(t.0 as usize);
        u64::from(low) | u64::from(self.high(t.0, a, b)) << 32
    }

    /// The upper half of the mask, which lies behind the operands if a variable from 32 on is free.
    #[inline(always)]
    fn high(&self, t: u32, a: u32, b: u32) -> u32 {
        match b << 2 >> 10 {
            ..=32 => 0,
            _ => self.words.word(t as usize + HEAD + (a >> 10) as usize),
        }
    }

    /// What lies behind that.
    #[inline(always)]
    fn behind(&self, t: Tm) -> usize {
        t.0 as usize + HEAD + (self.head(t.0) >> 10) as usize + usize::from(self.loose(t) > 32)
    }

    /// The free variables from 63 on, in order, of a term that has some; None if it is [`FUZZY`].
    #[inline]
    pub fn far(&self, t: Tm) -> Option<&[u32]> {
        let end = self.behind(t);
        (self.flags(t) & FUZZY == 0).then(|| self.words.get(end + 1, self.words.word(end) as usize))
    }

    /// One more than the largest free variable; 0 if the term is closed.
    #[inline(always)]
    pub fn loose(&self, t: Tm) -> u32 {
        self.words.word(t.0 as usize + 1) << 2 >> 10
    }

    /// No free variable is less.
    pub fn least(&self, t: Tm) -> u32 {
        match self.mask(t).trailing_zeros() {
            64 => u32::MAX,
            63 => self.far(t).map_or(63, |it| it[0]),
            x => x,
        }
    }

    /// How many of the innermost `under` variables reach to the last that it may name.
    pub(crate) fn innermost_named(&self, t: Tm, under: u32) -> u32 {
        let (mask, near) = (self.mask(t), under.min(63));
        let far = match under > 63 && mask >= DEEP || self.rooted(t) {
            true => self
                .far(t)
                .map(|it| &it[..it.partition_point(|&x| x < under)]),
            false => Some(&[][..]),
        };
        let near = 64 - (mask & ((1 << near) - 1)).leading_zeros();
        far.map_or(under, |far| far.last().map_or(near, |x| x + 1))
    }

    /// A blank or a level blank stands in it.
    #[inline(always)]
    pub fn hole(&self, t: Tm) -> bool {
        self.words.word(t.0 as usize + 1) & HAS_BLANK != 0
    }

    /// A blank in it shares the variables around the term (then `loose` is the depth of its place), or those that it binds.
    #[inline(always)]
    pub fn rooted(&self, t: Tm) -> bool {
        self.words.word(t.0 as usize + 1) & ROOTED != 0
    }

    /// Of a blank's node, as `Builder::blank` was given them.
    #[inline]
    pub(crate) fn placing(&self, t: Tm) -> (u32, u32, &[Tm]) {
        let o = self.ops(t.0);
        (o[1], o[2], words_as(&o[3..]))
    }

    /// It may be a term of a context of this depth.
    #[inline]
    pub fn fits(&self, t: Tm, depth: u32) -> bool {
        self.loose(t) == depth || self.loose(t) < depth && !self.rooted(t)
    }

    /// Of a rooted term: the least index that a blank shares, and the variables that are written out, as `mask` and `far`.
    #[inline]
    pub(crate) fn written(&self, t: Tm) -> (u32, u64, Option<&[u32]>) {
        let end = self.behind(t);
        let w = |k| self.words.word(end + k);
        let far = (w(3) != u32::MAX).then(|| self.words.get(end + 4, w(3) as usize));
        (w(0), u64::from(w(1)) | u64::from(w(2)) << 32, far)
    }

    #[inline(always)]
    pub fn tag(&self, t: Tm) -> u8 {
        self.head(t.0) as u8 & 63
    }

    /// One former over as many children, whatever their variables are called.
    pub(crate) fn same_former(&self, t: Tm, u: Tm) -> bool {
        let (tag, [x, y]) = (self.tag(t), [t, u].map(|t| self.ops(t.0)));
        let named = matches!(tag, LAM | ILAM | CLAM | LAMP | PI | LET);
        let own = plain(tag, x.len());
        tag == self.tag(u) && own < x.len() && x.len() == y.len() && (named || x[..own] == y[..own])
    }

    /// The children alone.
    #[inline]
    pub fn children(&self, t: Tm) -> &[Tm] {
        let o = self.ops(t.0);
        words_as(&o[plain(self.tag(t), o.len())..])
    }

    pub fn alike_but_children(&self, a: Tm, b: Tm) -> bool {
        let own = |t: Tm| {
            let o = self.all_ops(t.0);
            (self.tag(t), &o[..plain(self.tag(t), o.len())])
        };
        own(a) == own(b)
    }

    /// How many nodes the term has, and how many written out as a tree; no more than `most` are counted.
    pub fn sizes(&self, t: Tm, most: u64) -> (u64, Option<u64>) {
        let (mut todo, mut known) = (vec![t], crate::Map::<Tm, u64>::default());
        let mut met = crate::Set::default();
        while let Some(&t) = todo.last() {
            let (before, all) = (todo.len(), self.children(t));
            todo.extend(all.iter().filter(|it| !known.contains_key(it)));
            if met.insert(t) && met.len() as u64 > most {
                return (most, None);
            }
            if todo.len() == before {
                let size = (all.iter()).fold(1, |n: u64, it| n.saturating_add(known[it]));
                known.insert(t, size);
                todo.pop();
            }
        }
        (known.len() as u64, Some(known[&t]))
    }

    /// The names that a form of the cube gives its dimensions, in the order of the children; none if it gives none.
    pub fn dimensions(&self, t: Tm) -> &[Name] {
        match self.tag(t) {
            EXT => self.labels(Labels(self.ops(t.0)[1])),
            EXTLAM | COE | FCOE | TCOE | HCOM | CAP | BOX => self.labels(Labels(self.ops(t.0)[0])),
            _ => &[],
        }
    }

    /// The name that a Π, λ or let gives its variable; `Name(0)` if there is none.
    pub fn binder(&self, t: Tm) -> Name {
        match self.tag(t) {
            PI | LET => Name(self.ops(t.0)[0]),
            LAM | ILAM | CLAM | LAMP => Name(self.ops(t.0)[2]),
            _ => Name(0),
        }
    }

    /// The size of the term as a tree, or 255 if that is less.
    #[inline(always)]
    pub fn weight(&self, t: Tm) -> u8 {
        self.words.word(t.0 as usize + 1) as u8
    }

    /// Of a λ: how many λs of any class it begins with, and the body under them.
    #[inline(always)]
    pub fn lams(&self, t: Tm) -> (u32, Tm) {
        match self.head(t.0) as u8 & 63 {
            LAM | ILAM | CLAM | LAMP => {
                let at = t.0 as usize + HEAD;
                (self.words.word(at), Tm(self.words.word(at + 1)))
            }
            _ => (0, t),
        }
    }

    /// The children, each with the number of variables bound over it. (Of `Moved`: the environment alone.)
    pub fn kids(&self, t: Tm) -> impl Iterator<Item = (Tm, u32)> {
        let (tag, o) = (self.head(t.0) as u8 & 63, self.ops(t.0));
        let first = o.first().copied().unwrap_or(0);
        let each = move |(k, &c)| (Tm(c), binds(tag, first, k));
        o[plain(tag, o.len())..].iter().enumerate().map(each)
    }

    /// Whether a variable in `lo..hi` occurs: exact, whatever the mask says.
    #[inline]
    pub fn mentions(&self, t: Tm, lo: u32, hi: u32) -> bool {
        match self.exact_mask(t) {
            Some(it) => it.unbounded_shr(lo) & !u64::MAX.unbounded_shl(hi.saturating_sub(lo)) != 0,
            None => self.is_written_with(t, lo, hi),
        }
    }

    /// The mask, if it has the variables that are written out or shared by a blank, and no others.
    #[inline(always)]
    pub fn exact_mask(&self, t: Tm) -> Option<u64> {
        let listed = || self.rooted(t) && self.written(t).2.is_some();
        Some(self.mask(t)).filter(|&it| it < DEEP && (self.flags(t) & FUZZY == 0 || listed()))
    }

    fn is_written_with(&self, t: Tm, lo: u32, hi: u32) -> bool {
        let mut seen = crate::hash::Set::default();
        let mut work = vec![(t, 0)];
        while let Some((t, d)) = work.pop() {
            let (lo, hi) = (lo + d, (hi + d).min(self.loose(t)));
            if lo >= hi {
                continue;
            }
            if hi == self.loose(t) {
                return true;
            }
            if self.tag(t) == BLANK && matches!(self.placing(t), (1.., skip, _) if skip < hi) {
                return true;
            }
            if hi <= 63 {
                let some = self.mask(t) >> lo & !(u64::MAX << (hi - lo)) != 0;
                if !some || self.flags(t) & FUZZY == 0 {
                    if some {
                        return true;
                    }
                    continue;
                }
            }
            if seen.insert((t, d)) {
                work.extend(self.kids(t).map(|(c, k)| (c, d + k)));
            }
        }
        false
    }

    /// The variables that occur, ascending: exact too.
    pub fn all_free(&self, t: Tm) -> Vec<u32> {
        let (mut seen, mut work) = (crate::hash::Set::default(), vec![(t, 0)]);
        let mut found = vec![false; self.loose(t) as usize];
        while let Some((t, d)) = work.pop() {
            let mut is = |x: u32| x.checked_sub(d).map(|x| found[x as usize] = true);
            if self.loose(t) <= d {
                continue;
            }
            if self.flags(t) & FUZZY == 0 {
                crate::close::Bits(self.mask(t) & !DEEP).for_each(|x| _ = is(x));
                let far = if self.mask(t) >= DEEP {
                    self.far(t)
                } else {
                    None
                };
                far.into_iter().flatten().for_each(|&x| _ = is(x));
            } else if seen.insert((t, d)) {
                if self.tag(t) == BLANK {
                    let (prefix, skip, _) = self.placing(t);
                    (skip..skip + prefix).for_each(|x| _ = is(x));
                }
                work.extend(self.kids(t).map(|(c, k)| (c, d + k)));
            }
        }
        Vec::from_iter((0..).zip(found).filter(|it| it.1).map(|it| it.0))
    }

    pub fn levels(&self, l: Levels) -> &[Level] {
        words_as(self.ops(l.0))
    }

    pub fn labels(&self, l: Labels) -> &[Name] {
        words_as(self.ops(l.0))
    }

    pub fn list(&self, l: List) -> &[u32] {
        self.ops(l.0)
    }

    /// The constant, then each parameter with its offset; a number is two words.
    pub(crate) fn level_words(&self, l: Level) -> &[u32] {
        self.ops(l.0)
    }

    pub fn bytes(&self, n: Name) -> Vec<u8> {
        self.spelling(n).collect()
    }

    pub fn spelling(&self, n: Name) -> impl ExactSizeIterator<Item = u8> {
        let o = self.all_ops(n.0);
        (0..o[0] as usize).map(|k| (o[1 + k / 4] >> (k % 4 * 8)) as u8)
    }

    /// The operands of a node of this tag. (These five read a form or two without the whole match.)
    #[inline(always)]
    fn tagged<const N: usize>(&self, t: Tm, tag: u8) -> Option<[u32; N]> {
        let word = |k| self.words.word(t.0 as usize + HEAD + k);
        (self.head(t.0) as u8 & 63 == tag).then(|| std::array::from_fn(word))
    }

    #[inline(always)]
    pub fn var(&self, t: Tm) -> Option<u32> {
        self.tagged(t, VAR).map(|[x]| x)
    }

    #[inline(always)]
    pub fn nat(&self, t: Tm) -> Option<u64> {
        self.tagged(t, NAT)
            .map(|[low, high]| u64::from(low) | u64::from(high) << 32)
    }

    #[inline(always)]
    pub fn def(&self, t: Tm) -> Option<(DefId, Levels)> {
        self.tagged(t, DEF).map(|[d, ls]| (DefId(d), Levels(ls)))
    }

    #[inline(always)]
    pub fn app(&self, t: Tm) -> Option<(Tm, &[Tm])> {
        self.tagged(t, APP)
            .map(|[f]| (Tm(f), &words_as(self.ops(t.0))[1..]))
    }

    /// The head and all its arguments, over however many nodes; an eliminator at its methods is a head. Of another term: itself, with no argument.
    #[inline]
    pub fn applied(&self, t: Tm) -> (Tm, Cow<'_, [Tm]>) {
        match self.app(t) {
            None => (t, Cow::default()),
            Some((f, args)) if self.app(f).is_none_or(|it| self.tag(it.0) == ELIM) => {
                (f, args.into())
            }
            Some(last) => self.applied_at_length(last),
        }
    }

    #[cold]
    fn applied_at_length<'a>(&'a self, (mut f, last): (Tm, &'a [Tm])) -> (Tm, Cow<'a, [Tm]>) {
        let mut runs = vec![last];
        while let Some((g, before)) = self.app(f).filter(|it| self.tag(it.0) != ELIM) {
            runs.push(before);
            f = g;
        }
        (f, runs.into_iter().rev().flatten().copied().collect())
    }

    /// Of an eliminator at arguments: its sort, how many indices it takes, and the arguments.
    #[inline(always)]
    pub fn cases(&self, t: Tm) -> Option<(u32, usize, &[Tm])> {
        let (e, args) = self.app(t)?;
        self.tagged(e, ELIM)
            .map(|[_, sort, _, _, indices]| (sort, indices as usize, args))
    }

    #[inline(always)]
    pub fn node(&self, t: Tm) -> Node<'_> {
        use Node::*;
        // (no arm can fail, so that a match on a few forms reads those alone)
        let (head, at) = (self.head(t.0), t.0 as usize + HEAD);
        let w = |k: usize| self.words.word(at + k);
        let o = |k: usize| Tm(w(k));
        let from = |k: usize| {
            words_as::<Tm>(
                self.words
                    .get(at + k, ((head >> 10) as usize).wrapping_sub(k)),
            )
        };
        let four = |k: usize| [o(k), o(k + 1), o(k + 2), o(k + 3)];
        match head as u8 & 63 {
            VAR => Var(w(0)),
            DEF => Def(DefId(w(0)), Levels(w(1))),
            LET => Let(o(1), o(2), o(3)),
            THE => The(o(0), o(1)),
            TYPE => Type(Level(w(0))),
            PI => Pi(o(1), o(2)),
            LAM => Lam(Binder::Term, o(3)),
            ILAM => Lam(Binder::Dim, o(3)),
            CLAM => Lam(Binder::Cof, o(3)),
            LAMP => Lam(Binder::Proof(o(3)), o(4)),
            APP => App(o(0), from(1)),
            RECTY => RecTy(Labels(w(0)), from(1)),
            REC => Rec(Labels(w(0)), from(1)),
            PROJ => Proj(o(1), Name(w(0))),
            DATATY => Data(DataId(w(0)), w(1), Levels(w(2))),
            ELIM => Elim(DataId(w(0)), w(1), Levels(w(2)), w(3), w(4)),
            CON => Con(ConId(w(0)), from(1)),
            PATHCON => PathCon(ConId(w(0)), Levels(w(1))),
            RECORDTY => Record(RecId(w(0)), Levels(w(1))),
            NAT => Nat(u64::from(w(0)) | u64::from(w(1)) << 32),
            BIG => Big(self.all_ops(t.0)),
            CHAR => Char(char::from_u32(w(0)).unwrap_or_default()),
            STR => Str(Name(w(0))),
            ITYPE => Interval,
            I0 => Zero,
            I1 => One,
            COFTYPE => CofSort,
            COFEQ => Eq(o(0), o(1)),
            COFAND => And(o(0), o(1)),
            COFOR => Or(o(0), o(1)),
            COFTOP => Top,
            COFBOT => Bot,
            COFSYM => Sym(SymId(w(0))),
            PRFTYPE => PrfSort(o(0)),
            PRF => Star,
            EXT => Ext(w(0), o(2), from(3).as_chunks().0),
            EXTLAM => ExtLam(o(1)),
            EXTAPP => ExtApp(o(0), from(1)),
            SUBTY => Sub(o(0), o(1), o(2)),
            INS => InS(o(0)),
            OUTS => OutS(o(0)),
            SYS => Sys(from(0).as_chunks().0),
            COE => Coe(four(1)),
            FCOE => FCoe(four(1)),
            TCOE => TCoe(four(1), from(5)),
            HCOM => HCom(four(1), from(5).as_chunks().0),
            CAP => Cap(four(1), from(5).as_chunks().0),
            BOX => Box(four(1), from(5).as_chunks().0),
            VTY => V(four(0)),
            VIN => VIn([0, 1, 2, 3, 4, 5].map(o)),
            VPROJ => VProj([0, 1, 2, 3, 4].map(o)),
            MOVED => Moved(o(0), from(1)),
            DELAY => Delay(o(0)),
            LATER => Later(o(0)),
            PRIM => Prim(w(0), from(1)),
            BOTH => Both(o(0), o(1)),
            BLANK => Blank(BlankId(w(0))),
            BIND => Nothing(w(0)),
            _ => unreachable!("no term"),
        }
    }

    fn idle(&self) -> MutexGuard<'_, Vec<Chunk>> {
        self.idle.lock().unwrap_or_else(PoisonError::into_inner)
    }

    /// A builder. It holds up the table's growth while it lives: keep it for a short run of calls, and never make two.
    pub(crate) fn build<'a>(&'a self, pen: &'a mut Pen) -> Builder<'a> {
        Builder {
            terms: self,
            table: None,
            pen,
        }
    }

    /// Takes the node whose operands have been laid into the chunk.
    #[inline(always)]
    fn write(&self, chunk: &mut Chunk, tag: u8, flags: u8, ops: &[u32]) -> u32 {
        let (first, kids) = (ops.first().copied().unwrap_or(0), plain(tag, ops.len()));
        let (mut own, mut marks, mut mask, mut loose) = (0, 0, 0, 0);
        let mut weight = 1 + (ops.len() / SHORT) as u32;
        for (k, &c) in ops[kids..].iter().enumerate() {
            let ([a, b, low], under) = (self.words.three(c as usize), binds(tag, first, k));
            let high = self.high(c, a, b);
            (own, marks) = (own | a | high >> 31 << 9, marks | b);
            mask |= (u64::from(low) | u64::from(high) << 32).unbounded_shr(under);
            loose = (b << 2 >> 10).saturating_sub(under).max(loose);
            weight += b & 255;
        }
        let own = (own >> 6) as u8 & 15 | flags;
        if own & FUZZY != 0 || matches!(tag, VAR | BLANK | MOVED) {
            return self.write_wide(chunk, tag, flags, ops);
        }
        let dim = u8::from(matches!(tag, ITYPE..=CAP | COFSYM | PRIM)) * DIM;
        let marks = marks & HAS_BLANK | (u32::from(own & HOLE != 0) * HAS_BLANK);
        let head = [
            0,
            u32::from(tag) | u32::from(own & !HOLE | dim) << 6 | (ops.len() as u32) << 10,
            marks | loose << 8 | weight.min(255),
            mask as u32,
        ];
        let at = self.words.take(chunk, head, ops.len()) + 1;
        if loose > 32 {
            self.words.take(chunk, [(mask >> 32) as u32], 0);
        }
        at
    }

    /// The same of any node: also of one with variables from 63 on, or with blanks that share variables.
    fn write_wide(&self, chunk: &mut Chunk, tag: u8, flags: u8, ops: &[u32]) -> u32 {
        let (mut flags, mut mask, mut loose, mut weight) = (flags, 0, 0, 1u8);
        let first = ops.first().copied().unwrap_or(0);
        if tag == VAR && first >= (1 << 22) - 1 {
            limit(Limit::Rows)
        }
        let tidy = |far: &mut Vec<u32>| {
            far.sort_unstable();
            far.dedup();
            if far.len() <= MAX_FAR {
