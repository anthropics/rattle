// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Terms: one hash-consed store for all threads. Equal ids are equal terms, and the other way round.
//!
//! A node is three words (tag, flags, weight and length; the mask of its free variables; a link), then its operands.
//! If it is long, or a variable from 31 on is free, the second word has the length; bound and mask lie behind the operands.

use crate::globals::{ConId, DataId, DefId, RecId, SymId};
use crate::limit::{Grown, filled};
use crate::limit::{Limit, Meter, limit};
use crate::raw::{Apart, Chunk, LONGEST, Near, Table, Words, as_words, words_as, zeroed};
use std::hash::{BuildHasher, RandomState};
use std::sync::atomic::{AtomicU32, AtomicU64, AtomicUsize, Ordering::*};
use std::sync::{Arc, Mutex, RwLock, RwLockReadGuard};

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
    List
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
/// The text names a symbol, or an item that has this flag: a definition, or a declaration that names another item or a literal.
pub const SYM: u8 = 2;
/// The text names a level parameter.
pub const LEVEL: u8 = 4;
/// The mask may hold variables that do not occur, and those past it are not listed.
pub const FUZZY: u8 = 8;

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
    // Never read from a frame.
    /// the term in the environment made of these, outermost first
    Moved(Tm, &'a [Tm]),
    /// a partial element whose proof takes no index
    Delay(Tm),
    /// evaluated when its head form is needed
    Later(Tm),
    /// an operation of kan.rs on the values of these
    Prim(u32, &'a [Tm]),
}

/// The tags of nodes: those of the wire, then the store's own.
pub(crate) mod tag {
    macro_rules! tags { ($($name:ident),*) => { #[allow(clippy::upper_case_acronyms, clippy::enum_variant_names)] enum T { $($name),* } $(pub const $name: u8 = T::$name as u8;)* } }
    tags!(
        VAR, DEF, LET, THE, TYPE, PI, LAM, APP, RECTY, REC, PROJ, DATATY, CON, ELIM, PATHCON,
        RECORDTY, ITYPE, I0, I1, COFTYPE, COFEQ, COFAND, COFOR, COFTOP, COFBOT, PRFTYPE, PRF, BIND,
        ILAM, CLAM, LAMP, EXT, EXTBODY, EXTLAM, EXTAPP, SUBTY, INS, OUTS, SYS, COE, FCOE, TCOE,
        HCOM, VTY, VIN, VPROJ, BOX, CAP, LIT, COFSYM, SPEC, NAT, BIG, CHAR, STR, MOVED, DELAY,
        LATER, PRIM, LIST, BYTES, MAX
    );
}
use tag::*;

/// How many operands at the front are no children.
#[inline(always)]
fn plain(tag: u8, len: usize) -> usize {
    match tag {
        LAM | ILAM | CLAM | LAMP => 2,
        RECTY | REC | PROJ | CON | EXT | MOVED | PRIM => 1,
        LIST | VAR | DEF | TYPE | DATATY | ELIM | PATHCON | RECORDTY | NAT | BIG | CHAR | STR
        | COFSYM | BYTES | MAX => len,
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
/// In the link of a node: it is in a draft.
const DRAFT: u32 = 1 << 31;
/// In the second word: the node's bound and mask lie behind its operands.
const WIDE: u32 = 1 << 31;
/// In the place of a length that is this or more.
const LONG: u32 = (1 << 14) - 1;
pub const DEEP: u64 = 1 << 63;
/// A node lists its variables from 63 on behind its operands, if they are no more than this.
const MAX_FAR: usize = 128;
const DOORS: usize = 32;
/// Places that a builder reserves in the table at a time.
const BATCH: usize = 1 << 10;

/// The nodes by their hashes. A row has a node's hash above its id.
struct Rows {
    rows: Table<AtomicU64>,
}

impl Rows {
    fn new(len: usize) -> Option<Arc<Rows>> {
        zeroed(len).map(|rows| Arc::new(Rows { rows }))
    }

    /// Where the search for a node begins.
    #[inline(always)]
    fn home(&self, hash: u32) -> usize {
        ((u64::from(hash) * self.rows.len() as u64) >> 32) as usize
    }

    /// The row's node, if it may have this hash; 0 of a free row.
    #[inline(always)]
    fn node(row: u64, hash: u32) -> Option<u32> {
        ((row >> 32) as u32 == hash || row == 0).then_some(row as u32)
    }
}

pub struct Terms {
    words: Words,
    /// behind each of these doors, so that threads do not meet at one lock
    table: [Apart<RwLock<Arc<Rows>>>; DOORS],
    growing: Mutex<()>,
    /// the room of drafts that were dropped, beyond what their pens keep
    spare: Mutex<Vec<Chunk>>,
    pens: AtomicUsize,
    /// of the session, so that no text can be written to crowd the table
    seed: u32,
    /// places of the table that are taken or reserved
    taken: Apart<AtomicUsize>,
}

/// One step of a hash.
#[inline(always)]
pub(crate) fn step(h: u32, x: u32) -> u32 {
    let z = h.wrapping_mul(0x9E37_79B1).wrapping_add(x);
    let z = (z ^ z >> 16).wrapping_mul(0x85EB_CA6B);
    z ^ z >> 13
}

/// The operands of a name's node.
fn spelled(bytes: &[u8]) -> impl Iterator<Item = u32> {
    let (whole, rest) = bytes.as_chunks();
    let last = rest.iter().rev().fold(0, |w, &b| w << 8 | u32::from(b));
    let words = whole.iter().map(|&c| u32::from_le_bytes(c));
    [bytes.len() as u32].into_iter().chain(words).chain([last])
}

/// How many operands the node has.
#[inline(always)]
fn len(it: Near) -> usize {
    match it.word(0) >> 18 {
        LONG => (it.word(1) % WIDE) as usize,
        short => short as usize,
    }
}

impl Terms {
    /// With room for so many words.
    pub fn new(words: usize) -> Terms {
        let words = Words::new(words);
        let table = Rows::new(8 * BATCH).unwrap_or_else(|| limit(Limit::Memory));
        let terms = Terms {
            growing: Mutex::default(),
            spare: Mutex::default(),
            pens: AtomicUsize::new(0),
            seed: RandomState::new().hash_one(0) as u32,
            words,
            table: std::array::from_fn(|_| Apart(RwLock::new(table.clone()))),
            taken: Apart(AtomicUsize::new(0)),
        };
        // a pen of their own, which no other list is written with
        let pen = &mut Pen::default();
        assert!((1..=24).all(|n| terms.build(pen).identity(n).stand_for_themselves()));
        terms
    }

    #[inline(always)]
    fn head(&self, t: u32) -> u32 {
        self.words.word(t as usize)
    }

    #[inline(always)]
    fn ops(&self, t: u32) -> &[u32] {
        let it = self.words.near(t as usize);
        it.run(HEAD, len(it))
    }

    fn hash(&self, tag: u8, ops: &[u32]) -> u32 {
        (ops.iter()).fold(self.seed ^ u32::from(tag), |h, &w| step(h, w))
    }

    /// The first node that was made to last over this one as its youngest child.
    #[inline(always)]
    #[allow(unsafe_code)]
    fn first_over(&self, t: u32) -> &AtomicU32 {
        // SAFETY: it is a node's third word, which `write` lays before the id is known, and no other reader of this file takes.
        unsafe { self.words.cell(t as usize + 2) }
    }

    /// [`DIM`], [`SYM`], [`LEVEL`].
    #[inline(always)]
    pub fn flags(&self, t: Tm) -> u8 {
        (self.head(t.0) >> 6) as u8 & 15
    }

    /// Bit i: the variable i occurs, i < 63. Bit 63: a later one does. Of a [`FUZZY`] node it may have more bits.
    #[inline(always)]
    pub fn mask(&self, t: Tm) -> u64 {
        match self.words.word(t.0 as usize + 1) {
            narrow @ ..WIDE => narrow.into(),
            _ => {
                let [low, high] = [1, 2].map(|k| self.words.word(self.behind(t) + k));
                u64::from(low) | u64::from(high) << 32
            }
        }
    }

    /// Fetches these nodes into the cache, since they are about to be read.
    #[inline(always)]
    pub fn ahead(&self, all: &[Tm]) {
        (all.iter()).for_each(|t| self.words.near(t.0 as usize).fetch());
    }

    /// Of a wide node.
    #[inline]
    fn behind(&self, t: Tm) -> usize {
        t.0 as usize + HEAD + (self.words.word(t.0 as usize + 1) % WIDE) as usize
    }

    /// The free variables from 63 on, in order, of a term that has some; None if it is [`FUZZY`].
    #[inline]
    pub fn far(&self, t: Tm) -> Option<&[u32]> {
        let end = self.behind(t) + 3;
        (self.flags(t) & FUZZY == 0).then(|| self.words.get(end + 1, self.words.word(end) as usize))
    }

    /// One more than the largest free variable; 0 if the term is closed.
    #[inline(always)]
    pub fn loose(&self, t: Tm) -> u32 {
        match self.words.word(t.0 as usize + 1) {
            narrow @ ..WIDE => 32 - narrow.leading_zeros(),
            _ => self.words.word(self.behind(t)),
        }
    }

    #[inline(always)]
    pub fn closed(&self, t: Tm) -> bool {
        self.loose(t) == 0
    }

    /// The size of the term as a tree, or 255 if that is less.
    #[inline(always)]
    pub fn weight(&self, t: Tm) -> u8 {
        (self.head(t.0) >> 10) as u8
    }

    /// Of a λ: how many λs of any class it begins with, and the body under them.
    #[inline(always)]
    pub fn lams(&self, t: Tm) -> (u32, Tm) {
        let it = self.words.near(t.0 as usize);
        match it.word(0) as u8 & 63 {
            LAM | ILAM | CLAM | LAMP => (it.word(HEAD), Tm(it.word(HEAD + 1))),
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
    pub fn mentions(&self, meter: &mut Meter, t: Tm, lo: u32, hi: u32) -> bool {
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
                let before = work.len();
                work.extend(self.kids(t).map(|(c, k)| (c, d + k)));
                meter.tick((work.len() - before) as u64);
            }
        }
        false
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
        let o = self.ops(n.0);
        o[1..]
            .iter()
            .flat_map(|w| w.to_le_bytes())
            .take(o[0] as usize)
            .collect()
    }

    /// The operands of a node of this tag. (These five read a form or two without the whole match.)
    #[inline(always)]
    fn tagged<const N: usize>(&self, t: Tm, tag: u8) -> Option<[u32; N]> {
        let it = self.words.near(t.0 as usize);
        (it.word(0) as u8 & 63 == tag).then(|| std::array::from_fn(|k| it.word(HEAD + k)))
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
        let it = self.words.near(t.0 as usize);
        let args = || words_as(it.run(HEAD + 1, len(it).wrapping_sub(1)));
        (it.word(0) as u8 & 63 == APP).then(|| (Tm(it.word(HEAD)), args()))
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
        let it = self.words.near(t.0 as usize);
        let w = |k: usize| it.word(HEAD + k);
        let o = |k: usize| Tm(w(k));
        let from = |k: usize| words_as::<Tm>(it.run(HEAD + k, len(it).wrapping_sub(k)));
        let four = || [o(0), o(1), o(2), o(3)];
        match it.word(0) as u8 & 63 {
            VAR => Var(w(0)),
            DEF => Def(DefId(w(0)), Levels(w(1))),
            LET => Let(o(0), o(1), o(2)),
            THE => The(o(0), o(1)),
            TYPE => Type(Level(w(0))),
            PI => Pi(o(0), o(1)),
            LAM => Lam(Binder::Term, o(2)),
            ILAM => Lam(Binder::Dim, o(2)),
            CLAM => Lam(Binder::Cof, o(2)),
            LAMP => Lam(Binder::Proof(o(2)), o(3)),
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
            BIG => Big(as_words(from(0))),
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
            EXT => Ext(w(0), o(1), from(2).as_chunks().0),
            EXTLAM => ExtLam(o(0)),
            EXTAPP => ExtApp(o(0), from(1)),
            SUBTY => Sub(o(0), o(1), o(2)),
            INS => InS(o(0)),
            OUTS => OutS(o(0)),
            SYS => Sys(from(0).as_chunks().0),
            COE => Coe(four()),
            FCOE => FCoe(four()),
            TCOE => TCoe(four(), from(4)),
            HCOM => HCom(four(), from(4).as_chunks().0),
            CAP => Cap(four(), from(4).as_chunks().0),
            BOX => Box(four(), from(4).as_chunks().0),
            VTY => V(four()),
            VIN => VIn([0, 1, 2, 3, 4, 5].map(o)),
            VPROJ => VProj([0, 1, 2, 3, 4].map(o)),
            MOVED => Moved(o(0), from(1)),
            DELAY => Delay(o(0)),
            LATER => Later(o(0)),
            PRIM => Prim(w(0), from(1)),
            _ => unreachable!("no term"),
        }
    }

    /// A builder. It holds up the table's growth while it lives: keep it for a short run of calls, and never make two.
    pub fn build<'a>(&'a self, pen: &'a mut Pen) -> Builder<'a> {
        Builder {
            terms: self,
            table: None,
            pen,
        }
    }

    /// Puts a new node into the store.
    fn write(&self, pen: &mut Pen, drafted: bool, tag: u8, flags: u8, ops: &[u32]) -> u32 {
        let (mut flags, mut mask, mut loose, mut weight) = (flags, 0, 0, 1u8);
        let first = ops.first().copied().unwrap_or(0);
        let most = if matches!(tag, BYTES | BIG) {
            LONGEST
        } else {
            LONGEST / 2
        };
        if ops.len() + HEAD >= most || tag == VAR && first >= (1 << 24) - 1 {
            limit(Limit::Rows)
        }
        let tidy = |far: &mut Vec<u32>| {
            if !far.is_sorted_by(|a, b| a < b) {
                far.sort_unstable();
                far.dedup();
            }
            if far.len() > MAX_FAR { FUZZY } else { 0 }
        };
        let [mut far, mut whole] = std::mem::take(&mut pen.wide);
        far.clear();
        if tag == VAR {
            (mask, loose) = (1 << first.min(63), first + 1);
            far.extend((first >= 63).then_some(first));
        }
        if matches!(tag, ITYPE..=CAP | COFSYM | PRIM) {
            flags |= DIM;
        }
        for (k, &c) in ops[plain(tag, ops.len())..].iter().enumerate() {
            let (c, under) = (Tm(c), binds(tag, first, k));
            let (m, l) = (self.mask(c), self.loose(c).saturating_sub(under));
            flags |= self.flags(c);
            (weight, loose) = (weight.saturating_add(self.weight(c)), loose.max(l));
            if m < DEEP {
                mask |= m.checked_shr(under).unwrap_or(0);
            } else if let Some(known) = self.far(c) {
                mask |= (m - DEEP).checked_shr(under).unwrap_or(0);
                for x in known.iter().filter_map(|x| x.checked_sub(under)) {
                    mask |= 1 << x.min(63);
                    far.extend((x >= 63 && flags & FUZZY == 0).then_some(x));
                }
                if far.len() > 4 * MAX_FAR {
                    flags |= tidy(&mut far);
                }
            } else if l > 0 {
                // of the variables from 63 on it is known only that they lie below the bound
                let unknown = 63u32.saturating_sub(under)..l.min(63);
                let ones = |n: u32| (1u64 << n) - 1;
                mask |= (m - DEEP).checked_shr(under).unwrap_or(0) | if l > 63 { DEEP } else { 0 };
                mask |= ones(unknown.end.max(unknown.start)) - ones(unknown.start);
            }
        }
        if mask == 0 {
            flags &= !FUZZY;
        } else if mask >= DEEP {
            flags |= tidy(&mut far);
        }
        let len = ops.len() as u32;
        let head = u32::from(tag) | u32::from(flags) << 6 | u32::from(weight) << 10;
        let wide = loose > 31 || len >= LONG;
        assert!(wide || loose == 64 - mask.leading_zeros());
        let second = if wide { WIDE | len } else { mask as u32 };
        let link = if drafted { DRAFT } else { 0 };
        let head = [head | len.min(LONG) << 18, second, link];
        if wide {
            let far = if flags & FUZZY == 0 { &far[..] } else { &[] };
            whole.clear();
            whole.extend_from_slice(ops);
            whole.extend([loose, mask as u32, (mask >> 32) as u32, far.len() as u32]);
            whole.extend_from_slice(far);
        }
        let (tail, low) = (if wide { &whole } else { ops }, matches!(tag, LIST | MAX));
        let chunk = &mut pen.chunks[if drafted { 2 } else { usize::from(low) }];
        if chunk.room() < HEAD + tail.len() {
