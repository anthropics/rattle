
































































            0
            0 => Tag::Imm,
            10 => Tag::Lam,
            12 => Tag::Rec,
            14 => Tag::Data,
            16 => Tag::Obj,
            18 => Tag::Pi,
            2 => Tag::Dim,
            20 => Tag::Var,
            22 => Tag::Ne,
            24 => Tag::Call,
            26 => Tag::Cell,
            28 | 30 => Tag::Flex,
            4 => Tag::Con0,
            6 => Tag::Lit,
            8 => Tag::Con,
            _ => 0,
            _ => Tag::Nat,
            const ALL: &[Kind] = &[$(Kind::$name,)*];
            Imm::CofVar => atom_bit(n),
            Imm::Symbol => SYM,
            None, Star, Interval, CofSort, Top, Bot, Type, CofVar, Symbol, Char,
            pub const fn tag(self) -> Tag { match self { $(Kind::$name => Tag::$tag,)* } }
            self.payload()
        #[derive(Clone, Copy, PartialEq, Eq, Debug)]
        (self != Val::NONE).then_some(self)
        (self.0 & 1 == 1).then_some(self.0 >> 1)
        (self.0 & 31 == 30).then_some((cases, (self.0 >> 54) as u32))
        (self.0 >> (SHIFT + 4)) as u32
        (self.0 >> 32) as u32
        (self.0 >> 8 & 0xff_ffff) as usize
        (self.0 >> SHIFT) as usize
        (self.tag() == Tag::Imm).then(|| (ALL[self.payload() & 15], self.number()))
        /// the node's free variables, the innermost first.
        /// What a heap object is. "Closure" means: aux is a node, the parts are a `Lenv`, the values of
        ];
        assert!(held.0 >> 31 == 0);
        assert!(n <= Val::MAX_NAT);
        assert!(self.tag() == Tag::Dim);
        const ALL: [Imm; 10] = [
        f.debug_list().entries(self.iter()).finish()
        Header(u64::from(aux) << 32 | (parts as u64) << 8 | kind as u64)
        Held((self.0 >> 33) as u32)
        if self.0 & 1 == 0 && self.0 & 31 >= Tag::Lit as u64 {
        impl Kind {
        Kind::ALL[(self.0 & 255) as usize]
        Lenv((held.0 as u64) << 33 | (levels.0 as u64) << 1 | 1)
        Lenv(word.0)
        let cases = Val(self.0 & ((1 << 54) - 32) | Tag::Lam as u64);
        let flags = match kind {
        Levels((self.0 >> 1) as u32)
        match self.0 & 31 {
        matches!(self, Clo | Line | Cases | RecTy | Ext | Pi | Thunk | Unmet)
        pub enum Kind { $($(#[$doc])* $name,)* }
        Run(&self.0[..k])
        Run(&self.0[k..])
        self.0 & (1 | META) == META
        self.0 & (31 | META) == Tag::Ne as u64 | META
        self.0 & 25 == 24
        self.0 & 29 == 20
        self.0 & FLAGS & (self.0 & 1).wrapping_sub(1)
        self.0.is_empty()
        self.0.iter().map(|w| Val(w.get()))
        self.0.len()
        self.iter().collect()
        self.len() == other.len() && self.iter().eq(other.iter())
        self.payload().checked_sub(2).map(|x| x as Atom)
        self.tag() >= Tag::Var
        state.write_u64(self.0 ^ self.0 >> SHIFT);
        use Imm::*;
        use Kind::*;
        Val(((n as u64) << 4 | kind as u64) << SHIFT | flags)
        Val((at as u64) << SHIFT | flags | tag as u64)
        Val((at as u64) << SHIFT | self.0 & ((1 << SHIFT) - 1))
        Val((con as u64) << SHIFT | Tag::Con0 as u64)
        Val((x as u64 + 2) << SHIFT | atom_bit(x) | Tag::Dim as u64)
        Val(n << 1 | 1)
        Val(self.0)
        Val(self.0[k].get())
        Val(u64::from(sort) << 54 | cases.0 | 30)
        Val::imm(Imm::CofVar, x)
        Val::unmade(Val::object(payload, Tag::Lam, 0), kind)
        }
        }
        }
        } else {
        };
    #[inline(always)]
    #[inline(always)]
    #[inline(always)]
    #[inline(always)]
    #[inline(always)]
    #[inline(always)]
    #[inline(always)]
    #[inline(always)]
    #[inline(always)]
    #[inline(always)]
    #[inline(always)]
    #[inline(always)]
    #[inline(always)]
    #[inline(always)]
    #[inline(always)]
    #[inline(always)]
    #[inline(always)]
    #[inline(always)]
    #[inline(always)]
    #[inline(always)]
    #[inline(always)]
    #[inline(always)]
    #[inline(always)]
    #[inline(always)]
    #[inline(always)]
    ($($(#[$doc:meta])* $name:ident => $tag:ident,)*) => {
    // Eliminations: part 0 is what is eliminated. The tag is `Ne` where that is stuck.
    /// [a cell that stands for its value, arguments…], or with aux, one more than a label, its field
    /// [A, φ, partial element]
    /// [e, dimensions…]
    /// [f, arguments…]; f is no `App`
    /// [i, A, B, e]
    /// [i, u, v, A, B, e]; the last three are for readings alone, and may be `NONE`
    /// [r, s, cap, the tuple of A and (φ, line)…, (φ, side)…]; the same of the tuple
    /// [r, s, line, argument]
    /// [r, s, type, cap, (φ, tube)…]
    /// [r, s], [φ, ψ], [φ, ψ]
    /// [the context below, type, value]: names a context of the checker
    /// [thunk]: ignores its argument; a partial element
    /// [v, i, A, B, e]
    /// [v, r, s, type, (φ, line)…]
    /// [v]
    /// [value, substitution]
    /// [value]
    /// [φ]
    /// `OPEN`, `SYM`, `META` and the bits of `ATOMS` that may occur.
    /// A blank occurs, or did.
    /// a computation put off
    /// a constructor with no field
    /// a definition at arguments, folded
    /// A variable or another stuck value.
    /// a wide numeral or a text
    /// an elimination that waits for the head form of what it eliminates
    /// as `FCoe` and `FHCom`; [r, s, line, argument, indices…]
    /// As a part of an object: a numeral.
    /// aux: a blank; [the environment at which it stands, lenv]
    /// aux: a dimension variable, which is abstracted; [value, substitution that waits]
    /// aux: an operation of `kan`; parts: what it has captured
    /// aux: constructor; [lenv, arguments…], short of some
    /// aux: constructor; [lenv, parameters…, fields…, dimensions…]
    /// aux: constructor; parts: fields
    /// aux: de Bruijn level; [type, binder]
    /// aux: declaration; [lenv, sort, arguments…], short of some
    /// aux: declaration; [lenv, sort, parameters…, indices…]
    /// aux: definition; [lenv, arguments…]
    /// aux: definition; [lenv, arguments…]: an axiom, a sealed constant outside its face, or an operation that does not answer
    /// aux: how many entries, over a mark; [the entries before, the last entry, earlier links…]: scope.rs
    /// aux: label; [record]
    /// aux: labels; parts: fields
    /// aux: length in bytes; parts: the bytes
    /// aux: node; [context, hypotheses, expected type or mode, lenv]: a judgment of the checker; the cell keeps its answer
    /// aux: record; [lenv, arguments…], short of some
    /// aux: record; [lenv, parameters…]
    /// aux: sort; [scrutinee, a `Cases` or an `ElimPart` at the same arguments, indices…]
    /// aux: that of part 0; [closure or cases, arguments…]: no value, but the key to what that came to
    /// aux: the dimension's name; [function of the dimension]
    /// closure
    /// closure
    /// closure of a system in which no face holds, as under a hypothesis that has not been assumed
    /// closure of a term under one more variable, which is the argument
    /// closure of a λ of any class
    /// closure of an eliminator at its parameters, motives and methods
    /// closure of any term; the cell keeps its value, which may be folded
    /// closure; the cell keeps the domain
    /// Forcing may change it.
    /// In an environment: a place that a blank does not read.
    /// Its cases and sort.
    /// Its like at another offset.
    /// laid out by `subst`
    /// little-endian limbs of a numeral from 2⁶³ up, the last not zero
    /// Stuck, with a blank in it, so that it may have come to something since.
    /// stuck: a rigid head, or an elimination of a stuck value
    /// The number that `imm` put beside the kind.
    /// The offset of an object, or the constructor of a `Con0`.
    /// The offset of an object; 0 of an immediate.
    /// the other head forms: the header's kind says which
    /// The same for `CASES` or an `ARGUMENT`.
    /// the same of a sealed native operation at all its arguments
    /// the same, of its value with calls folded
    /// The variable that a dimension is, if it is no endpoint.
    /// What stands in a frame, just after a recursive field, for the hypothesis that has not been made.
    /// whatever takes an argument and is not neutral
    1 << (6 + if x < EXACT { x } else { EXACT })
    App => Flex,
    Asked => Pi,
    Big => Lit,
    Blank => Ne,
    Bot,
    Box => Obj,
    Call = 24,
    Call => Call,
    Cap => Flex,
    Cases => Lam,
    Cell = 26,
    Char,
    Clo => Lam,
    Coe => Cell,
    CofAnd => Obj,
    CofEq => Obj,
    CofOr => Obj,
    CofSort,
    CofVar,
    Con = 8,
    Con => Con,
    Con0 = 4,
    Data = 14,
    Data => Data,
    DataPart => Lam,
    Delay => Lam,
    Dim = 2,
    DimClo => Lam,
    Elim => Flex,
    ElimPart => Lam,
    Entry => Obj,
    Ext => Obj,
    ExtApp => Flex,
    ExtLam => Obj,
    FCoe => Obj,
    FHCom => Obj,
    Flex = 28,
    fn fmt(&self, f: &mut std::fmt::Formatter) -> std::fmt::Result {
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
    HCom => Cell,
    HComType => Obj,
    Imm = 0,
    InS => Obj,
    Interval,
    Lam = 10,
    Line => Lam,
    Link => Obj,
    Lit = 6,
    Memo => Pi,
    Moved => Cell,
    Nat = 1,
    Native => Lam,
    Ne = 22,
    None,
    Obj = 16,
    Op => Call,
    OutS => Flex,
    PathCon => Obj,
    PathConPart => Lam,
    Pi = 18,
    Pi => Pi,
    Proj => Flex,
    ProofSort => Obj,
    pub const BOT: Val = Val::imm(Imm::Bot, 0);
    pub const COF_SORT: Val = Val::imm(Imm::CofSort, 0);
    pub const DEAD: Val = Val::imm(Imm::None, 1);
    pub const EMPTY: Run<'static> = Run(&[]);
    pub const fn cof_var(x: Atom) -> Val {
    pub const fn con0(con: u32) -> Val {
    pub const fn dim(x: Atom) -> Val {
    pub const fn imm(kind: Imm, n: u32) -> Val {
    pub const fn new(levels: Levels, held: Held) -> Lenv {
    pub const INTERVAL: Val = Val::imm(Imm::Interval, 0);
    pub const MAX_NAT: u64 = u64::MAX >> 1;
    pub const MAX_PARTS: usize = 1 << 24;
    pub const NONE: Lenv = Lenv::new(Levels::NONE, Held::NONE);
    pub const NONE: Val = Val::imm(Imm::None, 0);
    pub const ONE: Val = Val(1 << SHIFT | Tag::Dim as u64);
    pub const STAR: Val = Val::imm(Imm::Star, 0);
    pub const TOP: Val = Val::imm(Imm::Top, 0);
    pub const ZERO: Val = Val(Tag::Dim as u64);
    pub fn as_imm(self) -> Option<(Imm, u32)> {
    pub fn as_nat(self) -> Option<u64> {
    pub fn atom(self) -> Option<Atom> {
    pub fn aux(self) -> u32 {
    pub fn flags(self) -> u64 {
    pub fn from(self, k: usize) -> Run<'h> {
    pub fn get(self, k: usize) -> Val {
    pub fn held(self) -> Held {
    pub fn is_closure(self) -> bool {
    pub fn is_empty(self) -> bool {
    pub fn iter(self) -> impl DoubleEndedIterator<Item = Val> + ExactSizeIterator + Clone + 'h {
    pub fn kind(self) -> Kind {
    pub fn len(self) -> usize {
    pub fn len(self) -> usize {
    pub fn levels(self) -> Levels {
    pub fn meta(self) -> bool {
    pub fn nat(n: u64) -> Val {
    pub fn neutral(self) -> bool {
    pub fn of(word: Val) -> Lenv {
    pub fn payload(self) -> usize {
    pub fn same(self, other: Run) -> bool {
    pub fn some(self) -> Option<Val> {
    pub fn stale(self) -> bool {
    pub fn stuck(self) -> bool {
    pub fn tag(self) -> Tag {
    pub fn to(self, k: usize) -> Run<'h> {
    pub fn to_vec(self) -> Vec<Val> {
    pub fn waits(self) -> bool {
    pub fn word(self) -> Val {
    pub lv: Lenv,
    pub top: usize,
    pub(crate) const fn moved_to(self, at: usize) -> Val {
    pub(crate) const fn object(at: usize, tag: Tag, flags: u64) -> Val {
    pub(crate) fn as_unmade(self) -> Option<(Val, u32)> {
    pub(crate) fn new(kind: Kind, parts: usize, aux: u32) -> Header {
    pub(crate) fn number(self) -> u32 {
    pub(crate) fn offset(self) -> usize {
    pub(crate) fn unmade(cases: Val, sort: u32) -> Val {
    pub(crate) fn unmade_text(kind: u32, payload: usize) -> Val {
    Put => Cell,
    Rec = 12,
    Rec => Rec,
    Record => Obj,
    RecordPart => Lam,
    RecTy => Obj,
    Rigid => Ne,
    Star,
    Str => Lit,
    StuckCoe => Ne,
    StuckHCom => Ne,
    StuckTCoe => Ne,
    Sub => Obj,
    Subst => Obj,
    Symbol,
    TCoe => Cell,
    Thunk => Cell,
    Top,
    Type,
    Unmet => Ne,
    Unrolled => Pi,
    V => Obj,
    Var = 20,
    Var => Var,
    VIn => Obj,
    VProj => Flex,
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
#[derive(Clone, Copy)]
#[derive(Clone, Copy, Debug)]
#[derive(Clone, Copy, PartialEq, Eq)]
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[derive(Clone, Copy, PartialEq, Eq, Debug, Default)]
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//!
//! A value is one word: a small numeral, another immediate, or an offset into the thread's heap.
//! Bit 0 set: a numeral below 2⁶³ in the other bits. Else bits 1 to 4 are the tag, bit 5 says that a
//! lies in the heap as [cells] row header parts… (machine.rs says what the row is for), and the offset is that of its first
//! part. Every part is a value, but for the bytes of a literal.
//! term variable may occur, bits 6 to 21 are for dimensions, blanks and symbols, and the rest is the payload. An object
/// A blank occurs, or did: a term's or a level's.
/// A dimension or cofibration variable.
/// an argument, whose text and environment lie at this place of the stack until its value does.
/// An object's first word: kind, number of parts, and one more number.
/// From `Pi` on an object has a cell; from `Var` on it is neutral; from `Call` on it may compute.
/// In place of the sort of what is not made: a `let` of cases, whose text is the payload;
/// The atoms below this have a bit of their own, and the others share one.
/// The aux of a `Delay` that is a line.
/// The immediates of `Tag::Imm`.
/// The low bits tell objects apart too, for a table that goes by them.
/// The value may change when more symbols hold.
/// The values of the variables in scope: index i lies at `top - 1 - i` of the machine's stack.
/// Values that lie side by side in the heap or on the stack.
/// What a closed text is evaluated under: level arguments, and the symbols that hold.
const FLAGS: u64 = OPEN | SYM | ATOMS | META;
const SHIFT: u32 = 22;
impl Header {
impl Kind {
impl Lenv {
impl std::fmt::Debug for Run<'_> {
impl std::hash::Hash for Val {
impl Val {
impl<'h> Run<'h> {
kinds! {
macro_rules! kinds {
pub const ATOMS: u64 = 0x3fff << 6;
pub const EXACT: Atom = 13;
pub const fn atom_bit(x: Atom) -> u64 {
pub const META: u64 = 1 << 20;
pub const OPEN: u64 = 1 << 5;
pub const SYM: u64 = 1 << 21;
pub enum Imm {
pub enum Tag {
pub struct Env {
pub struct Header(pub(crate) u64);
pub struct Lenv(u64);
pub struct Run<'h>(pub(crate) &'h [Cell<u64>]);
pub struct Val(pub u64);
pub type Atom = u32;
pub(crate) const ARGUMENT: u32 = 1022;
pub(crate) const CASES: u32 = 1023;
pub(crate) const CONSTANT: u32 = 1;
use crate::held::Held;
use crate::term::Levels;
use std::cell::Cell;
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
}
}
