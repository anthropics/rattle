// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A value is one word: a small numeral, another immediate, or an offset into the thread's heap.
//!
//! Bit 0 set: a numeral below 2⁶³ in the other bits. Else bits 1 to 4 are the tag, bit 5 says that a
//! term variable may occur, bits 6 to 21 are for dimensions, blanks and symbols, and the rest is the payload. An object
//! lies in the heap as [cells] row header parts… (machine.rs says what the row is for), and the offset is that of its first
//! part. Every part is a value, but for the bytes of a literal.

use crate::held::Held;
use crate::term::Levels;
use std::cell::Cell;

#[derive(Clone, Copy, PartialEq, Eq, Debug, Default)]
pub struct Val(pub u64);

/// The low bits tell objects apart too, for a table that goes by them.
impl std::hash::Hash for Val {
    #[inline(always)]
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        state.write_u64(self.0 ^ self.0 >> SHIFT);
    }
}

/// From `Pi` on an object has a cell; from `Var` on it is neutral; from `Call` on it may compute.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
pub enum Tag {
    Imm = 0,
    Nat = 1,
    Dim = 2,
    /// a constructor with no field
    Con0 = 4,
    /// a wide numeral or a text
    Lit = 6,
    Con = 8,
    /// whatever takes an argument and is not neutral
    Lam = 10,
    Rec = 12,
    Data = 14,
    /// the other head forms: the header's kind says which
    Obj = 16,
    Pi = 18,
    Var = 20,
    /// stuck: a rigid head, or an elimination of a stuck value
    Ne = 22,
    /// a definition at arguments, folded
    Call = 24,
    /// a computation put off
    Cell = 26,
    /// an elimination that waits for the head form of what it eliminates
    Flex = 28,
}

/// The immediates of `Tag::Imm`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Imm {
    None,
    Star,
    Interval,
    CofSort,
    Top,
    Bot,
    Type,
    CofVar,
    Symbol,
    Char,
}

macro_rules! kinds {
    ($($(#[$doc:meta])* $name:ident => $tag:ident,)*) => {
        /// What a heap object is. "Closure" means: aux is a node, the parts are a `Lenv`, the values of
        /// the node's free variables, the innermost first.
        #[derive(Clone, Copy, PartialEq, Eq, Debug)]
        pub enum Kind { $($(#[$doc])* $name,)* }
        impl Kind {
            const ALL: &[Kind] = &[$(Kind::$name,)*];
            pub const fn tag(self) -> Tag { match self { $(Kind::$name => Tag::$tag,)* } }
        }
    };
}

impl Kind {
    #[inline(always)]
    pub fn is_closure(self) -> bool {
        use Kind::*;
        matches!(self, Clo | Line | Cases | RecTy | Ext | Pi | Thunk | Unmet)
    }
}

kinds! {
    /// little-endian limbs of a numeral from 2⁶³ up, the last not zero
    Big => Lit,
    /// aux: length in bytes; parts: the bytes
    Str => Lit,
    /// aux: constructor; parts: fields
    Con => Con,
    /// closure of a λ of any class
    Clo => Lam,
    /// closure of a term under one more variable, which is the argument
    Line => Lam,
    /// aux: a dimension variable, which is abstracted; [value, substitution that waits]
    DimClo => Lam,
    /// aux: an operation of `kan`; parts: what it has captured
    Native => Lam,
    /// [thunk]: ignores its argument; a partial element
    Delay => Lam,
    /// closure of an eliminator at its parameters, motives and methods
    Cases => Lam,
    /// aux: declaration; [lenv, sort, arguments…], short of some
    ElimPart => Lam,
    DataPart => Lam,
    /// aux: record; [lenv, arguments…], short of some
    RecordPart => Lam,
    /// aux: constructor; [lenv, arguments…], short of some
    PathConPart => Lam,
    /// aux: labels; parts: fields
    Rec => Rec,
    /// aux: declaration; [lenv, sort, parameters…, indices…]
    Data => Data,
    /// aux: record; [lenv, parameters…]
    Record => Obj,
    /// closure
    RecTy => Obj,
    /// closure
    Ext => Obj,
    /// aux: the dimension's name; [function of the dimension]
    ExtLam => Obj,
    /// [A, φ, partial element]
    Sub => Obj,
    /// [value]
    InS => Obj,
    /// [φ]
    ProofSort => Obj,
    /// [r, s], [φ, ψ], [φ, ψ]
    CofEq => Obj,
    CofAnd => Obj,
    CofOr => Obj,
    /// laid out by `subst`
    Subst => Obj,
    /// [i, A, B, e]
    V => Obj,
    /// [i, u, v, A, B, e]; the last three are for readings alone, and may be `NONE`
    VIn => Obj,
    /// [r, s, cap, the tuple of A and (φ, line)…, (φ, side)…]; the same of the tuple
    Box => Obj,
    /// [r, s, type, cap, (φ, tube)…]
    HComType => Obj,
    FHCom => Obj,
    /// [r, s, line, argument]
    FCoe => Obj,
    /// aux: constructor; [lenv, parameters…, fields…, dimensions…]
    PathCon => Obj,
    /// [the context below, type, value]: names a context of the checker
    Entry => Obj,
    /// aux: node; [context, hypotheses, expected type or mode, lenv]: a judgment of the checker; the cell keeps its answer
    Asked => Pi,
    /// closure; the cell keeps the domain
    Pi => Pi,
    /// aux: that of part 0; [closure or cases, arguments…]: no value, but the key to what that came to
    Memo => Pi,
    /// the same, of its value with calls folded
    Unrolled => Pi,
    /// aux: de Bruijn level; [type, binder]
    Var => Var,
    /// aux: a blank; [the environment at which it stands, lenv]
    Blank => Ne,
    /// aux: how many entries, over a mark; [the entries before, the last entry, earlier links…]: scope.rs
    Link => Obj,
    /// aux: definition; [lenv, arguments…]: an axiom, a sealed constant outside its face, or an operation that does not answer
    Rigid => Ne,
    /// as `FCoe` and `FHCom`; [r, s, line, argument, indices…]
    StuckCoe => Ne,
    StuckHCom => Ne,
    StuckTCoe => Ne,
    /// closure of a system in which no face holds, as under a hypothesis that has not been assumed
    Unmet => Ne,
    /// aux: definition; [lenv, arguments…]
    Call => Call,
    /// the same of a sealed native operation at all its arguments
    Op => Call,
    /// closure of any term; the cell keeps its value, which may be folded
    Thunk => Cell,
    /// [value, substitution]
    Moved => Cell,
    /// [a cell that stands for its value, arguments…], or with aux, one more than a label, its field
    Put => Cell,
    Coe => Cell,
    HCom => Cell,
    TCoe => Cell,
    // Eliminations: part 0 is what is eliminated. The tag is `Ne` where that is stuck.
    /// [f, arguments…]; f is no `App`
    App => Flex,
    /// aux: label; [record]
    Proj => Flex,
    /// [e, dimensions…]
    ExtApp => Flex,
    /// [v]
    OutS => Flex,
    /// [v, i, A, B, e]
    VProj => Flex,
    /// [v, r, s, type, (φ, line)…]
    Cap => Flex,
    /// aux: sort; [scrutinee, a `Cases` or an `ElimPart` at the same arguments, indices…]
    Elim => Flex,
}

const SHIFT: u32 = 22;
pub const OPEN: u64 = 1 << 5;
/// The value may change when more symbols hold.
pub const SYM: u64 = 1 << 21;
pub const ATOMS: u64 = 0x3fff << 6;
/// A blank occurs, or did: a term's or a level's.
pub const META: u64 = 1 << 20;
const FLAGS: u64 = OPEN | SYM | ATOMS | META;

/// In place of the sort of what is not made: a `let` of cases, whose text is the payload;
pub(crate) const CASES: u32 = 1023;
/// an argument, whose text and environment lie at this place of the stack until its value does.
pub(crate) const ARGUMENT: u32 = 1022;

/// The aux of a `Delay` that is a line.
pub(crate) const CONSTANT: u32 = 1;

/// A dimension or cofibration variable.
pub type Atom = u32;

/// The atoms below this have a bit of their own, and the others share one.
pub const EXACT: Atom = 13;

pub const fn atom_bit(x: Atom) -> u64 {
    1 << (6 + if x < EXACT { x } else { EXACT })
}

impl Val {
    pub const NONE: Val = Val::imm(Imm::None, 0);
    /// In an environment: a place that a blank does not read.
    pub const DEAD: Val = Val::imm(Imm::None, 1);
    pub const STAR: Val = Val::imm(Imm::Star, 0);
    pub const INTERVAL: Val = Val::imm(Imm::Interval, 0);
    pub const COF_SORT: Val = Val::imm(Imm::CofSort, 0);
    pub const TOP: Val = Val::imm(Imm::Top, 0);
    pub const BOT: Val = Val::imm(Imm::Bot, 0);
    pub const ZERO: Val = Val(Tag::Dim as u64);
    pub const ONE: Val = Val(1 << SHIFT | Tag::Dim as u64);
    pub const MAX_NAT: u64 = u64::MAX >> 1;

    pub const fn imm(kind: Imm, n: u32) -> Val {
        let flags = match kind {
            Imm::CofVar => atom_bit(n),
            Imm::Symbol => SYM,
            _ => 0,
        };
        Val(((n as u64) << 4 | kind as u64) << SHIFT | flags)
    }

    pub fn nat(n: u64) -> Val {
        assert!(n <= Val::MAX_NAT);
        Val(n << 1 | 1)
    }
