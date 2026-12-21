// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A value is one word: a small numeral, another immediate, or an offset into the thread's heap.
//!
//! Bit 0 set: a numeral below 2⁶³ in the other bits. Else bits 1 to 4 are the tag, bit 5 says that a
//! term variable may occur, bits 6 to 21 are the mask that substitution reads, the next 36 are the
//! payload, and four from bit 58 on tell the levels of those variables apart. An object lies in the heap as [cells] row header parts… (machine.rs says what the row is for), and the offset is that of its first
//! part. Every part is a value, but for the bytes of a literal.

use crate::held::Held;
use crate::term::Levels;
use std::cell::Cell;

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, Default)]
pub struct Val(pub(crate) u64);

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
        matches!(self, Clo | Line | Cases | RecTy | Ext | Pi | Thunk)
    }
}

kinds! {
    /// little-endian limbs of a numeral from 2⁶³ up, the last not zero
    Big => Lit,
    /// aux: length in bytes; parts: the bytes
    Str => Lit,
    /// aux: the same; [a `Str`, the place in it of the first byte, as a plain number]
    Slice => Lit,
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
    /// [function of the dimension]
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
    /// [i, u, v]
    VIn => Obj,
    /// [r, s, cap, (φ, side)…]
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
    /// aux: de Bruijn level; [type]
    Var => Var,
    /// aux: definition; [lenv, arguments…]: an axiom, or a sealed constant outside its face
    Rigid => Ne,
    /// as `FCoe` and `FHCom`; [r, s, line, argument, indices…]
    StuckCoe => Ne,
    StuckHCom => Ne,
    StuckTCoe => Ne,
    /// aux: definition; [lenv, arguments…]
    Call => Call,
    /// the same of a sealed native operation at all its arguments
    Op => Call,
    /// closure of any term; the cell keeps its value, which may be folded
    Thunk => Cell,
    /// [value, substitution]
    Moved => Cell,
    /// [a cell that stands for its value, or a closure; arguments…], or with aux, one more than a label, its field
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
/// The bits of an offset.
pub const PLACE: u32 = 36;
pub const OPEN: u64 = 1 << 5;
/// The value may change when more symbols hold.
pub const SYM: u64 = 1 << 21;
pub const ATOMS: u64 = 0x7fff << 6;
/// Bit k: a term variable whose level is k more than a multiple of four.
const LEVELS: u64 = 0xf << 58;
const FLAGS: u64 = OPEN | SYM | ATOMS | LEVELS;

pub const fn level_bit(level: usize) -> u64 {
    OPEN | 1 << (58 + level % 4)
}

/// A dimension or cofibration variable.
pub type Atom = u32;

/// The atoms below this have a bit of their own, and the others share one.
pub const EXACT: Atom = 14;
const _: () = assert!(EXACT.is_multiple_of(2));

/// A variable for the binder at this level of a context whose values have these flags. From `EXACT` on those of 𝔽 are odd
/// and those of 𝕀 even; it is fresh because each free one was bound at a lower level, and conversion begins at the
/// context's length.
pub fn fresh(flags: u64, level: usize, sort: Val) -> Atom {
    match (flags >> 6).trailing_ones() {
        free @ ..EXACT => free,
        _ => EXACT + 2 * level as Atom + Atom::from(sort == Val::COF_SORT),
    }
}

pub const fn atom_bit(x: Atom) -> u64 {
    1 << (6 + if x < EXACT { x } else { EXACT })
}

/// What is kept under a value or a key names no variable, atom or symbol that these do not, as far as flags tell.
#[inline(always)]
pub fn kept(owner: u64, it: Val) {
    // (the bit that many atoms share may outlast them)
    let more = it.flags() & !(owner | atom_bit(EXACT));
    assert!(more == 0, "it names what its owner does not");
}

impl Val {
    pub const NONE: Val = Val::imm(Imm::None, 0);
