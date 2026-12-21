// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The extensions `nat`, `char` and `string`: literals, and the operations that answer at literals.

use crate::eval::{Args, Mode, Next, done};
use crate::globals::{ConId, DefId, Extension};
use crate::limit::{Limit, limit};
use crate::machine::Machine;
use crate::shape::DefRow;
use crate::term::{Labels, Node, Tm};
use crate::value::*;
use num_bigint::BigUint;
use std::cell::Cell;
use std::cmp::Ordering;

macro_rules! ops { ($($name:ident = $text:literal),*) => {
    #[allow(clippy::upper_case_acronyms, non_camel_case_types)]
    enum Op { $($name),* }
    $(const $name: u8 = Op::$name as u8 + 1;)*
} }
ops!(
    ADD = "Nat.◌+◌",
    MUL = "Nat.◌*◌",
    SUB = "Nat.◌-◌",
    DIV = "Nat.◌/◌",
    MOD = "Nat.◌%◌",
    COMPARE = "Nat.compare",
    POW = "Nat.◌^◌",
    MIN = "Nat.min",
    MAX = "Nat.max",
    AND = "Nat.bit_and",
    OR = "Nat.bit_or",
    XOR = "Nat.bit_xor",
    SHL = "Nat.shift_left",
    SHR = "Nat.shift_right",
    LOG2 = "Nat.log2",
    LEN_UTF8 = "Char.len_utf8",
    APPEND = "String.◌++◌",
    LEN = "String.len",
    COUNT = "String.count",
    STR_COMPARE = "String.compare",
    CHAR_AT = "String.char_at",
    SLICE = "String.slice",
    FIND = "String.find"
);

/// The most bits that a power or a shift may give.
const MAX_BITS: u64 = 1 << 30;

/// `n`, or `usize::MAX` if it does not fit.
fn at_most(n: u64) -> usize {
    usize::try_from(n).unwrap_or(usize::MAX)
}

/// Up to so many bits the factors of two are charged as a shift.
const SHIFTED: u64 = 1 << 23;
/// Up to so many limbs an operation is done again rather than remembered, and a product is made limb by limb.
const SHORT: usize = 16;

/// The extensions of an operation's arguments.
pub fn takes(op: u8) -> &'static [Extension] {
    use Extension::*;
    match op {
        LOG2 => &[Nat],
        LEN_UTF8 => &[Char],
        LEN | COUNT => &[String],
        APPEND | STR_COMPARE | FIND => &[String, String],
        CHAR_AT => &[String, Nat],
        SLICE => &[String, Nat, Nat],
        _ => &[Nat, Nat],
    }
}

/// The fields of a constructor that make its literal: a character's proof is not read.
pub fn made_of(x: Extension) -> &'static [Extension] {
    use Extension::*;
    match x {
        Nat | Char => &[Nat],
        String => &[Char, String],
    }
}

#[inline(always)]
pub fn arity(op: u8) -> usize {
    takes(op).len()
}

/// The extension's operation number k.
pub fn operation(x: Extension, k: u64) -> Option<u8> {
    let mut ops = match x {
        Extension::Nat => ADD..=LOG2,
        Extension::Char => LEN_UTF8..=LEN_UTF8,
        Extension::String => APPEND..=FIND,
    };
    ops.nth(usize::try_from(k).ok()?)
}

/// An operation on numerals below 2¹²⁸, if the answer is one too.
#[inline(always)]
fn narrow(op: u8, x: u128, y: u128) -> Option<u128> {
    Some(match op {
        ADD => x.checked_add(y)?,
        MUL => x.checked_mul(y)?,
        SUB => x.saturating_sub(y),
        DIV => x.checked_div(y).unwrap_or(0),
        MOD => x.checked_rem(y).unwrap_or(x),
        POW => x.checked_pow(u32::try_from(y).ok()?)?,
        MIN => x.min(y),
        MAX => x.max(y),
        AND => x & y,
        OR => x | y,
        XOR => x ^ y,
        SHL if y <= x.leading_zeros().min(127).into() => x << y,
        SHR if y < 128 => x >> y,
        SHR => 0,
        LOG2 => x.checked_ilog2().unwrap_or(0).into(),
        _ => return None,
    })
}

fn limb(r: Run, k: usize) -> u64 {
    r.0.get(k).map_or(0, Cell::get)
}

/// k, if the limbs are those of 2ᵏ.
fn log(r: Run) -> Option<u64> {
    let (top, below) = r.0.split_last().filter(|it| it.0.get().is_power_of_two())?;
    let zero = below.iter().fold(0, |all, w| all | w.get()) == 0;
    zero.then(|| 64 * below.len() as u64 + u64::from(top.get().ilog2()))
}

impl<'h> Machine<'h> {
    #[inline(always)]
    fn of_narrow(&mut self, n: u128) -> Val {
        match u64::try_from(n) {
            Ok(n) if n <= Val::MAX_NAT => Val::nat(n),
            _ => self.wide(2, |k| (n >> (64 * k)) as u64),
        }
    }

    #[inline(always)]
    fn as_narrow(&self, v: Val) -> Option<u128> {
        if let Some(n) = v.as_nat() {
            return Some(n.into());
        }
        let limbs = self.words_of(v);
        let high = if limbs.len() == 2 { limbs.get(1).0 } else { 0 };
        (limbs.len() <= 2).then(|| u128::from(high) << 64 | u128::from(limbs.get(0).0))
    }

    pub fn as_wide(&mut self, v: Val) -> BigUint {
        if let Some(n) = v.as_nat() {
            return n.into();
        }
        let limbs = self.words_of(v);
        self.meter.tick(limbs.len() as u64);
        BigUint::new(
            limbs
                .iter()
                .flat_map(|w| [w.0 as u32, (w.0 >> 32) as u32])
                .collect(),
        )
    }

    pub fn of_wide(&mut self, n: &BigUint) -> Val {
        let limbs = n.to_u64_digits();
        self.wide(limbs.len(), |k| limbs[k])
    }

    pub fn text(&mut self, bytes: &[u8]) -> Val {
        self.meter.tick(bytes.len() as u64 / 8);
        let word = |c: &[u8]| Val(c.iter().rev().fold(0, |w, &b| w << 8 | u64::from(b)));
        let len = u32::try_from(bytes.len()).unwrap_or_else(|_| self.meter.too_wide());
        self.mk(Kind::Str, len, bytes.chunks(8).map(word))
    }

    pub fn as_text(&mut self, v: Val) -> String {
        let len = self.aux(v) as usize;
        self.meter.tick(len as u64 / 8);
        let bytes = self.words_of(v).iter().flat_map(|w| w.0.to_le_bytes());
        String::from_utf8(bytes.take(len).collect()).expect("a text")
    }

    /// A wide numeral or a text that is written: made once.
    pub fn literal_text(&mut self, t: Tm) -> Val {
        let thunk = self.mk(Kind::Thunk, t.0, [Lenv::NONE.word()]);
        if self.cell(thunk) == Val::NONE {
            let v = match self.terms.node(t) {
                Node::Big(digits) => self.of_wide(&BigUint::from_slice(digits)),
                Node::Str(s) => self.text(&self.terms.bytes(s)),
                _ => unreachable!(),
            };
            self.set_cell(thunk, v);
        }
        self.cell(thunk)
    }

    /// Of two numerals from 2 up: the lesser, and each less that.
    pub fn shared_layers(&mut self, a: Val, b: Val) -> Option<(Val, Val, Val)> {
        let numeral = |v: Val| {
            v.as_nat()
                .map_or(self.kind_of(v) == Some(Kind::Big), |n| n > 1)
        };
        (numeral(a) && numeral(b)).then_some(())?;
        let (x, y) = (self.as_wide(a), self.as_wide(b));
        Some(match x <= y {
            true => (a, Val::nat(0), self.of_wide(&(y - x))),
            false => (b, self.of_wide(&(x - y)), Val::nat(0)),
        })
    }

    /// Whether two literals of one sort are equal.
    pub fn same_literal(&self, a: Val, b: Val) -> bool {
        let wide = a.tag() == Tag::Lit && b.tag() == Tag::Lit;
        a == b
            || wide && self.header(a) == self.header(b) && self.words_of(a).same(self.words_of(b))
    }

    /// Whether a wide numeral is one more than a value as it stands. No numeral is made.
    pub fn is_one_more(&self, wide: Val, than: Val) -> bool {
        let (limbs, mut carry) = (self.words_of(wide), true);
        let less = match than.as_nat() {
            Some(n) => return limbs.len() == 1 && limb(limbs, 0) == n + 1,
            None if self.kind_of(than) == Some(Kind::Big) => self.words_of(than),
            None => return false,
        };
        limbs.len().wrapping_sub(less.len()) <= 1
            && (0..limbs.len()).all(|k| {
                let sum;
                (sum, carry) = limb(less, k).overflowing_add(carry.into());
                sum == limb(limbs, k)
            })
    }

    pub fn is_literal(v: Val) -> bool {
        matches!(v.tag(), Tag::Nat | Tag::Lit) || matches!(v.as_imm(), Some((Imm::Char, _)))
    }

    /// The same, or the empty text as its constructor.
    pub fn is_native(&self, v: Val) -> bool {
        let nil = self.first_con(Extension::String);
        Self::is_literal(v) || nil.is_some_and(|c| v == Val::con0(c.0))
    }

    /// A literal with its outermost constructor written out.
    #[inline(always)]
    pub fn peel(&mut self, v: Val) -> (ConId, Run<'h>) {
        match v.as_nat() {
            Some(0) => (self.zero, Run::EMPTY),
            Some(n) => (ConId(self.zero.0 + 1), self.raw([Val::nat(n - 1)])),
            None => self.peel_slow(v),
        }
    }

    fn peel_slow(&mut self, v: Val) -> (ConId, Run<'h>) {
        if let Some((Imm::Char, c)) = v.as_imm() {
            let none = Labels(self.terms.build(&mut self.pen).list(&[]).0);
            let proof = self.mk(Kind::Rec, none.0, []);
            let con = self
                .first_con(Extension::Char)
                .expect("no data type is bound to these literals");
            return (con, self.raw([Val::nat(c.into()), proof]));
        }
        if self.kind(v) == Kind::Big {
            let less = self.as_wide(v) - 1u32;
            let less = self.of_wide(&less);
            return (ConId(self.zero.0 + 1), self.raw([less]));
        }
        let nil =
            (self.first_con(Extension::String)).expect("no data type is bound to these literals");
        let (words, len) = (self.words_of(v), self.aux(v));
        let word = |k: usize| words.0.get(k).map_or(0, |it| it.get());
        let first = word(0).to_le_bytes();
        let first = first[..len.min(4) as usize].utf8_chunks().next();
        let Some(c) = first.and_then(|it| it.valid().chars().next()) else {
            return (nil, Run::EMPTY);
        };
        if self.literals.get([v.0]) == 0 {
            // (priced as `wide` prices the limbs that it writes)
            let (by, len) = (8 * c.len_utf8() as u32, len - c.len_utf8() as u32);
            self.meter.tick(u64::from(len) / 32);
            let moved = |k| Val(word(k) >> by | word(k + 1) << (64 - by));
            let rest = self.mk(Kind::Str, len, (0..len.div_ceil(8) as usize).map(moved));
            self.literals.put([v.0], rest.0);
        }
        let rest = Val(self.literals.get([v.0]));
        (
            ConId(nil.0 + 1),
            self.raw([Val::imm(Imm::Char, c.into()), rest]),
        )
    }

    /// The numeral that `zero`, or `suc` of a small numeral, is.
    #[inline(always)]
    pub(crate) fn fold(&self, c: ConId, fields: Run) -> Option<Val> {
        match c.0.wrapping_sub(self.zero.0) {
            0 => Some(Val::nat(0)),
            1 => fields
                .get(0)
                .as_nat()
                .filter(|&n| n < Val::MAX_NAT)
                .map(|n| Val::nat(n + 1)),
            _ => None,
        }
    }

    /// For tactics: a constructor of a bound sort over what computes to literals is a literal.
    pub(crate) fn fold_computed(&mut self, c: ConId, fields: Run) -> Option<Val> {
        let is = |m: &Self, x, k| m.first_con(x).is_some_and(|first| c.0 == first.0 + k);
        let field =
            |m: &mut Self, k| Some(m.force(fields.get(k))).filter(|&it| Self::is_literal(it));
        if c.0 == self.zero.0 + 1 {
            let n = field(self, 0)?;
            return Some(self.arithmetic(ADD, n, Val::nat(1)));
        }
        if is(self, Extension::Char, 0) {
            let n = u32::try_from(field(self, 0)?.as_nat()?).ok()?;
            return Some(Val::imm(Imm::Char, char::from_u32(n)?.into()));
        }
        if is(self, Extension::String, 0) {
            return Some(self.text(&[]));
        }
        // (each link would copy the text)
        (is(self, Extension::String, 1) && !self.computes_at_length).then_some(())?;
        let (first, rest) = (
            char::from_u32(field(self, 0)?.as_imm()?.1)?,
            field(self, 1)?,
        );
        let text = format!("{first}{}", self.as_text(rest));
        Some(self.text(text.as_bytes()))
    }

    pub(crate) fn bound_zero(&self) -> ConId {
        self.first_con(Extension::Nat)
            .unwrap_or(ConId(u32::MAX - 1))
    }

    /// The literal that a value of a bound sort equals, if any.
    pub fn literal(&mut self, x: Extension, v: Val) -> Option<Val> {
        self.meter.probe();
        let (mut v, mut sucs, mut text) = (self.force(v), 0u64, String::new());
        let (mut marks, mut rests, mut links) = (Vec::new(), Vec::new(), 0u64);
        while !Self::is_literal(v) {
            self.tick();
            if let known @ 1.. = self.literals.get([v.0]) {
                v = Val(known);
                break;
            }
            if sucs % 16 == 8 {
                marks.push((v, sucs));
            }
            let (_, fields) = self.as_con(v)?;
            v = match (x, fields.len()) {
                (Extension::Nat, 0) => Val::nat(0),
                (Extension::Nat, _) => {
                    sucs += 1;
                    self.force(fields.get(0))
                }
                (Extension::Char, _) => {
                    let n = self.literal(Extension::Nat, fields.get(0))?.as_nat()?;
                    Val::imm(Imm::Char, char::from_u32(u32::try_from(n).ok()?)?.into())
                }
                (Extension::String, 0) => self.text(&[]),
                (Extension::String, _) => {
                    if links == 0 || links >= 16 && links.is_power_of_two() {
                        rests.push((v, text.len()));
                    }
                    links += 1;
                    let (_, c) = self.literal(Extension::Char, fields.get(0))?.as_imm()?;
                    text.push(char::from_u32(c)?);
                    self.force(fields.get(1))
                }
            };
        }
        // (a long run of constructors is not gone through again)
        for (link, above) in marks {
            let n = self.arithmetic(ADD, v, Val::nat(sucs - above));
            self.literals.put([link.0], n.0);
        }
        if sucs > 0 {
            v = self.arithmetic(ADD, v, Val::nat(sucs));
        }
        if !text.is_empty() {
            text += &self.as_text(v);
            for (link, from) in rests.into_iter().rev() {
                v = self.text(&text.as_bytes()[from..]);
                self.literals.put([link.0], v.0);
            }
        }
        Some(v)
    }

    fn ordering(&mut self, d: DefId, o: Ordering) -> Val {
        self.def_row(d).answer(o)
    }

    /// The first constructor of the type in which the operation `d` answers.
    pub(crate) fn first_answer(&mut self, d: DefId) -> ConId {
        let mut ty = self.type_text(d);
        loop {
            ty = match self.terms.node(ty) {
                Node::Sub(a, ..) | Node::Pi(_, a) => a,
                Node::Data(e, ..) => return self.data(e).first_con,
                _ => unreachable!("a data type"),
            }
        }
    }

    fn limbs(&mut self, v: Val) -> Run<'h> {
        match v.as_nat() {
            Some(0) => Run::EMPTY,
            Some(n) => self.raw([Val(n)]),
            None => {
                self.meter.tick(self.header(v).len() as u64 / 8);
                self.words_of(v)
            }
        }
    }

    fn order(&mut self, x: Val, y: Val) -> Ordering {
        let (a, b) = (self.limbs(x), self.limbs(y));
        let high_first = |r: Run<'h>| r.iter().rev().map(|w| w.0);
        a.len()
            .cmp(&b.len())
            .then_with(|| high_first(a).cmp(high_first(b)))
    }

    /// The answers that take one pass over the limbs.
    fn in_one_pass(&mut self, op: u8, x: Val, y: Val) -> Option<Val> {
        let (a, b) = (self.limbs(x), self.limbs(y));
        let left = |m: &mut Self, r: Run, by: u64| {
