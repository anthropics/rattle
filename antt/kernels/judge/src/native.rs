// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The extensions `nat`, `char` and `string`: literals, and the operations that answer at literals.

use crate::eval::{Args, Mode, Next, done};
use crate::globals::{ConId, DefId, Extension};
use crate::machine::Machine;
use crate::term::{Labels, Node, Tm};
use crate::value::*;
use num_bigint::BigUint;
use std::cell::Cell;
use std::cmp::Ordering;

macro_rules! ops { ($($name:ident = $text:literal),*) => {
    #[allow(clippy::upper_case_acronyms, non_camel_case_types)]
    enum Op { $($name),* }
    $(pub const $name: u8 = Op::$name as u8 + 1;)*
    const NAMES: &[&str] = &[$(concat!("Prim.Native.", $text)),*];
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

#[inline(always)]
pub fn arity(op: u8) -> usize {
    takes(op).len()
}

/// The extension of an operation's answer; none: one of the first three constructors of an enumeration.
pub fn gives(op: u8) -> Option<Extension> {
    match op {
        COMPARE | STR_COMPARE => None,
        APPEND | SLICE => Some(Extension::String),
        CHAR_AT => Some(Extension::Char),
        _ => Some(Extension::Nat),
    }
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

/// The names of the definitions for which an extension's operations are meant, by number.
pub fn operations(extension: &str) -> Vec<&'static str> {
    let ops = |x| (0..).map_while(move |k| operation(x, k));
    let all = crate::load::extension(extension.as_bytes())
        .into_iter()
        .flat_map(ops);
    all.map(|op| NAMES[usize::from(op) - 1]).collect()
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

/// The same on numerals of one word, if the answer is one too.
#[inline(always)]
pub fn short_answer(op: u8, x: u64, y: u64) -> Option<u64> {
    let n = match op {
        ADD => x.wrapping_add(y),
        MUL => x.checked_mul(y)?,
        SUB => x.saturating_sub(y),
        DIV => x.checked_div(y).unwrap_or(0),
        MOD => x.checked_rem(y).unwrap_or(x),
        POW if x == 2 && y < 63 => 1 << y,
        MIN => x.min(y),
        MAX => x.max(y),
        AND => x & y,
        OR => x | y,
        XOR => x ^ y,
        SHL if y < x.leading_zeros().into() => x << y,
        SHR => x >> y.min(63),
        _ => return None,
    };
    (n <= Val::MAX_NAT).then_some(n)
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

/// From so many successors on, the tables may have forgotten what gave the first ones.
const LONG_RUN: u64 = 1 << 10;
/// From so many bytes on, a part of a text is not copied.
const LONG: usize = 64;

/// Those of a text: so many, from this byte of the words on.
#[derive(Clone, Copy)]
struct Bytes<'h> {
    words: Run<'h>,
    from: usize,
    len: usize,
}

impl Bytes<'_> {
    fn byte(self, at: usize) -> u8 {
        (limb(self.words, (self.from + at) / 8) >> ((self.from + at) % 8 * 8)) as u8
    }

    /// The k-th eight, with zeros past the end.
    fn word(self, k: usize) -> u64 {
        let (at, bits) = (self.from / 8 + k, self.from % 8 * 8);
        let word = limb(self.words, at) >> bits | limb(self.words, at + 1) << 1 << (63 - bits);
        word & !u64::MAX.unbounded_shl(8 * self.len.saturating_sub(8 * k).min(8) as u32)
    }

    fn between(self, from: usize, to: usize) -> Vec<u8> {
        let (from, len) = (self.from + from, to.saturating_sub(from));
        let part = Bytes { from, len, ..self };
        let mut all = Vec::with_capacity(len + 8);
        (0..len.div_ceil(8)).for_each(|k| all.extend_from_slice(&part.word(k).to_le_bytes()));
        all.truncate(len);
        all
    }

    /// A character begins here, or the text ends.
    fn begins(self, at: usize) -> bool {
        at == self.len || self.byte(at) & 0xC0 != 0x80
    }

    fn char_at(self, at: usize) -> Option<char> {
        let end = (at + 1..=self.len).find(|&end| self.begins(end))?;
        str::from_utf8(&self.between(at, end)).ok()?.chars().next()
    }
}

impl<'h> Machine<'h> {
    fn first_con(&self, x: Extension) -> Option<ConId> {
        Some(self.g.data(self.g.sort_of(x)?).first_con)
    }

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
        let limbs = self.as_kind(v, &[Kind::Big]);
        let high = if limbs.len() == 2 { limbs.get(1).0 } else { 0 };
        (limbs.len() <= 2).then(|| u128::from(high) << 64 | u128::from(limbs.get(0).0))
    }

    fn as_wide(&mut self, v: Val) -> BigUint {
        if let Some(n) = v.as_nat() {
            return n.into();
        }
        let limbs = self.as_kind(v, &[Kind::Big]);
        self.meter.tick(limbs.len() as u64 / 4);
        BigUint::new(
            limbs
                .iter()
                .flat_map(|w| [w.0 as u32, (w.0 >> 32) as u32])
                .collect(),
        )
    }

    fn of_wide(&mut self, n: &BigUint) -> Val {
        let limbs = n.to_u64_digits();
        self.wide(limbs.len(), |k| limbs[k])
    }

    fn text(&mut self, bytes: &[u8]) -> Val {
        self.meter.tick(bytes.len() as u64 / 64);
        let word = |c: &[u8]| Val(c.iter().rev().fold(0, |w, &b| w << 8 | u64::from(b)));
        let len = u32::try_from(bytes.len()).unwrap_or_else(|_| self.meter.too_wide());
        self.mk(Kind::Str, len, bytes.chunks(8).map(word))
    }

    fn bytes(&self, v: Val) -> Bytes<'h> {
        let (header, parts) = (self.header(v), self.parts(v));
        let (words, from) = match header.kind() {
            Kind::Slice => (self.parts(parts.get(0)), parts.get(1).0 as usize),
            _ => (self.as_kind(v, &[Kind::Str]), 0),
        };
        Bytes {
            words,
            from,
            len: header.aux() as usize,
        }
    }

    fn as_text(&mut self, v: Val) -> String {
        let all = self.bytes(v);
        self.meter.tick(all.len as u64 / 64);
        String::from_utf8(all.between(0, all.len)).expect("a text")
    }

    /// The bytes of the text between these places; many are not copied.
    fn slice(&mut self, v: Val, from: usize, to: usize) -> Val {
        let all = self.bytes(v);
        if to < from + LONG || cfg!(antt_plain_way) {
            return self.text(&all.between(from, to));
        }
        let whole = if self.kind(v) == Kind::Slice {
            self.part(v, 0)
        } else {
            v
        };
        match to - from == self.aux(whole) as usize {
            true => whole,
            false => self.mk(
                Kind::Slice,
                (to - from) as u32,
                [whole, Val((all.from + from) as u64)],
            ),
        }
    }

    fn order_of_texts(&mut self, a: Val, b: Val) -> Ordering {
        let key = [a.0, b.0];
        if let known @ 1.. = self.ordered.get(key) {
            return known.cmp(&2);
        }
        let (a, b) = (self.bytes(a), self.bytes(b));
        let words = a.len.min(b.len) / 8 + 1;
        let same = (0..words).take_while(|&k| a.word(k) == b.word(k)).count();
        self.meter.tick(same as u64 / 2);
        let [x, y] = [a, b].map(|it| {
            if same < words {
                it.word(same).swap_bytes()
            } else {
                0
            }
        });
        let order = x.cmp(&y).then(a.len.cmp(&b.len));
        if same >= LONG {
            self.ordered.put(key, (order as i8 + 2) as u64);
        }
        order
    }

    /// A wide numeral or a text that is written: made once.
    pub(crate) fn literal_text(&mut self, t: Tm) -> Val {
        let own = u64::from(self.terms.flags(t) & crate::term::SYM != 0) * SYM;
        let thunk = self.make(Kind::Thunk, Tag::Cell, t.0, own, [Lenv::NONE.word()]);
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

    /// Whether two literals of one sort are equal.
    pub fn same_literal(&mut self, a: Val, b: Val) -> bool {
        if a == b || a.tag() != Tag::Lit || b.tag() != Tag::Lit {
            return a == b;
        }
        assert!((self.kind(a) == Kind::Big) == (self.kind(b) == Kind::Big));
        match self.kind(a) {
            Kind::Big => self.header(a) == self.header(b) && self.same_limbs(a, b),
            _ => self.aux(a) == self.aux(b) && self.order_of_texts(a, b).is_eq(),
        }
    }

    fn same_limbs(&mut self, a: Val, b: Val) -> bool {
        let (key, x, y) = ([a.0, b.0], self.parts(a), self.parts(b));
        if let known @ 1.. = self.ordered.get(key) {
            return known == 2;
        }
        let same = x.iter().zip(y.iter()).take_while(|(p, q)| p == q).count();
        self.meter.tick(same as u64 / 16);
        if same >= LONG {
            self.ordered.put(key, 1 + u64::from(same == x.len()));
        }
        same == x.len()
    }

    pub fn is_literal(v: Val) -> bool {
        matches!(v.tag(), Tag::Nat | Tag::Lit) || matches!(v.as_imm(), Some((Imm::Char, _)))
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
        self.meter.probe();
        let it = self.peeled(v);
        self.as_con(it).expect("a constructor")
    }

    /// The same of a character, a text or a wide numeral, as a value, which is made once.
    #[cold]
    pub(crate) fn peeled(&mut self, v: Val) -> Val {
        if let known @ 1.. = self.literals.get([v.0]) {
            return Val(known);
        }
        let it = if let Some((Imm::Char, c)) = v.as_imm() {
            let none = Labels(self.terms.build(&mut self.pen).list(&[]).0);
            let proof = self.mk(Kind::Rec, none.0, []);
            let con = self.first_con(Extension::Char).expect("bound");
            self.mk(Kind::Con, con.0, [Val::nat(c.into()), proof])
        } else if self.kind(v) == Kind::Big {
            let (limbs, mut borrow) = (self.limbs(v), true);
            let less = self.wide(limbs.len(), |k| {
                let word;
                (word, borrow) = limb(limbs, k).overflowing_sub(borrow.into());
                word
            });
            self.mk(Kind::Con, self.zero.0 + 1, [less])
        } else {
            let nil = self.first_con(Extension::String).expect("bound");
            let all = self.bytes(v);
            match all.char_at(0) {
                Some(c) => {
                    let rest = self.slice(v, c.len_utf8(), all.len);
                    self.mk(Kind::Con, nil.0 + 1, [Val::imm(Imm::Char, c.into()), rest])
                }
                None => Val::con0(nil.0),
            }
        };
        self.literals.put([v.0], it.0);
        it
    }

    /// The numeral that `zero`, or `suc` of a small numeral, is.
    #[inline(always)]
    pub(crate) fn fold(&self, c: ConId, fields: Run) -> Option<Val> {
        match c.0.wrapping_sub(self.zero.0) {
            _ if cfg!(antt_plain_way) => None,
            0 => Some(Val::nat(0)),
            1 => fields
                .get(0)
                .as_nat()
                .filter(|&n| n < Val::MAX_NAT)
                .map(|n| Val::nat(n + 1)),
            _ => None,
        }
    }

    pub(crate) fn bound_zero(&self) -> ConId {
        self.first_con(Extension::Nat)
            .unwrap_or(ConId(u32::MAX - 1))
    }

    /// Does the type of the proof of a character of this number compute to the record type with no fields?
    fn is_scalar(&mut self, n: u64) -> bool {
        if self.scalars.get([n + 1]) == 0 {
            let (sort, mark) = (self.g.sort_of(Extension::Char).expect("bound"), self.sp);
            let ty = self.data_decl(sort).info().cons[0].fields[1];
            let env = self.frame(Lenv::NONE, [Val::nat(n)]);
            let ty = self.eval(env, ty);
            let holds = self.open_record(ty).is_ok_and(|it| it.2.is_empty());
            self.sp = mark;
            self.scalars.put([n + 1], 1 + u64::from(holds));
        }
        self.scalars.get([n + 1]) == 2
    }

    /// Is it so of each character that is written here? All others are taken out of texts, or folded after that test.
    pub(crate) fn writes_scalars(&mut self, t: Tm) -> bool {
        match self.terms.node(t) {
            Node::Char(c) => self.is_scalar(c.into()),
            Node::Str(s) if self.scalars.get([u64::MAX - u64::from(s.0)]) == 0 => {
                let (text, mut last) = (self.terms.bytes(s), [None; 256]);
                self.meter.tick(text.len() as u64 / 64);
                let mut all = str::from_utf8(&text).expect("a text").chars();
                let holds = all.all(|c| {
                    last[c as usize % 256].replace(c) == Some(c) || self.is_scalar(c.into())
                });
                if holds {
                    self.scalars.put([u64::MAX - u64::from(s.0)], 2);
                }
                holds
            }
            _ => true,
        }
    }

    /// The literal that a value of a bound sort equals, if any.
    pub fn literal(&mut self, x: Extension, v: Val) -> Option<Val> {
        self.meter.probe();
        let (mut v, mut sucs, mut text) = (self.force(v), 0u64, String::new());
        let (mut marks, mut rests, mut links) = (Vec::new(), Vec::new(), 0u64);
        let mut makers = Vec::new();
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
                    if fields.get(0).waits() && makers.len() as u64 <= sucs / 16 {
                        makers.push(fields.get(0));
                    }
                    sucs += 1;
                    self.force(fields.get(0))
                }
                (Extension::Char, _) => {
                    let n = self.literal(Extension::Nat, fields.get(0))?.as_nat()?;
                    let c = char::from_u32(n.try_into().ok()?).filter(|_| self.is_scalar(n))?;
                    Val::imm(Imm::Char, c.into())
                }
