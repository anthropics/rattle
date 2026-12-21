// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What an operation may cost, and where the helpers of a bound definition are found.
use super::*;
use crate::{globals, laws};
use std::collections::{HashMap, HashSet, VecDeque};

#[derive(Default)]
pub struct State {
    /// the aux of the sorts of the three extensions
    sorts: [u64; 3],
    used: u128,
    /// of each operation, a definition whose reads this task has noted
    noted: [u32; 15],
    seen: HashSet<u64>,
    ways: VecDeque<(usize, usize)>,
    now: (usize, usize),
    /// of each definition that was met, its type as laws.rs writes it
    types: HashMap<u64, u64>,
    /// the root's body, if that is another definition
    alias: Option<u64>,
}

impl State {
    pub fn begin_task(&mut self) {
        self.noted = [0; 15]
    }
}

/// The names of the definitions for which an extension's operations are meant, by number.
pub fn operations(extension: &str) -> Vec<&'static str> {
    macro_rules! names { ($($n:literal)*) => { vec![$(concat!("Prim.Native.", $n)),*] } }
    match extension {
        "nat" => {
            names!("Nat.◌+◌" "Nat.◌*◌" "Nat.◌-◌" "Nat.◌/◌" "Nat.◌%◌" "Nat.compare" "Nat.◌^◌" "Nat.min" "Nat.max"
            "Nat.bit_and" "Nat.bit_or" "Nat.bit_xor" "Nat.shift_left" "Nat.shift_right" "Nat.log2")
        }
        "char" => names!("Char.len_utf8"),
        "string" => {
            names!("String.◌++◌" "String.len" "String.count" "String.compare" "String.char_at" "String.slice" "String.find")
        }
        _ => vec![],
    }
}

pub fn operation(g: &G, ext: u64, k: u64) -> u8 {
    match (ext, k) {
        _ if is_none(globals::find(g, NAT, ext)) => stop(Stop::No(INTERNAL)),
        (EXT_NAT, 0..=14) => OP_ADD + k as u8,
        (EXT_CHAR, 0) => OP_WIDTH,
        (EXT_STRING, 0..=6) => OP_APPEND + k as u8,
        _ => stop(Stop::No(INTERNAL)),
    }
}

#[inline(always)]
pub fn arity(bound: u64) -> usize {
    match (bound % 32) as u8 {
        0 => 0,
        OP_LOG2 | OP_WIDTH | OP_LEN | OP_COUNT => 1,
        OP_SLICE => 3,
        _ => 2,
    }
}

#[inline(always)]
pub fn is_short(op: u8, x: u64, y: u64) -> bool {
    match op {
        OP_ADD => x.checked_add(y).is_some(),
        OP_MUL => x.checked_mul(y).is_some(),
        OP_POW => x == 2 && y < 64,
        OP_SHL => y < 64 && y <= x.leading_zeros().into(),
        OP_SHR => y < 64,
        OP_LOG2 => false,
        _ => true,
    }
}

#[inline(always)]
pub fn answered(a: &mut Advice, c: T, answer: T) {
    if !is_none(answer) {
        door::read(a, APP, aux(c));
        door::read(a, NAT, EXT_NAT);
    }
}

/// A literal of this extension was met.
#[inline(always)]
pub fn met(a: &mut Advice, ext: u64) {
    door::read(a, NAT, ext)
}

/// The place and value of a numeral's highest digit that is not 0.
fn highest(v: T) -> (usize, u64) {
    if tag(v) == NAT {
        return (0, aux(v));
    }
    (0..len(kid(v, 0)))
        .map(|k| (k, aux(kid(kid(v, 0), k))))
        .rfind(|it| it.1 != 0)
        .unwrap_or((0, 0))
}

fn bits(v: T) -> u64 {
    let (below, last) = highest(v);
    48 * below as u64 + 64 - u64::from(last.leading_zeros())
}

fn is_power_of_two(v: T) -> bool {
    let (below, last) = highest(v);
    last.is_power_of_two() && (0..below).all(|k| aux(kid(kid(v, 0), k)) == 0)
}

/// The work of an operation; none if its answer or its count is too wide.
fn cost(op: u8, x: T, y: T) -> Option<u64> {
    let (m, n) = (bits(x) / 64 + 1, bits(y) / 64 + 1);
    let count = (tag(y) == NAT).then(|| aux(y));
    let words = |bits: Option<u64>| bits.filter(|&all| all <= 1 << 30).map(|all| all / 64 + 1);
    Some(match op {
        OP_MUL | OP_DIV | OP_MOD if !is_power_of_two(y) => m + n + m * n / 16,
        OP_POW if bits(x) == 2 && is_power_of_two(x) => words(count)?,
        OP_POW if bits(x) > 1 => words(bits(x).checked_mul(count?)).map(|w| w + w * w / 48)?,
        OP_SHL if bits(x) > 0 => words(bits(x).checked_add(count?))?,
        // (wide::arith panics at a count past 32 bits)
        OP_SHR if count.is_some_and(|by| (1 << 32..bits(x)).contains(&by)) => return None,
        _ => m + n,
    })
}

#[inline(never)]
fn is_cheap(a: &mut Advice, op: u8, x: T, y: T) -> bool {
    cost(op, x, y)
        .filter(|&work| work < 32)
        .inspect(|work| a.spent += 2 + work)
        .is_some()
}

#[inline(always)]
pub fn at_sight(a: &mut Advice, c: T, bound: u64, x: T, y: T) -> bool {
    let op = (bound % 32) as u8;
    let cheap =
        tag(x) == NAT && tag(y) == NAT && is_short(op, aux(x), aux(y)) || is_cheap(a, op, x, y);
    if cheap && std::mem::replace(&mut a.native.noted[op as usize], aux(c) as u32) != aux(c) as u32
    {
