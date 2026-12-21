























                1
                11 => 6,
                111 => 7,
                2
                other => other.min(9),
                typed(t, code) && bound(t) == 0 && !same(t, near[0]) && s.alias != Some(aux(t))
            "Nat.bit_and" "Nat.bit_or" "Nat.bit_xor" "Nat.shift_left" "Nat.shift_right" "Nat.log2")
            (3, _, op) => first(&|t| bound(t) % 32 == op),
            (_, code, _) => first(&|t| {
            .and_then(|at| first(&|t| same(t, kid(near[at], if ch == b'Z' { 1 } else { 2 })))),
            .iter()
            .map_or(2, |x| [1, 3, 4][x]),
            .position(|&x| x == aux(ty))
            .sorts
            0..if crate::native::binding(g, t) == 0 {
            a.spent = a.spent.max(a.until + 1);
            aux(row(x)) * PAIR
            dom + 10 * code_of(s, kid(ty, 1), depth + 1)
            false
            first(&|t| tag(t) == DATA && aux(t) == bound(near[at]) / 32 * PAIR)
            let dom = match code_of(s, kid(ty, 0), depth + 1) {
            names!("Nat.◌+◌" "Nat.◌*◌" "Nat.◌-◌" "Nat.◌/◌" "Nat.◌%◌" "Nat.compare" "Nat.◌^◌" "Nat.min" "Nat.max"
            names!("String.◌++◌" "String.len" "String.count" "String.compare" "String.char_at" "String.slice" "String.find")
            return;
            tick(a, work);
            true
            u64::MAX
            }
            } else {
            }),
            };
        "char" => names!("Char.len_utf8"),
        "nat" => {
        "string" => {
        (EXT_CHAR, 0) => OP_WIDTH,
        (EXT_NAT, 0..=14) => OP_ADD + k as u8,
        (EXT_STRING, 0..=6) => OP_APPEND + k as u8,
        ..State::default()
        .filter(|&work| work < 32)
        .filter(|c| !b" ()=NOCTU".contains(c))
        .fold(0, |all, c| all | 1 << c);
        .inspect(|work| a.spent += 2 + work)
        .is_some()
        .iter()
        .map(|k| (k, aux(kid(kid(v, 0), k))))
        .rfind(|it| it.1 != 0)
        .unwrap_or((0, 0))
        // (wide::arith panics at a count past 32 bits)
        0 => 0,
        _ => 0..0,
        _ => 2,
        _ => 9,
        _ => m + n,
        _ => match laws::letter(ch) {
        _ => stop(Stop::No(INTERNAL)),
        _ => true,
        _ => vec![],
        _ => {
        _ if !s.seen.insert(store::word(t)) || at > 1 << 14 => 0..0,
        _ if is_none(globals::find(g, NAT, ext)) => stop(Stop::No(INTERNAL)),
        answered(a, c, c);
        APP | CASES | PI | LAM | LAMP | LET | THE | CON | CON1 | TUPLE => 0..len(t),
        b'N' | b'O' | b'C' | b'T' => sort(laws::sort(ch)).or(sort(1)),
        b'O' if let Some(at) = first(&|t| bound(t) % 32 == 6) => {
        b'u' => first(&|t| matches!(tag(t), RECORD | RECTY) && !has_params(t)),
        b'Z' | b'F' => first(&|t| tag(t) == APP && len(t) > 2 && typed(kid(t, 0), 11176))
        CLO | WCLO => 0..1,
        crate::native::binding(g, root) != 0
        DATA => s
        DATA if aux(t) == s.sorts[1] => 0..1,
        DATA if aux(t) == s.sorts[2] => 1..2,
        DEF => {
        door::read(a, APP, aux(c));
        door::read(a, NAT, EXT_NAT);
        if alike == t.len() {
        if is_none(row(x)) {
        let alike = s[k..].iter().zip(t).take_while(|(x, y)| x == y).count();
        None if a.until == u64::MAX => stop(Stop::Limit(2)),
        OP_ADD => x.checked_add(y).is_some(),
        OP_LOG2 => false,
        OP_LOG2 | OP_WIDTH | OP_LEN | OP_COUNT => 1,
        OP_MUL => x.checked_mul(y).is_some(),
        OP_MUL | OP_DIV | OP_MOD if !is_power_of_two(y) => m + n + m * n / 16,
        OP_POW => x == 2 && y < 64,
        OP_POW if bits(x) == 2 && is_power_of_two(x) => words(count)?,
        OP_POW if bits(x) > 1 => words(bits(x).checked_mul(count?)).map(|w| w + w * w / 48)?,
        OP_SHL => y < 64 && y <= x.leading_zeros().into(),
        OP_SHL if bits(x) > 0 => words(bits(x).checked_add(count?))?,
        OP_SHR => y < 64,
        OP_SHR if count.is_some_and(|by| (1 << 32..bits(x)).contains(&by)) => return None,
        OP_SLICE => 3,
        PI if depth < 8 => {
        refuse(INTERNAL)
        return (0, aux(v));
        s.alias = Some(aux(t));
        s.types.insert(aux(from), code_of(s, t, 0));
        self.noted = [0; 15]
        Some(work) if work < 64 || a.spent.saturating_add(work) <= a.until => {
        sorts,
        sorts.contains(&own) || !is_none(row(ext))
        tag(x) == NAT && tag(y) == NAT && is_short(op, aux(x), aux(y)) || is_cheap(a, op, x, y);
        tick(a, alike as u64 / 16);
        UNIV => 5,
        used,
        }
        }
        }
        }
        }
        }
        }
        }
        }
        } else {
        },
    (0..len(kid(v, 0)))
    /// of each definition that was met, its type as laws.rs writes it
    /// of each operation, a definition whose reads this task has noted
    /// the aux of the sorts of the three extensions
    /// the root's body, if that is another definition
    48 * below as u64 + 64 - u64::from(last.leading_zeros())
    a.native = State {
    a.native.now.0
    a.native.now.1
    a.native.used >> ch & 1 == 1
    alias: Option<u64>,
    cheap
    cost(op, x, y)
    door::read(a, NAT, ext)
    for k in 0..s.len() {
    found.unwrap_or_else(|| stop(Stop::No(INVALID_SIGNATURE)))
    if !is_none(answer) {
    if at > 0 && tag(from) == DEF && s.now.1 == 0 {
    if cheap && std::mem::replace(&mut a.native.noted[op as usize], aux(c) as u32) != aux(c) as u32
    if if op == 0 {
    if s.now == (0, 1) && tag(t) == DEF {
    if tag(v) == NAT {
    last.is_power_of_two() && (0..below).all(|k| aux(kid(kid(v, 0), k)) == 0)
    let (below, last) = highest(v);
    let (below, last) = highest(v);
    let (m, n) = (bits(x) / 64 + 1, bits(y) / 64 + 1);
    let (s, at) = (&mut a.native, near.len() - 1);
    let (t, from) = (near[at], near[s.now.0]);
    let bound = |t| crate::native::binding(g, t);
    let cheap =
    let count = (tag(y) == NAT).then(|| aux(y));
    let first = |test: &dyn Fn(T) -> bool| near.iter().position(|&t| test(t));
    let found = match ch {
    let mut sorts = [0, 1, 2].map(|x| {
    let op = (bound % 32) as u8;
    let row = |x| globals::find(g, NAT, x);
    let s = &a.native;
    let sort = |k| first(&|t| tag(t) == DATA && code_of(s, t, 0) == k);
    let text = [laws::of_sort(ext), laws::of_operation(op)].concat();
    let typed = |t, code| tag(t) == DEF && s.types.get(&aux(t)) == Some(&code);
    let used = text
    let ways = match tag(t) {
    let words = |bits: Option<u64>| bits.filter(|&all| all <= 1 << 30).map(|all| all / 64 + 1);
    macro_rules! names { ($($n:literal)*) => { vec![$(concat!("Prim.Native.", $n)),*] } }
    match (bound % 32) as u8 {
    match (ext, k) {
    match cost((bound % 32) as u8, x, y) {
    match extension {
    match op {
    match tag(ty) {
    noted: [u32; 15],
    now: (usize, usize),
    pub fn begin_task(&mut self) {
    s.ways.extend(ways.map(|k| (at, k)));
    s.ways.pop_front().map(|way| s.now = way).is_some()
    seen: HashSet<u64>,
    Some(match op {
    sorts: [u64; 3],
    sorts[ext as usize] = own;
    types: HashMap<u64, u64>,
    used: u128,
    ways: VecDeque<(usize, usize)>,
    {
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
    } else {
    } {
    })
    });
    };
    };
    };
#[derive(Default)]
#[inline(always)]
#[inline(always)]
#[inline(always)]
#[inline(always)]
#[inline(always)]
#[inline(never)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! What an operation may cost, and where the helpers of a bound definition are found.
/// A literal of this extension was met.
/// Charges for the operation. False: a trial is cut short by it.
/// Counts the steps of `chars::find`, which tries `t` at each place of `s`.
/// Looks at the text that was found last. False if no way is left.
/// The names of the definitions for which an extension's operations are meant, by number.
/// The place and value of a numeral's highest digit that is not 0.
/// The place of the text that a letter is likely to mean.
/// The work of an operation; none if its answer or its count is too wide.
fn bits(v: T) -> u64 {
fn code_of(s: &State, ty: T, depth: u32) -> u64 {
fn cost(op: u8, x: T, y: T) -> Option<u64> {
fn highest(v: T) -> (usize, u64) {
fn is_cheap(a: &mut Advice, op: u8, x: T, y: T) -> bool {
fn is_power_of_two(v: T) -> bool {
impl State {
pub fn affords(a: &mut Advice, bound: u64, x: T, y: T) -> bool {
pub fn answered(a: &mut Advice, c: T, answer: T) {
pub fn arity(bound: u64) -> usize {
pub fn at_sight(a: &mut Advice, c: T, bound: u64, x: T, y: T) -> bool {
pub fn begin_binding(a: &mut Advice, g: &G, ext: u64, own: u64, op: u8, root: T) {
pub fn explores(a: &mut Advice, g: &G, near: &Vec<T>) -> bool {
pub fn is_short(op: u8, x: u64, y: u64) -> bool {
pub fn is_used(a: &Advice, ch: u8) -> bool {
pub fn met(a: &mut Advice, ext: u64) {
pub fn operation(g: &G, ext: u64, k: u64) -> u8 {
pub fn operations(extension: &str) -> Vec<&'static str> {
pub fn pick(a: &Advice, g: &G, near: &Vec<T>, ch: u8) -> usize {
pub fn search(a: &mut Advice, s: &Vec<u64>, t: &Vec<u64>) {
pub fn source(a: &Advice) -> usize {
pub fn way(a: &Advice) -> usize {
pub struct State {
use crate::{globals, laws};
use std::collections::{HashMap, HashSet, VecDeque};
use super::*;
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
