// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Every operation that the extensions list, through the kernel that decides: at the edges of machine words and at wide
//! numerals against `big::Big`, and at texts against the modules' clauses, written out here. The kernel knows an operation
//! by its number in the list alone, so an operation that is listed and has no claim here fails the test.

use antt_elab::session::{CheckOptions, Status, check_file_with};
use big::Big;
use std::cmp::Ordering;

#[path = "../../antt-native/tests/nat_second_oracle/big.rs"]
mod big;

/// A call, its type, the right answer and a wrong one.
struct Claim(String, &'static str, String, String);

fn number(call: String, answer: &Big) -> Claim {
    let wrong = answer.add(&Big::from_u128(1));
    Claim(call, "ℕ", answer.to_decimal(), wrong.to_decimal())
}

fn count(call: String, answer: usize) -> Claim {
    number(call, &Big::from_u128(answer as u128))
}

fn order(call: String, answer: Ordering) -> Claim {
    let (right, wrong) = match answer {
        Ordering::Less => ("Ordering.lt", "Ordering.eq"),
        Ordering::Equal => ("Ordering.eq", "Ordering.gt"),
        Ordering::Greater => ("Ordering.gt", "Ordering.lt"),
    };
    Claim(call, "Ordering", right.into(), wrong.into())
}

fn two_to(k: u64) -> Big {
    Big::from_u128(2).pow(k)
}

fn numbers() -> Vec<Big> {
    let one = Big::from_u128(1);
    let around = |k| [two_to(k).monus(&one), two_to(k), two_to(k).add(&one)];
    let edges = [32, 59, 62, 63, 64, 127, 128, 1024].into_iter();
    let small = [0, 1, 2, 10, 64].map(Big::from_u128);
    let wide = [(3, 300), (7, 500), (10, 40)].map(|(b, e)| Big::from_u128(b).pow(e));
    (small.into_iter().chain(edges.flat_map(around)).chain(wide)).collect()
}

/// The claims of `nat`'s operation at x, and at y if it takes any second number.
fn of_nat(op: &str, x: &Big, y: &Big) -> Vec<Claim> {
    let (a, b, less) = (x.to_decimal(), y.to_decimal(), x.compare(y).is_lt());
    let by = y.to_u128().filter(|&k| k <= 64).map(|k| k as u64);
    let counts = || by.into_iter().flat_map(|k| [k, k + 63, k + 127]);
    let infix = |sign: &str, answer: Big| vec![number(format!("{a} {sign} {b}"), &answer)];
    let named = |answer: &Big| vec![number(format!("{op} {a} {b}"), answer)];
    match op {
        "◌+◌" => infix("+", x.add(y)),
        "◌*◌" => infix("*", x.mul(y)),
        "◌-◌" => infix("-", x.monus(y)),
        "◌/◌" => infix("/", x.div_rem(y).0),
        "◌%◌" => infix("%", x.div_rem(y).1),
        "compare" => vec![order(format!("compare_ℕ {a} {b}"), x.compare(y))],
        "◌^◌" if x.bits() <= 1 && !y.is_zero() => infix("^", x.clone()),
        "◌^◌" if x.bits() > 130 => vec![],
        "◌^◌" => Vec::from_iter(counts().map(|k| number(format!("{a} ^ {k}"), &x.pow(k)))),
        "min" => named(if less { x } else { y }),
        "max" => named(if less { y } else { x }),
        "bit_and" => named(&x.bytewise(y, |a, b| a & b)),
        "bit_or" => named(&x.bytewise(y, |a, b| a | b)),
        "bit_xor" => named(&x.bytewise(y, |a, b| a ^ b)),
        "shift_left" if x.is_zero() => named(x),
        "shift_left" => {
            let one = |k| number(format!("{op} {a} {k}"), &x.mul(&two_to(k)));
            counts().map(one).collect()
        }
        "shift_right" if by.is_none() => named(&Big::from_u128(0)),
        "shift_right" => {
            let one = |k| number(format!("{op} {a} {k}"), &x.div_rem(&two_to(k)).0);
            counts().map(one).collect()
        }
        "log2" if y.is_zero() => vec![count(format!("log2 {a}"), x.bits().max(1) as usize - 1)],
        "log2" => vec![],
        _ => panic!("no claim for nat's {op}"),
    }
}

/// One to four bytes a character; lengths about the words in which a kernel may hold a text; a beginning that repeats.
const TEXTS: [&str; 13] = [
    "",
    "a",
    "aab",
    "aλb",
    "→𝕀",
    "a\0",
    "abcdefg",
    "abcdefgh",
    "abcdefgh\0",
    "abcdefgλh",
    "abcdefghabcdefghab",
    "\u{7f}\u{80}\u{7ff}\u{800}\u{ffff}\u{10000}",
    "\u{d7ff}\u{e000}\u{10ffff}",
];

fn width(c: char) -> usize {
    1 + [0x80, 0x800, 0x10000]
        .iter()
        .filter(|&&n| c as u32 >= n)
        .count()
}

fn len(s: &[char]) -> usize {
    s.iter().map(|&c| width(c)).sum()
}

fn char_at(s: &[char], i: usize) -> char {
    match s {
        [c, ..] if i == 0 => *c,
        [c, rest @ ..] if i >= width(*c) => char_at(rest, i - width(*c)),
        _ => '\0',
    }
}

fn slice(s: &[char], a: usize, b: usize) -> Vec<char> {
    let [c, rest @ ..] = s else { return vec![] };
    let after = slice(
