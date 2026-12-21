// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The `nat` extension's operations on large numerals, through the kernel: both numerals large, but for a power's exponent.
//! The unary bodies of `native_ops_law.rs` cannot reach them. The right answers are `big::Big`'s, by schoolbook arithmetic
//! that shares no code with `nat`'s library.

use antt_elab::elab::error::ElabErrorKind;
use antt_elab::report::note_kind;
use antt_elab::session::{CheckOptions, DeclReport, Status, check_file_with};

// Rattle's gate builds this test under Bazel from a list of exactly two files, this one and `big.rs`. A third file
// taken in here builds under Cargo and breaks their gate. So this test asks for itself most of what other tests ask through
// `antt-elab/tests/common/internal.rs`.
#[path = "../../antt-native/tests/nat_second_oracle/big.rs"]
mod big;

/// Each claim has a twin that claims one more, or for `compare` another constructor. The twin must be refused: a kernel
/// that compared nothing would fail here.
#[test]
fn on_large_numerals_the_kernel_accepts_the_schoolbook_answer_and_no_other() {
    use big::Big;
    use std::cmp::Ordering;
    let small = Big::from_u128;
    let power = |base: u128, exponent: u64| small(base).pow(exponent);
    // from 7 limbs of 64 bits to 149
    let pairs = [
        (power(3, 300), power(7, 150)),
        (power(7, 1000), power(3, 900)),
        (
            power(2, 4096).monus(&small(1)),
            power(2, 2048).add(&small(1)),
        ),
        (power(10, 1500), power(10, 700).add(&small(7))),
        (power(5, 3000), power(5, 3000)),
        (power(5, 3000), power(5, 3000).add(&small(1))),
        (power(3, 6000), power(11, 1200)),
    ];
    let mut src = String::from(
        "from Prim.Native.Nat use ℕ, Ordering, ◌+◌, ◌*◌, ◌-◌, ◌/◌, ◌%◌, ◌^◌, compare, min, max, bit_and, bit_or, bit_xor\n\n",
    );
    let mut expected = Vec::new();
    let mut claim = |what: String, ty: &str, call: String, right: String, wrong: String| {
        let twins = [
            ("right", Status::Admitted, right),
            ("wrong", Status::Rejected, wrong),
        ];
        for (verdict, status, answer) in twins {
            let name = format!("{verdict}-{what}");
            src.push_str(&format!(
                "abbrev {name} : (i : 𝕀) → {ty} [ i = 0 ↦ {call} | i = 1 ↦ {answer} ]\n{name} i = {answer}\n\n"
            ));
            expected.push((name, status));
        }
    };
    let mut number = |what: String, call: String, answer: Big| {
        let wrong = answer.add(&small(1)).to_decimal();
        claim(what, "ℕ", call, answer.to_decimal(), wrong);
    };
    let both_ways = pairs.iter().flat_map(|(x, y)| [(x, y), (y, x)]);
    for (k, (x, y)) in both_ways.clone().enumerate() {
        let (a, b) = (x.to_decimal(), y.to_decimal());
        let (quotient, remainder) = x.div_rem(y);
        let (least, most) = match x.compare(y) {
            Ordering::Less => (x, y),
            _ => (y, x),
        };
        number(format!("sum-{k}"), format!("{a} + {b}"), x.add(y));
        number(format!("product-{k}"), format!("{a} * {b}"), x.mul(y));
        number(format!("difference-{k}"), format!("{a} - {b}"), x.monus(y));
        number(format!("quotient-{k}"), format!("{a} / {b}"), quotient);
        number(format!("remainder-{k}"), format!("{a} % {b}"), remainder);
        number(format!("min-{k}"), format!("min {a} {b}"), least.clone());
