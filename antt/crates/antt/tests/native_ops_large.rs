



                "abbrev {name} : (i : 𝕀) → {ty} [ i = 0 ↦ {call} | i = 1 ↦ {answer} ]\n{name} i = {answer}\n\n"
                ..CheckOptions::on(stack)
                natives,
                || (d.notes.iter()).any(|(_, note)| note_kind(note) == Some("internal"))
            "antt reported a fault of its own in {names:?}"
            "Ordering",
            "these declarations did not get the status that schoolbook arithmetic expects, which stands beside each: {amiss:?}"
            &src,
            ("bit_and", x.bytewise(y, |a, b| a & b)),
            ("bit_or", x.bytewise(y, |a, b| a | b)),
            ("bit_xor", x.bytewise(y, |a, b| a ^ b)),
            ("right", Status::Admitted, right),
            ("wrong", Status::Rejected, wrong),
            ));
            .expect("nat is offered");
            .select("nat")
            _ => (y, x),
            amiss.is_empty(),
            call,
            CheckOptions {
            d.errors.iter().any(|e| e.kind.name() == internal)
            decls.any(|d| d.name == *name && d.status == *status)
            expected.push((name, status));
            format!("order-{k}"),
            let mut decls = checked.decls.iter();
            let name = format!("{verdict}-{what}");
            names.is_empty(),
            number(format!("{name}-{k}"), format!("{name} {a} {b}"), answer);
            Ordering::Equal => ("Ordering.eq", "Ordering.gt"),
            Ordering::Greater => ("Ordering.gt", "Ordering.lt"),
            Ordering::Less => ("Ordering.lt", "Ordering.eq"),
            Ordering::Less => (x, y),
            power(2, 2048).add(&small(1)),
            power(2, 4096).monus(&small(1)),
            right.into(),
            src.push_str(&format!(
            wrong.into(),
            },
        "from Prim.Native.Nat use ℕ, Ordering, ◌+◌, ◌*◌, ◌-◌, ◌/◌, ◌%◌, ◌^◌, compare, min, max, bit_and, bit_or, bit_xor\n\n",
        (
        (power(10, 1500), power(10, 700).add(&small(7))),
        (power(10, 30), 64),
        (power(2, 64).add(&small(1)), 100),
        (power(3, 100), 25),
        (power(3, 300), power(7, 150)),
        (power(3, 6000), power(11, 1200)),
        (power(5, 3000), power(5, 3000)),
        (power(5, 3000), power(5, 3000).add(&small(1))),
        (power(7, 1000), power(3, 900)),
        ),
        );
        );
        );
        );
        // (a twin must be refused because its claim is false, not because antt panicked or reported a fault of its own)
        ] {
        ];
        assert!(
        assert!(
        assert!(caught.is_empty(), "antt caught a panic: {caught:?}");
        assert!(checked.stopped.is_none(), "{:?}", checked.stopped);
        claim(
        claim(what, "ℕ", call, answer.to_decimal(), wrong);
        eprintln!("{claims} claims on large numerals admitted, and their {claims} twins refused");
        for (name, answer) in [
        for (verdict, status, answer) in twins {
        let (a, b) = (x.to_decimal(), y.to_decimal());
        let (least, most) = match x.compare(y) {
        let (quotient, remainder) = x.div_rem(y);
        let (right, wrong) = match x.compare(y) {
        let amiss: Vec<_> = expected.iter().filter(|e| !found(e)).collect();
        let antts_own = |d: &&DeclReport| {
        let call = format!("compare {} {}", x.to_decimal(), y.to_decimal());
        let call = format!("{} ^ {exponent}", base.to_decimal());
        let caught = checked.all_caught();
        let checked = check_file_with(
        let claims = expected.len() / 2;
        let faults: Vec<_> = checked.decls.iter().filter(antts_own).collect();
        let found = |(name, status): &&(String, Status)| {
        let internal = ElabErrorKind::Internal.name();
        let names: Vec<_> = faults.iter().map(|d| &d.name).collect();
        let natives = antt_terms::native::NativeRegistry::new(antt_native::ALL)
        let twins = [
        let wrong = answer.add(&small(1)).to_decimal();
        number(format!("difference-{k}"), format!("{a} - {b}"), x.monus(y));
        number(format!("max-{k}"), format!("max {a} {b}"), most.clone());
        number(format!("min-{k}"), format!("min {a} {b}"), least.clone());
        number(format!("power-{k}"), call, base.pow(exponent));
        number(format!("product-{k}"), format!("{a} * {b}"), x.mul(y));
        number(format!("quotient-{k}"), format!("{a} / {b}"), quotient);
        number(format!("remainder-{k}"), format!("{a} % {b}"), remainder);
        number(format!("sum-{k}"), format!("{a} + {b}"), x.add(y));
        }
        }
        };
        };
        };
        };
    );
    // from 7 limbs of 64 bits to 149
    ];
    ];
    antt_terms::with_large_stack(move |stack| {
    for (k, (base, exponent)) in powers.into_iter().enumerate() {
    for (k, (x, y)) in both_ways.clone().enumerate() {
    for (k, (x, y)) in both_ways.enumerate() {
    let both_ways = pairs.iter().flat_map(|(x, y)| [(x, y), (y, x)]);
    let mut claim = |what: String, ty: &str, call: String, right: String, wrong: String| {
    let mut expected = Vec::new();
    let mut number = |what: String, call: String, answer: Big| {
    let mut src = String::from(
    let pairs = [
    let power = |base: u128, exponent: u64| small(base).pow(exponent);
    let powers = [
    let small = Big::from_u128;
    use big::Big;
    use std::cmp::Ordering;
    }
    }
    }
    });
    };
    };
#[path = "../../antt-native/tests/nat_second_oracle/big.rs"]
#[test]
// `antt-elab/tests/common/internal.rs`.
// Copyright 2026 Anthropic PBC
// Rattle's gate builds this test under Bazel from a list of exactly two files, this one and `big.rs`. A third file
// SPDX-License-Identifier: Apache-2.0
// taken in here builds under Cargo and breaks their gate. So this test asks for itself most of what other tests ask through
//! that shares no code with `nat`'s library.
//! The `nat` extension's operations on large numerals, through the kernel: both numerals large, but for a power's exponent.
//! The unary bodies of `native_ops_law.rs` cannot reach them. The right answers are `big::Big`'s, by schoolbook arithmetic
/// Each claim has a twin that claims one more, or for `compare` another constructor. The twin must be refused: a kernel
/// that compared nothing would fail here.
fn on_large_numerals_the_kernel_accepts_the_schoolbook_answer_and_no_other() {
mod big;
use antt_elab::elab::error::ElabErrorKind;
use antt_elab::report::note_kind;
use antt_elab::session::{CheckOptions, DeclReport, Status, check_file_with};
}
