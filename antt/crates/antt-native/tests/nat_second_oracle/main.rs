// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Holds the `nat` extension's answers on LARGE numbers to [`big::Big`], schoolbook arithmetic that does not use
//! the library behind `nat`. The checked definitions in `modules/Nat.antt` count in unary, so they cannot reach such numbers. The tests in
//! `src/nat.rs` compare the library with itself, or with the answers that are written out there.
//! `nat` runs on num-bigint. The sizes and shapes are chosen for GMP's thresholds, and pass num-bigint's too (32 and 256 limbs for a product, 64 for a numeral).
//! Every number here comes from a fixed seed, so every run tests the same numbers.

mod big;

use antt_terms::native::{Peeled, Produced, ScalarLiterals};
use big::Big;
use std::cmp::Ordering;

/// The extension as the kernel holds it.
fn nat() -> &'static dyn ScalarLiterals {
    let nat = antt_native::ALL.iter().find(|x| x.name() == "nat");
    nat.and_then(|x| x.scalar())
        .expect("`nat` is offered, and has literals")
}

/// The extension's answer for the operation that `modules/Nat.antt` declares as `name`. The kernel too finds an operation by
/// its name, and calls `cost` and then `reduce` on the arguments' payloads.
fn answer(name: &str, x: &[u8], y: &[u8]) -> Produced {
    let listed = |op: &&str| op.strip_prefix("Prim.Native.Nat.") == Some(name);
    let op = nat().ops().iter().position(listed);
    let op = op.unwrap_or_else(|| panic!("`nat` binds no operation `{name}`"));
    let charge = nat().cost(op, &[x, y]);
    assert!(
        (1..u64::MAX).contains(&charge),
        "`{name}` charged {charge} steps; expected at least 1 and below u64::MAX"
    );
    nat().reduce(op, &[x, y])
}

/// A number, and how it was made: that is what a failure prints, since the digits would fill pages.
#[derive(Clone)]
struct Number {
    made: String,
    is: Big,
}

impl Number {
    fn new(made: String, is: Big) -> Number {
        Number { made, is }
    }
    fn small(n: u64) -> Number {
        Number::new(n.to_string(), Big::from_u128(n.into()))
    }
    fn plus(&self, n: &Number) -> Number {
        Number::new(format!("({} + {})", self.made, n.made), self.is.add(&n.is))
    }
    /// Truncated subtraction: zero where `n` is the greater.
    fn minus(&self, n: &Number) -> Number {
        Number::new(
            format!("({} - {})", self.made, n.made),
            self.is.monus(&n.is),
        )
    }
    fn times(&self, n: &Number) -> Number {
        Number::new(format!("({} * {})", self.made, n.made), self.is.mul(&n.is))
    }
}

fn literal(n: &Big) -> Produced {
    Produced::Lit(n.to_bytes())
}

/// Panics unless the extension's answer for `name` at `x` and `y` is the oracle's.
fn same(name: &str, x: &Number, y: &Number, oracle: Produced) {
    let extension = answer(name, &x.is.to_bytes(), &y.is.to_bytes());
    let show = |answer: &Produced| match answer {
        Produced::Lit(bytes) if bytes.len() <= 40 => Big::from_bytes(bytes).to_decimal(),
        Produced::Lit(bytes) => format!("a number of {} bytes", bytes.len()),
        Produced::Con(k) => format!("constructor #{k}"),
    };
    assert!(
        extension == oracle,
        "The extension and the oracle differ on `{name}` at x and y.\n  x = {}\n  y = {}\n  the extension's answer: {}\n  the oracle's answer: {}\nx and y are shown as the calls to this file's functions that make them again.",
        x.made,
        y.made,
        show(&extension),
        show(&oracle)
    );
}

/// The operations that [`hold`] tests. `◌^◌` is [`hold_power`]'s, and the rest have a test of their own.
const HELD: [&str; 11] = [
    "◌+◌", "◌*◌", "◌-◌", "◌/◌", "◌%◌", "compare", "min", "max", "bit_and", "bit_or", "bit_xor",
];

/// Tests every operation but the power, at `x` and `y` and at `y` and `x`.
fn hold(x: &Number, y: &Number) {
    let (sum, product) = (x.is.add(&y.is), x.is.mul(&y.is));
    for (x, y) in [(x, y), (y, x)] {
        let (quotient, remainder) = x.is.div_rem(&y.is);
        let order = x.is.compare(&y.is);
        for name in HELD {
            let oracle = match name {
                "◌+◌" => literal(&sum),
                "◌*◌" => literal(&product),
                "◌-◌" => literal(&x.is.monus(&y.is)),
                "◌/◌" => literal(&quotient),
                "◌%◌" => literal(&remainder),
                // by position in `modules/Nat.antt`'s declaration: `Ordering.lt`, `Ordering.eq`, `Ordering.gt`
                "compare" => Produced::Con(match order {
                    Ordering::Less => 0,
                    Ordering::Equal => 1,
                    Ordering::Greater => 2,
                }),
                "min" => literal(if order == Ordering::Less {
                    &x.is
                } else {
                    &y.is
                }),
                "max" => literal(if order == Ordering::Less {
                    &y.is
                } else {
                    &x.is
                }),
                "bit_and" => literal(&x.is.bytewise(&y.is, |a, b| a & b)),
                "bit_or" => literal(&x.is.bytewise(&y.is, |a, b| a | b)),
                "bit_xor" => literal(&x.is.bytewise(&y.is, |a, b| a ^ b)),
                _ => panic!("`hold` has no oracle for `{name}`"),
            };
            same(name, x, y, oracle);
        }
    }
}

fn hold_power(base: &Number, exponent: u64) {
    let oracle = literal(&base.is.pow(exponent));
    same("◌^◌", base, &Number::small(exponent), oracle);
}

/// SplitMix64 (Steele, Lea and Flood, "Fast splittable pseudorandom number generators", 2014).
struct Random(u64);

impl Random {
    fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let z = (self.0 ^ (self.0 >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        let z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        z ^ (z >> 31)
    }
    /// A number below `bound`. `bound` must not be 0. (Not quite evenly spread, which does not matter here.)
    fn below(&mut self, bound: u64) -> u64 {
        self.next() % bound
    }
}

/// A number of exactly so many limbs (a limb is 64 bits), all random. The top limb has a random number of
/// bits, so the payloads' lengths in bytes vary too.
fn noise(limbs: usize, random: &mut Random) -> Number {
    let made = format!("noise({limbs}, &mut Random({:#x}))", random.0);
    let mut all: Vec<u64> = (0..limbs).map(|_| random.next()).collect();
    all[limbs - 1] = (all[limbs - 1] | 1 << 63) >> random.below(64);
    Number::new(made, Big::from_limbs(all))
}

/// A number of exactly so many limbs whose bits are runs of ones and runs of zeros by turns, short in one number
/// and long in another. Such numbers meet the long carries and the wrongly guessed quotient digits that random limbs seldom do.
fn runs(limbs: usize, random: &mut Random) -> Number {
    let made = format!("runs({limbs}, &mut Random({:#x}))", random.0);
    let bits = 64 * limbs as u64 - random.below(64);
    let longest = [8, 64, 1024, bits][random.below(4) as usize];
    let mut all = vec![0u64; limbs];
    let (mut left, mut ones) = (bits, true);
    while left > 0 {
        let run = (1 + random.below(longest)).min(left);
        for bit in (left - run..left).filter(|_| ones) {
            all[(bit / 64) as usize] |= 1 << (bit % 64);
        }
        (left, ones) = (left - run, !ones);
    }
    Number::new(made, Big::from_limbs(all))
}

type Make = fn(usize, &mut Random) -> Number;
const MAKES: [Make; 2] = [noise, runs];

/// 2 to the power `bits`.
fn two_to_the(bits: usize) -> Number {
    let mut all = vec![0; bits / 64 + 1];
    all[bits / 64] = 1 << (bits % 64);
    Number::new(format!("two_to_the({bits})"), Big::from_limbs(all))
}

/// So many limbs of ones: 2 to the power `64 * limbs`, less one.
fn all_ones(limbs: usize) -> Number {
    Number::new(
        format!("all_ones({limbs})"),
        Big::from_limbs(vec![u64::MAX; limbs]),
    )
}

/// From 1 up to `most`, each size more than the one before it by one part in `parts` (and by at least 1).
fn sizes(most: usize, parts: usize) -> Vec<usize> {
    let next = |s: &usize| Some(s + (s / parts).max(1));
    std::iter::successors(Some(1), next)
        .take_while(|s| *s <= most)
        .collect()
}

/// From 1 up to `most`, each size one less than twice the one before it: 1, 2, 3, 5, 9, 17, 33 and so on.
fn few_sizes(most: usize) -> Vec<usize> {
    let next = |s: &usize| Some((2 * s - 1).max(2));
    std::iter::successors(Some(1), next)
        .take_while(|s| *s <= most)
        .collect()
}

/// The largest size in limbs. GMP changes its algorithm with its operands' sizes, at thresholds that differ from build to
/// build and from processor to processor. For a product, a square, a quotient or a decimal numeral the last change comes at
/// 4,000 limbs in the build that `gmp-mpfr-sys` 1.7 makes of GMP 6.3.0, and at up to 11,520 in that GMP's tables for x86-64.
const MOST: usize = 13_000;

/// Up to this size some tests climb by a sixteenth at a time, since two thresholds can be close.
const FINE: usize = 4_000;

/// If the extension comes to bind another operation, this test fails until the tests here hold it to the oracle too.
#[test]
fn every_operation_that_the_extension_binds_is_held_to_the_oracle() {
    let full = |name: &&str| format!("Prim.Native.Nat.{name}");
    let others = ["◌^◌", "shift_left", "shift_right", "log2"];
    let mut held: Vec<String> = HELD.iter().chain(&others).map(full).collect();
    let mut bound = nat().ops().to_vec();
    held.sort();
    bound.sort();
    assert_eq!(held, bound);
}

#[test]
fn on_small_numbers_the_oracle_is_the_machines_arithmetic() {
    let mut random = Random(1);
    let mut some: Vec<u128> = vec![0, 1, 2, 3, 10, u128::MAX, u128::MAX - 1, 1 << 127];
    for bits in [31, 32, 33, 63, 64, 65, 96] {
        some.extend([(1 << bits) - 1, 1 << bits, (1 << bits) + 1]);
    }
    for _ in 0..60 {
        let n = u128::from(random.next()) << 64 | u128::from(random.next());
        some.push(n >> random.below(128));
    }
    let big = Big::from_u128;
    for &x in &some {
        assert_eq!(big(x).to_u128(), Some(x));
        assert_eq!(big(x).bits(), u64::from(128 - x.leading_zeros()));
        assert_eq!(big(x).to_decimal(), x.to_string());
        assert_eq!(Big::from_decimal(&x.to_string()), big(x));
        assert_eq!(Big::from_bytes(&x.to_le_bytes()), big(x));
        assert_eq!(Big::from_bytes(&big(x).to_bytes()), big(x));
        assert_ne!(big(x).to_bytes().last(), Some(&0));
        for &y in &some {
            assert_eq!(big(x).compare(&big(y)), x.cmp(&y), "{x} {y}");
            assert_eq!(big(x).monus(&big(y)), big(x.saturating_sub(y)), "{x} - {y}");
            if let Some(sum) = x.checked_add(y) {
                assert_eq!(big(x).add(&big(y)), big(sum), "{x} + {y}");
            }
            if let Some(product) = x.checked_mul(y) {
                assert_eq!(big(x).mul(&big(y)), big(product), "{x} * {y}");
            }
            let by_zero = (0, x);
            let (quotient, remainder) = x.checked_div(y).zip(x.checked_rem(y)).unwrap_or(by_zero);
            assert_eq!(
                big(x).div_rem(&big(y)),
                (big(quotient), big(remainder)),
                "{x} / {y}"
            );
        }
        for exponent in 0..130 {
            if let Some(power) = x.checked_pow(exponent) {
                assert_eq!(big(x).pow(exponent.into()), big(power), "{x} ^ {exponent}");
                assert_eq!(
                    big(x).pow_by_the_clauses(exponent.into()),
                    big(power),
                    "{x} ^ {exponent}"
                );
            }
        }
    }
}

/// A product is tested by its remainders: modulo `p` it is the product of its factors' remainders, and [`Big::modulo`]
/// shares no code with [`Big::mul`].
#[test]
fn on_large_numbers_the_oracle_obeys_the_laws_of_arithmetic() {
    let mut random = Random(2);
    // (any modulus would do; these are the largest primes below 2⁶⁴, 2⁶³ and 2³²)
    let primes = [
        18_446_744_073_709_551_557,
        9_223_372_036_854_775_783,
        4_294_967_291,
    ];
    for m in few_sizes(1100) {
        for n in few_sizes(1100) {
            for make in MAKES {
                let (x, y, z) = (
                    make(m, &mut random).is,
                    make(n, &mut random).is,
                    make(n, &mut random).is,
                );
                let product = x.mul(&y);
                for p in primes {
                    let factors = u128::from(x.modulo(p)) * u128::from(y.modulo(p));
                    assert_eq!(u128::from(product.modulo(p)), factors % u128::from(p));
                    let terms = u128::from(x.modulo(p)) + u128::from(y.modulo(p));
                    assert_eq!(u128::from(x.add(&y).modulo(p)), terms % u128::from(p));
                }
                assert_eq!(product, y.mul(&x));
                assert_eq!(x.add(&y), y.add(&x));
                assert_eq!(x.mul(&y.add(&z)), product.add(&x.mul(&z)));
                assert_eq!(x.add(&y).monus(&y), x);
                let below_y = z.div_rem(&y).1;
                assert_eq!(product.add(&below_y).div_rem(&y), (x, below_y));
            }
        }
        let x = runs(m, &mut random).is;
        assert_eq!(Big::from_bytes(&x.to_bytes()), x);
        if m <= 300 {
            assert_eq!(Big::from_decimal(&x.to_decimal()), x);
        }
    }
    for limbs in [1, 2, 3, 7] {
        let x = noise(limbs, &mut random).is;
        for exponent in (0..40).chain([63, 64, 65, 100, 255, 256, 257]) {
            assert_eq!(
                x.pow(exponent),
                x.pow_by_the_clauses(exponent),
                "{limbs} limbs ^ {exponent}"
            );
        }
    }
}

#[test]
fn every_pair_of_sizes_up_to_forty_limbs() {
    let mut random = Random(3);
    for m in 1..=40 {
        for n in 1..=m {
            for (make_x, make_y) in MAKES.iter().flat_map(|x| MAKES.map(|y| (x, y))) {
