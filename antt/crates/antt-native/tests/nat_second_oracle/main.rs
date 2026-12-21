








































                        .filter(|r| r.is.compare(&d.is) == Ordering::Less)
                        .iter()
                        any,
                        d.minus(&one),
                        d.minus(&two),
                        let dividend = product.plus(r);
                        Number::small(0),
                        one.clone(),
                        same("◌%◌", &dividend, d, literal(&r.is));
                        same("◌/◌", &dividend, d, literal(&q.is));
                    "{x} ^ {exponent}"
                    &x.is
                    &x.is
                    &y.is
                    &y.is
                    .flat_map(|q| divisors.iter().map(move |d| (q, d)))
                    .iter()
                    ];
                    assert_eq!(u128::from(product.modulo(p)), factors % u128::from(p));
                    assert_eq!(u128::from(x.add(&y).modulo(p)), terms % u128::from(p));
                    big(power),
                    big(x).pow_by_the_clauses(exponent.into()),
                    for r in remainders
                    hold(&x, &y);
                    let any = d.minus(&make(d_limbs.max(2) - 1, &mut random));
                    let factors = u128::from(x.modulo(p)) * u128::from(y.modulo(p));
                    let product = q.times(d);
                    let remainders = [
                    let terms = u128::from(x.modulo(p)) + u128::from(y.modulo(p));
                    make(d_limbs, &mut random),
                    make(d_limbs.div_ceil(2), &mut random).times(&two_to_the(64 * (d_limbs / 2))),
                    make(m, &mut random).is,
                    make(n, &mut random).is,
                    make(n, &mut random).is,
                    Ordering::Equal => 1,
                    Ordering::Greater => 2,
                    Ordering::Less => 0,
                    two_to_the(64 * d_limbs - 1).plus(&one),
                    {
                    }
                "`construct` differs from the oracle at {}",
                "`peel` differs from the oracle at {}",
                "bit_and" => literal(&x.is.bytewise(&y.is, |a, b| a & b)),
                "bit_or" => literal(&x.is.bytewise(&y.is, |a, b| a | b)),
                "bit_xor" => literal(&x.is.bytewise(&y.is, |a, b| a ^ b)),
                "compare" => Produced::Con(match order {
                "max" => literal(if order == Ordering::Less {
                "min" => literal(if order == Ordering::Less {
                "{limbs} limbs ^ {exponent}"
                "{x} / {y}"
                "◌%◌" => literal(&remainder),
                "◌*◌" => literal(&product),
                "◌+◌" => literal(&sum),
                "◌-◌" => literal(&x.is.monus(&y.is)),
                "◌/◌" => literal(&quotient),
                (big(quotient), big(remainder)),
                );
                );
                // (GMP's remainder sets a divisor's zero limbs at the bottom aside first)
                // by position in `modules/Nat.antt`'s declaration: `Ordering.lt`, `Ordering.eq`, `Ordering.gt`
                ];
                _ => panic!("`hold` has no oracle for `{name}`"),
                assert_eq!(
                assert_eq!(big(x).add(&big(y)), big(sum), "{x} + {y}");
                assert_eq!(big(x).mul(&big(y)), big(product), "{x} * {y}");
                assert_eq!(big(x).pow(exponent.into()), big(power), "{x} ^ {exponent}");
                assert_eq!(product, y.mul(&x));
                assert_eq!(product.add(&below_y).div_rem(&y), (x, below_y));
                assert_eq!(x.add(&y), y.add(&x));
                assert_eq!(x.add(&y).monus(&y), x);
                assert_eq!(x.mul(&y.add(&z)), product.add(&x.mul(&z)));
                big(x).div_rem(&big(y)),
                con: 1,
                fields: vec![x.minus(&one).is.to_bytes()],
                for (q, d) in quotients
                for p in primes {
                for y in special(n, &mut random) {
                hold(&make(m, &mut random), &make(n, &mut random));
                hold(&make_x(m, &mut random), &make_y(n, &mut random));
                let (x, y) = (make(m, &mut random), make(n, &mut random));
                let (x, y, z) = (
                let below_y = z.div_rem(&y).1;
                let divisors = [
                let product = x.mul(&y);
                let quotients = [make(q_limbs, &mut random), all_ones(q_limbs)];
                more == x.plus(&one).is.to_bytes(),
                nat().peel(&payload) == less,
                same("◌*◌", &x, &y, literal(&x.is.mul(&y.is)));
                x.made
                x.made
                x.pow(exponent),
                x.pow_by_the_clauses(exponent),
                {
                }
                }
                }
                } else {
                } else {
                }),
                }),
                }),
            "`parse` differs from the oracle at {}",
            "`print` differs from the oracle at {}",
            &"9".repeat(zeros as usize),
            &ten_to_the.minus(&Number::small(1)),
            );
            );
            );
            );
            .chain([1003])
            .filter(|m| *m >= n)
            .flat_map(|m| MAKES.map(|make| (m, make)))
            .into_iter()
            .into_iter()
            // (constructor 1 is `suc`, the second in `modules/Nat.antt`'s declaration of ℕ)
            // with zero limbs and zero bits at the bottom
            all[(bit / 64) as usize] |= 1 << (bit % 64);
            all_ones(limbs),
            all_ones(limbs),
            all_ones(limbs),
            assert!(
            assert!(
            assert_eq!(
            assert_eq!(
            assert_eq!(big(x).compare(&big(y)), x.cmp(&y), "{x} {y}");
            assert_eq!(big(x).monus(&big(y)), big(x.saturating_sub(y)), "{x} - {y}");
            assert_eq!(Big::from_decimal(&x.to_decimal()), x);
            for (make_x, make_y) in MAKES.iter().flat_map(|x| MAKES.map(|y| (x, y))) {
            for m in [n, n + n / 8, n + n / 4] {
            for make in MAKES {
            for make in MAKES {
            for make in MAKES {
            for x in special(m, &mut random) {
            format!("({} - {})", self.made, n.made),
            hold(&make(m, random), &make(n, random));
            hold(&x, &Number::small(0));
            hold(&x, &one);
            hold(&x, &x);
            hold(&x, &x.plus(&one));
            hold(&x, &x.plus(&two_to_the(64 * (m - 1))));
            hold_power(&all_ones(limbs), 2);
            hold_power(&noise(limbs, &mut random), 3);
            hold_power(base, exponent);
            if let Some(power) = x.checked_pow(exponent) {
            if let Some(product) = x.checked_mul(y) {
            if let Some(sum) = x.checked_add(y) {
            let (by, power) = (Number::small(k as u64), two_to_the(k).is);
            let (quotient, remainder) = x.checked_div(y).zip(x.checked_rem(y)).unwrap_or(by_zero);
            let (x, y) = (make(m, &mut random), make(n, &mut random));
            let by_zero = (0, x);
            let less = Peeled {
            let more = nat().construct(1, &[&payload]);
            let oracle = match name {
            let payload = x.is.to_bytes();
            let product = literal(&x.is.mul(&y.is));
            nat().parse(text) == Some(payload),
            nat().print(&payload) == text,
            noise(limbs, &mut random),
            noise(limbs, &mut random),
            panic!("a number")
            runs(limbs, &mut random),
            runs(limbs, &mut random),
            runs(limbs, &mut random),
            same("shift_left", x, &by, literal(&x.is.mul(&power)));
            same("shift_right", x, &by, literal(&x.is.div_rem(&power).0));
            same("◌*◌", &x, &y, product.clone());
            same("◌*◌", &y, &x, product);
            same("◌^◌", &base, &exponent, literal(&base.is));
            same(name, x, y, oracle);
            self.is.monus(&n.is),
            top,
            top,
            two_to_the(64 * limbs),
            two_to_the(64 * limbs).plus(&one),
            written(&x, &x.is.to_decimal());
            x,
            x.made
            x.made
            x.times(&two_to_the(64 * limbs + 7)),
            }
            }
            }
            }
            }
            }
            }
            }
            }
            };
            };
        "`{name}` charged {charge} steps; expected at least 1 and below u64::MAX"
        "The extension and the oracle differ on `{name}` at x and y.\n  x = {}\n  y = {}\n  the extension's answer: {}\n  the oracle's answer: {}\nx and y are shown as the calls to this file's functions that make them again.",
        (1..u64::MAX).contains(&charge),
        (10, 240_000),
        (2, 800_000),
        (255, 100_000),
        (3, 500_000),
        (6, 300_000),
        (left, ones) = (left - run, !ones);
        )
        );
        );
        );
        .collect()
        .collect()
        .expect("`nat` is offered, and has literals")
        .take_while(|s| *s <= most)
        .take_while(|s| *s <= most)
        // beside 0 and 1; equal; one apart, which is a difference in the lowest limb; a difference in the top limb alone
        // results of up to 1200 limbs: a power has at most as many bits as its base, times the exponent
        0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 15, 16, 17, 31, 32, 33, 63, 64, 65, 100, 127, 128, 129,
        18_446_744_073_709_551_557,
        2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 15, 16, 17, 24, 96, 100, 255, 256, 257, 1000, 65_535,
        255, 256, 257, 1000, 1023, 1024, 1025, 4095, 4096, 10_000, 65_535, 65_536, 65_537,
        4_294_967_291,
        65_536, 65_537,
        9_223_372_036_854_775_783,
        ] {
        ] {
        ]);
        all.extend([all_ones(limbs), two_to_the(64 * limbs)]);
        all.extend(MAKES.map(|make| make(limbs, &mut random)));
        all_ones(limbs),
        all_ones(limbs).minus(&one),
        assert!(
        assert!(
        assert_eq!(big(x).bits(), u64::from(128 - x.leading_zeros()));
        assert_eq!(big(x).to_decimal(), x.to_string());
        assert_eq!(big(x).to_u128(), Some(x));
        assert_eq!(Big::from_bytes(&big(x).to_bytes()), big(x));
        assert_eq!(Big::from_bytes(&x.to_bytes()), x);
        assert_eq!(Big::from_bytes(&x.to_le_bytes()), big(x));
        assert_eq!(Big::from_decimal(&x.to_string()), big(x));
        assert_eq!(quotient, Big::from_u128(1), "log2 {}", x.made);
        assert_ne!(big(x).to_bytes().last(), Some(&0));
        bases.extend([
        bases.extend([n.minus(&one), n.plus(&one), n]);
        Big::from_limbs(vec![u64::MAX; limbs]),
        extension == oracle,
        for &y in &some {
        for (m, make) in [8 * n + 5, 10 * n - 5]
        for base in [0, 1].map(Number::small) {
        for bit in (left - run..left).filter(|_| ones) {
        for d_limbs in few_sizes(4100) {
        for exponent in (0..40).chain([63, 64, 65, 100, 255, 256, 257]) {
        for exponent in 0..130 {
        for exponent in exponents.into_iter().filter(fits) {
        for k in (0..200).chain([2_559, 2_560, 2_561, 5_000]) {
        for m in sizes(1100, 16)
        for make in MAKES {
        for n in 1..=m {
        for n in few_sizes(1100) {
        for n in few_sizes(m) {
        for n in sizes(m, 4) {
        for name in HELD {
        for x in [
        for x in [
        for x in [noise(m, &mut random), runs(m, &mut random)] {
        format!("all_ones({limbs})"),
        hold_power(&noise(limbs, &mut random), 2);
        hold_power(&noise(limbs, &mut random), 2);
        hold_power(&Number::small(base), exponent);
        hold_power(&runs(limbs, &mut random), 2);
        if limbs <= FINE {
        if m <= 300 {
        let (quotient, remainder) = x.is.div_rem(&y.is);
        let answer = nat().reduce(log2.expect("bound"), &[&x.is.to_bytes()]);
        let fits = |exponent: &u64| base.is.bits() * exponent <= 64 * 1200;
        let k = Big::from_bytes(&k).to_u128().expect("small") as usize;
        let n = u128::from(random.next()) << 64 | u128::from(random.next());
        let order = x.is.compare(&y.is);
        let payload = x.is.to_bytes();
        let Produced::Lit(k) = answer else {
        let quotient = x.is.div_rem(&two_to_the(k).is).0;
        let run = (1 + random.below(longest)).min(left);
        let ten_to_the = Number::new(format!("10 ^ {zeros}"), Big::from_u128(10).pow(zeros));
        let top = two_to_the(64 * limbs);
        let top = two_to_the(64 * limbs);
        let x = noise(limbs, &mut random).is;
        let x = noise(limbs, &mut random);
        let x = runs(m, &mut random).is;
        let z = (self.0 ^ (self.0 >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        let z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        Number { made, is }
        Number::new(
        Number::new(format!("({} * {})", self.made, n.made), self.is.mul(&n.is))
        Number::new(format!("({} + {})", self.made, n.made), self.is.add(&n.is))
        Number::new(n.to_string(), Big::from_u128(n.into()))
        Produced::Con(k) => format!("constructor #{k}"),
        Produced::Lit(bytes) => format!("a number of {} bytes", bytes.len()),
        Produced::Lit(bytes) if bytes.len() <= 40 => Big::from_bytes(bytes).to_decimal(),
        same("◌+◌", &all_ones(m), &one, literal(&two_to_the(64 * m).is));
        same("◌-◌", &two_to_the(64 * m), &all_ones(m), literal(&one.is));
        same("◌-◌", &two_to_the(64 * m), &one, literal(&all_ones(m).is));
        self.0 = self.0.wrapping_add(0x9e37_79b9_7f4a_7c15);
        self.next() % bound
        show(&extension),
        show(&oracle)
        some.extend([(1 << bits) - 1, 1 << bits, (1 << bits) + 1]);
        some.push(n >> random.below(128));
        top,
        top.plus(&noise(1, random)),
        top.plus(&one),
        two_to_the(64 * limbs - 1),
        two_to_the(64 * limbs - 1).minus(&one),
        written(
        written(&ten_to_the, &format!("1{}", "0".repeat(zeros as usize)));
        x.made,
        y.made,
        z ^ (z >> 31)
        {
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
        }
        }
        }
        }
        }
        }
        }
        };
    "◌+◌", "◌*◌", "◌-◌", "◌/◌", "◌%◌", "compare", "min", "max", "bit_and", "bit_or", "bit_xor",
    )
    );
    );
    // (any modulus would do; these are the largest primes below 2⁶⁴, 2⁶³ and 2³²)
    // a carry and a borrow through every limb, at every size
    // an exponent past 32 bits, and one past 64: the extension answers for the bases 0 and 1 alone
    // powers of ten and the numbers before them, whose digits are known without any division
    // results of about 12,000 limbs
    // two limbs that are one limb without their zero bits at the bottom, and three that are two
    /// A number below `bound`. `bound` must not be 0. (Not quite evenly spread, which does not matter here.)
    /// Truncated subtraction: zero where `n` is the greater.
    ]
    ] {
    ];
    ];
    ];
    all.extend((0..200).map(two_to_the));
    all[bits / 64] = 1 << (bits % 64);
    all[limbs - 1] = (all[limbs - 1] | 1 << 63) >> random.below(64);
    assert!(
    assert!(
    assert_eq!(held, bound);
    bases.push(two_to_the(100).minus(&one).times(&two_to_the(40)));
    bases.push(two_to_the(30).minus(&one).times(&two_to_the(40)));
    bound.sort();
    every_pair_of_sizes(MOST / 2, runs, &mut Random(5));
    every_pair_of_sizes(MOST, noise, &mut Random(4));
    fn below(&mut self, bound: u64) -> u64 {
    fn minus(&self, n: &Number) -> Number {
    fn new(made: String, is: Big) -> Number {
    fn next(&mut self) -> u64 {
    fn plus(&self, n: &Number) -> Number {
    fn small(n: u64) -> Number {
    fn times(&self, n: &Number) -> Number {
    for &x in &some {
    for (base, exponent) in [
    for (x, y) in [(x, y), (y, x)] {
    for _ in 0..60 {
    for base in &bases {
    for bits in [31, 32, 33, 63, 64, 65, 96] {
    for exponent in [two_to_the(40), noise(5, &mut random)] {
    for limbs in [1, 2, 3, 4, 5, 8, 13, 21, 34, 55, 89, 144] {
    for limbs in [1, 2, 3, 5, 40] {
    for limbs in [1, 2, 3, 7] {
    for limbs in sizes(2200, 4) {
    for limbs in sizes(FINE, 16) {
    for limbs in sizes(MOST, 4) {
    for limbs in sizes(MOST, 4) {
    for m in 1..=40 {
    for m in few_sizes(1100) {
    for m in few_sizes(1100) {
    for m in sizes(MOST, 4) {
    for m in sizes(most, 4) {
    for n in 1..=140 {
    for n in [32, 63, 64].map(two_to_the) {
    for n in [700, 1400, 2200, 3900] {
    for n in sizes(FINE, 16) {
    for q_limbs in few_sizes(4100) {
    for x in &all {
    for x in all.iter().filter(|x| !x.is.is_zero()) {
    for zeros in [19, 20, 38, 39, 77, 100, 1000, 2500, 10_000, 40_000] {
    held.sort();
    hold_power(&noise(3, &mut random), 4000);
    hold_power(&Number::small(u64::MAX), 12_500);
    hold_power(&runs(100, &mut random), 120);
    is: Big,
    let (mut left, mut ones) = (bits, true);
    let (one, top) = (Number::small(1), two_to_the(64 * limbs));
    let (one, two) = (Number::small(1), Number::small(2));
    let (sum, product) = (x.is.add(&y.is), x.is.mul(&y.is));
    let big = Big::from_u128;
    let bits = 64 * limbs as u64 - random.below(64);
    let charge = nat().cost(op, &[x, y]);
    let exponents = [
    let extension = answer(name, &x.is.to_bytes(), &y.is.to_bytes());
    let full = |name: &&str| format!("Prim.Native.Nat.{name}");
    let listed = |op: &&str| op.strip_prefix("Prim.Native.Nat.") == Some(name);
    let log2 = nat().ops().iter().position(|op| op.ends_with(".log2"));
    let longest = [8, 64, 1024, bits][random.below(4) as usize];
    let made = format!("noise({limbs}, &mut Random({:#x}))", random.0);
    let made = format!("runs({limbs}, &mut Random({:#x}))", random.0);
    let mut all = vec![0; bits / 64 + 1];
    let mut all = vec![0u64; limbs];
    let mut all = vec![Number::small(0), Number::small(1), Number::small(255)];
    let mut all: Vec<u64> = (0..limbs).map(|_| random.next()).collect();
    let mut bases: Vec<Number> = small.into_iter().map(Number::small).collect();
    let mut bound = nat().ops().to_vec();
    let mut held: Vec<String> = HELD.iter().chain(&others).map(full).collect();
    let mut random = Random(1);
    let mut random = Random(10);
    let mut random = Random(11);
    let mut random = Random(11);
    let mut random = Random(12);
    let mut random = Random(13);
    let mut random = Random(14);
    let mut random = Random(2);
    let mut random = Random(3);
    let mut random = Random(6);
    let mut random = Random(7);
    let mut random = Random(8);
    let mut random = Random(9);
    let mut some: Vec<u128> = vec![0, 1, 2, 3, 10, u128::MAX, u128::MAX - 1, 1 << 127];
    let nat = antt_native::ALL.iter().find(|x| x.name() == "nat");
    let next = |s: &usize| Some((2 * s - 1).max(2));
    let next = |s: &usize| Some(s + (s / parts).max(1));
    let one = Number::small(1);
    let one = Number::small(1);
    let one = Number::small(1);
    let op = nat().ops().iter().position(listed);
    let op = op.unwrap_or_else(|| panic!("`nat` binds no operation `{name}`"));
    let oracle = literal(&base.is.pow(exponent));
    let others = ["◌^◌", "shift_left", "shift_right", "log2"];
    let primes = [
    let show = |answer: &Produced| match answer {
    let small = [
    let written = |x: &Number, text: &str| {
    made: String,
    nat().reduce(op, &[x, y])
    nat.and_then(|x| x.scalar())
    Number::new(
    Number::new(format!("two_to_the({bits})"), Big::from_limbs(all))
    Number::new(made, Big::from_limbs(all))
    Number::new(made, Big::from_limbs(all))
    Produced::Lit(n.to_bytes())
    same("◌^◌", base, &Number::small(exponent), oracle);
    std::iter::successors(Some(1), next)
    std::iter::successors(Some(1), next)
    vec![
    while left > 0 {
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
    };
    };
#[derive(Clone)]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! `nat` runs on num-bigint. The sizes and shapes are chosen for GMP's thresholds, and pass num-bigint's too (32 and 256 limbs for a product, 64 for a numeral).
//! `src/nat.rs` compare the library with itself, or with the answers that are written out there.
//! Every number here comes from a fixed seed, so every run tests the same numbers.
//! Holds the `nat` extension's answers on LARGE numbers to [`big::Big`], schoolbook arithmetic that does not use
//! the library behind `nat`. The checked definitions in `modules/Nat.antt` count in unary, so they cannot reach such numbers. The tests in
/// 2 to the power `bits`.
/// 4,000 limbs in the build that `gmp-mpfr-sys` 1.7 makes of GMP 6.3.0, and at up to 11,520 in that GMP's tables for x86-64.
/// A library may square by other code than it multiplies, and the extension reaches that through the power alone.
/// A number of exactly so many limbs (a limb is 64 bits), all random. The top limb has a random number of
/// A number of exactly so many limbs whose bits are runs of ones and runs of zeros by turns, short in one number
/// A number, and how it was made: that is what a failure prints, since the digits would fill pages.
/// A product is tested by its remainders: modulo `p` it is the product of its factors' remainders, and [`Big::modulo`]
/// A remainder next to 0 or next to the divisor is where a division has to correct an approximate quotient. No random
/// and long in another. Such numbers meet the long carries and the wrongly guessed quotient digits that random limbs seldom do.
/// and of two.
/// bits, so the payloads' lengths in bytes vary too.
/// build and from processor to processor. For a product, a square, a quotient or a decimal numeral the last change comes at
/// dividend comes near that.
/// For factors of unlike sizes GMP chooses among more methods, by the shorter factor's size and by how many times longer the
/// for the schoolbook method, which cuts a long factor into pieces of 500: the last piece is then no longer than the other factor.
/// From 1 up to `most`, each size more than the one before it by one part in `parts` (and by at least 1).
/// From 1 up to `most`, each size one less than twice the one before it: 1, 2, 3, 5, 9, 17, 33 and so on.
/// GMP cuts a factor that is eight times as long as the other into pieces of three times the shorter one's length. It multiplies
/// GMP sets a base's zero limbs and zero bits at the bottom aside first, and then has ways of its own for a base of one limb
/// GMP uses its higher Toom-Cook methods only where the longer factor is less than a third longer than the shorter.
/// If the extension comes to bind another operation, this test fails until the tests here hold it to the oracle too.
/// its name, and calls `cost` and then `reduce` on the arguments' payloads.
/// Numbers of about so many limbs in which a carry or a borrow runs the whole length, or nearly all limbs are zero.
/// Of the two lengths here, the first leaves a last piece that is longer than the shorter factor, the second a shorter one.
/// other is. Below the FFT, every threshold for that is at most 130 limbs in the build that `gmp-mpfr-sys` makes. The 1003 limbs are
/// Panics unless the extension's answer for `name` at `x` and `y` is the oracle's.
/// Past 64 bits `print` and `parse` are the library's too, and it changes its algorithm with the size there as well.
/// shares no code with [`Big::mul`].
/// So many limbs of ones: 2 to the power `64 * limbs`, less one.
/// SplitMix64 (Steele, Lea and Flood, "Fast splittable pseudorandom number generators", 2014).
/// Tests every operation but the power, at `x` and `y` and at `y` and `x`.
/// The dividend is made as `q * d + r` with `r < d`, so the answers have to be `q` and `r`, and the oracle need not divide.
/// The extension as the kernel holds it.
/// The extension's answer for the operation that `modules/Nat.antt` declares as `name`. The kernel too finds an operation by
/// The largest size in limbs. GMP changes its algorithm with its operands' sizes, at thresholds that differ from build to
/// The operations that [`hold`] tests. `◌^◌` is [`hold_power`]'s, and the rest have a test of their own.
/// them by the FFT if that length passes the FFT's threshold, as three times 3900 limbs does in every table ([`MOST`]).
/// Up to this size some tests climb by a sixteenth at a time, since two thresholds can be close.
];
const FINE: usize = 4_000;
const HELD: [&str; 11] = [
const MAKES: [Make; 2] = [noise, runs];
const MOST: usize = 13_000;
fn a_constructor_put_on_and_taken_off() {
fn all_ones(limbs: usize) -> Number {
fn answer(name: &str, x: &[u8], y: &[u8]) -> Produced {
fn carries_borrows_zero_limbs_and_numbers_that_are_nearly_equal() {
fn dividends_made_from_a_quotient_and_a_remainder() {
fn every_operation_that_the_extension_binds_is_held_to_the_oracle() {
fn every_pair_of_sizes(most: usize, make: Make, random: &mut Random) {
fn every_pair_of_sizes_up_to_forty_limbs() {
fn few_sizes(most: usize) -> Vec<usize> {
fn hold(x: &Number, y: &Number) {
fn hold_power(base: &Number, exponent: u64) {
fn like_sizes_on_the_finer_ladder() {
fn literal(n: &Big) -> Produced {
fn nat() -> &'static dyn ScalarLiterals {
fn noise(limbs: usize, random: &mut Random) -> Number {
fn numerals_are_written_and_read_in_decimal() {
fn on_large_numbers_the_oracle_obeys_the_laws_of_arithmetic() {
fn on_small_numbers_the_oracle_is_the_machines_arithmetic() {
fn powers_of_short_long_and_even_bases() {
fn products_of_a_long_number_and_one_under_an_eighth_as_long() {
fn products_with_a_shorter_factor_of_every_size_up_to_140_limbs() {
fn runs(limbs: usize, random: &mut Random) -> Number {
fn same(name: &str, x: &Number, y: &Number, oracle: Produced) {
fn shifts_and_the_highest_digit() {
fn sizes(most: usize, parts: usize) -> Vec<usize> {
fn sizes_across_the_thresholds_with_random_limbs() {
fn sizes_across_the_thresholds_with_runs_of_ones_and_zeros() {
fn special(limbs: usize, random: &mut Random) -> Vec<Number> {
fn squares_and_cubes_across_the_thresholds() {
fn two_to_the(bits: usize) -> Number {
impl Number {
impl Random {
mod big;
struct Number {
struct Random(u64);
type Make = fn(usize, &mut Random) -> Number;
use antt_terms::native::{Peeled, Produced, ScalarLiterals};
use big::Big;
use std::cmp::Ordering;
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
