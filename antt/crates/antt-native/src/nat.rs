










































                            0
                            1
                            2
                            let (q, r) = (x / y, x % y);
                            Produced::Lit(encode(if op == DIV { &q } else { &r }))
                            Produced::Lit(if op == DIV { vec![] } else { a.clone() })
                        (one() << bits) * 12_345u16 + 77u8,
                        (one() << bits) - 1u8,
                        _ => unreachable!(),
                        ADD => Produced::Lit(encode(&(x + y))),
                        AND => Produced::Lit(encode(&(x & y))),
                        assert_eq!(Nat.reduce(DIV, &args), Produced::Lit(encode(&(&x / &y))));
                        assert_eq!(Nat.reduce(MOD, &args), Produced::Lit(encode(&(&x % &y))));
                        assert_eq!(Nat.reduce(MUL, &[args[1], args[0]]), product);
                        assert_eq!(Nat.reduce(MUL, &args), product);
                        COMPARE => Produced::Con(if x < y {
                        con: ZERO,
                        DIV | MOD => {
                        DIV | MOD if b.is_empty() => {
                        false => square(all),
                        fields: vec![]
                        let args = [&encode(&x)[..], &encode(&y)[..]];
                        let product = Produced::Lit(encode(&(&x * &y)));
                        MAX => Produced::Lit(encode(x.max(y))),
                        MIN => Produced::Lit(encode(x.min(y))),
                        MONUS => Produced::Lit(if x > y { encode(&(x - y)) } else { vec![] }),
                        MUL => Produced::Lit(encode(&(x * y))),
                        one() << bits,
                        OR => Produced::Lit(encode(&(x | y))),
                        Produced::Con(i) => assert!(*i < 3),
                        Produced::Lit(v) => assert!(nat.is_canonical(v), "op {op} on {x} {y}"),
                        return Produced::Lit(encode_u64(p));
                        return Produced::Lit(encode_u64(p));
                        return Produced::Lit(encode_u64(s));
                        true => square(bits.of_the_odd_part) + bits.shifted_in / 64,
                        XOR => Produced::Lit(encode(&(x ^ y))),
                        || (n + 1u32).count_ones() == 1
                        || (n - 1u32).count_ones() == 1)
                        || n.count_ones() == 1
                        }
                        }
                        } else if x == y {
                        } else {
                        }),
                    "nat: a power of more than 2^30 bits, which `cost` puts past every step limit"
                    && (n.bits() % 7 == 1
                    + match all <= MOST_BITS_BY_A_SHIFT {
                    ] {
                    assert!(nat.cost(op, &args) >= 1);
                    assert_eq!(got, want, "op {op} on {x} {y}");
                    con: SUC,
                    false => u64::MAX,
                    fields: vec![b.clone()]
                    for x in [
                    if let Some(p) = u32::try_from(y).ok().and_then(|y| x.checked_pow(y)) {
                    if let Some(p) = x.checked_mul(y) {
                    if let Some(s) = x.checked_add(y) {
                    let got = nat.reduce(op, &args);
                    let want = match op {
                    match &got {
                    n_checked += 1;
                    p,
                    Peeled {
                    power_bits(a, b).is_some(),
                    true => (a.len() as u64 / 8 + 1) + (b.len() as u64 / 8 + 1) + words * words / 3,
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    };
                "nat: a shift to more than 2^30 bits, which `cost` puts past every step limit",
                "nat: construct outside the shape [zero, suc n]: constructor #{con} with {} field(s)",
                "nat: operation #{op} takes two arguments, got {}",
                && args.iter().any(|it| power_of_two(it).is_some()) =>
                (m * n).min(m + n)
                (p.con as usize) < SHAPE.len() && p.fields.len() == SHAPE[p.con as usize].len()
                );
                );
                // (a panic unwinds and is caught at the task's edge)
                // (the factors of two come back as a shift, as `cost` charges them)
                // (the others have tests of their own, here and in `tests/nat_second_oracle`)
                // by zero: quotient 0, remainder the dividend (the module's first clauses)
                _ => encode(&(decode(n) + 1u32)),
                _ => {}
                ADD => {
                all => all.map_or(u64::MAX, square),
                AND => return Produced::Lit(encode_u64(x & y)),
                args.len()
                assert!(
                assert!(nat.cost(POW, &[&a, &b]) <= before, "{x} ^ {y}");
                assert!(nat.cost(POW, &args) >= 1);
                assert!(nat.is_canonical(&p.fields[0]));
                assert_eq!(
                assert_eq!(decode(&bytes), n, "{len} bytes");
                assert_eq!(decode(&p.fields[0]), &n - 1u32, "peel {n}");
                assert_eq!(encode(&n), by_bytes(&n), "{len} bytes");
                assert_eq!(encode_u64(k), b, "{n}");
                assert_eq!(nat.reduce(POW, &args), want, "{x} ^ {y}");
                assert_eq!(p.con, SUC);
                assert_eq!(prev, n, "two naturals, one payload");
                assert_eq!(small(&b), None);
                assert_eq!(small(&b), Some(k));
                COMPARE => return ord(x.cmp(&y)),
                con: ZERO,
                DIV => return Produced::Lit(encode_u64(x.checked_div(y).unwrap_or(0))),
                fields.len()
                fields: Vec::new(),
                for bits in [0, 7, 64, 65, 199, 4_096, 5_000] {
                for op in (0..SHIFT_LEFT).filter(|op| *op != POW) {
                let (a, b) = (encode(&x), encode_u64(u64::from(y)));
                let (a, b) = (encode(&x), encode_u64(y));
                let (a, b) = (encode(x), encode(y));
                let all = bits.of_the_odd_part + bits.shifted_in;
                let args: [&[u8]; 2] = [&a, &b];
                let args: [&[u8]; 2] = [&a, &b];
                let before = match whole <= MAX_POWER_BITS {
                let bytes: Vec<u8> = (0..len).map(|k| fill(k, len)).collect();
                let n = BigUint::from_bytes_le(&bytes);
                let twos = x.trailing_zeros().expect("the base is not 0");
                let want = Produced::Lit(encode(&x.pow(y)));
                let whole = x.bits() * y;
                let words = whole / 64 + 1;
                let y = u32::try_from(y).expect("within the bound, so below 2^30");
                m + n
                MAX => return Produced::Lit(encode_u64(x.max(y))),
                MIN => return Produced::Lit(encode_u64(x.min(y))),
                MOD => return Produced::Lit(encode_u64(x.checked_rem(y).unwrap_or(x))),
                MONUS => return Produced::Lit(encode_u64(x.saturating_sub(y))),
                MUL => {
                nat.peel(&s),
                Nat.reduce(SHIFT_RIGHT, &[&huge, far]),
                OR => return Produced::Lit(encode_u64(x | y)),
                Peeled {
                POW => {
                Produced::Lit(encode(&((x >> twos).pow(y) << (twos * u64::from(y)))))
                Produced::Lit(vec![])
                return Produced::Lit(encode_u64(bits(a).saturating_sub(1)));
                Some(all) if all <= MOST_BITS_BY_A_SHIFT => n + all / 64,
                Some(k) if k < u64::MAX => encode_u64(k + 1),
                XOR => return Produced::Lit(encode_u64(x ^ y)),
                || n.bits() > 6
                }
                }
                }
                }
                }
                }
                };
             a lower -Ctarget-cpu.",
             No file that uses `nat` was checked. Run the program on the kind that it was built for, or build it with \
             several machine words). Most likely this program was built for another kind of processor than this one. \
            "", "-1", "+1", "1.0", "1e3", "0x10", "１２", "12 ", " 12", "1_000", "one",
            "nat: peel of a non-canonical payload"
            "the native extension `nat` gave a wrong answer to a calculation whose answer is known (`{}` on numbers of \
            (1u64 << 32) + 1,
            (1u64 << 32) - 1,
            (1u64 << 32),
            (SUC, [n]) => match small(n) {
            (ZERO, []) => Vec::new(),
            ),
            );
            );
            );
            );
            );
            *n < 70u32.into()
            ..KNOWN_ANSWERS[2]
            // and the other way: suc n peels back to n
            // the machine path agrees with the library's where both apply
            0,
            0x0000_0000_0000_0000,
            0x0000_0000_000a_4040,
            0x0000_0000_000f_4240,
            0x0021_0467_88aa_c00d,
            0x0123_4567_89ab_cdef,
            0xdebf_ffff_fffe_fc1d,
            1u64 << 63,
            3,
            7u32, 8, 15, 16, 31, 32, 63, 64, 65, 127, 128, 129, 255, 256, 1000, 4096,
            _ => m + n,
            _ => panic!(
            _ => panic!("nat: no operation #{op}"),
            answer: &REMAINDER,
            assert!(
            assert!(Nat.cost(SHIFT_LEFT, &[&[1], far]) > 5_000_000_000);
            assert!(Nat.cost(SHIFT_LEFT, &[&[], far]) < 10);
            assert!(Nat.cost(SHIFT_RIGHT, &[&huge, far]) < 10);
            assert!(nat.is_canonical(&b), "{n}");
            assert!(nat.is_canonical(&s));
            assert_eq!(
            assert_eq!(
            assert_eq!(decode(&b), n);
            assert_eq!(decode(&s), &n + 1u32);
            assert_eq!(encode(&n), by_bytes(&n), "{n}");
            assert_eq!(nat.construct(p.con, &fields), b, "construct ∘ peel at {n}");
            assert_eq!(Nat.cost(op, &[&x, &beside]), 7_938);
            assert_eq!(Nat.cost(op, &[&x, &y]), 189);
            assert_eq!(nat.parse(&s), Some(b.clone()), "{s}");
            assert_eq!(nat.parse(bad), None, "{bad:?}");
            assert_eq!(Nat.reduce(SHIFT_LEFT, &[&[], far]), Produced::Lit(vec![]));
            assert_eq!(s, n.to_string());
            c.push(BigUint::from(e));
            carry = here >> 64;
            con: SUC,
            DIV => Produced::Lit(encode(&(x / y))),
            DIV if b.is_empty() => Produced::Lit(Vec::new()),
            DIV | MOD if power_of_two(args[1]).is_some() => (m * n).min(m + n),
            Err(_) => BigUint::parse_bytes(text.as_bytes(), 10).map(|n| encode(&n)),
            fields: vec![pred],
            for fill in fills {
            for y in &c {
            for y in [0u32, 1, 2, 3, 5, 8, 13, 31, 32, 33, 63, 64, 65] {
            for y in [0u64, 1, 2, 3, 31, 64, 65, 1_000, 100_000, 1 << 18] {
            for y in [one() << k, (one() << k) + 1u8, (one() << k) * 3u8] {
            here as u64
            if b.is_empty() {
            if let (LOG2, [a]) = (op, args) {
            if let Ok(k) = u64::try_from(&n) {
            if let Some(prev) = seen.insert(b.clone(), n.clone()) {
            let all = bits_of_a_shift(a, b).expect(
            let b = encode(&n);
            let b = encode(&n);
            let b = encode(&n);
            let fields: Vec<&[u8]> = p.fields.iter().map(|f| &**f).collect();
            let here = f(x.into(), y.into(), carry);
            let mut low = a[..b.len()].to_vec();
            let p = nat.peel(&b);
            let p = two_to_the(k);
            let s = nat.construct(SUC, &[&b]);
            let s = nat.print(&b);
            low
            low[b.len() - 1] &= b[b.len() - 1] - 1;
            match op {
            MOD => Produced::Lit(encode(&(x % y))),
            MOD if b.is_empty() => Produced::Lit(a.to_vec()),
            MUL => Produced::Lit(encode(&(x * y))),
            MUL if 64 * (m + n) <= MOST_BITS_BY_A_SHIFT
            MUL | DIV | MOD => m * n,
            name: MODULE_NAME,
            nat.cost(POW, &[&[12], &encode_u64(6_400)]),
            nat.cost(POW, &[&[3], &encode_u64(6_400)]) + 200
            Nat.reduce(*op, &[&a, &b]) == Produced::Lit(answer),
            None => decode(bytes).to_string(),
            None => encode(&(decode(bytes) - 1u32)),
            Ok(n) => Some(encode_u64(n)),
            OPS[*op]
            panic!(
            POW => power_bits(args[0], args[1]).map_or(u64::MAX, |bits| {
            POW => {
            POW if a.is_empty() => Produced::Lit(Vec::new()),
            POW if b.is_empty() || *a == [1] => Produced::Lit(encode_u64(1)),
            POW if matches!(args[0], [] | [1]) => m + n,
            return 1;
            return answer;
            return None;
            return Peeled {
            self.is_canonical(bytes),
            SHIFT_LEFT if !args[0].is_empty() => match bits_of_a_shift(args[0], args[1]) {
            shifted_left(a, all - bits(a))
            Some(n) => encode_u64(n - 1),
            Some(n) => n.to_string(),
            source: MODULE,
            u64::MAX - 1,
            u64::MAX,
            v.push(&p + 1u32);
            v.push(&p - 1u32);
            v.push(p.clone());
            v.push(x.clone());
            x %= two_to_the(190);
            x = &x * 6_364_136_223_846_793_005u64 + 1_442_695_040_888_963_407u64;
            {
            |_, _| 0,
            |_, _| 0xff,
            |k, _| (k * 37 + 1) as u8,
            |k, _| if k / 8 % 2 == 0 { 0x80 } else { 0 },
            |k, _| u8::from(k == 0),
            |k, len| u8::from(k + 1 == len),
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
            } else {
            }),
            },
            },
            };
        "arbitrary-precision naturals (num-bigint): `from Prim.Native.Nat use ℕ` brings its ℕ, whose closed terms are numerals, with + * - / % ^ min max compare bit_and bit_or bit_xor shift_left shift_right log2 computed natively on numerals and stuck on anything else, where their clauses are lemmas (trusted: the native answers agree with the checked bodies)"
        "nat"
        &CHILDREN
        &OPS
        &SHAPE
        );
        );
        );
        .checked_add(shifted_in)?
        .checked_add(u64::from(of_the_odd_part == 0))?;
        .then(|| 8 * below.len() as u64 + u64::from(last.trailing_zeros()))
        // (`a`, the complement of `b`, and one)
        // (the library writes zero as one byte)
        // 0 ^ 0 is 1: the body's first clause
        // 8 KiB) is cheap and 3 ^ 500000 (at most 122 KiB) too dear
        // a large base is charged for, even to the power 0
        // a power of two is a shift: a step for each word
        // a simple LCG walk for variety, reproducible
        // at the very bound on a result's size a power still has a price
        // No power is dearer than by the rule that stood before: a third of the square of the base's bits times the exponent, in words.
        // past the bound on the result's size, whether or not the exponent is a machine word
        // the factors of two in a base are a shift too: 12 is 3 * 2 ^ 2
        // the largest admitted costs no more than u64 holds
        // the word boundary exactly: 2⁶⁴ − 1 + 1 leaves the machine path
        // thin it to keep pairs ~ manageable: all < 70, boundaries, some LCG
        // up to a result of 1 MiB. Past that the whole power is charged by the square of its size: more than the default limit leaves
        // within it, by the size of the odd part's power: against the default limit of fifty million steps, 3 ^ 32768 (at most
        1 => 0,
        8 * bytes.len() as u64 - u64::from(top.leading_zeros())
        ] {
        ] {
        ],
        ],
        ];
        ];
        _ => return None,
        ADD => carrying(0, |x, y, carry| x + y + carry),
        all
        all.iter_mut().zip(short).for_each(|(x, y)| *x = f(*x, *y));
        AND => a.iter().zip(b).map(|(x, y)| x & y).collect(),
        answer: &[
        answer: &[
        answer: &[0xdead_beef_cafe_f00d, 1],
        answer: &DIVIDEND,
        answer: &POWER,
        answer: &QUOTIENT,
        answer: &REMAINDER,
        args: [&BASE, &[7]],
        args: [&DIVIDEND, &[]],
        args: [&DIVIDEND, &DIVISOR],
        args: [&DIVIDEND, &DIVISOR],
        args: [&DIVIDEND, &DIVISOR],
        args: [&DIVISOR, &[0, 0x0123_4567_89ab_cdee, 0x0000_0000_000f_4240]],
        args: [&DIVISOR, &BASE],
        assert!(
        assert!(
        assert!(!nat.is_canonical(&[0]) && !nat.is_canonical(&[5, 0]) && nat.is_canonical(&[]));
        assert!(encode(&BigUint::ZERO).is_empty());
        assert!(Nat.cost(MUL, &[&wide, &wide]) > 4_000_000_000);
        assert!(nat.cost(POW, &[&[10], &encode_u64(1 << 28)]) < u64::MAX);
        assert!(nat.cost(POW, &[&[12], &encode_u64((1 << 21) + 1)]) > 5_000_000_000);
        assert!(nat.cost(POW, &[&[12], &encode_u64(1 << 21)]) < 2_000_000_000);
        assert!(nat.cost(POW, &[&[1], &huge]) < 16);
        assert!(nat.cost(POW, &[&[2], &encode_u64((1 << 23) + 1)]) > 5_000_000_000);
        assert!(nat.cost(POW, &[&[2], &encode_u64((1 << 30) - 1)]) < u64::MAX);
        assert!(nat.cost(POW, &[&[3], &encode_u64(1 << 15)]) < 2_000_000);
        assert!(nat.cost(POW, &[&[3], &encode_u64(1 << 28)]) < 1 << 47);
        assert!(nat.cost(POW, &[&[3], &encode_u64(1 << 29)]) < u64::MAX);
        assert!(nat.cost(POW, &[&[3], &encode_u64(500_000)]) > 50_000_000);
        assert!(nat.cost(POW, &[&huge, &[]]) >= huge.len() as u64 / 8);
        assert!(Nat.cost(SHIFT_LEFT, &[&[1], &k((1 << 23) - 1)]) < 1 << 18);
        assert!(Nat.cost(SHIFT_LEFT, &[&[1], &k(1 << 23)]) > 5_000_000_000);
        assert_eq!(
        assert_eq!(decode(&over), two_to_the(64));
        assert_eq!(nat.construct(ZERO, &[]), Vec::<u8>::new());
        assert_eq!(Nat.cost(MUL, &[&beside, &beside]), 3_969);
        assert_eq!(Nat.cost(MUL, &[&beside, &x]), 189);
        assert_eq!(Nat.cost(MUL, &[&x, &beside]), 189);
        assert_eq!(nat.cost(POW, &[&[0, 1], &encode_u64(2_400)]), 2 + 300);
        assert_eq!(nat.cost(POW, &[&[2], &encode_u64(1 << 23)]), 2 + (1 << 17));
        assert_eq!(nat.cost(POW, &[&[2], &encode_u64(1 << 30)]), u64::MAX);
        assert_eq!(nat.cost(POW, &[&[2], &encode_u64(1 << 31)]), u64::MAX);
        assert_eq!(nat.cost(POW, &[&[2], &encode_u64(19_200)]), 2 + 300);
        assert_eq!(nat.cost(POW, &[&[2], &huge]), u64::MAX);
        assert_eq!(nat.cost(POW, &[&huge, &encode_u64(1 << 23)]), u64::MAX);
        assert_eq!(Nat.cost(SHIFT_LEFT, &[&[1], &k(1 << 30)]), u64::MAX);
        assert_eq!(Nat.cost(SHIFT_LEFT, &[&[1], &k(6_399)]), 101);
        assert_eq!(nat.parse("0"), Some(vec![]));
        assert_eq!(nat.parse("007"), Some(vec![7]));
        assert_eq!(nat.peel(&over).fields[0], max);
        assert_eq!(nat.print(&nat.parse(&big).unwrap()), big);
        assert_eq!(nat.reduce(POW, &[&[1], &huge]), Produced::Lit(vec![1]));
        assert_eq!(nat.reduce(POW, &[&[], &[]]), Produced::Lit(vec![1]));
        assert_eq!(nat.reduce(POW, &[&[], &huge]), Produced::Lit(vec![]));
        assert_eq!(Nat.witness(), Vec::<u8>::new());
        assert_known_answers(&[planted]);
        assert_known_answers(&KNOWN_ANSWERS);
        BigUint::from(1u32) << k
        bytes.extend_from_slice(&word.to_le_bytes());
        bytes.last() != Some(&0)
        bytes.pop();
        c.push(two_to_the(64) + 1u32);
        c.push(two_to_the(64));
        c.retain(|n| {
        COMPARE => return Some(ord(order())),
        DIV => shifted_right(a, power_of_two(b)?),
        eprintln!("{n_checked} reduce calls checked");
        eprintln!("{} values, {} pairs", c.len(), c.len() * c.len());
        expected = "gave a wrong answer to a calculation whose answer is known (`Prim.Native.Nat.◌/◌` on numbers"
        for _ in 0..200 {
        for bad in [
        for e in extra {
        for far in [&k(100_000_000), &k(1 << 35), &k(u64::MAX), &huge] {
        for k in (0..200).chain([1_000, 4_096]) {
        for k in [
        for len in (0..=41).chain(4_999..=5_009) {
        for n in corpus() {
        for n in corpus() {
        for n in corpus() {
        for n in corpus() {
        for op in [DIV, MOD] {
        for x in &c {
        for x in corpus().into_iter().filter(|n| n.bits() <= 130) {
        for x in corpus().into_iter().filter(|n| n.bits() > 1) {
        if bytes.is_empty() {
        if let (Some(x), Some(y)) = (small(a), small(b)) {
        if let Some(answer) = in_one_pass(op, a, b) {
        if op == LOG2 {
        if text.is_empty() || !text.bytes().all(|b| b.is_ascii_digit()) {
        le[..bytes.len()].copy_from_slice(bytes);
        let (huge, k) = (encode(&two_to_the(200)), |k: u64| encode_u64(k));
        let (m, n) = (args[0].len() as u64 / 8 + 1, args[1].len() as u64 / 8 + 1);
        let (x, y) = (decode(a), decode(b));
        let (x, y) = (encode(&(one() << 8_000)), encode(&(one() << 4_000)));
        let [a, b, answer] = [args[0], args[1], answer].map(|words| payload(words.iter().copied()));
        let [a, b] = args else {
        let beside = encode(&((one() << 4_000) + 1u8));
        let big = "1".repeat(200);
        let both = words(a).zip(words(b)).take(long.len() / 8 + 1);
        let by_bytes = |n: &BigUint| n.to_bytes_le()[..n.bits().div_ceil(8) as usize].to_vec();
        let extra = [
        let fills: [fn(usize, usize) -> u8; 6] = [
        let huge = encode(&two_to_the(200));
        let max = encode_u64(u64::MAX);
        let mut all = long.to_vec();
        let mut c: Vec<BigUint> = corpus();
        let mut le = [0u8; 8];
        let mut n_checked = 0u64;
        let mut seen = std::collections::HashMap::new();
        let mut v: Vec<BigUint> = (0u32..300).map(BigUint::from).collect();
        let mut x = BigUint::from(0x9e37_79b9_7f4a_7c15u64);
        let nat = Nat;
        let nat = Nat;
        let nat = Nat;
        let nat = Nat;
        let nat = Nat;
        let one = || BigUint::from(1u8);
        let over = nat.construct(SUC, &[&max]);
        let planted = Calculation {
        let pred = match small(bytes) {
        let square = |bits: u64| (bits / 64 + 1) * (bits / 64 + 1) / 3;
        let wide = encode(&(one() << (1 << 22)));
        match (con, fields) {
        match op {
        match op {
        match small(bytes) {
        match text.parse::<u64>() {
        MAX => if order().is_ge() { a } else { b }.to_vec(),
        MIN => if order().is_le() { a } else { b }.to_vec(),
        MOD if power_of_two(b).is_some() && a.len() < b.len() => a.to_vec(),
        MOD if power_of_two(b).is_some() => {
        MONUS => carrying(1, |x, y, carry| x + (u128::from(u64::MAX) - y) + carry),
        MONUS if order().is_le() => Vec::new(),
        move |(low, high): (&u8, &u8)| (u16::from_le_bytes([*low, *high]) << bits >> 8) as u8;
        MUL if let Some(k) = power_of_two(a) => shifted_left(b, k),
        MUL if let Some(k) = power_of_two(b) => shifted_left(a, k),
        name: "Prim.Native.Nat.add",
        name: "Prim.Native.Nat.Arith",
        name: "Prim.Native.Nat.Arith.core",
        name: "Prim.Native.Nat.compare",
        name: "Prim.Native.Nat.div",
        name: "Prim.Native.Nat.layers",
        name: "Prim.Native.Nat.max",
        name: "Prim.Native.Nat.min",
        name: "Prim.Native.Nat.mod",
        name: "Prim.Native.Nat.mul",
        name: "Prim.Native.Nat.pow",
        name: "Prim.Native.Nat.sub",
        Nat.construct(2, &[]);
        Nat.reduce(POW, &[&[2], &encode_u64(1 << 31)]);
        odd => odd.checked_mul(exponent)?,
        of_the_odd_part,
        op: ADD,
        op: AND,
        op: DIV,
        op: MOD,
        op: OR,
        op: POW,
        op: XOR,
        OR => into_long(|x, y| x | y),
        payload(both.map(|(x, y)| {
        Peeled {
        POW if power_of_two(a).is_some() => shifted_left(&[1], power_bits(a, b)?.shifted_in),
        SHIFT_LEFT => {
        SHIFT_LEFT if a.is_empty() => Vec::new(),
        SHIFT_RIGHT => small(b).map_or(Vec::new(), |k| shifted_right(a, k)),
        shifted_in,
        Some(NativeModule {
        Some(self)
        SORT
        source: include_str!("../modules/Nat/add.antt"),
        source: include_str!("../modules/Nat/Arith.antt"),
        source: include_str!("../modules/Nat/Arith.core.antt"),
        source: include_str!("../modules/Nat/compare.antt"),
        source: include_str!("../modules/Nat/div.antt"),
        source: include_str!("../modules/Nat/layers.antt"),
        source: include_str!("../modules/Nat/max.antt"),
        source: include_str!("../modules/Nat/min.antt"),
        source: include_str!("../modules/Nat/mod.antt"),
        source: include_str!("../modules/Nat/mul.antt"),
        source: include_str!("../modules/Nat/pow.antt"),
        source: include_str!("../modules/Nat/sub.antt"),
        std::cmp::Ordering::Equal => 1,
        std::cmp::Ordering::Greater => 2,
        std::cmp::Ordering::Less => 0,
        true
        u64::from_le_bytes(le)
        v
        vec![]
        XOR => into_long(|x, y| x ^ y),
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
        })
        }))
        });
        };
        };
        };
    "Prim.Native.Nat.bit_and",
    "Prim.Native.Nat.bit_or",
    "Prim.Native.Nat.bit_xor",
    "Prim.Native.Nat.compare",
    "Prim.Native.Nat.log2",
    "Prim.Native.Nat.max",
    "Prim.Native.Nat.min",
    "Prim.Native.Nat.shift_left",
    "Prim.Native.Nat.shift_right",
    "Prim.Native.Nat.◌%◌",
    "Prim.Native.Nat.◌*◌",
    "Prim.Native.Nat.◌+◌",
    "Prim.Native.Nat.◌-◌",
    "Prim.Native.Nat.◌/◌",
    "Prim.Native.Nat.◌^◌",
    #[should_panic(
    #[should_panic(expected = "more than 2^30 bits")]
    #[should_panic(expected = "outside the shape")]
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
    (all <= MAX_POWER_BITS).then_some(PowerBits {
    (bytes.last()).map_or(0, |top| {
    (bytes.len() <= 8).then(|| {
    (last.is_power_of_two() && below.iter().fold(0, |all, b| all | b) == 0)
    (small(k)?.checked_add(bits(a))).filter(|all| *all <= MAX_POWER_BITS)
    )]
    // (the highest word cancels)
    // (the last word is 0 if the bytes end on a word, and the library drops it)
    // `f` gives a word of the result in its low half, and in its high half what it is handed at the next word
    //! 2⁶⁴ boundary; everything is total on canonical input (no panics), but
    //! and `parse` are mutually inverse; the machine path and the library's path agree across the
    //! for a power or a shift that `cost` puts past every step limit.
    //! injective; `peel` and `construct` are mutually inverse and stay within the shape; `print`
    //! The laws the kernel relies on and cannot check (`ScalarLiterals`' doc; the design note's
    //! §6.1: "property tests at build time … and only those"): the encoding is canonical and
    ///
    ///
    ///
    /// ([`PowerBits::of_the_odd_part`]): a third of that size's schoolbook square, which is what the
    /// 2⁶³, 2⁶⁴±1 —, every output canonical, `cost` ≥ 1. That is the library against itself, so this does not test
    /// [`OPS`] on numerals: by machine words when both fit and the result does, else [`in_one_pass`] or by `BigUint`.
    /// `(zero, []) ↦ 0`, `(suc, [n]) ↦ n+1`.
    /// `0 ↦ (zero, [])`, `n+1 ↦ (suc, [n])`.
    /// `^` against `BigUint::pow` at small exponents across the word boundary; the two bases that take
    /// `reduce` against a plain `BigUint` reference across the corpus (thinned to keep the pairs
    /// `shift_left` is charged by the size of its result, under the same two bounds, and `log2` one step.
    /// A decimal numeral: ASCII digits only, no sign, no separators, no leading `+`; leading zeros
    /// A deterministic spread of naturals: every small one, the word boundaries, and big ones.
    /// affordable) and the seam at 64 bits — the overflow points of `checked_add`/`checked_mul`, 2³²,
    /// an upper bound on the bits of `b ^ exponent`: the bits of `b` times the exponent; none if `b` is 1
    /// any exponent; and the cost that keeps every other large power from being computed.
    /// are accepted and mean nothing (`007` is `7`).
    /// base and come back as a shift. The power of the odd part that is left is charged by its size
    /// bytes that it brings in. So `2 ^ k` costs `k / 64` steps beside its operands.
    /// computed. A power whose bound passes [`MAX_POWER_BITS`] costs `u64::MAX`: more than any
    /// Decimal.
    /// for its operands and as `reduce` computes it: the factors of two are taken out of the
    /// its arithmetic: `tests/nat_second_oracle` does, against an oracle that shares nothing with it.
    /// limit leaves, since the kernel has by then counted a step for the unfolding.
    /// multiplications of a repeated squaring would be charged together. The shift is charged one step per 8
    /// No trailing zero byte (zero is the empty string).
    /// schoolbook product of the operand sizes), at least 1 — no less than the library's work
    /// Steps charged: one per 8 bytes of operand (and, for multiplication and division, of the
    /// tested here, before a verdict can rest on it: panics if it gets a known answer wrong ([`assert_known_answers`]).
    /// That holds up to a result of [`MOST_BITS_BY_A_SHIFT`]. Past it a product is charged as any other, and the whole power by the square of its
    /// The crossing by words against the library's own by bytes: at every length round the first word boundaries and at 5 KB, with zero bytes and zero words at either end and inside.
    /// The kernel asks for this once, when it binds the extension, whatever program opened the session. So the arithmetic is
    /// The kernel charges before it calls `reduce`, so a power too dear for the step limit is never
    /// the zero bits below that: `t` times the exponent
    /// up to a constant, and a function of the numerals alone. A multiplication or a division by a power of two is a shift or a mask, charged the sum of the operand sizes where that is less. A power is charged
    /// which counts no steps of its own.
    /// whole size, shift and all. The square has a second job: it keeps a numeral small enough for antt's printing,
    0x0000_0000_0000_00c3,
    0x0000_0000_0000_1fb3,
    0x0000_0000_000c_9cd3,
    0x0000_0000_000f_4240,
    0x0000_0000_0bad_c0de,
    0x0123_4567_89ab_cdef,
    0x0123_4567_89ab_cdef,
    0x0f1e_2d3c_4b5a_6978,
    0x1e52_58ef_bd4b_d845,
    0x1fc7_5815_819d_1e9e,
    0x5573_d0fe_51d0_9d05,
    0x5ecb_31e4_ccd2_721d,
    0x5f8a_a3ab_75b6_d879,
    0x619a_eb1b_048c_9673,
    0x646a_19f7_a88e_8b8c,
    0x8796_a5b4_c3d2_e1f0,
    0x9350_5a2a_b1cd_3187,
    0xa4a1_4ca7_f303_6d5c,
    0xdead_beef_cafe_f00d,
    0xefbc_fff6_0a0f_5eee,
    0xfe3e_aa99_9f20_8c08,
    0xfedc_ba98_7654_3210,
    all
    all
    all.extend(a.first().map(|first| pair((&0, first))));
    all.extend(a.iter().zip(&a[a.len().min(1)..]).map(pair));
    all.extend(a.iter().zip(&a[a.len().min(1)..]).map(pair));
    all.extend(a.last().map(|last| pair((last, &0))));
    all.extend(a.last().map(|last| pair((last, &0))));
    all.reserve_exact(a.len() + 1);
    answer: &'static [u64],
    args: [&'static [u64]; 2],
    BigUint::new(words.chain(small(rest).map(|last| last as u32)).collect())
    bytes
    Calculation {
    Calculation {
    Calculation {
    Calculation {
    Calculation {
    Calculation {
    Calculation {
    fn a_power_past_the_bound_panics_before_it_is_computed() {
    fn a_shift_is_charged_by_its_result_and_computes_no_power() {
    fn a_wrong_answer_to_a_known_calculation_panics_in_words() {
    fn children(&self) -> &'static [NativeModule] {
    fn comes_with_antt(&self) -> bool {
    fn construct(&self, con: u32, fields: &[&[u8]]) -> Vec<u8> {
    fn construct_outside_the_shape_panics() {
    fn corpus() -> Vec<BigUint> {
    fn cost(&self, op: usize, args: &[&[u8]]) -> u64 {
    fn is_canonical(&self, bytes: &[u8]) -> bool {
    fn module(&self) -> Option<NativeModule> {
    fn name(&self) -> &'static str {
    fn ops(&self) -> &'static [&'static str] {
    fn parse(&self, text: &str) -> Option<Vec<u8>> {
    fn peel(&self, bytes: &[u8]) -> Peeled {
    fn peel_and_construct_are_mutually_inverse_within_the_shape() {
    fn power_agrees_with_an_integer_reference_and_is_charged_by_its_result() {
    fn print(&self, bytes: &[u8]) -> String {
    fn print_and_parse_are_mutually_inverse_and_parse_refuses_non_numerals() {
    fn reduce(&self, op: usize, args: &[&[u8]]) -> Produced {
    fn reduce_agrees_with_an_integer_reference_across_the_word_boundary() {
    fn scalar(&self) -> Option<&dyn ScalarLiterals> {
    fn shape(&self) -> &'static [&'static [Field]] {
    fn shifts_and_masks_agree_with_the_library_and_are_charged_by_their_operands() {
    fn sort(&self) -> &'static str {
    fn summary(&self) -> &'static str {
    fn the_encoding_is_canonical_and_injective() {
    fn the_known_answers_are_given() {
    fn two_to_the(k: u32) -> BigUint {
    fn witness(&self) -> Vec<u8> {
    fn words_cross_as_bytes_do() {
    for Calculation { op, args, answer } in known {
    for word in words {
    le[..len].to_vec()
    let (a, bits) = (&a[a.len().min((k / 8) as usize)..], k % 8);
    let (last, below) = bytes.split_last()?;
    let (long, short) = if a.len() < b.len() { (b, a) } else { (a, b) };
    let (mut all, bits) = (vec![0; (k / 8) as usize], k % 8);
    let (whole, rest) = bytes.as_chunks::<4>();
    let (whole, rest) = bytes.as_chunks::<8>();
    let all = of_the_odd_part
    let carrying = |mut carry: u128, f: fn(u128, u128, u128) -> u128| {
    let exponent = small(exponent)?;
    let into_long = |f: fn(u8, u8) -> u8| {
    let le = n.to_le_bytes();
    let len = 8 - (n.leading_zeros() / 8) as usize;
    let mut all = Vec::with_capacity(a.len());
    let mut bytes = Vec::with_capacity(8 * words.size_hint().0);
    let of_the_odd_part = match bits(base) - twos {
    let order = || (a.len().cmp(&b.len())).then_with(|| a.iter().rev().cmp(b.iter().rev()));
    let pair =
    let pair = move |(low, high): (&u8, &u8)| (u16::from_le_bytes([*low, *high]) >> bits) as u8;
    let shifted_in = twos.checked_mul(exponent)?;
    let twos = zero_bytes as u64 * 8 + u64::from(base[zero_bytes].trailing_zeros());
    let whole = whole.iter().map(|word| u64::from_le_bytes(*word));
    let words = whole.iter().map(|word| u32::from_le_bytes(*word));
    let zero_bytes = base.iter().take_while(|byte| **byte == 0).count();
    NativeModule {
    NativeModule {
    NativeModule {
    NativeModule {
    NativeModule {
    NativeModule {
    NativeModule {
    NativeModule {
    NativeModule {
    NativeModule {
    NativeModule {
    NativeModule {
    of_the_odd_part: u64,
    op: usize,
    payload(n.iter_u64_digits())
    Produced::Con(match o {
    shifted_in: u64,
    Some(Produced::Lit(trimmed(match op {
    trimmed(bytes)
    use super::*;
    while bytes.last() == Some(&0) {
    whole.chain(small(rest)).chain(std::iter::repeat(0))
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
    })
    })
    })
    })
    })))
    },
    },
    },
    },
    },
    },
    },
    },
    },
    },
    },
    },
    },
    },
    },
    },
    },
    },
    },
    };
    };
    };
#[cfg(test)]
#[derive(Clone, Copy)]
#[derive(Debug)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//!
//! **The payload.** What the kernel interns, compares byte for byte and hashes is the number's
//! `+ * - / % ^ min max compare bit_and bit_or bit_xor shift_left shift_right log2` natively on numerals; on anything else they are stuck, and their clauses are lemmas.
//! `nat`: arbitrary-precision natural numbers by the crate `num-bigint`.
//! below 2⁶⁴, nearly all of them, take the machine path here and never reach the library.
//! byte string per natural. It crosses to `BigUint` and back in words. Numerals
//! data type `zero | suc n`, whose closed constructor terms are then numerals. It computes
//! It binds `ℕ` of its module [`MODULE`], a checked
//! magnitude in LITTLE-ENDIAN BYTES WITH NO TRAILING ZERO BYTE; zero is the empty string. One
/// [`PowerBits`] of a base that is not 0. `None` if the two together, and with them the one bit of a `b` that is 1, are
/// `k`, if the payload is `2 ^ k`.
/// `Ordering`'s constructor for an ordering, by position: `Ordering.lt`, `.eq`, `.gt`.
/// `zero`'s and `suc`'s positions in the declaration, and their fields.
/// A limit of its own on a numeral's size would do that job
/// An operation of [`OPS`] with two arguments and the answer. Each number is written in 64-bit words, the least
/// and `cost` are handed.
/// antt (see [`Nat`]), where a hash of it may be pinned: their owners are told before the file's bytes change too.
/// before one of the three is renamed or removed.
/// better.
/// bounds the size of one numeral, and so what printing one may cost: `antt nf` takes some 15 s to write out one of this size.
/// By 32-bit words, the widest that the library takes in: by bytes a check that computes with numbers of some kilobytes took a tenth longer.
/// Calculations that take the library through its powers and its long division. The answers were worked out with Python's integers.
/// fifty million steps it is the largest numeral that a short text can make (by the square alone that was some 98 KB). It
/// How many binary digits `a * 2 ^ k` has, for `a` other than 0. `None` past [`MAX_POWER_BITS`].
/// How many binary digits the payload has.
/// leading zeros wrongly on another, and the processor reports no error.
/// more than [`MAX_POWER_BITS`].
/// Panics unless each of `known` is answered as written. A program that was compiled for one kind of processor can count
/// significant first.
/// The `nat` extension. Programs outside antt may name this item, [`MODULE_NAME`] and [`MODULE`]: their owners are told
/// The answers that take one pass over the payloads, which is less work than to hand the numbers to the library.
/// The bytes of `a * 2 ^ k`, the highest of which may be zero.
/// The bytes of `a / 2 ^ k`, the highest of which may be zero.
/// The kernel name of the data type the numerals inhabit.
/// The largest result, in bits, whose factors of two [`ScalarLiterals::cost`] charges as a shift: 1 MiB. At the default limit of
/// The module's children, in the order in which they are checked: one for each operation whose clauses are a family of lemmas, `layers`, and `Arith`, the theorems of the tactics for arithmetic, with its core text.
/// The module's definitions that compute natively on numerals. An index here is what `reduce`
/// The module's name, as a file imports it. Named from outside antt: see [`Nat`].
/// The module's text: ℕ and its arithmetic, every definition checked by the kernel like a user's. Named from outside
/// The most bits that [`power_bits`] may bound a power by: 128 MiB. The library allocates outside the kernel's byte budget.
/// The payload as a machine word, if it fits (≤ 8 bytes): the common case, kept off the library.
/// The payload of the number with these words, the least significant first.
/// The size of `base ^ exponent`, where the base is `2 ^ t * b` with `b` odd: [`power_bits`].
/// The words of the payload, the least significant first, and then zeros without end.
];
];
];
];
];
];
];
];
const BASE: [u64; 2] = [0x9e37_79b9_7f4a_7c15, 0x0000_0000_0000_0003];
const DIVIDEND: [u64; 5] = [
const DIVISOR: [u64; 3] = [
const KNOWN_ANSWERS: [Calculation; 7] = [
const MAX_POWER_BITS: u64 = 1 << 30;
const MOST_BITS_BY_A_SHIFT: u64 = 1 << 23;
const POWER: [u64; 8] = [
const QUOTIENT: [u64; 3] = [
const REMAINDER: [u64; 3] = [
const SHAPE: [&[Field]; 2] = [&[], &[Field::Own]];
fn assert_known_answers(known: &[Calculation]) {
fn bits(bytes: &[u8]) -> u64 {
fn bits_of_a_shift(a: &[u8], k: &[u8]) -> Option<u64> {
fn decode(bytes: &[u8]) -> BigUint {
fn encode(n: &BigUint) -> Vec<u8> {
fn in_one_pass(op: usize, a: &[u8], b: &[u8]) -> Option<Produced> {
fn payload(words: impl Iterator<Item = u64>) -> Vec<u8> {
fn power_bits(base: &[u8], exponent: &[u8]) -> Option<PowerBits> {
fn power_of_two(bytes: &[u8]) -> Option<u64> {
fn shifted_left(a: &[u8], k: u64) -> Vec<u8> {
fn shifted_right(a: &[u8], k: u64) -> Vec<u8> {
fn trimmed(mut bytes: Vec<u8>) -> Vec<u8> {
fn words(bytes: &[u8]) -> impl Iterator<Item = u64> {
impl NativeExtension for Nat {
impl ScalarLiterals for Nat {
mod tests {
pub const ADD: usize = 0;
pub const AND: usize = 9;
pub const CHILDREN: [NativeModule; 12] = [
pub const COMPARE: usize = 5;
pub const DIV: usize = 3;
pub const LOG2: usize = 14;
pub const MAX: usize = 8;
pub const MIN: usize = 7;
pub const MOD: usize = 4;
pub const MODULE: &str = include_str!("../modules/Nat.antt");
pub const MODULE_NAME: &str = "Prim.Native.Nat";
pub const MONUS: usize = 2;
pub const MUL: usize = 1;
pub const OPS: [&str; 15] = [
pub const OR: usize = 10;
pub const POW: usize = 6;
pub const SHIFT_LEFT: usize = 12;
pub const SHIFT_RIGHT: usize = 13;
pub const SORT: &str = "Prim.Native.Nat.ℕ";
pub const SUC: u32 = 1;
pub const XOR: usize = 11;
pub const ZERO: u32 = 0;
pub struct Nat;
pub(crate) fn encode_u64(n: u64) -> Vec<u8> {
pub(crate) fn ord(o: std::cmp::Ordering) -> Produced {
pub(crate) fn small(bytes: &[u8]) -> Option<u64> {
struct Calculation {
struct PowerBits {
use antt_terms::native::{Field, NativeExtension, NativeModule, Peeled, Produced, ScalarLiterals};
use num_bigint::BigUint;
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
