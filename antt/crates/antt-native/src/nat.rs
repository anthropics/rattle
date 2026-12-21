// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! `nat`: arbitrary-precision natural numbers by the crate `num-bigint`.
//! It binds `ℕ` of its module [`MODULE`], a checked
//! data type `zero | suc n`, whose closed constructor terms are then numerals. It computes
//! `+ * - / % ^ min max compare bit_and bit_or bit_xor shift_left shift_right log2` natively on numerals; on anything else they are stuck, and their clauses are lemmas.
//!
//! **The payload.** What the kernel interns, compares byte for byte and hashes is the number's
//! magnitude in LITTLE-ENDIAN BYTES WITH NO TRAILING ZERO BYTE; zero is the empty string. One
//! byte string per natural. It crosses to `BigUint` and back in words. Numerals
//! below 2⁶⁴, nearly all of them, take the machine path here and never reach the library.

use antt_terms::native::{Field, NativeExtension, NativeModule, Peeled, Produced, ScalarLiterals};
use num_bigint::BigUint;

/// The `nat` extension. Programs outside antt may name this item, [`MODULE_NAME`] and [`MODULE`]: their owners are told
/// before one of the three is renamed or removed.
#[derive(Debug)]
pub struct Nat;

/// The module's name, as a file imports it. Named from outside antt: see [`Nat`].
pub const MODULE_NAME: &str = "Prim.Native.Nat";
/// The module's text: ℕ and its arithmetic, every definition checked by the kernel like a user's. Named from outside
/// antt (see [`Nat`]), where a hash of it may be pinned: their owners are told before the file's bytes change too.
pub const MODULE: &str = include_str!("../modules/Nat.antt");
/// The module's children, in the order in which they are checked: one for each operation whose clauses are a family of lemmas, `layers`, and `Arith`, the theorems of the tactics for arithmetic, with its core text.
pub const CHILDREN: [NativeModule; 12] = [
    NativeModule {
        name: "Prim.Native.Nat.layers",
        source: include_str!("../modules/Nat/layers.antt"),
    },
    NativeModule {
        name: "Prim.Native.Nat.add",
        source: include_str!("../modules/Nat/add.antt"),
    },
    NativeModule {
        name: "Prim.Native.Nat.mul",
        source: include_str!("../modules/Nat/mul.antt"),
    },
    NativeModule {
        name: "Prim.Native.Nat.sub",
        source: include_str!("../modules/Nat/sub.antt"),
    },
    NativeModule {
        name: "Prim.Native.Nat.min",
        source: include_str!("../modules/Nat/min.antt"),
    },
    NativeModule {
        name: "Prim.Native.Nat.max",
        source: include_str!("../modules/Nat/max.antt"),
    },
    NativeModule {
        name: "Prim.Native.Nat.pow",
        source: include_str!("../modules/Nat/pow.antt"),
    },
    NativeModule {
        name: "Prim.Native.Nat.compare",
        source: include_str!("../modules/Nat/compare.antt"),
    },
    NativeModule {
        name: "Prim.Native.Nat.div",
        source: include_str!("../modules/Nat/div.antt"),
    },
    NativeModule {
        name: "Prim.Native.Nat.mod",
        source: include_str!("../modules/Nat/mod.antt"),
    },
    NativeModule {
        name: "Prim.Native.Nat.Arith.core",
        source: include_str!("../modules/Nat/Arith.core.antt"),
    },
    NativeModule {
        name: "Prim.Native.Nat.Arith",
        source: include_str!("../modules/Nat/Arith.antt"),
    },
];
/// The kernel name of the data type the numerals inhabit.
pub const SORT: &str = "Prim.Native.Nat.ℕ";
/// `zero`'s and `suc`'s positions in the declaration, and their fields.
pub const ZERO: u32 = 0;
pub const SUC: u32 = 1;
const SHAPE: [&[Field]; 2] = [&[], &[Field::Own]];

/// The module's definitions that compute natively on numerals. An index here is what `reduce`
/// and `cost` are handed.
pub const OPS: [&str; 15] = [
    "Prim.Native.Nat.◌+◌",
    "Prim.Native.Nat.◌*◌",
    "Prim.Native.Nat.◌-◌",
    "Prim.Native.Nat.◌/◌",
    "Prim.Native.Nat.◌%◌",
    "Prim.Native.Nat.compare",
    "Prim.Native.Nat.◌^◌",
    "Prim.Native.Nat.min",
    "Prim.Native.Nat.max",
    "Prim.Native.Nat.bit_and",
    "Prim.Native.Nat.bit_or",
    "Prim.Native.Nat.bit_xor",
    "Prim.Native.Nat.shift_left",
    "Prim.Native.Nat.shift_right",
    "Prim.Native.Nat.log2",
];
pub const ADD: usize = 0;
pub const MUL: usize = 1;
pub const MONUS: usize = 2;
pub const DIV: usize = 3;
pub const MOD: usize = 4;
pub const COMPARE: usize = 5;
pub const POW: usize = 6;
pub const MIN: usize = 7;
pub const MAX: usize = 8;
pub const AND: usize = 9;
pub const OR: usize = 10;
pub const XOR: usize = 11;
pub const SHIFT_LEFT: usize = 12;
pub const SHIFT_RIGHT: usize = 13;
pub const LOG2: usize = 14;

/// `Ordering`'s constructor for an ordering, by position: `Ordering.lt`, `.eq`, `.gt`.
pub(crate) fn ord(o: std::cmp::Ordering) -> Produced {
    Produced::Con(match o {
        std::cmp::Ordering::Less => 0,
        std::cmp::Ordering::Equal => 1,
        std::cmp::Ordering::Greater => 2,
    })
}

impl NativeExtension for Nat {
    fn name(&self) -> &'static str {
        "nat"
    }
    fn comes_with_antt(&self) -> bool {
        true
    }
    fn summary(&self) -> &'static str {
        "arbitrary-precision naturals (num-bigint): `from Prim.Native.Nat use ℕ` brings its ℕ, whose closed terms are numerals, with + * - / % ^ min max compare bit_and bit_or bit_xor shift_left shift_right log2 computed natively on numerals and stuck on anything else, where their clauses are lemmas (trusted: the native answers agree with the checked bodies)"
    }
    fn scalar(&self) -> Option<&dyn ScalarLiterals> {
        Some(self)
    }
    fn module(&self) -> Option<NativeModule> {
        Some(NativeModule {
            name: MODULE_NAME,
            source: MODULE,
        })
    }
    fn children(&self) -> &'static [NativeModule] {
        &CHILDREN
    }
}

impl ScalarLiterals for Nat {
    fn sort(&self) -> &'static str {
        SORT
    }
    fn shape(&self) -> &'static [&'static [Field]] {
        &SHAPE
    }
    /// The kernel asks for this once, when it binds the extension, whatever program opened the session. So the arithmetic is
    /// tested here, before a verdict can rest on it: panics if it gets a known answer wrong ([`assert_known_answers`]).
    fn witness(&self) -> Vec<u8> {
        assert_known_answers(&KNOWN_ANSWERS);
        vec![]
    }
    /// `0 ↦ (zero, [])`, `n+1 ↦ (suc, [n])`.
    fn peel(&self, bytes: &[u8]) -> Peeled {
        assert!(
            self.is_canonical(bytes),
            "nat: peel of a non-canonical payload"
        );
        if bytes.is_empty() {
            return Peeled {
                con: ZERO,
                fields: Vec::new(),
            };
        }
        let pred = match small(bytes) {
            Some(n) => encode_u64(n - 1),
            None => encode(&(decode(bytes) - 1u32)),
        };
        Peeled {
            con: SUC,
            fields: vec![pred],
        }
    }
    /// `(zero, []) ↦ 0`, `(suc, [n]) ↦ n+1`.
    fn construct(&self, con: u32, fields: &[&[u8]]) -> Vec<u8> {
        match (con, fields) {
            (ZERO, []) => Vec::new(),
            (SUC, [n]) => match small(n) {
                Some(k) if k < u64::MAX => encode_u64(k + 1),
                _ => encode(&(decode(n) + 1u32)),
            },
            _ => panic!(
                "nat: construct outside the shape [zero, suc n]: constructor #{con} with {} field(s)",
                fields.len()
            ),
        }
    }
    /// No trailing zero byte (zero is the empty string).
    fn is_canonical(&self, bytes: &[u8]) -> bool {
        bytes.last() != Some(&0)
    }
    /// Decimal.
    fn print(&self, bytes: &[u8]) -> String {
        match small(bytes) {
            Some(n) => n.to_string(),
            None => decode(bytes).to_string(),
        }
    }
    /// A decimal numeral: ASCII digits only, no sign, no separators, no leading `+`; leading zeros
    /// are accepted and mean nothing (`007` is `7`).
    fn parse(&self, text: &str) -> Option<Vec<u8>> {
        if text.is_empty() || !text.bytes().all(|b| b.is_ascii_digit()) {
            return None;
        }
        match text.parse::<u64>() {
            Ok(n) => Some(encode_u64(n)),
            Err(_) => BigUint::parse_bytes(text.as_bytes(), 10).map(|n| encode(&n)),
        }
    }
    fn ops(&self) -> &'static [&'static str] {
        &OPS
    }
    /// [`OPS`] on numerals: by machine words when both fit and the result does, else [`in_one_pass`] or by `BigUint`.
    fn reduce(&self, op: usize, args: &[&[u8]]) -> Produced {
        let [a, b] = args else {
            if let (LOG2, [a]) = (op, args) {
                return Produced::Lit(encode_u64(bits(a).saturating_sub(1)));
            }
            panic!(
                "nat: operation #{op} takes two arguments, got {}",
                args.len()
            );
        };
        if let (Some(x), Some(y)) = (small(a), small(b)) {
            match op {
                ADD => {
                    if let Some(s) = x.checked_add(y) {
                        return Produced::Lit(encode_u64(s));
                    }
                }
                MUL => {
                    if let Some(p) = x.checked_mul(y) {
                        return Produced::Lit(encode_u64(p));
                    }
                }
                MONUS => return Produced::Lit(encode_u64(x.saturating_sub(y))),
                // by zero: quotient 0, remainder the dividend (the module's first clauses)
                DIV => return Produced::Lit(encode_u64(x.checked_div(y).unwrap_or(0))),
                MOD => return Produced::Lit(encode_u64(x.checked_rem(y).unwrap_or(x))),
                COMPARE => return ord(x.cmp(&y)),
                MIN => return Produced::Lit(encode_u64(x.min(y))),
                MAX => return Produced::Lit(encode_u64(x.max(y))),
                AND => return Produced::Lit(encode_u64(x & y)),
                OR => return Produced::Lit(encode_u64(x | y)),
                XOR => return Produced::Lit(encode_u64(x ^ y)),
                POW => {
                    if let Some(p) = u32::try_from(y).ok().and_then(|y| x.checked_pow(y)) {
                        return Produced::Lit(encode_u64(p));
                    }
                }
                _ => {}
            }
        }
        if let Some(answer) = in_one_pass(op, a, b) {
            return answer;
        }
        let (x, y) = (decode(a), decode(b));
        match op {
            MUL => Produced::Lit(encode(&(x * y))),
            DIV if b.is_empty() => Produced::Lit(Vec::new()),
            MOD if b.is_empty() => Produced::Lit(a.to_vec()),
            DIV => Produced::Lit(encode(&(x / y))),
            MOD => Produced::Lit(encode(&(x % y))),
            POW if b.is_empty() || *a == [1] => Produced::Lit(encode_u64(1)),
            POW if a.is_empty() => Produced::Lit(Vec::new()),
            POW => {
                // (a panic unwinds and is caught at the task's edge)
                assert!(
                    power_bits(a, b).is_some(),
                    "nat: a power of more than 2^30 bits, which `cost` puts past every step limit"
                );
                let y = u32::try_from(y).expect("within the bound, so below 2^30");
                // (the factors of two come back as a shift, as `cost` charges them)
                let twos = x.trailing_zeros().expect("the base is not 0");
                Produced::Lit(encode(&((x >> twos).pow(y) << (twos * u64::from(y)))))
            }
            _ => panic!("nat: no operation #{op}"),
        }
    }
    /// Steps charged: one per 8 bytes of operand (and, for multiplication and division, of the
    /// schoolbook product of the operand sizes), at least 1 — no less than the library's work
    /// up to a constant, and a function of the numerals alone. A multiplication or a division by a power of two is a shift or a mask, charged the sum of the operand sizes where that is less. A power is charged
    /// for its operands and as `reduce` computes it: the factors of two are taken out of the
    /// base and come back as a shift. The power of the odd part that is left is charged by its size
    /// ([`PowerBits::of_the_odd_part`]): a third of that size's schoolbook square, which is what the
    /// multiplications of a repeated squaring would be charged together. The shift is charged one step per 8
    /// bytes that it brings in. So `2 ^ k` costs `k / 64` steps beside its operands.
    ///
    /// That holds up to a result of [`MOST_BITS_BY_A_SHIFT`]. Past it a product is charged as any other, and the whole power by the square of its
    /// whole size, shift and all. The square has a second job: it keeps a numeral small enough for antt's printing,
    /// which counts no steps of its own.
    ///
    /// The kernel charges before it calls `reduce`, so a power too dear for the step limit is never
    /// computed. A power whose bound passes [`MAX_POWER_BITS`] costs `u64::MAX`: more than any
    /// limit leaves, since the kernel has by then counted a step for the unfolding.
    ///
    /// `shift_left` is charged by the size of its result, under the same two bounds, and `log2` one step.
    fn cost(&self, op: usize, args: &[&[u8]]) -> u64 {
        if op == LOG2 {
            return 1;
        }
        let (m, n) = (args[0].len() as u64 / 8 + 1, args[1].len() as u64 / 8 + 1);
        let square = |bits: u64| (bits / 64 + 1) * (bits / 64 + 1) / 3;
        match op {
            DIV | MOD if power_of_two(args[1]).is_some() => (m * n).min(m + n),
            MUL if 64 * (m + n) <= MOST_BITS_BY_A_SHIFT
                && args.iter().any(|it| power_of_two(it).is_some()) =>
            {
                (m * n).min(m + n)
            }
            MUL | DIV | MOD => m * n,
            POW if matches!(args[0], [] | [1]) => m + n,
            POW => power_bits(args[0], args[1]).map_or(u64::MAX, |bits| {
                let all = bits.of_the_odd_part + bits.shifted_in;
                m + n
                    + match all <= MOST_BITS_BY_A_SHIFT {
                        true => square(bits.of_the_odd_part) + bits.shifted_in / 64,
                        false => square(all),
                    }
            }),
            SHIFT_LEFT if !args[0].is_empty() => match bits_of_a_shift(args[0], args[1]) {
                Some(all) if all <= MOST_BITS_BY_A_SHIFT => n + all / 64,
                all => all.map_or(u64::MAX, square),
            },
            _ => m + n,
        }
    }
}

/// The payload as a machine word, if it fits (≤ 8 bytes): the common case, kept off the library.
pub(crate) fn small(bytes: &[u8]) -> Option<u64> {
    (bytes.len() <= 8).then(|| {
        let mut le = [0u8; 8];
        le[..bytes.len()].copy_from_slice(bytes);
        u64::from_le_bytes(le)
    })
}

/// `k`, if the payload is `2 ^ k`.
fn power_of_two(bytes: &[u8]) -> Option<u64> {
    let (last, below) = bytes.split_last()?;
    (last.is_power_of_two() && below.iter().fold(0, |all, b| all | b) == 0)
        .then(|| 8 * below.len() as u64 + u64::from(last.trailing_zeros()))
}

/// The answers that take one pass over the payloads, which is less work than to hand the numbers to the library.
fn in_one_pass(op: usize, a: &[u8], b: &[u8]) -> Option<Produced> {
    let order = || (a.len().cmp(&b.len())).then_with(|| a.iter().rev().cmp(b.iter().rev()));
    let (long, short) = if a.len() < b.len() { (b, a) } else { (a, b) };
    let into_long = |f: fn(u8, u8) -> u8| {
        let mut all = long.to_vec();
        all.iter_mut().zip(short).for_each(|(x, y)| *x = f(*x, *y));
        all
    };
    // `f` gives a word of the result in its low half, and in its high half what it is handed at the next word
    let carrying = |mut carry: u128, f: fn(u128, u128, u128) -> u128| {
        let both = words(a).zip(words(b)).take(long.len() / 8 + 1);
        payload(both.map(|(x, y)| {
            let here = f(x.into(), y.into(), carry);
            carry = here >> 64;
            here as u64
        }))
    };
    Some(Produced::Lit(trimmed(match op {
        ADD => carrying(0, |x, y, carry| x + y + carry),
        MONUS if order().is_le() => Vec::new(),
        // (`a`, the complement of `b`, and one)
        MONUS => carrying(1, |x, y, carry| x + (u128::from(u64::MAX) - y) + carry),
        MUL if let Some(k) = power_of_two(b) => shifted_left(a, k),
        MUL if let Some(k) = power_of_two(a) => shifted_left(b, k),
        DIV => shifted_right(a, power_of_two(b)?),
        MOD if power_of_two(b).is_some() && a.len() < b.len() => a.to_vec(),
        MOD if power_of_two(b).is_some() => {
            let mut low = a[..b.len()].to_vec();
            low[b.len() - 1] &= b[b.len() - 1] - 1;
            low
        }
        COMPARE => return Some(ord(order())),
        MIN => if order().is_le() { a } else { b }.to_vec(),
        MAX => if order().is_ge() { a } else { b }.to_vec(),
        AND => a.iter().zip(b).map(|(x, y)| x & y).collect(),
        OR => into_long(|x, y| x | y),
        XOR => into_long(|x, y| x ^ y),
        POW if power_of_two(a).is_some() => shifted_left(&[1], power_bits(a, b)?.shifted_in),
        SHIFT_LEFT if a.is_empty() => Vec::new(),
        SHIFT_LEFT => {
            let all = bits_of_a_shift(a, b).expect(
                "nat: a shift to more than 2^30 bits, which `cost` puts past every step limit",
            );
            shifted_left(a, all - bits(a))
        }
        SHIFT_RIGHT => small(b).map_or(Vec::new(), |k| shifted_right(a, k)),
        _ => return None,
    })))
}

/// The bytes of `a * 2 ^ k`, the highest of which may be zero.
fn shifted_left(a: &[u8], k: u64) -> Vec<u8> {
    let (mut all, bits) = (vec![0; (k / 8) as usize], k % 8);
    all.reserve_exact(a.len() + 1);
    let pair =
        move |(low, high): (&u8, &u8)| (u16::from_le_bytes([*low, *high]) << bits >> 8) as u8;
    all.extend(a.first().map(|first| pair((&0, first))));
    all.extend(a.iter().zip(&a[a.len().min(1)..]).map(pair));
    all.extend(a.last().map(|last| pair((last, &0))));
    all
}

/// The bytes of `a / 2 ^ k`, the highest of which may be zero.
fn shifted_right(a: &[u8], k: u64) -> Vec<u8> {
    let (a, bits) = (&a[a.len().min((k / 8) as usize)..], k % 8);
    let pair = move |(low, high): (&u8, &u8)| (u16::from_le_bytes([*low, *high]) >> bits) as u8;
    let mut all = Vec::with_capacity(a.len());
    all.extend(a.iter().zip(&a[a.len().min(1)..]).map(pair));
    all.extend(a.last().map(|last| pair((last, &0))));
    all
}

/// The most bits that [`power_bits`] may bound a power by: 128 MiB. The library allocates outside the kernel's byte budget.
const MAX_POWER_BITS: u64 = 1 << 30;

/// The largest result, in bits, whose factors of two [`ScalarLiterals::cost`] charges as a shift: 1 MiB. At the default limit of
/// fifty million steps it is the largest numeral that a short text can make (by the square alone that was some 98 KB). It
/// bounds the size of one numeral, and so what printing one may cost: `antt nf` takes some 15 s to write out one of this size.
/// A limit of its own on a numeral's size would do that job
/// better.
const MOST_BITS_BY_A_SHIFT: u64 = 1 << 23;

/// The size of `base ^ exponent`, where the base is `2 ^ t * b` with `b` odd: [`power_bits`].
struct PowerBits {
    /// an upper bound on the bits of `b ^ exponent`: the bits of `b` times the exponent; none if `b` is 1
    of_the_odd_part: u64,
    /// the zero bits below that: `t` times the exponent
    shifted_in: u64,
}

/// How many binary digits the payload has.
fn bits(bytes: &[u8]) -> u64 {
    (bytes.last()).map_or(0, |top| {
        8 * bytes.len() as u64 - u64::from(top.leading_zeros())
    })
}

/// How many binary digits `a * 2 ^ k` has, for `a` other than 0. `None` past [`MAX_POWER_BITS`].
fn bits_of_a_shift(a: &[u8], k: &[u8]) -> Option<u64> {
    (small(k)?.checked_add(bits(a))).filter(|all| *all <= MAX_POWER_BITS)
}

/// [`PowerBits`] of a base that is not 0. `None` if the two together, and with them the one bit of a `b` that is 1, are
/// more than [`MAX_POWER_BITS`].
fn power_bits(base: &[u8], exponent: &[u8]) -> Option<PowerBits> {
    let zero_bytes = base.iter().take_while(|byte| **byte == 0).count();
    let twos = zero_bytes as u64 * 8 + u64::from(base[zero_bytes].trailing_zeros());
    let exponent = small(exponent)?;
    let of_the_odd_part = match bits(base) - twos {
        1 => 0,
        odd => odd.checked_mul(exponent)?,
    };
    let shifted_in = twos.checked_mul(exponent)?;
    let all = of_the_odd_part
        .checked_add(shifted_in)?
        .checked_add(u64::from(of_the_odd_part == 0))?;
    (all <= MAX_POWER_BITS).then_some(PowerBits {
        of_the_odd_part,
        shifted_in,
    })
}

pub(crate) fn encode_u64(n: u64) -> Vec<u8> {
    let le = n.to_le_bytes();
    let len = 8 - (n.leading_zeros() / 8) as usize;
    le[..len].to_vec()
}

/// The payload of the number with these words, the least significant first.
fn payload(words: impl Iterator<Item = u64>) -> Vec<u8> {
    let mut bytes = Vec::with_capacity(8 * words.size_hint().0);
    for word in words {
        bytes.extend_from_slice(&word.to_le_bytes());
    }
    trimmed(bytes)
}

fn trimmed(mut bytes: Vec<u8>) -> Vec<u8> {
    while bytes.last() == Some(&0) {
        bytes.pop();
    }
    bytes
