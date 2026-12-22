


























                    .add(&Big::from_limbs(vec![group.iter().fold(0, digit)]))
                    10 * value + u64::from((*c as char).to_digit(10).expect("a decimal digit"))
                    break;
                    carry = t >> 64;
                    let t = wide(u[j + i]) + wide(v[i]) + carry;
                    u[j + i] = t as u64;
                && remainder.compare(divisor) == Ordering::Less,
                (quotient, Big::from_limbs(vec![remainder]))
                // at most (2⁶⁴ − 1)² + 2 (2⁶⁴ − 1) = 2¹²⁸ − 1, so it fits
                borrowed = 1 - (t >> 64);
                carry = p >> 64;
                carry = t >> 64;
                digit -= 1;
                digit -= 1;
                for i in 0..n {
                if left >= BASE {
                left += wide(v[n - 1]);
                let (quotient, remainder) = self.short_division(d);
                let digit = |value: u64, c: &u8| {
                let mut carry = 0;
                let p = digit * wide(v[i]) + carry;
                let t = BASE + wide(u[j + i]) - wide(p as u64) - borrowed;
                let t = u128::from(*a) * u128::from(*b) + u128::from(product[i + j]) + carry;
                n.mul(&shift)
                power = power.mul(self);
                product[i + j] = t as u64;
                u[j + i] = t as u64;
                u[j + n] = (wide(u[j + n]) + carry) as u64;
                }
                }
                };
            "the oracle's own decimal is wrong"
            "the oracle's own division is wrong"
            "the oracle's own subtraction is wrong"
            .fold(Big(vec![]), |n, group| {
            .rchunks(19)
            .rev()
            // (`left` is below the divisor, so the digit is below 2⁶⁴)
            // (no earlier row has reached this place)
            // and lower the guess while the divisor's second limb shows it too high. It is then right or 1 too high.
            // D3: guess the digit from the top two limbs of what is left and the top limb of the divisor,
            // D4: take digit * divisor away at this place
            // D5, D6: if that was too much, the digit was 1 too high: add the divisor back once.
            // each place is lent 2⁶⁴, which the next place pays if it was used
            // The carry out of the top cancels what was borrowed there.
            [d] => {
            _ => self.long_division(divisor),
            Big::from_decimal(&text) == *self,
            borrowed = 1 - (t >> 64);
            bytes.pop();
            carry = t >> 64;
            difference.add(other) == *self,
            difference.push(t as u64);
            eight.iter().enumerate().map(place).sum::<u64>()
            for (j, b) in other.0.iter().enumerate() {
            for i in 0..n {
            groups.push(group);
            if exponent >> bit & 1 == 1 {
            if t >> 64 == 0 {
            left = t % u128::from(divisor);
            let (mut carry, mut borrowed) = (0, 0);
            let (mut digit, mut left) = (top / wide(v[n - 1]), top % wide(v[n - 1]));
            let (quotient, group) = rest.short_division(TEN_TO_THE_19);
            let mut carry = 0;
            let place = |(k, byte): (usize, &u8)| u64::from(*byte) << (8 * k);
            let t = BASE + self.limb(k) - other.limb(k) - borrowed;
            let t = BASE + wide(u[j + n]) - carry - borrowed;
            let t = left << 64 | self.limb(k);
            let t = self.limb(k) + other.limb(k) + carry;
            let top = wide(u[j + n]) << 64 | wide(u[j + n - 1]);
            limbs.pop();
            power = power.mul(&power);
            product[i + other.0.len()] = carry as u64;
            quotient.mul(divisor).add(&remainder) == *self
            quotient[j] = digit as u64;
            quotient[k] = (t / u128::from(divisor)) as u64;
            rest = quotient;
            return (Big(vec![]), self.clone());
            return (Big(vec![]), self.clone());
            return Big(vec![]);
            sum.push(t as u64);
            u[j + n] = t as u64;
            while digit >= BASE || digit * wide(v[n - 2]) > (left << 64 | wide(u[j + n - 2])) {
            }
            }
            }
            }
            }
            }
            })
        (0..exponent).fold(Big(vec![1]), |power, _| power.mul(self))
        (Big::from_limbs(quotient), left as u64)
        (Big::from_limbs(quotient), remainder)
        (quotient, remainder)
        (self.0.len() <= 2).then(|| self.limb(1) << 64 | self.limb(0))
        );
        );
        );
        // D1: scale both so that the divisor's top bit is set. The quotient stays; the remainder is scaled.
        // D2, D7: one digit of the quotient at a time, from the top
        // D8: undo the scaling of the remainder
        64 * self.0.len().saturating_sub(1) as u64 + u64::from(top)
        assert!(
        assert!(
        assert!(
        assert_eq!(none, 0, "the oracle's own division is wrong");
        Big(limbs)
        Big::from_bytes(&all.collect::<Vec<u8>>())
        Big::from_limbs(bytes.chunks(8).map(limb).collect())
        Big::from_limbs(product)
        Big::from_limbs(sum)
        Big::from_limbs(vec![n as u64, (n >> 64) as u64])
        bytes
        difference
        for (i, a) in self.0.iter().enumerate() {
        for bit in (0..64).rev() {
        for j in (0..u.len() - n).rev() {
        for k in (0..self.0.len()).rev() {
        for k in 0..self.0.len() {
        for k in 0..self.0.len().max(other.0.len()) {
        if divisor.is_zero() {
        if self.compare(divisor) == Ordering::Less {
        if self.compare(other) == Ordering::Less {
        lengths.then_with(|| self.0.iter().rev().cmp(other.0.iter().rev()))
        let (a, b) = (self.to_bytes(), other.to_bytes());
        let (mut rest, mut groups) = (self.clone(), Vec::new());
        let (quotient, remainder) = match divisor.0[..] {
        let (remainder, none) = Big::from_limbs(u).short_division(scale);
        let all = (0..a.len().max(b.len())).map(|k| f(at(&a, k), at(&b, k)));
        let at = |bytes: &[u8], k: usize| bytes.get(k).copied().unwrap_or(0);
        let difference = Big::from_limbs(difference);
        let first = groups.pop().unwrap_or(0).to_string();
        let lengths = self.0.len().cmp(&other.0.len());
        let limb = |eight: &[u8]| {
        let mut borrowed = 0;
        let mut bytes: Vec<u8> = self.0.iter().flat_map(|limb| limb.to_le_bytes()).collect();
        let mut carry = 0;
        let mut difference = Vec::new();
        let mut left = 0;
        let mut power = Big(vec![1]);
        let mut product = vec![0; self.0.len() + other.0.len()];
        let mut quotient = vec![0; self.0.len()];
        let mut quotient = vec![0; u.len() - n];
        let mut sum = Vec::new();
        let mut u = self.mul(&Big(vec![scale])).0;
        let n = v.len();
        let scale = 1 << divisor.0[divisor.0.len() - 1].leading_zeros();
        let shift = Big(vec![TEN_TO_THE_19]);
        let text = (groups.iter().rev()).fold(first, |text, group| text + &format!("{group:019}"));
        let top = self.0.last().map_or(0, |limb| 64 - limb.leading_zeros());
        let v = divisor.mul(&Big(vec![scale])).0;
        let wide = |limb: u64| u128::from(limb);
        power
        self.0.get(k).copied().unwrap_or(0).into()
        self.0.is_empty()
        self.0.len()
        self.short_division(divisor).1
        sum.push(carry as u64);
        text
        text.as_bytes()
        u.resize(self.0.len() + 1, 0);
        u.truncate(n);
        while !rest.is_zero() {
        while bytes.last() == Some(&0) {
        while limbs.last() == Some(&0) {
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
    /// `/` and `%` in `modules/Nat.antt` have it. For any other divisor they are the one pair with
    /// `f` at each pair of bytes, the shorter number filled up with zeros.
    /// `n ^ (2 k) = (n ^ k)²` and `n ^ (2 k + 1) = (n ^ k)² * n`.
    /// `nat` extension is read so.
    /// `quotient * divisor + remainder = dividend` and `remainder < divisor`, and that is tested here of
    /// Algorithm D, whose steps the comments name. [`Big::div_rem`] tests the answer.
    /// differs decides.
    /// Division by one limb that is not zero, from the top: what is left over at a place goes in front of the next limb.
    /// Division by two limbs or more: Knuth, The Art of Computer Programming, volume 2, 4.3.1,
    /// Each limb of the one by each limb of the other, added in at the sum of their places.
    /// How many binary digits the number has: none for zero.
    /// How many limbs the number has: none for zero.
    /// In decimal, with no leading zero; zero is "0". Nineteen digits at a time, since 10¹⁹ is below 2⁶⁴.
    /// Limb by limb from the bottom, carrying 0 or 1.
    /// The limb at 2⁶⁴ᵏ, which is zero past the end. It is widened so that sums and products of limbs fit.
    /// The longer number is the greater. Of two of one length, the first limb from the top that
    /// The number that these decimal digits write: from the left, nineteen digits at a time. The first group takes what is left over.
    /// The number whose digits in base 256 are these, the least significant first. A payload of the
    /// The number with these limbs, the least significant first. Zero limbs at the end are dropped.
    /// The number's digits in base 256, the least significant first, the last of them not zero.
    /// The number, if it is below 2¹²⁸.
    /// The power by squaring, for exponents at which the clauses take too long: through the exponent's bits from the top,
    /// The power by the two clauses of `modules/Nat.antt`: `n ^ zero = 1` (for zero too) and `n ^ suc m = n ^ m * n`.
    /// The quotient and the remainder. By zero they are zero and the dividend, as the first clauses of
    /// The remainder by one limb that is not zero.
    /// Truncated subtraction: zero where `other` is the greater.
    /// whatever the division found.
    fn limb(&self, k: usize) -> u128 {
    fn long_division(&self, divisor: &Big) -> (Big, Big) {
    fn short_division(&self, divisor: u64) -> (Big, u64) {
    pub fn add(&self, other: &Big) -> Big {
    pub fn bits(&self) -> u64 {
    pub fn bytewise(&self, other: &Big, f: fn(u8, u8) -> u8) -> Big {
    pub fn compare(&self, other: &Big) -> Ordering {
    pub fn div_rem(&self, divisor: &Big) -> (Big, Big) {
    pub fn from_bytes(bytes: &[u8]) -> Big {
    pub fn from_decimal(text: &str) -> Big {
    pub fn from_limbs(mut limbs: Vec<u64>) -> Big {
    pub fn from_u128(n: u128) -> Big {
    pub fn is_zero(&self) -> bool {
    pub fn limbs(&self) -> usize {
    pub fn modulo(&self, divisor: u64) -> u64 {
    pub fn monus(&self, other: &Big) -> Big {
    pub fn mul(&self, other: &Big) -> Big {
    pub fn pow(&self, exponent: u64) -> Big {
    pub fn pow_by_the_clauses(&self, exponent: u64) -> Big {
    pub fn to_bytes(&self) -> Vec<u8> {
    pub fn to_decimal(&self) -> String {
    pub fn to_u128(&self) -> Option<u128> {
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
#![allow(dead_code)] // (each test crate that takes this file uses its part)
#[derive(Clone, Debug, PartialEq, Eq)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! [`Big::compare`], [`Big::add`], [`Big::mul`] and [`Big::bytewise`]: `monus`, `div_rem` and `to_decimal` test each answer by the first three before they give it.
//! Natural numbers of any size by the schoolbook's methods, for tests to hold `nat`'s answers to. This file must call
//! neither the extension nor its library, so that no error of theirs can be repeated here. A reader has to believe
/// A natural number as its digits in base 2⁶⁴, called limbs, the least significant first. The last
/// limb is never zero. So each number is written in exactly one way, zero is the empty list, and
/// the derived `==` is equality of numbers.
const BASE: u128 = 1 << 64;
const TEN_TO_THE_19: u64 = 10_000_000_000_000_000_000;
impl Big {
pub struct Big(Vec<u64>);
use std::cmp::Ordering;
}
