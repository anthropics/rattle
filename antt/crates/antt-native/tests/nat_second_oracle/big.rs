// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Natural numbers of any size by the schoolbook's methods, for tests to hold `nat`'s answers to. This file must call
//! neither the extension nor its library, so that no error of theirs can be repeated here. A reader has to believe
//! [`Big::compare`], [`Big::add`], [`Big::mul`] and [`Big::bytewise`]: `monus`, `div_rem` and `to_decimal` test each answer by the first three before they give it.
#![allow(dead_code)] // (each test crate that takes this file uses its part)

use std::cmp::Ordering;

/// A natural number as its digits in base 2⁶⁴, called limbs, the least significant first. The last
/// limb is never zero. So each number is written in exactly one way, zero is the empty list, and
/// the derived `==` is equality of numbers.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Big(Vec<u64>);

const BASE: u128 = 1 << 64;

impl Big {
    /// The number with these limbs, the least significant first. Zero limbs at the end are dropped.
    pub fn from_limbs(mut limbs: Vec<u64>) -> Big {
        while limbs.last() == Some(&0) {
            limbs.pop();
        }
        Big(limbs)
    }

    pub fn from_u128(n: u128) -> Big {
        Big::from_limbs(vec![n as u64, (n >> 64) as u64])
    }

    /// The number, if it is below 2¹²⁸.
    pub fn to_u128(&self) -> Option<u128> {
        (self.0.len() <= 2).then(|| self.limb(1) << 64 | self.limb(0))
    }

    /// How many limbs the number has: none for zero.
    pub fn limbs(&self) -> usize {
        self.0.len()
    }

    /// How many binary digits the number has: none for zero.
    pub fn bits(&self) -> u64 {
        let top = self.0.last().map_or(0, |limb| 64 - limb.leading_zeros());
        64 * self.0.len().saturating_sub(1) as u64 + u64::from(top)
    }

    pub fn is_zero(&self) -> bool {
        self.0.is_empty()
    }

    /// The limb at 2⁶⁴ᵏ, which is zero past the end. It is widened so that sums and products of limbs fit.
    fn limb(&self, k: usize) -> u128 {
        self.0.get(k).copied().unwrap_or(0).into()
    }

    /// The number whose digits in base 256 are these, the least significant first. A payload of the
    /// `nat` extension is read so.
    pub fn from_bytes(bytes: &[u8]) -> Big {
        let limb = |eight: &[u8]| {
            let place = |(k, byte): (usize, &u8)| u64::from(*byte) << (8 * k);
            eight.iter().enumerate().map(place).sum::<u64>()
        };
        Big::from_limbs(bytes.chunks(8).map(limb).collect())
    }

    /// The number's digits in base 256, the least significant first, the last of them not zero.
    pub fn to_bytes(&self) -> Vec<u8> {
        let mut bytes: Vec<u8> = self.0.iter().flat_map(|limb| limb.to_le_bytes()).collect();
        while bytes.last() == Some(&0) {
            bytes.pop();
        }
        bytes
    }

    /// `f` at each pair of bytes, the shorter number filled up with zeros.
    pub fn bytewise(&self, other: &Big, f: fn(u8, u8) -> u8) -> Big {
        let (a, b) = (self.to_bytes(), other.to_bytes());
        let at = |bytes: &[u8], k: usize| bytes.get(k).copied().unwrap_or(0);
        let all = (0..a.len().max(b.len())).map(|k| f(at(&a, k), at(&b, k)));
        Big::from_bytes(&all.collect::<Vec<u8>>())
    }

    /// The longer number is the greater. Of two of one length, the first limb from the top that
    /// differs decides.
    pub fn compare(&self, other: &Big) -> Ordering {
        let lengths = self.0.len().cmp(&other.0.len());
        lengths.then_with(|| self.0.iter().rev().cmp(other.0.iter().rev()))
    }

    /// Limb by limb from the bottom, carrying 0 or 1.
    pub fn add(&self, other: &Big) -> Big {
        let mut sum = Vec::new();
        let mut carry = 0;
        for k in 0..self.0.len().max(other.0.len()) {
            let t = self.limb(k) + other.limb(k) + carry;
            sum.push(t as u64);
            carry = t >> 64;
        }
        sum.push(carry as u64);
        Big::from_limbs(sum)
    }

    /// Truncated subtraction: zero where `other` is the greater.
    pub fn monus(&self, other: &Big) -> Big {
        if self.compare(other) == Ordering::Less {
            return Big(vec![]);
        }
        let mut difference = Vec::new();
        let mut borrowed = 0;
        for k in 0..self.0.len() {
            // each place is lent 2⁶⁴, which the next place pays if it was used
            let t = BASE + self.limb(k) - other.limb(k) - borrowed;
            difference.push(t as u64);
            borrowed = 1 - (t >> 64);
        }
        let difference = Big::from_limbs(difference);
        assert!(
            difference.add(other) == *self,
            "the oracle's own subtraction is wrong"
        );
        difference
    }

    /// Each limb of the one by each limb of the other, added in at the sum of their places.
    pub fn mul(&self, other: &Big) -> Big {
        let mut product = vec![0; self.0.len() + other.0.len()];
        for (i, a) in self.0.iter().enumerate() {
            let mut carry = 0;
            for (j, b) in other.0.iter().enumerate() {
                // at most (2⁶⁴ − 1)² + 2 (2⁶⁴ − 1) = 2¹²⁸ − 1, so it fits
                let t = u128::from(*a) * u128::from(*b) + u128::from(product[i + j]) + carry;
                product[i + j] = t as u64;
                carry = t >> 64;
            }
            // (no earlier row has reached this place)
            product[i + other.0.len()] = carry as u64;
        }
        Big::from_limbs(product)
    }

    /// The quotient and the remainder. By zero they are zero and the dividend, as the first clauses of
    /// `/` and `%` in `modules/Nat.antt` have it. For any other divisor they are the one pair with
    /// `quotient * divisor + remainder = dividend` and `remainder < divisor`, and that is tested here of
    /// whatever the division found.
    pub fn div_rem(&self, divisor: &Big) -> (Big, Big) {
        if divisor.is_zero() {
