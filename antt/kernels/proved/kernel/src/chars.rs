// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The operations on texts, as vectors of scalar values. Places count bytes of UTF-8.
use crate::numeral::*;
use crate::prelude::*;

#[inline(always)]
pub fn is_scalar(c: u64) -> bool {
    c < 55296 || (57343 < c && c < 1114112)
}

pub fn all_scalar(s: &Vec<u64>) {
    let mut i = 0;
    while i < s.len() {
        want(is_scalar(s[i]), INVALID_LITERAL);
        i += 1;
    }
}

pub fn width(c: u64) -> u64 {
    if c < 128 {
        1
    } else if c < 2048 {
        2
    } else if c < 65536 {
        3
    } else {
        4
    }
}

pub fn bytes(s: &Vec<u64>) -> u64 {
    let mut n = 0;
    let mut i = 0;
    while i < s.len() {
        n += width(s[i]);
        i += 1;
    }
    n
}

pub fn append(s: &mut Vec<u64>, t: &Vec<u64>) {
    let mut i = 0;
    while i < t.len() {
        s.push(t[i]);
        i += 1;
    }
}

pub fn compare(s: &Vec<u64>, t: &Vec<u64>) -> u64 {
    let mut i = 0;
    while i < s.len() {
        if i >= t.len() {
            return 2;
        }
        if s[i] != t[i] {
            return order(s[i], t[i]);
        }
