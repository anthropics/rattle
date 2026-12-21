// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The state of a task, and short ways to make nodes.
use crate::advice::Advice;
use crate::prelude::*;
use store::{Heap, Memo, give, mk, mk_marked, take};

pub struct M {
    pub h: Heap,
    pub memo: Memo,
    pub adv: Advice,
}

#[inline(always)]
pub fn is_none(t: T) -> bool {
    tag(t) == NONE
}

#[inline(always)]
pub fn node(m: &mut M, tag: u8, aux: u64, kids: &[T]) -> T {
    mk(&mut m.h, tag, aux, kids)
}

#[inline(always)]
pub fn mk0(m: &mut M, tag: u8, aux: u64) -> T {
    let kids: [T; 0] = [];
    mk(&mut m.h, tag, aux, &kids)
}

#[inline(always)]
pub fn mk1(m: &mut M, tag: u8, aux: u64, a: T) -> T {
    let kids: [T; 1] = [a];
    mk(&mut m.h, tag, aux, &kids)
}

#[inline(always)]
pub fn mk2(m: &mut M, tag: u8, aux: u64, a: T, b: T) -> T {
    let kids: [T; 2] = [a, b];
    mk(&mut m.h, tag, aux, &kids)
}

#[inline(always)]
pub fn mk3(m: &mut M, tag: u8, aux: u64, a: T, b: T, c: T) -> T {
    let kids: [T; 3] = [a, b, c];
    mk(&mut m.h, tag, aux, &kids)
}

#[inline(always)]
pub fn mk4(m: &mut M, tag: u8, aux: u64, a: T, b: T, c: T, d: T) -> T {
    let kids: [T; 4] = [a, b, c, d];
    mk(&mut m.h, tag, aux, &kids)
}

#[inline(always)]
pub fn mk5(m: &mut M, tag: u8, aux: u64, a: T, b: T, c: T, d: T, e: T) -> T {
    let kids: [T; 5] = [a, b, c, d, e];
    mk(&mut m.h, tag, aux, &kids)
}

#[inline(always)]
pub fn mk6(m: &mut M, tag: u8, aux: u64, a: T, b: T, c: T, d: T, e: T, f: T) -> T {
    let kids: [T; 6] = [a, b, c, d, e, f];
    mk(&mut m.h, tag, aux, &kids)
}

