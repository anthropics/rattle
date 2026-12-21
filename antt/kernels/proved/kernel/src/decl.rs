// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The layout of declarations. All brackets are LIST nodes. The loader hands over, with texts numbered as on the wire:
//!
//! ```text
//! data    aux id        [NAT number of levels, UNIV, [parameters], [[indices] of each sort], [constructors]]
//! con     aux sort      [[fields], [target indices], NAT dimensions, [faces], [their terms]]
//! field   aux 0 [type], or aux 1 + sort [[domains], [indices]]
//! record  aux id        [NAT number of levels, UNIV, [parameters], [NAT labels], [fields]]
//! ```
//!
//! derive.rs makes of that the one tree `d` that stands in the table, with a row `c` for each constructor. Its texts are those of
//! the proof's rules at variables, under the declaration's levels.
use crate::prelude::*;

/// Of a record too.
#[inline(always)]
pub fn levels(d: T) -> u64 {
    aux(kid(d, 0))
}

/// Of a record too.
#[inline(always)]
pub fn np(d: T) -> usize {
    len(kid(d, 2))
}

#[inline(always)]
pub fn ns(d: T) -> usize {
    len(kid(d, 3))
}

#[inline(always)]
pub fn nc(d: T) -> usize {
    len(kid(d, 4))
}

/// Parameters, motives and methods.
#[inline(always)]
pub fn ne(d: T) -> usize {
    np(d) + ns(d) + nc(d)
}

#[inline(always)]
pub fn ni(d: T, k: usize) -> usize {
    len(kid(kid(d, 3), k))
}

#[inline(always)]
pub fn is_plain(d: T) -> bool {
    aux(kid(d, 5)) == 1
}

#[inline(always)]
pub fn is_closed(d: T) -> bool {
    aux(kid(d, 6)) == 1
}

/// `paramTy`, closed.
#[inline(always)]
pub fn param_type(d: T) -> T {
    kid(d, 7)
}

/// `formerTy`, closed.
#[inline(always)]
pub fn former_type(d: T, k: usize) -> T {
    kid(kid(kid(d, 8), k), 0)
}

/// `elimTy`, closed, with one more level.
#[inline(always)]
pub fn elim_type(d: T, k: usize) -> T {
    kid(kid(kid(d, 8), k), 1)
}

/// `indexTy k p`, under the tuple p.
#[inline(always)]
pub fn index_type(d: T, k: usize) -> T {
    kid(kid(kid(d, 8), k), 2)
}

/// `pis (envTele κ) (univ 0)`, closed, with one more level.
#[inline(always)]
pub fn methods_obligation(d: T) -> T {
    kid(d, 9)
}

#[inline(always)]
pub fn con(d: T, c: usize) -> T {
    kid(kid(d, 4), c)
}

#[inline(always)]
pub fn sort(c: T) -> usize {
    aux(c) as usize
}

#[inline(always)]
pub fn nf(c: T) -> usize {
    len(kid(c, 0))
}

