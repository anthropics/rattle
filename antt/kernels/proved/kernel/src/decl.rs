
































        has_levels(c, levels(d) + 1);
        return elim_type(d, k);
        return former_type(d, k);
    assert!(!is_none(kid(c, 0)));
    assert!(tag(c) == PATHCON);
    aux(c) as usize
    aux(kid(c, 2)) as usize
    aux(kid(d, 0))
    aux(kid(d, 5)) == 1
    aux(kid(d, 6)) == 1
    has_levels(c, levels(d));
    if tag(c) == DATA {
    if tag(c) == ELIM {
    kid(c, 10)
    kid(c, 11)
    kid(c, 3)
    kid(c, 5)
    kid(c, 6)
    kid(c, 7)
    kid(c, 8)
    kid(c, 9)
    kid(d, 7)
    kid(d, 9)
    kid(kid(c, 0), j)
    kid(kid(c, 12), j)
    kid(kid(d, 4), c)
    kid(kid(kid(d, 8), k), 0)
    kid(kid(kid(d, 8), k), 1)
    kid(kid(kid(d, 8), k), 2)
    kid(r, 5)
    kid(r, 6)
    len(kid(c, 0))
    len(kid(d, 2))
    len(kid(d, 3))
    len(kid(d, 4))
    len(kid(field, 0)) == 0 && len(kid(field, 1)) == 0
    len(kid(kid(d, 3), k))
    let k = (aux(c) % PAIR) as usize;
    np(d) + ns(d) + nc(d)
    path_type(con(d, k))
    want(dims(con(d, k)) != 0, CONSTRUCTOR_ARITY);
    want(len(kid(c, 0)) as u64 == n, LEVEL_ARITY)
    }
    }
#[inline(always)]
#[inline(always)]
#[inline(always)]
#[inline(always)]
#[inline(always)]
#[inline(always)]
#[inline(always)]
#[inline(always)]
#[inline(always)]
#[inline(always)]
#[inline(always)]
#[inline(always)]
#[inline(always)]
#[inline(always)]
#[inline(always)]
#[inline(always)]
#[inline(always)]
#[inline(always)]
#[inline(always)]
#[inline(always)]
#[inline(always)]
#[inline(always)]
#[inline(always)]
#[inline(always)]
#[inline(always)]
#[inline(always)]
#[inline(always)]
#[inline(always)]
#[inline(always)]
#[inline(always)]
#[inline(always)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//!
//!
//! ```
//! ```text
//! con     aux sort      [[fields], [target indices], NAT dimensions, [faces], [their terms]]
//! data    aux id        [NAT number of levels, UNIV, [parameters], [[indices] of each sort], [constructors]]
//! derive.rs makes of that the one tree `d` that stands in the table, with a row `c` for each constructor. Its texts are those of
//! field   aux 0 [type], or aux 1 + sort [[domains], [indices]]
//! record  aux id        [NAT number of levels, UNIV, [parameters], [NAT labels], [fields]]
//! The layout of declarations. All brackets are LIST nodes. The loader hands over, with texts numbered as on the wire:
//! the proof's rules at variables, under the declaration's levels.
/// `(x̄ : fields) → X p̄ ē`, under the parameters.
/// `bdryAt`, under the parameters, the fields and the dimensions.
/// `conObligation`, closed.
/// `elimTy`, closed, with one more level.
/// `fieldsTy p`, a TUPLETY under the tuple p.
/// `formerTy`, closed.
/// `indexTy k p`, under the tuple p.
/// `paramTy`, closed.
/// `pathConTy`, closed.
/// `pis (envTele κ) (univ 0)`, closed, with one more level.
/// `target p x`, under the tuples p and x.
/// A LIST of NAT: 1 where G1 composes the field by `com`, else 0.
/// A recursive field has neither domain nor index.
/// As the loader wrote it: its aux is 0, or 1 + the sort of a recursive field.
/// Its RECTY, under the parameters.
/// Of a record too.
/// Of a record too.
/// Of a record: its closed type.
/// Of a recursive field x: `λ ȳ. F ē (x ȳ)`, under the parameters, all fields, and F, the eliminator of x's sort at its shared arguments.
/// Parameters, motives and methods.
/// The type of a DATA, ELIM or PATHCON constant of the declaration, which has its number of levels.
/// Under the dimensions; BOT just if there is no face.
pub fn boundary(c: T) -> T {
pub fn com_marks(c: T) -> T {
pub fn con(d: T, c: usize) -> T {
pub fn con_text(c: T) -> T {
pub fn constant_type(d: T, c: T) -> T {
pub fn dims(c: T) -> usize {
pub fn elim_type(d: T, k: usize) -> T {
pub fn face(c: T) -> T {
pub fn field(c: T, j: usize) -> T {
pub fn fields_type(c: T) -> T {
pub fn former_type(d: T, k: usize) -> T {
pub fn has_levels(c: T, n: u64) {
pub fn hypothesis(c: T, j: usize) -> T {
pub fn index_type(d: T, k: usize) -> T {
pub fn is_closed(d: T) -> bool {
pub fn is_plain(d: T) -> bool {
pub fn is_simple(field: T) -> bool {
pub fn levels(d: T) -> u64 {
pub fn methods_obligation(d: T) -> T {
pub fn nc(d: T) -> usize {
pub fn ne(d: T) -> usize {
pub fn nf(c: T) -> usize {
pub fn ni(d: T, k: usize) -> usize {
pub fn np(d: T) -> usize {
pub fn ns(d: T) -> usize {
pub fn obligation(c: T) -> T {
pub fn param_type(d: T) -> T {
pub fn path_type(c: T) -> T {
pub fn record_fields(r: T) -> T {
pub fn record_former(r: T) -> T {
pub fn sort(c: T) -> usize {
pub fn target(c: T) -> T {
use crate::prelude::*;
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
