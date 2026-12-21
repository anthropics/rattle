// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Two values that spell one term, found with no node made: their closures may be cut in other places.
use crate::level;
use crate::prelude::*;

/// A text inside the value `of`, under so many of its binders.
pub struct Place {
    pub of: T,
    pub text: T,
    pub under: usize,
}

#[inline(always)]
fn start(v: T) -> Place {
    Place {
        of: v,
        text: text(v),
        under: 0,
    }
}

/// Kid `i`, which is under `more` binders more; or the value that it stands for.
#[inline(always)]
fn down(p: &Place, i: usize, more: usize) -> Place {
    let (t, under) = (kid(p.text, i), p.under + more);
    if tag(t) == BVAR && aux(t) as usize >= under {
        start(captured(p.of, aux(t) as usize - under))
    } else if under == 0 && !is_closure(p.of) {
        start(t)
    } else {
        Place {
            of: p.of,
            text: t,
            under,
        }
    }
}

#[inline(always)]
fn levels(v: T) -> T {
    if is_closure(v) { kid(v, 1) } else { none() }
}

#[inline(always)]
fn at_sight(p: &Place, q: &Place) -> bool {
    if !same(p.text, q.text) {
        false
    } else if closed(p.text) {
        !has_params(p.text) || same(levels(p.of), levels(q.of))
    } else if tag(p.text) == BVAR {
        (aux(p.text) as usize) < p.under && (aux(p.text) as usize) < q.under
    } else {
        same(p.of, q.of) && p.under == q.under
    }
}

