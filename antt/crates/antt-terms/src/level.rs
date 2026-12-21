// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Universe levels: prenex level parameters on
//! definitions, level expressions `n | α + n | ℓ ⊔ ℓ`, no `Level` type, no `ω` in user hands
//! (`docs/kernel/core.md`, "Universes").
//!
//! A level is kept in *saturated max-plus normal form*
//!
//! ```text
//!     max(n, α₁ + n₁, …, αₖ + nₖ)        n ≥ nᵢ for every i;  α₁ < … < αₖ
//! ```
//!
//! — the representation of Kovács's `simple-univ-poly` experiment (elaboration-zoo,
//! `experiments/simple-univ-poly/Main.hs`, `VFinLevel`), with the constant additionally saturated
//! upward so that it dominates every offset. Saturation is what makes *structural* equality
//! complete for the intended semantics (levels are natural numbers, a parameter ranges over
//! all of them, `⊔` is `max`): evaluating two equal levels at ᾱ = 0 shows their constants
//! agree, and letting one αᵢ alone grow shows it occurs on both sides with the same offset.
//! Hence `1 ⊔ (α+1)` and `α+1` are the same `Level` value and `Type (1 ⊔ (α+1)) ≡ Type (α+1)`
//! holds by `==`.
//!
//! Arithmetic is bounded, and the bounds are arranged so that no honest input meets them and
//! no input at all can wrap around (a wrapped level would be a universe cycle). Every level
//! occurring in a term must be *small* — constant at most [`Level::INPUT_MAX`] = 2²⁴, checked
//! at every `Type ℓ` and `c{ℓ̄}` ([`Level::is_small`]; `ErrorKind::LevelTooLarge`).
//! Storage is `u64`, and every operation that raises a level is checked against [`Level::LIMIT`] = 2⁶².
//!
//! This module is the only place that knows the representation.

use crate::inline_buf::InlineBuf;
use std::fmt;

/// A prenex level parameter of the enclosing definition, by position: in
/// `def f {α β} : …`, `α` is `LevelParam(0)` and `β` is `LevelParam(1)`.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct LevelParam(pub u32);

/// A universe level in saturated max-plus normal form (module documentation).
///
/// Equality, hashing and `Debug` are those of `(constant, summands)` — the normal form — however
/// the summands happen to be stored (inline while short, and not canonically: see `Params` below).
#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub struct Level {
    /// `n`; invariant: `constant >= offset` for every entry of `params`.
    constant: u64,
    /// `(αᵢ, nᵢ)`, strictly increasing in `αᵢ`.
    params: Params,
}

/// Summands a [`Level`] holds inline; a longer list is heap-allocated. One covers the commonest
/// levels — a constant, a single parameter — at one word over a bare vector.
const INLINE_PARAMS: usize = 1;

/// The summand list of a [`Level`].
type Params = InlineBuf<(LevelParam, u64), INLINE_PARAMS>;

/// The filler for a summand buffer's unused inline slots (never read).
const NO_PARAM: (LevelParam, u64) = (LevelParam(0), 0);

impl Level {
    /// The normal form's summands: the constant `n` and the `(αᵢ, nᵢ)`, increasing in `αᵢ`, each
    /// `nᵢ ≤ n` (module documentation). Read-only; for a solver of level equations outside the
    /// kernel (the elaborator's level metavariables are parameters past the declaration's own).
    pub fn summands(&self) -> (u64, &[(LevelParam, u64)]) {
        (self.constant, &*self.params)
    }

    /// `max(n, αᵢ + nᵢ, …)` from its summands, saturating the constant upward so the result is in
    /// normal form whatever the input (`n` is raised to dominate every offset; duplicate or
    /// unordered parameters are merged by `⊔`). `None` past [`Level::LIMIT`]. The inverse of
    /// [`Level::summands`] on normal forms.
    pub fn from_summands(n: u64, params: &[(LevelParam, u64)]) -> Option<Level> {
        if n > Level::LIMIT || params.iter().any(|&(_, k)| k > Level::LIMIT) {
            return None;
        }
        let mut out = Level {
            constant: n,
            params: Params::new(NO_PARAM),
        };
        for &(a, k) in params {
            out.raise_to(&Level {
                constant: k,
                params: Params::with_first((a, k)),
            });
        }
        Some(out)
    }

    /// The level whose NORMAL-FORM summands are `(n, params)` — the inverse of
    /// [`Level::summands`] with nothing re-normalized: for the term arena reading back a level it
    /// stored itself (`syntax.rs`, the shared level payloads). The invariant is asserted.
    pub(crate) fn from_normal_summands(
        n: u64,
        summands: impl ExactSizeIterator<Item = (LevelParam, u64)>,
    ) -> Level {
        let mut params = Params::with_capacity(summands.len(), NO_PARAM);
        summands.for_each(|p| params.push(p));
        assert!(
            params.windows(2).all(|w| w[0].0 < w[1].0) && params.iter().all(|&(_, k)| k <= n),
            "from_normal_summands: not a normal form: {n} {params:?}"
        );
        Level {
            constant: n,
            params,
        }
    }

    /// The literal level `n`.
    pub fn constant(n: u32) -> Level {
        Level {
            constant: u64::from(n),
            params: Params::new(NO_PARAM),
        }
    }

    /// `α + n` — in normal form `max(n, α + n)`, which is the same function of `α ∈ ℕ`.
    pub fn param(alpha: LevelParam, n: u32) -> Level {
        Level {
            constant: u64::from(n),
            params: Params::with_first((alpha, u64::from(n))),
        }
    }

    /// `ℓ₁ ⊔ ℓ₂`: pointwise maximum. Saturation is preserved because each side's constant already
    /// dominates that side's offsets.
    pub fn max(&self, other: &Level) -> Level {
        let (ps, qs) = (&*self.params, &*other.params);
        // at most as long as both lists together and usually no longer than the longer one:
        // start inline and let `push` spill, rather than reserve for the bound
        let mut params = Params::new(NO_PARAM);
        let (mut i, mut j) = (0, 0);
        while i < ps.len() || j < qs.len() {
            match (ps.get(i), qs.get(j)) {
                (Some(&(a, m)), Some(&(b, n))) if a == b => {
                    params.push((a, m.max(n)));
                    i += 1;
                    j += 1;
                }
                (Some(&(a, m)), Some(&(b, _))) if a < b => {
                    params.push((a, m));
                    i += 1;
                }
                (Some(_), Some(&(b, n))) | (None, Some(&(b, n))) => {
                    params.push((b, n));
                    j += 1;
                }
                (Some(&(a, m)), None) => {
                    params.push((a, m));
                    i += 1;
                }
                (None, None) => unreachable!(),
            }
        }
        Level {
            constant: self.constant.max(other.constant),
            params,
        }
    }

    /// `self := self ⊔ other`. Where `other`'s parameters all come after `self`'s they are appended, so a join in increasing order costs its length.
    pub fn raise_to(&mut self, other: &Level) {
        match (self.params.last(), other.params.first()) {
            (Some(last), Some(first)) if last.0 >= first.0 => *self = self.max(other),
            _ => {
                other.params.iter().for_each(|&p| self.params.push(p));
                self.constant = self.constant.max(other.constant);
            }
        }
    }

    /// `ℓ + n`. `None` past [`Level::LIMIT`].
    pub fn plus(&self, n: u32) -> Option<Level> {
        self.shift(u64::from(n))
    }

    /// The arithmetic bound: every constant and offset stays at or below this (module doc).
    pub const LIMIT: u64 = 1 << 62;

    /// The input bound: a level written in a term must have constant (hence, by saturation,
    /// every offset) at most this. 2²⁴ universes are more than anyone writes, and small enough
    /// that compounding through any chain of definitions stays far below [`Level::LIMIT`].
    pub const INPUT_MAX: u64 = 1 << 24;

    /// Whether this level is small enough to appear in a term ([`Level::INPUT_MAX`]).
    pub fn is_small(&self) -> bool {
        self.constant <= Level::INPUT_MAX
    }

    fn shift(&self, k: u64) -> Option<Level> {
        let add = |n: u64| n.checked_add(k).filter(|&m| m <= Level::LIMIT);
        let constant = add(self.constant)?;
        let ps = &*self.params;
        let mut params = Params::with_capacity(ps.len(), NO_PARAM);
        for &(a, n) in ps {
            params.push((a, add(n)?));
        }
        Some(Level { constant, params })
    }

    /// Whether every parameter mentioned is among the first `count` — i.e. the level is well-scoped
    /// in a definition with `count` prenex parameters.
    pub fn params_below(&self, count: u32) -> bool {
        self.params.iter().all(|&(LevelParam(a), _)| a < count)
    }
}
