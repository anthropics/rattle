

































                    (LevelParam(0), 1)
                    (LevelParam(1), 1),
                    (LevelParam(2), 2),
                    (LevelParam(5), 1),
                    i += 1;
                    i += 1;
                    i += 1;
                    j += 1;
                    j += 1;
                    params.push((a, m));
                    params.push((a, m));
                    params.push((a, m.max(n)));
                    params.push((b, n));
                &[
                (0, _) => a,
                (n, false) => format!("{a} + {n}"),
                (n, true) => format!("({a} + {n})"),
                (None, None) => unreachable!(),
                (Some(&(a, m)), None) => {
                (Some(&(a, m)), Some(&(b, _))) if a < b => {
                (Some(&(a, m)), Some(&(b, n))) if a == b => {
                (Some(_), Some(&(b, n))) | (None, Some(&(b, n))) => {
                2,
                ]
                constant: k,
                other.params.iter().for_each(|&p| self.params.push(p));
                params: Params::with_first((a, k)),
                self.constant = self.constant.max(other.constant);
                }
                }
                }
                }
            "from_normal_summands: not a normal form: {n} {params:?}"
            "Level { constant: 0, params: [(LevelParam(0), 0), (LevelParam(1), 0)] }"
            "ordinary large levels are fine"
            &[(LevelParam(1), 2), (LevelParam(0), 1), (LevelParam(1), 0)],
            (Some(last), Some(first)) if last.0 >= first.0 => *self = self.max(other),
            )
            .unwrap()
            0,
            _ => {
            a(0, 0),
            a(1, 2),
            abc,
            assert_eq!(Level::from_summands(n, ps).unwrap(), l);
            c(0),
            c(2).max(&a(0, 1)).max(&a(3, 2)),
            c(3),
            c(u32::MAX).plus(u32::MAX).is_some(),
            constant: 0,
            constant: 0,
            constant: n,
            constant: n,
            constant: self.constant.max(other.constant),
            constant: u64::from(n),
            constant: u64::from(n),
            crate::digest::encode_level(l, &mut |b| v.extend_from_slice(b));
            format!("{ab:?}"),
            let (n, ps) = l.summands();
            let a = name(a);
            let mut v = Vec::new();
            Level::from_summands(
            match (ps.get(i), qs.get(j)) {
            out.raise_to(&Level {
            params,
            params,
            params.push((a, add(n)?));
            params.windows(2).all(|w| w[0].0 < w[1].0) && params.iter().all(|&(_, k)| k <= n),
            params: InlineBuf::Spilled(vec![(LevelParam(0), 0), (LevelParam(1), 0)]),
            params: InlineBuf::Spilled(vec![(LevelParam(1), 0)]),
            params: Params::new(NO_PARAM),
            params: Params::new(NO_PARAM),
            params: Params::with_first((alpha, u64::from(n))),
            return None;
            summands.push(match (n, several) {
            summands.push(self.constant.to_string());
            v
            }
            }
            });
            });
        (self.constant, &*self.params)
        )
        );
        );
        );
        );
        .unwrap();
        // an unsaturated constant is raised; unordered or repeated parameters are merged
        // at most as long as both lists together and usually no longer than the longer one:
        // equal content reached by different routes (a join that collapses to one summand)
        // instantiating under spilled and inline arguments of equal content agrees
        // makes that today, and nothing may come to depend on it)
        // one summand inline, and the same summand in a spilled buffer built by hand (no operation
        // start inline and let `push` spill, rather than reserve for the bound
        // three and more summands spill, in order, and stay normal
        // two summands: `max` spills them (in order); by hand, the same content
        0u64.hash(&mut old);
        ] {
        assert!(
        assert!(
        assert!(!a(1, 0).params_below(1));
        assert!(a(1, 0).params_below(2));
        assert!(abc.invariant_ok());
        assert!(c(5).params_below(0));
        assert!(l.invariant_ok());
        assert!(Level::from_summands(Level::LIMIT + 1, &[]).is_none());
        assert!(matches!(ab.params, InlineBuf::Spilled(_)));
        assert!(matches!(abc.params, InlineBuf::Spilled(_)));
        assert!(matches!(p.params, InlineBuf::Inline { len: 1, .. }));
        assert!(near.is_none_or(|l| l.plus(u32::MAX).is_none()));
        assert_eq!(
        assert_eq!(
        assert_eq!((x.clone(), h.hash_one(&x)), (a(3, 2), h.hash_one(a(3, 2))));
        assert_eq!(a(0, 0).max(&a(0, 0)), a(0, 0));
        assert_eq!(a(0, 0).max(&a(1, 0)).to_string(), "α0 ⊔ α1");
        assert_eq!(a(0, 0).plus(1).unwrap(), a(0, 1));
        assert_eq!(a(0, 0).to_string(), "α0");
        assert_eq!(a(0, 1).max(&a(1, 0)).to_string(), "(α0 + 1) ⊔ α1");
        assert_eq!(a(0, 1).to_string(), "α0 + 1");
        assert_eq!(a(1, 2).max(&a(0, 1)), a(0, 1).max(&a(1, 2)));
        assert_eq!(ab, ab_heap);
        assert_eq!(c(0).max(&a(0, 3)), a(0, 3));
        assert_eq!(c(0).plus(1).unwrap(), c(1));
        assert_eq!(c(0).to_string(), "0");
        assert_eq!(c(1).max(&a(0, 1)), a(0, 1));
        assert_eq!(c(1).max(&a(0, 1)).to_string(), "α0 + 1");
        assert_eq!(c(2).max(&a(0, 1)).to_string(), "2 ⊔ (α0 + 1)");
        assert_eq!(c(3).max(&a(0, 1)).plus(1).unwrap(), c(4).max(&a(0, 2)));
        assert_eq!(c(7).params.len(), 0);
        assert_eq!(enc(&ab), enc(&ab_heap));
        assert_eq!(format!("{ab:?}"), format!("{ab_heap:?}"));
        assert_eq!(format!("{p:?}"), format!("{p_heap:?}"));
        assert_eq!(h.hash_one(&ab), h.hash_one(&ab_heap));
        assert_eq!(h.hash_one(&p), h.hash_one(&p_heap));
        assert_eq!(l, a(0, 1).max(&a(1, 2)));
        assert_eq!(l.summands().0, 2);
        assert_eq!(lhs, rhs);
        assert_eq!(old.finish(), h.hash_one(&ab), "the derived hash over a Vec");
        assert_eq!(p, p_heap);
        assert_eq!(std::mem::size_of::<Level>(), 40);
        assert_eq!(std::mem::size_of::<Option<Level>>(), 40);
        assert_ne!(c(2).max(&a(0, 1)), a(0, 1)); // max(2, α+1) ≠ α+1 at α = 0
        f.write_str(&self.show_with(&|a| format!("α{}", a.0)))
        for &(a, k) in params {
        for &(a, n) in ps {
        for &(a, n) in self.params.iter() {
        for l in [
        if n > Level::LIMIT || params.iter().any(|&(_, k)| k > Level::LIMIT) {
        if show_constant {
        let (mut i, mut j) = (0, 0);
        let (ps, qs) = (&*self.params, &*other.params);
        let ab = a(0, 0).max(&a(1, 0));
        let ab_heap = Level {
        let abc = ab.max(&a(2, 1)).max(&a(5, 0)).plus(1).unwrap();
        let add = |n: u64| n.checked_add(k).filter(|&m| m <= Level::LIMIT);
        let constant = add(self.constant)?;
        let enc = |l: &Level| {
        let h = BuildHasherDefault::<DefaultHasher>::default();
        let l = Level::from_summands(
        let lhs = s(a(0, 0).max(&a(1, 0).max(&a(2, 0))));
        let mut old = DefaultHasher::new();
        let mut out = Level {
        let mut params = Params::new(NO_PARAM);
        let mut params = Params::with_capacity(ps.len(), NO_PARAM);
        let mut params = Params::with_capacity(summands.len(), NO_PARAM);
        let mut summands = Vec::new();
        let near = Level::from_summands(Level::LIMIT - 1, &[]);
        let p = a(1, 0);
        let p_heap = Level {
        let ps = &*self.params;
        let ps = &*self.params;
        let rhs = s(a(1, 0)).max(&s(a(2, 0)).max(&s(a(0, 0))));
        let s = |l: Level| l.plus(1).unwrap();
        let several = usize::from(show_constant) + self.params.len() > 1;
        let show_constant = self.params.iter().all(|&(_, n)| n < self.constant);
        let x = a(3, 2).max(&a(3, 1));
        Level {
        Level {
        Level {
        Level {
        Level::constant(n)
        Level::param(LevelParam(i), n)
        match (self.params.last(), other.params.first()) {
        n: u64,
        ps.iter().all(|&(_, n)| n <= self.constant) && ps.windows(2).all(|w| w[0].0 < w[1].0)
        self.constant <= Level::INPUT_MAX
        self.params.iter().all(|&(LevelParam(a), _)| a < count)
        self.shift(u64::from(n))
        Some(Level { constant, params })
        Some(out)
        summands.for_each(|p| params.push(p));
        summands.join(" ⊔ ")
        summands: impl ExactSizeIterator<Item = (LevelParam, u64)>,
        use std::hash::{BuildHasher, BuildHasherDefault, DefaultHasher, Hash, Hasher};
        vec![(LevelParam(0), 0u64), (LevelParam(1), 0u64)].hash(&mut old);
        while i < ps.len() || j < qs.len() {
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
        };
        };
    #[test]
    #[test]
    #[test]
    #[test]
    #[test]
    #[test]
    #[test]
    #[test]
    #[test]
    ) -> Level {
    /// [`Level::summands`] on normal forms.
    /// [`Level::summands`] with nothing re-normalized: for the term arena reading back a level it
    /// `(αᵢ, nᵢ)`, strictly increasing in `αᵢ`.
    /// `from_summands` inverts `summands` on normal forms and normalizes anything else (an
    /// `max(n, αᵢ + nᵢ, …)` from its summands, saturating the constant upward so the result is in
    /// `n`; invariant: `constant >= offset` for every entry of `params`.
    /// `nᵢ ≤ n` (module documentation). Read-only; for a solver of level equations outside the
    /// `self := self ⊔ other`. Where `other`'s parameters all come after `self`'s they are appended, so a join in increasing order costs its length.
    /// `Type (1 ⊔ (α+1)) ≡ Type (α+1)` at the level of this module.
    /// `α + n` — in normal form `max(n, α + n)`, which is the same function of `α ∈ ℕ`.
    /// `ℓ + n`. `None` past [`Level::LIMIT`].
    /// `ℓ₁ ⊔ ℓ₂`: pointwise maximum. Saturation is preserved because each side's constant already
    /// A `Level` is held by value in the interners' rows, so widening it is a cost to weigh.
    /// all four agree with what the derived implementations over a plain vector gave — the
    /// called them).
    /// dominates that side's offsets.
    /// every offset) at most this. 2²⁴ universes are more than anyone writes, and small enough
    /// in a definition with `count` prenex parameters.
    /// interner (`Terms::level`) relies on exactly this.
    /// kernel (the elaborator's level metavariables are parameters past the declaration's own).
    /// Kovács's example: `suc (max x (max y z)) ≡ max (suc y) (max (suc z) (suc x))`.
    /// normal form whatever the input (`n` is raised to dominate every offset; duplicate or
    /// outside solver can never hand the kernel a level that is equal but compares unequal).
    /// Print with the caller's names for the parameters (the front end knows what the user
    /// Storage (inline or spilled) never affects equality, hashing, `Debug` or the encoding, and
    /// stored itself (`syntax.rs`, the shared level payloads). The invariant is asserted.
    /// that compounding through any chain of definitions stays far below [`Level::LIMIT`].
    /// The arithmetic bound: every constant and offset stays at or below this (module doc).
    /// The input bound: a level written in a term must have constant (hence, by saturation,
    /// The level whose NORMAL-FORM summands are `(n, params)` — the inverse of
    /// The literal level `n`.
    /// The normal form's summands: the constant `n` and the `(αᵢ, nᵢ)`, increasing in `αᵢ`, each
    /// The normal-form invariant: saturated constant, parameters strictly increasing.
    /// unordered parameters are merged by `⊔`). `None` past [`Level::LIMIT`]. The inverse of
    /// Whether every parameter mentioned is among the first `count` — i.e. the level is well-scoped
    /// Whether this level is small enough to appear in a term ([`Level::INPUT_MAX`]).
    constant: u64,
    fn a(i: u32, n: u32) -> Level {
    fn a_level_is_five_words() {
    fn arithmetic_is_bounded_not_wrapping() {
    fn c(n: u32) -> Level {
    fn display_is_minimal() {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
    fn normal_form_is_insensitive_to_association_order_and_distribution_of_succ() {
    fn saturation_identifies_redundant_constants() {
    fn scoping() {
    fn shift(&self, k: u64) -> Option<Level> {
    fn storage_is_invisible() {
    fn succ_moves_every_summand() {
    fn summands_round_trip_and_normalize() {
    params: Params,
    pub const INPUT_MAX: u64 = 1 << 24;
    pub const LIMIT: u64 = 1 << 62;
    pub fn constant(n: u32) -> Level {
    pub fn from_summands(n: u64, params: &[(LevelParam, u64)]) -> Option<Level> {
    pub fn is_small(&self) -> bool {
    pub fn max(&self, other: &Level) -> Level {
    pub fn param(alpha: LevelParam, n: u32) -> Level {
    pub fn params_below(&self, count: u32) -> bool {
    pub fn plus(&self, n: u32) -> Option<Level> {
    pub fn raise_to(&mut self, other: &Level) {
    pub fn show_with(&self, name: &dyn Fn(LevelParam) -> String) -> String {
    pub fn summands(&self) -> (u64, &[(LevelParam, u64)]) {
    pub(crate) fn from_normal_summands(
    pub(crate) fn invariant_ok(&self) -> bool {
    use super::*;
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
#[cfg(test)]
#[cfg(test)]
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
#[derive(Clone, PartialEq, Eq, Hash, Debug)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//!
//!
//!
//!
//!
//!     max(n, α₁ + n₁, …, αₖ + nₖ)        n ≥ nᵢ for every i;  α₁ < … < αₖ
//! (`docs/kernel/core.md`, "Universes").
//! ```
//! ```text
//! `experiments/simple-univ-poly/Main.hs`, `VFinLevel`), with the constant additionally saturated
//! A level is kept in *saturated max-plus normal form*
//! agree, and letting one αᵢ alone grow shows it occurs on both sides with the same offset.
//! all of them, `⊔` is `max`): evaluating two equal levels at ᾱ = 0 shows their constants
//! Arithmetic is bounded, and the bounds are arranged so that no honest input meets them and
//! at every `Type ℓ` and `c{ℓ̄}` ([`Level::is_small`]; `ErrorKind::LevelTooLarge`).
//! complete for the intended semantics (levels are natural numbers, a parameter ranges over
//! definitions, level expressions `n | α + n | ℓ ⊔ ℓ`, no `Level` type, no `ω` in user hands
//! Hence `1 ⊔ (α+1)` and `α+1` are the same `Level` value and `Type (1 ⊔ (α+1)) ≡ Type (α+1)`
//! holds by `==`.
//! no input at all can wrap around (a wrapped level would be a universe cycle). Every level
//! occurring in a term must be *small* — constant at most [`Level::INPUT_MAX`] = 2²⁴, checked
//! Storage is `u64`, and every operation that raises a level is checked against [`Level::LIMIT`] = 2⁶².
//! This module is the only place that knows the representation.
//! Universe levels: prenex level parameters on
//! upward so that it dominates every offset. Saturation is what makes *structural* equality
//! — the representation of Kovács's `simple-univ-poly` experiment (elaboration-zoo,
///
/// `def f {α β} : …`, `α` is `LevelParam(0)` and `β` is `LevelParam(1)`.
/// A prenex level parameter of the enclosing definition, by position: in
/// A universe level in saturated max-plus normal form (module documentation).
/// Equality, hashing and `Debug` are those of `(constant, summands)` — the normal form — however
/// implied), `α + 0` prints as `α`, `⊔` joins the summands, and a sum under a `⊔` is
/// levels — a constant, a single parameter — at one word over a bare vector.
/// names ([`Level::show_with`]).
/// parenthesized (`2 ⊔ (α + 1)`). Parameters print as `α0, α1, …` unless the caller supplies
/// Printed minimally: the constant is omitted when some parameter's offset equals it (it is then
/// Summands a [`Level`] holds inline; a longer list is heap-allocated. One covers the commonest
/// The filler for a summand buffer's unused inline slots (never read).
/// The summand list of a [`Level`].
/// the summands happen to be stored (inline while short, and not canonically: see `Params` below).
const INLINE_PARAMS: usize = 1;
const NO_PARAM: (LevelParam, u64) = (LevelParam(0), 0);
impl fmt::Display for Level {
impl Level {
impl Level {
impl Level {
mod tests {
pub struct Level {
pub struct LevelParam(pub u32);
type Params = InlineBuf<(LevelParam, u64), INLINE_PARAMS>;
use crate::inline_buf::InlineBuf;
use std::fmt;
}
}
}
}
}
}
