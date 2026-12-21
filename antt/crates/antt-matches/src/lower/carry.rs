// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Carrying forward (9.2), and the telescopic equations that it is stated along (5.1).
//!
//! Let `(y₁ : I₁) … (y_j : I_j)` be X's index telescope, s̄ and t̄ two instances of it. The equations are
//! `e_k : Id I_k[t̄_{<k}] ŝ_k t_k`: each stands at the type of the side that `Id` spells second, and the
//! side spelled first is carried into that type along the equations of the positions on which I_k
//! rests (2.8). `car(F ; v)` takes `v : F[s̄]` to `F[t̄]`, by J on the first equation outermost.
//!
//! Every carrying is by J (9.1). `Prim.tr` is never emitted.

use crate::deriv::DataHead;
use crate::sem::{Ask, Bound, Hint, JForm, Lv, Sem, Tele, TeleOf, Tm, Types, V};

use super::{apply, lam_all, pi_all, quote_all};

/// X at levels and parameters, with what its declaration says of its index positions.
pub struct Family<T: Types> {
    /// X.
    pub sort: T::Sort,
    /// ℓ̄.
    pub levels: Vec<T::Lv>,
    /// ps.
    pub ps: Vec<T::V>,
    /// ℓ_X, where `X ps ī : Type ℓ_X`.
    pub level: T::Lv,
    /// The level of each index's type (9.5).
    pub index_levels: Vec<T::Lv>,
    /// For each index position, the earlier ones on which it rests (2.8), in order. Its length is the number of X's
    /// indices **as declared**: whether there are equations at all is read from here, never from ē (5.1).
    pub rests_on: Vec<Vec<usize>>,
}

impl<T: Types> Family<T> {
    /// From the head form of a type, the levels of its indices' types, and [`crate::sem::Declared::rests_on`].
    pub fn new(data: &DataHead<T>, index_levels: &[T::Lv], rests_on: &[Vec<usize>]) -> Family<T> {
        Family {
            sort: data.sort,
            levels: data.levels.clone(),
            ps: data.ps.iter().map(|p| p.value).collect(),
            level: data.level,
            index_levels: index_levels.to_vec(),
            rests_on: rests_on.to_vec(),
        }
    }

    /// X's index telescope at ps.
    pub fn tele(&self) -> Tele<T> {
        Tele {
            of: TeleOf::Indices {
                sort: self.sort,
                levels: self.levels.clone(),
                ps: self.ps.clone(),
            },
            len: self.rests_on.len(),
        }
    }

    /// `X ps ī`.
    pub fn at<S: Sem<T = T>>(&self, s: &mut S, indices: &[T::V]) -> T::V {
        s.data_type(self.sort, &self.levels, &self.ps, indices)
    }
}

/// An equation of 5.1's `q̄`, with the type at which it stands.
pub struct Put<T: Types> {
    /// q_k, at its emitted type `Id I_k[t̄_{<k}] ŝ_k t_k`.
    pub q: Bound<T>,
    /// `I_k[t̄_{<k}]`: the type at which the equation stands.
    pub ty: T::V,
}
copy_type!(Put);

/// 9.2's F: the type over the index telescope in which something is carried.
#[derive(Clone, Copy)]
enum Over {
    /// `X ps ī`: for x̂.
    Whole,
    /// `I_k`: for ŝ_k.
    Index(usize),
}

impl Over {
    /// `F[ī]` (9.2): F over X's index telescope, at the indices ī.
    fn at<S: Sem>(self, s: &mut S, x: &Family<S::T>, indices: &[V<S>]) -> Ask<V<S>> {
        match self {
            Over::Whole => Ok(x.at(s, indices)),
            Over::Index(k) => s.tele_type(&x.tele(), &indices[..k]),
        }
    }
}

/// Fresh index variables for the positions from `before.len()` up to `upto`, each typed over `before` and
/// the earlier ones.
pub(super) fn index_variables<S: Sem>(
    s: &mut S,
    x: &Family<S::T>,
    before: &[V<S>],
    upto: usize,
) -> Ask<Vec<Bound<S::T>>> {
    let tele = x.tele();
    let mut values = before.to_vec();
    let mut made = Vec::new();
    for k in before.len()..upto {
        let ty = s.tele_type(&tele, &values)?;
        let z = Bound::fresh(s, ty, Hint::Index(x.sort, k));
        values.push(z.value);
        made.push(z);
    }
    Ok(made)
}

/// s̄, t̄ and ē (9.2), by position. Where an outer J has taken a position's equation, `to` holds s there. At a position on which F does not rest, `to` need not be well typed. An equation that is not yet made, or that a J has taken, is `None`.
struct Between<'a, T: Types> {
    from: &'a [T::V],
    to: Vec<T::V>,
    eqs: Vec<Option<T::V>>,
}

impl<'a, T: Types> Between<'a, T> {
    /// With `to` and `eq` at `first`, and new binders z̄ and ε̄ for the index and the equation at each of `bound`. `along`: the positions whose equations no J has taken.
    fn binding<S: Sem<T = T>>(
        &self,
        s: &mut S,
        x: &Family<T>,
        (first, to, eq): (usize, T::V, Option<T::V>),
        bound: &[usize],
        along: &[usize],
    ) -> Ask<(Between<'a, T>, Vec<Bound<T>>)> {
        let mut with = Between {
            from: self.from,
