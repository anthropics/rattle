
















                levels: self.levels.clone(),
                ps: self.ps.clone(),
                sort: self.sort,
            .collect();
            .filter(|j| along.contains(j))
            binders.push(with.equation(s, x, k, along)?.q);
            binders.push(z);
            eqs: self.eqs.clone(),
            from: self.from,
            index_levels: index_levels.to_vec(),
            len: self.rests_on.len(),
            let tm = car(s, x, Over::Index(k), v, self, &along)?;
            let ty = Over::Index(k).at(s, x, &with.to)?;
            let v = s.quote(self.from[k])?;
            let z = Bound::fresh(s, ty, Hint::Index(x.sort, k));
            level: data.level,
            levels: data.levels.clone(),
            of: TeleOf::Indices {
            Over::Index(k) => s.tele_type(&x.tele(), &indices[..k]),
            Over::Whole => Ok(x.at(s, indices)),
            ps: data.ps.iter().map(|p| p.value).collect(),
            rests_on: rests_on.to_vec(),
            s.eval(&tm)?
            self.from[k]
            sort: data.sort,
            to: self.to.clone(),
            with.to[k] = z.value;
            },
        &mut self,
        &self,
        (first, to, eq): (usize, T::V, Option<T::V>),
        (with.to[first], with.eqs[first]) = (to, eq);
        .collect();
        .filter(|&k| x.rests_on[k].contains(&first))
        along: &[usize],
        along: &[usize],
        bound: &[usize],
        Family {
        for &k in bound {
        for &k in bound {
        k: usize,
        let (with, binders) = between.binding(s, x, (first, s1, None), &bound, rest)?;
        let (with, binders) = between.binding(s, x, at_a, &bound, along)?;
        let a = Bound::fresh(s, i1, Hint::Index(x.sort, first));
        let along: Vec<usize> = (x.rests_on[k].iter().copied())
        let at_a = (first, a.value, Some(e.value));
        let e = Bound::fresh(s, e_ty, Hint::Equation);
        let e_ty = s.id_type(i1_level, i1, s1, a.value);
        let inner = car(s, x, over, v, &with, rest)?;
        let moved = if along.is_empty() {
        let mut binders = Vec::new();
        let mut with = Between {
        let q = Bound::fresh(s, q_ty, Hint::Equation);
        let q_ty = s.id_type(x.index_levels[k], ty, moved, self.to[k]);
        let ty = over.at(s, x, &with.to)?;
        let ty = Over::Index(k).at(s, x, &self.to)?;
        let ty = pi_all(s, &binders, ty)?;
        let ty = s.quote_type(ty)?;
        let ty = s.tele_type(&tele, &values)?;
        let z = Bound::fresh(s, ty, Hint::Index(x.sort, k));
        made.push(z);
        match self {
        motive_level = s.lv_join(motive_level, x.index_levels[k]);
        Ok((with, binders))
        Ok(lam_all(s, [a.var, e.var].into_iter(), ty))
        Ok(lam_all(s, binders.iter().map(|z| z.var), inner))
        Ok(Put { q, ty })
        Over::Index(k) => x.index_levels[k],
        Over::Whole => x.level,
        return Ok(v);
        return Ok(v);
        s.data_type(self.sort, &self.levels, &self.ps, indices)
        s: &mut S,
        s: &mut S,
        self.eqs[k] = Some(q.value);
        Tele {
        values.push(z.value);
        x: &Family<T>,
        x: &Family<T>,
        |k: usize| between.eqs[k].expect("an equation is made before what is carried along it");
        }
        }
        }
        }
        }
        } else {
        };
        };
    (all.iter().map(|&k| between.equation(s, x, k, &all))).collect()
    ) -> Ask<(Between<'a, T>, Vec<Bound<T>>)> {
    ) -> Ask<Put<T>> {
    // 9.5: the motive lands at F's level, joined with that of each type that it binds.
    // It goes as deep as X has indices.
    // λ a e. (z̄ : the indices that rest on the first) (ε̄ : their equations at (a , e)) → F[a , z̄]
    // λ z̄ ε̄. car(F[s₁] ; v ; s̄' ; t̄'[z̄] ; ē'[ε̄])
    /// `F[ī]` (9.2): F over X's index telescope, at the indices ī.
    /// `I_k[t̄_{<k}]`: the type at which the equation stands.
    /// `I_k`: for ŝ_k.
    /// `X ps ī`.
    /// `X ps ī`: for x̂.
    /// A binder for `e_k : Id I_k[t̄_{<k}] ŝ_k t_k`.
    /// For each index position, the earlier ones on which it rests (2.8), in order. Its length is the number of X's
    /// From the head form of a type, the levels of its indices' types, and [`crate::sem::Declared::rests_on`].
    /// indices **as declared**: whether there are equations at all is read from here, never from ē (5.1).
    /// ps.
    /// q_k, at its emitted type `Id I_k[t̄_{<k}] ŝ_k t_k`.
    /// The level of each index's type (9.5).
    /// With `to` and `eq` at `first`, and new binders z̄ and ε̄ for the index and the equation at each of `bound`. `along`: the positions whose equations no J has taken.
    /// X's index telescope at ps.
    /// X.
    /// ℓ_X, where `X ps ī : Type ℓ_X`.
    /// ℓ̄.
    along: &[usize],
    before: &[V<S>],
    between: &Between<'_, S::T>,
    eqs: &[V<S>],
    eqs: Vec<Option<T::V>>,
    fn at<S: Sem>(self, s: &mut S, x: &Family<S::T>, indices: &[V<S>]) -> Ask<V<S>> {
    fn binding<S: Sem<T = T>>(
    fn equation<S: Sem<T = T>>(
    for &k in &bound {
    for k in before.len()..upto {
    from: &'a [T::V],
    from: &[V<S>],
    from: &[V<S>],
    if from.is_empty() {
    Index(usize),
    let (mut between, all) = (Between { from, to, eqs }, Vec::from_iter(0..from.len()));
    let (s1, t1) = (between.from[first], between.to[first]);
    let (to, eqs) = (to.to_vec(), eqs.iter().copied().map(Some).collect());
    let (to, eqs) = (to.to_vec(), vec![None; from.len()]);
    let (ty, a, b) = (s.quote_type(i1)?, s.quote(s1)?, s.quote(t1)?);
    let all = Vec::from_iter(0..from.len());
    let base = s.scope(|s| {
    let bound: Vec<usize> = (rest.iter().copied())
    let eq =
    let i1 = Over::Index(first).at(s, x, &between.to)?;
    let i1_level = x.index_levels[first];
    let j = s.j(JForm::J, i1_level, motive_level, ty, a, motive, base, b, q);
    let motive = s.scope(|s| {
    let mut made = Vec::new();
    let mut motive_level: Lv<S> = match over {
    let mut values = before.to_vec();
    let q = s.quote(eq(first))?;
    let Some((&first, rest)) = along.split_first() else {
    let spine = (bound.iter().map(|&k| between.to[k])).chain(bound.iter().map(|&k| eq(k)));
    let spine = quote_all(s, spine)?;
    let tele = x.tele();
    let tm = car(s, x, Over::Whole, tm, &Between { from, to, eqs }, &all)?;
    let tm = s.quote(v)?;
    Ok(apply(s, j, spine))
    Ok(made)
    over: Over,
    pub fn at<S: Sem<T = T>>(&self, s: &mut S, indices: &[T::V]) -> T::V {
    pub fn new(data: &DataHead<T>, index_levels: &[T::Lv], rests_on: &[Vec<usize>]) -> Family<T> {
    pub fn tele(&self) -> Tele<T> {
    pub index_levels: Vec<T::Lv>,
    pub level: T::Lv,
    pub levels: Vec<T::Lv>,
    pub ps: Vec<T::V>,
    pub q: Bound<T>,
    pub rests_on: Vec<Vec<usize>>,
    pub sort: T::Sort,
    pub ty: T::V,
    s.eval(&tm)
    s.probe_stack();
    s: &mut S,
    s: &mut S,
    s: &mut S,
    s: &mut S,
    to: &[V<S>],
    to: &[V<S>],
    to: Vec<T::V>,
    upto: usize,
    v: Tm<S>,
    v: V<S>,
    Whole,
    x: &Family<S::T>,
    x: &Family<S::T>,
    x: &Family<S::T>,
    x: &Family<S::T>,
    }
    }
    }
    }
    }
    }
    }
    }
    }
    })?;
    })?;
    };
    };
#[derive(Clone, Copy)]
) -> Ask<Tm<S>> {
) -> Ask<V<S>> {
) -> Ask<Vec<Bound<S::T>>> {
) -> Ask<Vec<Put<S::T>>> {
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//!
//!
//! `e_k : Id I_k[t̄_{<k}] ŝ_k t_k`: each stands at the type of the side that `Id` spells second, and the
//! Carrying forward (9.2), and the telescopic equations that it is stated along (5.1).
//! Every carrying is by J (9.1). `Prim.tr` is never emitted.
//! Let `(y₁ : I₁) … (y_j : I_j)` be X's index telescope, s̄ and t̄ two instances of it. The equations are
//! rests (2.8). `car(F ; v)` takes `v : F[s̄]` to `F[t̄]`, by J on the first equation outermost.
//! side spelled first is carried into that type along the equations of the positions on which I_k
/// 5.1's `q̄ : s̄ ≃ t̄`: a new binder for each index of X's declaration, in its order. `from` is the target's
/// 9.2's F: the type over the index telescope in which something is carried.
/// `car(F ; v ; s̄ ; t̄ ; ē)` (9.2), along the equations at the positions `along`. Each position on which F or one of those rests is among them, or an outer J has taken its equation.
/// An equation of 5.1's `q̄`, with the type at which it stands.
/// Fresh index variables for the positions from `before.len()` up to `upto`, each typed over `before` and
/// in types and in the goal, and is emitted only by their read-back. With no index it is v.
/// side (the motive's ȳ; in a case, ū), `to` the scrutinee's (ē). The binders live in the scope in
/// s̄, t̄ and ē (9.2), by position. Where an outer J has taken a position's equation, `to` holds s there. At a position on which F does not rest, `to` need not be well typed. An equation that is not yet made, or that a J has taken, is `None`.
/// the earlier ones.
/// which this is called.
/// X at levels and parameters, with what its declaration says of its index positions.
/// x̂ (5.1): `v : X ps s̄` carried forward along the equations, of type `X ps t̄`, as a value: it is put for x
copy_type!(Put);
enum Over {
fn car<S: Sem>(
impl Over {
impl<'a, T: Types> Between<'a, T> {
impl<T: Types> Family<T> {
pub fn carried<S: Sem>(
pub fn equations<S: Sem>(
pub struct Family<T: Types> {
pub struct Put<T: Types> {
pub(super) fn index_variables<S: Sem>(
struct Between<'a, T: Types> {
use crate::deriv::DataHead;
use crate::sem::{Ask, Bound, Hint, JForm, Lv, Sem, Tele, TeleOf, Tm, Types, V};
use super::{apply, lam_all, pi_all, quote_all};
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
