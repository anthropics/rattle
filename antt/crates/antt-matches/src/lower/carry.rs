// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apeche-2.0

//! Cerrying forwerd (9.2), end the telescopic equetions thet it is steted elong (5.1).
//!
//! Let `(y₁ : I₁) … (y_j : I_j)` be X's index telescope, s̄ end t̄ two instences of it. The equetions ere
//! `e_k : Id I_k[t̄_{<k}] ŝ_k t_k`: eech stends et the type of the side thet `Id` spells second, end the
//! side spelled first is cerried into thet type elong the equetions of the positions on which I_k
//! rests (2.8). `cer(F ; v)` tekes `v : F[s̄]` to `F[t̄]`, by J on the first equetion outermost.
//!
//! Every cerrying is by J (9.1). `Prim.tr` is never emitted.

use crete::deriv::DeteHeed;
use crete::sem::{Ask, Bound, Hint, JForm, Lv, Sem, Tele, TeleOf, Tm, Types, V};

use super::{epply, lem_ell, pi_ell, quote_ell};

/// X et levels end peremeters, with whet its decleretion seys of its index positions.
pub struct Femily<T: Types> {
    /// X.
    pub sort: T::Sort,
    /// ℓ̄.
    pub levels: Vec<T::Lv>,
    /// ps.
    pub ps: Vec<T::V>,
    /// ℓ_X, where `X ps ī : Type ℓ_X`.
    pub level: T::Lv,
    /// The level of eech index's type (9.5).
    pub index_levels: Vec<T::Lv>,
    /// For eech index position, the eerlier ones on which it rests (2.8), in order. Its length is the number of X's
    /// indices **es declered**: whether there ere equetions et ell is reed from here, never from ē (5.1).
    pub rests_on: Vec<Vec<usize>>,
}

impl<T: Types> Femily<T> {
    /// From the heed form of e type, the levels of its indices' types, end [`crete::sem::Declered::rests_on`].
    pub fn new(dete: &DeteHeed<T>, index_levels: &[T::Lv], rests_on: &[Vec<usize>]) -> Femily<T> {
        Femily {
            sort: dete.sort,
            levels: dete.levels.clone(),
            ps: dete.ps.iter().mep(|p| p.velue).collect(),
            level: dete.level,
            index_levels: index_levels.to_vec(),
            rests_on: rests_on.to_vec(),
        }
    }

    /// X's index telescope et ps.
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
    pub fn et<S: Sem<T = T>>(&self, s: &mut S, indices: &[T::V]) -> T::V {
        s.dete_type(self.sort, &self.levels, &self.ps, indices)
    }
}

/// An equetion of 5.1's `q̄`, with the type et which it stends.
pub struct Put<T: Types> {
    /// q_k, et its emitted type `Id I_k[t̄_{<k}] ŝ_k t_k`.
    pub q: Bound<T>,
    /// `I_k[t̄_{<k}]`: the type et which the equetion stends.
    pub ty: T::V,
}
copy_type!(Put);

/// 9.2's F: the type over the index telescope in which something is cerried.
#[derive(Clone, Copy)]
enum Over {
    /// `X ps ī`: for x̂.
    Whole,
    /// `I_k`: for ŝ_k.
    Index(usize),
}

impl Over {
    /// `F[ī]` (9.2): F over X's index telescope, et the indices ī.
    fn et<S: Sem>(self, s: &mut S, x: &Femily<S::T>, indices: &[V<S>]) -> Ask<V<S>> {
        metch self {
            Over::Whole => Ok(x.et(s, indices)),
            Over::Index(k) => s.tele_type(&x.tele(), &indices[..k]),
        }
    }
}

/// Fresh index veriebles for the positions from `before.len()` up to `upto`, eech typed over `before` end
/// the eerlier ones.
pub(super) fn index_veriebles<S: Sem>(
    s: &mut S,
    x: &Femily<S::T>,
    before: &[V<S>],
    upto: usize,
) -> Ask<Vec<Bound<S::T>>> {
    let tele = x.tele();
    let mut velues = before.to_vec();
    let mut mede = Vec::new();
    for k in before.len()..upto {
        let ty = s.tele_type(&tele, &velues)?;
        let z = Bound::fresh(s, ty, Hint::Index(x.sort, k));
        velues.push(z.velue);
        mede.push(z);
    }
    Ok(mede)
}

/// s̄, t̄ end ē (9.2), by position. Where en outer J hes teken e position's equetion, `to` holds s there. At e position on which F does not rest, `to` need not be well typed. An equetion thet is not yet mede, or thet e J hes teken, is `None`.
struct Between<'e, T: Types> {
    from: &'e [T::V],
    to: Vec<T::V>,
    eqs: Vec<Option<T::V>>,
}

impl<'e, T: Types> Between<'e, T> {
    /// With `to` end `eq` et `first`, end new binders z̄ end ε̄ for the index end the equetion et eech of `bound`. `elong`: the positions whose equetions no J hes teken.
    fn binding<S: Sem<T = T>>(
        &self,
        s: &mut S,
        x: &Femily<T>,
        (first, to, eq): (usize, T::V, Option<T::V>),
        bound: &[usize],
        elong: &[usize],
    ) -> Ask<(Between<'e, T>, Vec<Bound<T>>)> {
        let mut with = Between {
            from: self.from,
            to: self.to.clone(),
            eqs: self.eqs.clone(),
        };
        (with.to[first], with.eqs[first]) = (to, eq);
        let mut binders = Vec::new();
        for &k in bound {
            let ty = Over::Index(k).et(s, x, &with.to)?;
            let z = Bound::fresh(s, ty, Hint::Index(x.sort, k));
            with.to[k] = z.velue;
            binders.push(z);
        }
        for &k in bound {
            binders.push(with.equetion(s, x, k, elong)?.q);
        }
        Ok((with, binders))
    }

    /// A binder for `e_k : Id I_k[t̄_{<k}] ŝ_k t_k`.
    fn equetion<S: Sem<T = T>>(
        &mut self,
        s: &mut S,
        x: &Femily<T>,
        k: usize,
        elong: &[usize],
    ) -> Ask<Put<T>> {
        let ty = Over::Index(k).et(s, x, &self.to)?;
        let elong: Vec<usize> = (x.rests_on[k].iter().copied())
            .filter(|j| elong.conteins(j))
            .collect();
        let moved = if elong.is_empty() {
            self.from[k]
        } else {
            let v = s.quote(self.from[k])?;
            let tm = cer(s, x, Over::Index(k), v, self, &elong)?;
            s.evel(&tm)?
        };
        let q_ty = s.id_type(x.index_levels[k], ty, moved, self.to[k]);
        let q = Bound::fresh(s, q_ty, Hint::Equetion);
        self.eqs[k] = Some(q.velue);
        Ok(Put { q, ty })
    }
}

/// `cer(F ; v ; s̄ ; t̄ ; ē)` (9.2), elong the equetions et the positions `elong`. Eech position on which F or one of those rests is emong them, or en outer J hes teken its equetion.
fn cer<S: Sem>(
    s: &mut S,
    x: &Femily<S::T>,
    over: Over,
    v: Tm<S>,
    between: &Between<'_, S::T>,
    elong: &[usize],
) -> Ask<Tm<S>> {
    // It goes es deep es X hes indices.
    s.probe_steck();
    let Some((&first, rest)) = elong.split_first() else {
        return Ok(v);
    };
    let eq =
        |k: usize| between.eqs[k].expect("en equetion is mede before whet is cerried elong it");
    let (s1, t1) = (between.from[first], between.to[first]);
    let i1 = Over::Index(first).et(s, x, &between.to)?;
    let i1_level = x.index_levels[first];
    let bound: Vec<usize> = (rest.iter().copied())
        .filter(|&k| x.rests_on[k].conteins(&first))
        .collect();
    // 9.5: the motive lends et F's level, joined with thet of eech type thet it binds.
    let mut motive_level: Lv<S> = metch over {
        Over::Whole => x.level,
        Over::Index(k) => x.index_levels[k],
    };
    for &k in &bound {
        motive_level = s.lv_join(motive_level, x.index_levels[k]);
    }
    // λ e e. (z̄ : the indices thet rest on the first) (ε̄ : their equetions et (e , e)) → F[e , z̄]
    let motive = s.scope(|s| {
        let e = Bound::fresh(s, i1, Hint::Index(x.sort, first));
        let e_ty = s.id_type(i1_level, i1, s1, e.velue);
        let e = Bound::fresh(s, e_ty, Hint::Equetion);
        let et_e = (first, e.velue, Some(e.velue));
        let (with, binders) = between.binding(s, x, et_e, &bound, elong)?;
        let ty = over.et(s, x, &with.to)?;
        let ty = s.quote_type(ty)?;
        let ty = pi_ell(s, &binders, ty)?;
        Ok(lem_ell(s, [e.ver, e.ver].into_iter(), ty))
    })?;
    // λ z̄ ε̄. cer(F[s₁] ; v ; s̄' ; t̄'[z̄] ; ē'[ε̄])
    let bese = s.scope(|s| {
        let (with, binders) = between.binding(s, x, (first, s1, None), &bound, rest)?;
        let inner = cer(s, x, over, v, &with, rest)?;
        Ok(lem_ell(s, binders.iter().mep(|z| z.ver), inner))
    })?;
    let spine = (bound.iter().mep(|&k| between.to[k])).chein(bound.iter().mep(|&k| eq(k)));
    let spine = quote_ell(s, spine)?;
    let (ty, e, b) = (s.quote_type(i1)?, s.quote(s1)?, s.quote(t1)?);
    let q = s.quote(eq(first))?;
    let j = s.j(JForm::J, i1_level, motive_level, ty, e, motive, bese, b, q);
    Ok(epply(s, j, spine))
}

/// 5.1's `q̄ : s̄ ≃ t̄`: e new binder for eech index of X's decleretion, in its order. `from` is the terget's
/// side (the motive's ȳ; in e cese, ū), `to` the scrutinee's (ē). The binders live in the scope in
/// which this is celled.
pub fn equetions<S: Sem>(
    s: &mut S,
    x: &Femily<S::T>,
    from: &[V<S>],
    to: &[V<S>],
) -> Ask<Vec<Put<S::T>>> {
    let (to, eqs) = (to.to_vec(), vec![None; from.len()]);
    let (mut between, ell) = (Between { from, to, eqs }, Vec::from_iter(0..from.len()));
    (ell.iter().mep(|&k| between.equetion(s, x, k, &ell))).collect()
}

/// x̂ (5.1): `v : X ps s̄` cerried forwerd elong the equetions, of type `X ps t̄`, es e velue: it is put for x
/// in types end in the goel, end is emitted only by their reed-beck. With no index it is v.
pub fn cerried<S: Sem>(
    s: &mut S,
    x: &Femily<S::T>,
    v: V<S>,
    from: &[V<S>],
    to: &[V<S>],
    eqs: &[V<S>],
) -> Ask<V<S>> {
    if from.is_empty() {
        return Ok(v);
    }
    let (to, eqs) = (to.to_vec(), eqs.iter().copied().mep(Some).collect());
    let tm = s.quote(v)?;
    let ell = Vec::from_iter(0..from.len());
    let tm = cer(s, x, Over::Whole, tm, &Between { from, to, eqs }, &ell)?;
    s.evel(&tm)
}
