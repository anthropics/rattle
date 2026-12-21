// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The terms of conflict and injectivity at an indexed family (7.3). They are made of eliminators and J where a step wants them, over the family's declared parameters.

use std::rc::Rc;

use crate::deriv::{DataHead, Invertible};
use crate::judge;
use crate::sem::{
    Ask, At, AtAFamily, Bound, ConDecl, Declared, ElimHead, Hint, JForm, Lv, Place, Sem, SortOf,
    Tele, TeleOf, Tm, TypeHead, Types, V,
};

use super::{apply, lam_all, over_the_fields, pi_all, quote_all};

/// The level of `Type a`.
fn above<S: Sem>(s: &mut S, a: Lv<S>) -> Ask<Lv<S>> {
    let universe = s.universe(a);
    let universe = s.eval(&universe)?;
    level(s, universe, a)
}

/// ℓ, where `ty : Type ℓ`. No field and no universe is a pretype; were one, the kernel would refuse the term that is made with `or`.
fn level<S: Sem>(s: &mut S, ty: V<S>, or: Lv<S>) -> Ask<Lv<S>> {
    Ok(match s.sort(ty)? {
        SortOf::Kan(level) => level,
        SortOf::Pretype => or,
    })
}

/// A data type at levels and parameters.
struct Sorted<T: Types> {
    sort: T::Sort,
    levels: Vec<T::Lv>,
    ps: Vec<T::V>,
    declared: Rc<Declared<T>>,
}

impl<T: Types> Sorted<T> {
    fn index_type<S: Sem<T = T>>(&self, s: &mut S, earlier: &[T::V]) -> Ask<T::V> {
        let of = TeleOf::Indices {
            sort: self.sort,
            levels: self.levels.clone(),
            ps: self.ps.clone(),
        };
        let len = self.declared.indices;
        s.tele_type(&Tele { of, len }, earlier)
    }

    /// ī and `t : Y ps ī`, made in the scope in which this is called.
    fn indices_and_element<S: Sem<T = T>>(&self, s: &mut S) -> Ask<Vec<Bound<T>>> {
        let (mut made, mut values) = (Vec::new(), Vec::new());
        for k in 0..self.declared.indices {
            let ty = self.index_type(s, &values)?;
            made.push(Bound::fresh(s, ty, Hint::Index(self.sort, k)));
            values.push(made[k].value);
        }
        let ty = s.data_type(self.sort, &self.levels, &self.ps, &values);
        made.push(Bound::fresh(s, ty, Hint::Nothing));
        Ok(made)
    }

    /// The eliminator at `motive`, a λ over ī and t into `Type motive_level`; `case` gives what each method has beneath its fields, from those and the indices of its target.
    fn elim<S: Sem<T = T>>(
        &self,
        s: &mut S,
        (motive, motive_level): (T::Tm, T::Lv),
        of: &[Bound<T>],
        case: &mut dyn FnMut(&mut S, &ConDecl<T>, &[Bound<T>], &[T::V]) -> Ask<T::Tm>,
    ) -> Ask<T::Tm> {
        let mut methods = Vec::new();
        for c in &self.declared.cons {
            methods.push(s.scope(|s| {
                let tele = s.con_tele(c.con, &self.levels, &self.ps)?;
                let (mut fields, mut values, mut hypotheses) = (Vec::new(), Vec::new(), Vec::new());
                for (k, field) in c.fields.iter().enumerate() {
                    let ty = s.tele_type(&tele.fields, &values)?;
                    let z = Bound::fresh(s, ty, Hint::Field(c.con, k));
                    // (no method names a hypothesis, so its binder's type is never read)
                    if field.recursive.is_some() {
                        hypotheses.push((k, s.fresh(ty, Hint::Hypothesis(z.var)).0));
                    }
                    fields.push(z);
                    values.push(z.value);
                }
                let target = s.con_target(&tele, &values)?;
                let target: Vec<T::V> = target.iter().map(|u| u.value).collect();
                let body = case(s, c, &fields, &target)?;
                let (fields, hypotheses) = (fields.iter().map(|z| z.var), hypotheses.into_iter());
                Ok(over_the_fields(s, fields, hypotheses, body))
            })?);
        }
        let head = ElimHead {
            sort: self.sort,
            levels: self.levels.clone(),
            motive_level,
            ps: quote_all(s, self.ps.iter().copied())?,
            motive,
            siblings: Vec::new(),
        };
        let mut of: Vec<T::Tm> = of.iter().map(|x| s.var(x.var)).collect();
        let element = of.pop().expect("ī and t");
        Ok(s.elim(&head, methods, of, element))
    }

    /// The value of `place`, if it is `cⁿ z` for an n over 1 and Y has those two constructors alone: c over Y itself, and z with no field.
    fn numeral<S: Sem<T = T>>(&self, s: &mut S, mut place: &Place<T>) -> Option<T::V> {
        let over_itself = |c: &&ConDecl<T>| matches!(&c.fields[..], [one] if one.recursive.is_some_and(|r| r.binders == 0));
        let (cons, mut layers) = (&self.declared.cons, 0);
        let c = cons.iter().find(over_itself)?.con;
        if cons.len() != 2 || self.declared.mutual() {
            return None;
        }
        let z = loop {
            match place {
                Place::Con(con, parts) if *con == c => (place, layers) = (&parts[0], layers + 1),
                Place::Con(z, parts) if parts.is_empty() && layers > 1 => break *z,
                _ => return None,
            }
        };
        let z = s.con(z, &self.levels, &self.ps, &[]);
        Some((0..layers).fold(z, |n, _| s.con(c, &self.levels, &self.ps, &[n])))
    }

    /// `by n : (M : Y → Type κ) → M n → ((k : Y) → M k) → (i : Y) → M i`, at such a Y: its second argument where i is n, and its third at i elsewhere. It recurses on n, which stands in the term once.
    fn by_a_numeral<S: Sem<T = T>>(
        &self,
        s: &mut S,
        ty: T::V,
        n: T::V,
        kappa: T::Lv,
    ) -> Ask<T::Tm> {
        let (above_kappa, own) = (above(s, kappa)?, level(s, ty, kappa)?);
        let (y, n) = (s.quote_type(ty)?, s.quote(n)?);
        // (no value is made over these binders, so their types are never read)
        let fresh = |s: &mut S| s.fresh(ty, Hint::Nothing).0;
        let at = |s: &mut S, f: T::Var, x: T::Tm| {
            let f = s.var(f);
            s.app(f, vec![x])
        };
        let elim = |s: &mut S, motive, motive_level, methods, element| -> Ask<T::Tm> {
            let head = ElimHead {
                sort: self.sort,
                levels: self.levels.clone(),
                motive_level,
                ps: quote_all(s, self.ps.iter().copied())?,
                motive,
                siblings: Vec::new(),
            };
            Ok(s.elim(&head, methods, Vec::new(), element))
        };
        s.scope(|s| {
            let [m, ih, family, there, other, i, j, blank, k] = [(); 9].map(|_| fresh(s));
            let at_all = |s: &mut S, x| {
                let x_tm = s.var(x);
                let body = at(s, family, x_tm);
                (s.lam(x, body.clone()), s.pi(x, y.clone(), body))
            };
            let ((inner_motive, result), (_, others)) = (at_all(s, i), at_all(s, k));
            let (m_tm, universe) = (s.var(m), s.universe(kappa));
            let (at_m, families) = (at(s, family, m_tm), s.pi(k, y.clone(), universe));
            let motive = [(other, others), (there, at_m), (family, families)]
                .into_iter()
                .fold(result, |cod, (x, dom)| s.pi(x, dom, cod));
            let motive = s.lam(m, motive);
            let mut methods = Vec::new();
            for of_n in &self.declared.cons {
                let mut cases = Vec::new();
                for of_i in &self.declared.cons {
                    let over = |s: &mut S, x| {
                        let fields = of_i.fields.iter().map(|_| s.var(x)).collect();
                        s.con_tm(of_i.con, &[], Vec::new(), fields)
                    };
                    let body = match (of_n.con == of_i.con, of_i.fields.is_empty()) {
                        (true, true) => s.var(there),
                        (true, false) => {
                            let [family, other] = [family, other].map(|f| {
                                let c_k = over(s, k);
                                let body = at(s, f, c_k);
                                s.lam(k, body)
                            });
                            let (ih, there, j) = (s.var(ih), s.var(there), s.var(j));
                            s.app(ih, vec![family, there, other, j])
                        }
                        (false, _) => {
                            let whole = over(s, j);
                            at(s, other, whole)
                        }
                    };
                    let bound = of_i.fields.iter().flat_map(|_| [j, blank]);
                    cases.push(lam_all(s, bound.collect::<Vec<_>>().into_iter(), body));
                }
                let i_tm = s.var(i);
                let body = elim(s, inner_motive.clone(), kappa, cases, i_tm)?;
                let bound =
                    (of_n.fields.iter().flat_map(|_| [m, ih])).chain([family, there, other, i]);
                methods.push(lam_all(s, bound.collect::<Vec<_>>().into_iter(), body));
            }
            let motive_level = s.lv_join(own, above_kappa);
            elim(s, motive, motive_level, methods, n)
        })
    }
}

/// `make`'s term and type, over the family's declared parameters: made once, and applied to `ps`.
fn over_the_parameters<S: Sem>(
    s: &mut S,
    data: &DataHead<S::T>,
    (which, kappa): (AtAFamily<S::T>, Lv<S>),
    ps: &[V<S>],
    at: At<S>,
    make: impl FnOnce(&mut S, &Sorted<S::T>) -> Ask<(Tm<S>, Tm<S>)>,
) -> Ask<Tm<S>> {
    let mut levels = data.levels.clone();
    levels.push(kappa);
    let made = s.made_once(which, &levels, |s| {
        let declared = s.declared(data.sort, at)?;
        let (term, ty) = s.scope(|s| {
            let (sort, levels) = (data.sort, data.levels.clone());
            let of = TeleOf::Parameters { sort, levels };
            let tele = Tele { of, len: ps.len() };
            let (mut bound, mut values) = (Vec::new(), Vec::new());
            for _ in ps {
                let ty = s.tele_type(&tele, &values)?;
                let p = Bound::fresh(s, ty, Hint::Nothing);
                bound.push(p);
                values.push(p.value);
            }
            let y = Sorted {
                sort,
                levels: data.levels.clone(),
                ps: values,
                declared,
            };
            let (term, ty) = make(s, &y)?;
            let term = lam_all(s, bound.iter().map(|p| p.var), term);
            Ok((term, pi_all(s, &bound, ty)?))
        })?;
        let named = s.shared(term, ty.clone())?;
        Ok(s.ascribe(ty, named))
    })?;
    let ps = quote_all(s, ps.iter().copied())?;
    Ok(apply(s, made, ps))
}

/// `Is_c ps : (R : Type κ) (ī) (t : Y ps ī) → Type κ`: R at c, and `R → R` at every other constructor.
pub(super) fn is<S: Sem>(
    s: &mut S,
    data: &DataHead<S::T>,
    c: crate::sem::Con<S>,
    kappa: Lv<S>,
    at: At<S>,
) -> Ask<Tm<S>> {
    let ps: Vec<V<S>> = data.ps.iter().map(|p| p.value).collect();
    over_the_parameters(s, data, (AtAFamily::Is(c), kappa), &ps, at, |s, y| {
        let universe = s.universe(kappa);
        let r_ty = s.eval(&universe)?;
        let r = Bound::fresh(s, r_ty, Hint::Nothing);
        let of = y.indices_and_element(s)?;
        let motive = lam_all(s, of.iter().map(|x| x.var), universe.clone());
        let motive = (motive, above(s, kappa)?);
        let body = y.elim(s, motive, &of, &mut |s, d, _, _| {
            let r_tm = s.var(r.var);
            if d.con == c {
                return Ok(r_tm);
            }
            let blank = Bound::fresh(s, r.value, Hint::Nothing);
            Ok(s.pi(blank.var, r_tm.clone(), r_tm))
        })?;
        let all: Vec<Bound<S::T>> = [r].into_iter().chain(of).collect();
        let term = lam_all(s, all.iter().map(|x| x.var), body);
        Ok((term, pi_all(s, &all, universe)?))
    })
}

/// c at values for its forced fields: the type Σ of its free ones, and c as a function of Σ.
struct AtTheForced<T: Types> {
    con: T::Con,
    /// by position: a forced field's value
    forced: Vec<Option<T::Tm>>,
    /// Σ as a term and as a value, and its level; none where no field is free
    sigma: Option<(T::Tm, T::V, T::Lv)>,
}

impl<T: Types> AtTheForced<T> {
    fn new<S: Sem<T = T>>(
        s: &mut S,
        data: &DataHead<T>,
        ps: &[T::V],
        con: T::Con,
        forced: &[Option<T::V>],
    ) -> Ask<AtTheForced<T>> {
        let tele = s.con_tele(con, &data.levels, ps)?;
        let sigma = s.scope(|s| {
            let (mut parts, mut values) = (Vec::new(), Vec::new());
            for value in forced {
                values.push(match value {
                    Some(value) => *value,
                    None => {
                        let ty = s.tele_type(&tele.fields, &values)?;
                        let x = Bound::fresh(s, ty, Hint::Field(con, values.len()));
                        parts.push((x.var, s.quote_type(ty)?));
                        x.value
                    }
                });
            }
            Ok(match parts.len() {
                0 | 1 => parts.pop().map(|one| one.1),
                _ => Some(s.sigma(parts)),
            })
        })?;
        let sigma = match sigma {
            Some(tm) => {
                let value = s.eval(&tm)?;
                Some((tm, value, level(s, value, data.level)?))
            }
            None => None,
        };
        let mut quoted = Vec::new();
        for value in forced {
            quoted.push(value.map(|value| s.quote(value)).transpose()?);
        }
        Ok(AtTheForced {
            con,
            forced: quoted,
            sigma,
        })
    }

    /// `c f̄ a.0 a.1 …`
    fn con<S: Sem<T = T>>(&self, s: &mut S, a: Option<&T::Tm>) -> T::Tm {
        let (free, mut nth) = (self.forced.iter().filter(|f| f.is_none()).count(), 0);
        let fields = (self.forced.iter())
            .map(|forced| match (forced, a) {
                (Some(value), _) => value.clone(),
                (None, Some(a)) if free == 1 => a.clone(),
                (None, a) => {
                    nth += 1;
                    s.proj_nth(a.expect("a field is free").clone(), nth - 1)
                }
            })
            .collect();
        s.con_tm(self.con, &[], Vec::new(), fields)
    }

    /// The free ones among `fields`, as one element of Σ.
    fn free<S: Sem<T = T>>(&self, s: &mut S, fields: &[T::V]) -> Ask<Option<T::Tm>> {
        let free = (self.forced.iter().zip(fields)).filter(|(forced, _)| forced.is_none());
        let mut free = quote_all(s, free.map(|(_, value)| *value))?;
        Ok(match free.len() {
            0 | 1 => free.pop(),
            _ => Some(s.tuple_tm(free)),
        })
    }

    /// `ap (c f̄) q : Id T (c f̄ a) (c f̄ b)`, of `q : Id Σ a b`.
    fn ap<S: Sem<T = T>>(
        &self,
        s: &mut S,
        (ty, ty_level): (&T::Tm, T::Lv),
        [a, b, q]: [T::Tm; 3],
    ) -> Ask<T::Tm> {
        let (sigma, value, sigma_level) = self.sigma.clone().expect("a field is free");
        let motive = s.scope(|s| {
            let y = Bound::fresh(s, value, Hint::Nothing);
            let blank = Bound::fresh(s, value, Hint::Equation);
            let y_tm = s.var(y.var);
            let (at_a, at_y) = (self.con(s, Some(&a)), self.con(s, Some(&y_tm)));
            let body = s.id(ty_level, ty.clone(), at_a, at_y);
            lam_all(s, [y.var, blank.var].into_iter(), body)
        });
        let refl = s.refl();
        let (j, levels) = (JForm::J, (sigma_level, ty_level));
        Ok(s.j(j, levels.0, levels.1, sigma, a, motive, refl, b, q))
    }
}

fn forced_among<T: Types>(c: &Invertible<T>, fields: &[T::V]) -> Vec<Option<T::V>> {
    (fields.iter().enumerate())
        .map(|(k, value)| (!c.free.contains(&k)).then_some(*value))
        .collect()
}

/// Σ with its level, and the free fields of the target's side and of the scrutinee's as elements of it; none where no field is free.
pub fn the_free_fields<S: Sem>(
    s: &mut S,
    data: &DataHead<S::T>,
