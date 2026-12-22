



































                                let body = at(s, f, c_k);
                                let c_k = over(s, k);
                                s.lam(k, body)
                            at(s, other, whole)
                            let (ih, there, j) = (s.var(ih), s.var(there), s.var(j));
                            let [family, other] = [family, other].map(|f| {
                            let whole = over(s, j);
                            s.app(ih, vec![family, there, other, j])
                            });
                        (false, _) => {
                        (true, false) => {
                        (true, true) => s.var(there),
                        hypotheses.push((k, s.fresh(ty, Hint::Hypothesis(z.var)).0));
                        let fields = of_i.fields.iter().map(|_| s.var(x)).collect();
                        let ty = s.tele_type(&tele.fields, &values)?;
                        let x = Bound::fresh(s, ty, Hint::Field(con, values.len()));
                        parts.push((x.var, s.quote_type(ty)?));
                        s.con_tm(of_i.con, &[], Vec::new(), fields)
                        x.value
                        }
                        }
                    (of_n.fields.iter().flat_map(|_| [m, ih])).chain([family, there, other, i]);
                    // (no method names a hypothesis, so its binder's type is never read)
                    cases.push(lam_all(s, bound.collect::<Vec<_>>().into_iter(), body));
                    con: *con,
                    done: Vec::new(),
                    fields.push(z);
                    if field.recursive.is_some() {
                    let (bound, _) = base_and_equation(s, &c, (t.ty, data.level), t.value)?;
                    let (ty, q_tm) = (s.quote_type(ty)?, s.var(q));
                    let (universe, unit) = (s.universe(big), s.unit(big));
                    let ap = c.ap(s, (&ty, data.level), [a, b, q_tm])?;
                    let at_ap = s.app(p_tm.clone(), vec![ap]);
                    let body = match (of_n.con == of_i.con, of_i.fields.is_empty()) {
                    let bound = bound.iter().map(|x| x.var);
                    let bound = of_i.fields.iter().flat_map(|_| [j, blank]);
                    let c = AtTheForced::new(s, data, &y.ps, c.con, forced)?;
                    let element = lam_all(s, bound.iter().map(|x| x.var), unit);
                    let over = |s: &mut S, x| {
                    let q = s.fresh(sigma.1, Hint::Equation).0;
                    let q_ty = s.id(sigma.2, sigma.0.clone(), a.clone(), b.clone());
                    let refl = s.refl();
                    let ty = pi_all(s, &bound, universe)?;
                    let ty = s.tele_type(&tele.fields, &values)?;
                    let z = Bound::fresh(s, ty, Hint::Field(c.con, k));
                    None => {
                    nth += 1;
                    of: of.clone(),
                    Ok(lam_all(s, bound, self.elsewhere.clone()))
                    Ok(s.tuple_tm(vec![ty, element]))
                    parts,
                    s.app(p_tm.clone(), vec![refl])
                    s.pi(q, q_ty, at_ap)
                    s.proj_nth(a.expect("a field is free").clone(), nth - 1)
                    Some(value) => *value,
                    values.push(z.value);
                    }
                    }
                    };
                    };
                (None, a) => {
                (None, Some(a)) if free == 1 => a.clone(),
                (s.lam(x, body.clone()), s.pi(x, y.clone(), body))
                (Some(a), Some(b), Some(sigma)) => {
                (Some(value), _) => value.clone(),
                .fold(result, |cod, (x, dom)| s.pi(x, dom, cod));
                .into_iter()
                0 | 1 => parts.pop().map(|one| one.1),
                _ => return None,
                _ => Some(s.sigma(parts)),
                _ => {
                along = self.with(s, &along, x.value);
                along.forced[*k] = Some(x.value);
                along.open.push(Open {
                at,
                bound.push(p);
                bound.push(x);
                declared,
                elsewhere: s.tuple_tm(elsewhere),
                false => self.left(s, &with, Left::Elsewhere),
                for (k, field) in c.fields.iter().enumerate() {
                for of_i in &self.declared.cons {
                into,
                Left::Elsewhere => {
                Left::TheirType => pi_all(s, &bound, self.into.clone()),
                let (fields, hypotheses) = (fields.iter().map(|z| z.var), hypotheses.into_iter());
                let (mut fields, mut values, mut hypotheses) = (Vec::new(), Vec::new(), Vec::new());
                let [ty, element] = [(); 2].map(|_| s.fresh(of_types, Hint::Nothing).0);
                let body = at(s, family, x_tm);
                let body = case(s, c, &fields, &target)?;
                let body = elim(s, inner_motive.clone(), kappa, cases, i_tm)?;
                let body = self.from(s, along, &[x])?;
                let bound =
                let i_tm = s.var(i);
                let left = self.left(s, &with, what)?;
                let mut along = along.clone();
                let mut cases = Vec::new();
                let p = Bound::fresh(s, ty, Hint::Nothing);
                let t = self.element(s, along);
                let target = s.con_target(&tele, &values)?;
                let target: Vec<T::V> = target.iter().map(|u| u.value).collect();
                let tele = s.con_tele(c.con, &self.levels, &self.ps)?;
                let tele = s.con_tele(open.con, &open.of.levels, &open.of.ps)?;
                let there = (self.there)(s, &along.forced, t)?;
                let ty = s.tele_type(&tele, &values)?;
                let ty = s.tele_type(&tele.fields, &open.done)?;
                let ty_tm = s.var(ty);
                let value = s.eval(&tm)?;
                let with = self.with(s, along, x.value);
                let x = Bound::fresh(s, ty, Hint::Nothing);
                let x = Bound::fresh(s, ty, Hint::Nothing);
                let x = Bound::fresh(s, ty, Hint::Nothing);
                let x_tm = s.var(x);
                level: above(s, bigger)?,
                levels: data.levels.clone(),
                levels: self.levels.clone(),
                methods.push(lam_all(s, bound.collect::<Vec<_>>().into_iter(), body));
                motive,
                motive_level,
                None => None,
                Ok(over_the_fields(s, fields, hypotheses, body))
                Ok(s.lam(t.var, there))
                Ok(s.lam(x.var, body))
                Ok(s.lam(x.var, left))
                pattern: &c.pattern,
                Place::Con(con, parts) if *con == c => (place, layers) = (&parts[0], layers + 1),
                Place::Con(z, parts) if parts.is_empty() && layers > 1 => break *z,
                ps: quote_all(s, self.ps.iter().copied())?,
                ps: values,
                return along;
                return at_c_of(s, &y.ps, [target, &[whole]].concat(), 1);
                return Ok(r_tm);
                return self.from(s, &along, fields);
                s.sigma(vec![(ty, universe), (element, ty_tm)])
                siblings: Vec::new(),
                Some((&open.parts[open.done.len()], ty))
                Some((tm, value, level(s, value, data.level)?))
                Some(place) => Some((place, self.y.index_type(s, &along.indices)?)),
                sort,
                sort, levels, ps, ..
                sort: self.sort,
                there: &|s: &mut S, forced, t: Bound<S::T>| {
                true => self.from(s, &with, &[]),
                values.push(match value {
                values.push(p.value);
                y,
                }
                }
                }
                }
                }
                }
                });
                });
                },
            .collect();
            .map(|forced| match (forced, a) {
            0 | 1 => free.pop(),
            _ => Some(s.tuple_tm(free)),
            _,
            along.open.pop();
            bound.push(t);
            by.whole(s, fields)
            con,
            con: open.con,
            declared: s.declared(sort, self.at)?,
            done: open.done.clone(),
            elim(s, motive, motive_level, methods, n)
            false => s.app(k_tm, vec![refl]),
            for _ in ps {
            for of_n in &self.declared.cons {
            for value in forced {
            forced: quoted,
            forced: self.forced.clone(),
            forced: vec![None; fields],
            if d.con != c.con {
            if d.con == *con && !parts.is_empty() {
            if d.con == c {
            if let Place::Field(k, _) = place {
            if open.done.len() < open.parts.len() {
            indices: self.indices.clone(),
            indices: Vec::new(),
            lam_all(s, [y.var, blank.var].into_iter(), body)
            let ((inner_motive, result), (_, others)) = (at_all(s, i), at_all(s, k));
            let (at_a, at_y) = (self.con(s, Some(&a)), self.con(s, Some(&y_tm)));
            let (at_m, families) = (at(s, family, m_tm), s.pi(k, y.clone(), universe));
            let (bound, a) = base_and_equation(s, &c, (ty, data.level), whole)?;
            let (k, e_tm) = (s.fresh(ty, Hint::Nothing).0, s.var(e.var));
            let (m_tm, universe) = (s.var(m), s.universe(kappa));
            let (mut along, mut bound) = (along.clone(), Vec::new());
            let (mut bound, mut values) = (Vec::new(), Vec::new());
            let (mut parts, mut values) = (Vec::new(), Vec::new());
            let (sort, levels) = (data.sort, data.levels.clone());
            let (term, ty) = make(s, &y)?;
            let [m, ih, family, there, other, i, j, blank, k] = [(); 9].map(|_| fresh(s));
            let at_all = |s: &mut S, x| {
            let at_e = s.app(p_tm, vec![e_tm]);
            let blank = Bound::fresh(s, r.value, Hint::Nothing);
            let blank = Bound::fresh(s, value, Hint::Equation);
            let body = s.id(ty_level, ty.clone(), at_a, at_y);
            let by = ByThePattern {
            let by = of.by_a_numeral(s, ty, n, self.level)?;
            let c = AtTheForced::new(s, data, &y.ps, c.con, &forced_among(c, &values))?;
            let cases = s.app(by, vec![motive, there, elsewhere, x]);
            let continued = s.pi(k, k_ty, at_e);
            let e = *bound.last().expect("a and e");
            let elsewhere = at_any_value(s, Left::Elsewhere)?;
            let elsewhere = vec![s.unit(bigger), s.tuple_tm(Vec::new())];
            let f = s.var(f);
            let head = ElimHead {
            let into = s.scope(|s| {
            let k_ty = match (a, c.free(s, &values)?, &c.sigma) {
            let motive = [(other, others), (there, at_m), (family, families)]
            let motive = s.lam(m, motive);
            let motive_level = s.lv_join(own, above_kappa);
            let mut along = self.with(s, along, x.value);
            let mut methods = Vec::new();
            let of = TeleOf::Parameters { sort, levels };
            let of_types = s.eval(&universe)?;
            let p = Bound::fresh(s, p_value, Hint::Nothing);
            let p_tm = s.var(p.var);
            let p_ty = pi_all(s, &[e], universe)?;
            let p_value = s.eval(&p_ty)?;
            let r_tm = s.var(r.var);
            let says = s.pi(p.var, p_ty, continued);
            let t = self.element(s, &along);
            let tele = Tele { of, len: ps.len() };
            let term = lam_all(s, bound.iter().map(|p| p.var), term);
            let there = self.from(s, &with, &[])?;
            let ty = s.data_type(y.sort, &y.levels, &y.ps, target);
            let ty = self.index_type(s, &values)?;
            let universe = s.universe(bigger);
            let universe = s.universe(kappa);
            let value = s.con(d.con, &of.levels, &of.ps, &values);
            let values: Vec<V<S>> = fields.iter().map(|z| z.value).collect();
            let values: Vec<V<S>> = fields.iter().map(|z| z.value).collect();
            let whole = s.con(d.con, &y.levels, &y.ps, &values);
            let with = self.with(s, along, n);
            let with = self.with(s, along, value);
            let x = s.var(x.var);
            let y = Bound::fresh(s, value, Hint::Nothing);
            let y = Sorted {
            let y_tm = s.var(y.var);
            levels,
            levels: self.levels.clone(),
            levels: self.levels.clone(),
            made.push(Bound::fresh(s, ty, Hint::Index(self.sort, k)));
            match d.con == *con {
            match place {
            match what {
            methods.push(s.scope(|s| {
            motive,
            motive_level,
            None => match self.pattern.get(along.indices.len()) {
            None => None,
            of: open.of.clone(),
            Ok((term, pi_all(s, &bound, ty)?))
            Ok(lam_all(s, bound.iter().map(|x| x.var), says))
            Ok(match parts.len() {
            Ok(s.elim(&head, methods, Vec::new(), element))
            Ok(s.pi(blank.var, r_tm.clone(), r_tm))
            open.done.push(value);
            open: open.collect(),
            open: Vec::new(),
            parts: open.parts,
            ps: ps.iter().map(|p| p.value).collect(),
            ps: quote_all(s, self.ps.iter().copied())?,
            ps: self.ps.clone(),
            quoted.push(value.map(|value| s.quote(value)).transpose()?);
            return None;
            return Ok(apply(s, cases, later));
            return s.scope(|s| {
            return s.scope(|s| {
            return self.from(s, &along, later);
            s.app(f, vec![x])
            s.scope(|s| {
            siblings: Vec::new(),
            sigma,
            Some(open) => {
            Some(tm) => {
            sort,
            sort: self.sort,
            sort: self.sort,
            true => k_tm,
            TypeHead::Data {
            unreachable!("a constructor stands at its own data type")
            value = s.con(open.con, &open.of.levels, &open.of.ps, &open.done);
            values.push(made[k].value);
            while let Some((_, ty)) = self.next(s, &along)? {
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
            })
            })
            })
            });
            });
            });
            })?);
            },
            },
            };
            };
            };
            };
            };
        &self,
        &self,
        &self,
        (motive, motive_level): (T::Tm, T::Lv),
        (ty, ty_level): (&T::Tm, T::Lv),
        ) = judge::type_head_or_none(s, ty)?
        .collect()
        .map(|(k, value)| (!c.free.contains(&k)).then_some(*value))
        // (no value is made over these binders, so their types are never read)
        // It goes as deep as the pattern has places.
        [a, b, q]: [T::Tm; 3],
        a = vec![s.tuple_tm(a)];
        along
        Along {
        along.indices.push(value);
        args.extend(a);
        args.push(s.var(along.var));
        args.push(s.var(y.var));
        Bound::fresh(s, ty, Hint::Nothing)
        case: &mut dyn FnMut(&mut S, &ConDecl<T>, &[Bound<T>], &[T::V]) -> Ask<T::Tm>,
        con: T::Con,
        data: &DataHead<T>,
        else {
        for c in &self.declared.cons {
        for k in 0..self.declared.indices {
        for value in forced {
        forced: &[Option<T::V>],
        if cons.len() != 2 || self.declared.mutual() {
        if let Some(n) = of.numeral(s, place) {
        kappa: T::Lv,
        lam_all(s, [p, k].into_iter(), body)
        let (
        let (above_kappa, own) = (above(s, kappa)?, level(s, ty, kappa)?);
        let (cons, mut layers) = (&self.declared.cons, 0);
        let (free, mut nth) = (self.forced.iter().filter(|f| f.is_none()).count(), 0);
        let (j, levels) = (JForm::J, (sigma_level, ty_level));
        let (k_tm, refl) = (s.var(k), s.refl());
        let (mut made, mut values) = (Vec::new(), Vec::new());
        let (sigma, value, sigma_level) = self.sigma.clone().expect("a field is free");
        let (term, ty) = s.scope(|s| {
        let (y, n) = (s.quote_type(ty)?, s.quote(n)?);
        let [p, k] = [(); 2].map(|_| s.fresh(e.ty, Hint::Nothing).0);
        let all: Vec<Bound<S::T>> = [r].into_iter().chain(of).collect();
        let along = Along {
        let along = Bound::fresh(s, e_ty, Hint::Equation);
        let args = quote_all(s, of)?;
        let at = |s: &mut S, f: T::Var, x: T::Tm| {
        let at_any_value = |s: &mut S, what| {
        let body = apply(s, code, args);
        let body = match c.free.is_empty() {
        let body = y.elim(s, (motive, bigger), &of, &mut |s, d, fields, target| {
        let body = y.elim(s, motive, &of, &mut |s, d, _, _| {
        let c = cons.iter().find(over_itself)?.con;
        let cases = of.elim(s, (motive, self.level), &[*x], &mut |s, d, fields, _| {
        let declared = s.declared(data.sort, at)?;
        let e_ty = s.id_type(e.level, e.ty, e.target.value, y.value);
        let element = of.pop().expect("ī and t");
        let elim = |s: &mut S, motive, motive_level, methods, element| -> Ask<T::Tm> {
        let fields = (self.forced.iter())
        let free = (self.forced.iter().zip(fields)).filter(|(forced, _)| forced.is_none());
        let free = at.free(s, fields)?.expect("a field is free");
        let fresh = |s: &mut S| s.fresh(ty, Hint::Nothing).0;
        let head = at_c(s, ps)?;
        let head = ElimHead {
        let into = at_c_of(s, &y.ps, of.iter().map(|x| x.value).collect(), 0)?;
        let later = later.iter().map(|z| s.var(z.var)).collect();
        let len = self.declared.indices;
        let motive = (motive, above(s, kappa)?);
        let motive = at_any_value(s, Left::TheirType)?;
        let motive = lam_all(s, of.iter().map(|x| x.var), into.clone());
        let motive = lam_all(s, of.iter().map(|x| x.var), universe.clone());
        let motive = s.scope(|s| {
        let mut along = along.clone();
        let mut args = quote_all(s, c.indices.iter().copied())?;
        let mut free = quote_all(s, free.map(|(_, value)| *value))?;
        let mut methods = Vec::new();
        let mut of: Vec<T::Tm> = of.iter().map(|x| s.var(x.var)).collect();
        let mut quoted = Vec::new();
        let named = s.shared(term, ty.clone())?;
        let of = Rc::new(Sorted {
        let of = TeleOf::Indices {
        let of = y.indices_and_element(s)?;
        let of = y.indices_and_element(s)?;
        let open = self.open.iter().map(|open| Open {
        let over_itself = |c: &&ConDecl<T>| matches!(&c.fields[..], [one] if one.recursive.is_some_and(|r| r.binders == 0));
        let Place::Con(con, parts) = place else {
        let r = Bound::fresh(s, r_ty, Hint::Nothing);
        let r_ty = s.eval(&universe)?;
        let refl = s.refl();
        let sigma = match sigma {
        let sigma = s.scope(|s| {
        let Some((place, ty)) = self.next(s, along)? else {
        let Some((x, later)) = given.split_first() else {
        let tele = s.con_tele(con, &data.levels, ps)?;
        let term = lam_all(s, all.iter().map(|x| x.var), body);
        let term = lam_all(s, of.iter().map(|x| x.var), body);
        let term = self.from(s, &along, &[])?;
        let ty = s.data_type(self.sort, &self.levels, &self.ps, &values);
        let ty = s.data_type(self.y.sort, &self.y.levels, &self.y.ps, &along.indices);
        let universe = s.universe(kappa);
        let whole = apply(s, head, args);
        let y = Bound::fresh(s, e.ty, Hint::Nothing);
        let z = loop {
        let z = s.con(z, &self.levels, &self.ps, &[]);
        made.push(Bound::fresh(s, ty, Hint::Nothing));
        n: T::V,
        of: &[Bound<T>],
        Ok((term, pi_all(s, &all, universe)?))
        Ok((term, pi_all(s, &of, into)?))
        Ok((term, self.left(s, &along, Left::TheirType)?))
        Ok(apply(s, cases, later))
        Ok(AtTheForced {
        Ok(lam_all(s, [y.var, along.var].into_iter(), body))
        Ok(made)
        Ok(match along.open.last() {
        Ok(match free.len() {
        Ok(s.ascribe(ty, named))
        Ok(s.elim(&head, methods, of, element))
        Ok(s.j(j, levels.0, levels.1, sigma, a, motive, refl, b, q))
        Ok(s.proj_nth(whole, part))
        over_the_parameters(s, data, (AtAFamily::At(c.con), kappa), ps, at, |s, y| {
        ps: &[T::V],
        return Ok(None);
        return Ok(s.refl());
        s.con_tm(self.con, &[], Vec::new(), fields)
        s.eval(&free)
        s.probe_stack();
        s.scope(|s| {
        s.scope(|s| {
        s.tele_type(&Tele { of, len }, earlier)
        s: &mut S,
        s: &mut S,
        s: &mut S,
        s: &mut S,
        Some((0..layers).fold(z, |n, _| s.con(c, &self.levels, &self.ps, &[n])))
        SortOf::Kan(level) => level,
        SortOf::Pretype => or,
        ty: T::V,
        while let Some(open) = along.open.last_mut() {
        }
        }
        }
        }
        }
        }
        }
        })
        })
        })
        })
        })
        })
        });
        });
        });
        })?;
        })?;
        })?;
        })?;
        })?;
        };
        };
        };
        };
        };
        };
        };
        };
        };
        };
        };
        };
        };
    (fields.iter().enumerate())
    (ty, level): (V<S>, Lv<S>),
    (which, kappa): (AtAFamily<S::T>, Lv<S>),
    ) -> Ask<AtTheForced<T>> {
    ) -> Ask<T::Tm> {
    ) -> Ask<T::Tm> {
    ) -> Ask<T::Tm> {
    /// `ap (c f̄) q : Id T (c f̄ a) (c f̄ b)`, of `q : Id Σ a b`.
    /// `by n : (M : Y → Type κ) → M n → ((k : Y) → M k) → (i : Y) → M i`, at such a Y: its second argument where i is n, and its third at i elsewhere. It recurses on n, which stands in the term once.
    /// `c f̄ a.0 a.1 …`
    /// A function of the places that are left. `given` are variables that stand at the first of them.
    /// by position: a forced field's value
    /// its value where ī is the pattern, at the forced fields, and t with its type
    /// the constructors of the pattern that are being gone through, the innermost last
    /// The eliminator at `motive`, a λ over ī and t into `Type motive_level`; `case` gives what each method has beneath its fields, from those and the indices of its target.
    /// The free ones among `fields`, as one element of Σ.
    /// The function, and its type.
    /// The next place, with its type.
    /// the type of its value, and that type's level
    /// The value of `place`, if it is `cⁿ z` for an n over 1 and Y has those two constructors alone: c over Y itself, and z with no field.
    /// With `value` at the next place.
    /// ī and `t : Y ps ī`, made in the scope in which this is called.
    /// Σ as a term and as a value, and its level; none where no field is free
    [target, scrutinee]: [&[V<S>]; 2],
    [target, scrutinee]: [&[V<S>]; 2],
    Ask, At, AtAFamily, Bound, ConDecl, Declared, ElimHead, Hint, JForm, Lv, Place, Sem, SortOf,
    at.ap(s, (&ty, data.level), [a, b, q])
    at: At<S>,
    at: At<S>,
    at: At<S>,
    at: At<S>,
    at: At<S>,
    c: &AtTheForced<S::T>,
    c: &Invertible<S::T>,
    c: &Invertible<S::T>,
    c: &Invertible<S::T>,
    c: &Invertible<S::T>,
    c: crate::sem::Con<S>,
    con: T::Con,
    con: T::Con,
    data: &DataHead<S::T>,
    data: &DataHead<S::T>,
    data: &DataHead<S::T>,
    data: &DataHead<S::T>,
    data: &DataHead<S::T>,
    data: &DataHead<S::T>,
    declared: Rc<Declared<T>>,
    done: Vec<T::V>,
    Elsewhere,
    elsewhere: Tm<S>,
    fn ap<S: Sem<T = T>>(
    fn by_a_numeral<S: Sem<T = T>>(
    fn clone(&self) -> Self {
    fn con<S: Sem<T = T>>(&self, s: &mut S, a: Option<&T::Tm>) -> T::Tm {
    fn element(&self, s: &mut S, along: &Along<'p, S::T>) -> Bound<S::T> {
    fn elim<S: Sem<T = T>>(
    fn free<S: Sem<T = T>>(&self, s: &mut S, fields: &[T::V]) -> Ask<Option<T::Tm>> {
    fn from(&self, s: &mut S, along: &Along<'p, S::T>, given: &[Bound<S::T>]) -> Ask<Tm<S>> {
    fn index_type<S: Sem<T = T>>(&self, s: &mut S, earlier: &[T::V]) -> Ask<T::V> {
    fn indices_and_element<S: Sem<T = T>>(&self, s: &mut S) -> Ask<Vec<Bound<T>>> {
    fn left(&self, s: &mut S, along: &Along<'p, S::T>, what: Left) -> Ask<Tm<S>> {
    fn new<S: Sem<T = T>>(
    fn next(&self, s: &mut S, along: &Along<'p, S::T>) -> Ask<Option<(&'p Place<S::T>, V<S>)>> {
    fn numeral<S: Sem<T = T>>(&self, s: &mut S, mut place: &Place<T>) -> Option<T::V> {
    fn whole(&self, s: &mut S, fields: usize) -> Ask<(Tm<S>, Tm<S>)> {
    fn with(&self, s: &mut S, along: &Along<'p, S::T>, mut value: V<S>) -> Along<'p, S::T> {
    forced: Vec<Option<T::Tm>>,
    forced: Vec<Option<T::V>>,
    if a.len() > 1 {
    indices: Vec<T::V>,
    into: Tm<S>,
    kappa: Lv<S>,
    kappa: Lv<S>,
    kappa: Lv<S>,
    let (code, big) = code(s, data, c, kappa, at)?;
    let (v, u) = (s.quote(e.target.value)?, s.quote(e.scrutinee.value)?);
    let a = (c.sigma.as_ref()).map(|sigma| Bound::fresh(s, sigma.1, Hint::Nothing));
    let a = at.free(s, target)?.expect("a field is free");
    let a_tm = a.map(|a| s.var(a.var));
    let above_kappa = above(s, kappa)?;
    let at = AtTheForced::new(s, data, &ps, c.con, &forced_among(c, target))?;
    let at = AtTheForced::new(s, data, &ps, c.con, &forced_among(c, target))?;
    let at_c = |s: &mut S, ps: &[V<S>]| {
    let at_c_of = |s: &mut S, ps: &[V<S>], of: Vec<V<S>>, part: usize| {
    let b = at.free(s, scrutinee)?.expect("a field is free");
    let base = c.con(s, a_tm.as_ref());
    let base = s.eval(&base)?;
    let base = s.scope(|s| {
    let big = s.lv_join(data.level, above_kappa);
    let bigger = above(s, big)?;
    let code = over_the_parameters(s, data, (AtAFamily::Code(c.con), kappa), &ps, at, |s, y| {
    let e = &q.equation;
    let e = Bound::fresh(s, e_ty, Hint::Equation);
    let e_ty = s.id_type(level, ty, base, t);
    let fields = c.fields;
    let free = c.free.iter().map(|k| target[*k]);
    let made = s.made_once(which, &levels, |s| {
    let motive = s.scope(|s| {
    let mut a = quote_all(s, free)?;
    let mut levels = data.levels.clone();
    let mut side = |fields: &[V<S>]| {
    let ps = quote_all(s, ps.iter().copied())?;
    let ps: Vec<V<S>> = data.ps.iter().map(|p| p.value).collect();
    let ps: Vec<V<S>> = data.ps.iter().map(|p| p.value).collect();
    let ps: Vec<V<S>> = data.ps.iter().map(|p| p.value).collect();
    let ps: Vec<V<S>> = data.ps.iter().map(|p| p.value).collect();
    let q = s.var(q.q.var);
    let Some((_, sigma, level)) = at.sigma.clone() else {
    let Some(q) = part else {
    let ty = s.quote_type(e.ty)?;
    let ty = s.quote_type(ty)?;
    let universe = s.eval(&universe)?;
    let universe = s.universe(a);
    level(s, universe, a)
    level: Lv<S>,
    levels.push(kappa);
    levels: Vec<T::Lv>,
    make: impl FnOnce(&mut S, &Sorted<S::T>) -> Ask<(Tm<S>, Tm<S>)>,
    of: Rc<Sorted<T>>,
    Ok((a.into_iter().chain([e]).collect(), a_tm))
    Ok((code, big))
    Ok(apply(s, made, ps))
    Ok(match s.sort(ty)? {
    Ok(s.j(JForm::J, e.level, big, ty, v, motive, base, u, q))
    Ok(Some((sigma, level, [side(target)?, side(scrutinee)?])))
    open: Vec<Open<'p, T>>,
    over_the_parameters(s, data, (AtAFamily::Is(c), kappa), &ps, at, |s, y| {
    part: Option<Tm<S>>,
    parts: &'p [Place<T>],
    pattern: &'p [Place<S::T>],
    ps: &[V<S>],
    ps: Vec<T::V>,
    q: &crate::state::EquationAt<S::T>,
    s: &mut S,
    s: &mut S,
    s: &mut S,
    s: &mut S,
    s: &mut S,
    s: &mut S,
    s: &mut S,
    sigma: Option<(T::Tm, T::V, T::Lv)>,
    sort: T::Sort,
    t: V<S>,
    target: &[V<S>],
    Tele, TeleOf, Tm, TypeHead, Types, V,
    TheirType,
    there: &'p dyn Fn(&mut S, &[Option<V<S>>], Bound<S::T>) -> Ask<Tm<S>>,
    ty: V<S>,
    y: &'p Sorted<S::T>,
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
    })
    })
    });
    })?;
    })?;
    })?;
    };
    };
    };
    };
    };
#[derive(Clone, Copy)]
) -> Ask<(Tm<S>, Lv<S>)> {
) -> Ask<(Vec<Bound<S::T>>, Option<Tm<S>>)> {
) -> Ask<Option<(V<S>, Lv<S>, [V<S>; 2])>> {
) -> Ask<Tm<S>> {
) -> Ask<Tm<S>> {
) -> Ask<Tm<S>> {
) -> Ask<Tm<S>> {
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! The terms of conflict and injectivity at an indexed family (7.3). They are made of eliminators and J where a step wants them, over the family's declared parameters.
/// `At_c ps ī t` is a type with an element of it: `(a : Σ) → Id T (c f̄ a) t → Type L` where ī is c's pattern at f̄, and `Unit` elsewhere. `Code_c` goes into that type; it is that element
/// `Code_c ps : (ī) (t : Y ps ī) → (At_c ps ī t).0`. With L = ℓ_Y ⊔ (κ + 1):
/// `Is_c ps : (R : Type κ) (ī) (t : Y ps ī) → Type κ`: R at c, and `R → R` at every other constructor.
/// `J T v (λ y e. Code_c ps ī y a e) (λ P k. k refl) u q`, with a the free fields of `v = c f̄ a`: a function of P and of the continuation. Where no field is free the base is `λ P k. k`.
/// `make`'s term and type, over the family's declared parameters: made once, and applied to `ps`.
/// a and `e : Id T (c f̄ a) t`, made in the scope in which this is called; and a as a term.
/// A data type at levels and parameters.
/// A function of ī and t by cases on ī, along c's pattern.
/// at another constructor, and `Code_c ps ī (c f̄ b) a e` is `(P : Id T (c f̄ a) (c f̄ b) → Type κ) → ((q : Id Σ a b) → P (ap (c f̄) q)) → P e`. Beside it comes L.
/// c at values for its forced fields: the type Σ of its free ones, and c as a function of Σ.
/// How far c's pattern has been gone through.
/// The level of `Type a`.
/// What is made of the places that are left, their patterns not looked at.
/// What stands for q once the step is taken: `ap (c f̄) q'`, or `refl` where no field is free.
/// Σ with its level, and the free fields of the target's side and of the scrutinee's as elements of it; none where no field is free.
/// ℓ, where `ty : Type ℓ`. No field and no universe is a pretype; were one, the kernel would refuse the term that is made with `or`.
enum Left {
fn above<S: Sem>(s: &mut S, a: Lv<S>) -> Ask<Lv<S>> {
fn base_and_equation<S: Sem>(
fn code<S: Sem>(
fn forced_among<T: Types>(c: &Invertible<T>, fields: &[T::V]) -> Vec<Option<T::V>> {
fn level<S: Sem>(s: &mut S, ty: V<S>, or: Lv<S>) -> Ask<Lv<S>> {
fn over_the_parameters<S: Sem>(
impl<'p, S: Sem> ByThePattern<'p, S> {
impl<T: Types> AtTheForced<T> {
impl<T: Types> Clone for Along<'_, T> {
impl<T: Types> Sorted<T> {
pub fn ap_at_the_forced<S: Sem>(
pub fn the_free_fields<S: Sem>(
pub(super) fn inverted<S: Sem>(
pub(super) fn is<S: Sem>(
struct Along<'p, T: Types> {
struct AtTheForced<T: Types> {
struct ByThePattern<'p, S: Sem> {
struct Open<'p, T: Types> {
struct Sorted<T: Types> {
use crate::deriv::{DataHead, Invertible};
use crate::judge;
use crate::sem::{
use std::rc::Rc;
use super::{apply, lam_all, over_the_fields, pi_all, quote_all};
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
};
