

































                    parts.push(s.project(r, *f)?);
                (head, quote_all(s, sides[from..].iter().copied())?)
                (head, Vec::new())
                a1,
                along,
                first_level,
                for f in self.shape.later {
                from,
                inner,
                JForm::J,
                JForm::J,
                let b = Bound::fresh(s, self.a1, first);
                let blank = Bound::fresh(s, blank_ty, Hint::Nothing);
                let blank = Bound::fresh(s, blank_ty, Hint::Nothing);
                let blank_ty = s.id_type(rest_level, at_v1, v_rest, r.value);
                let blank_ty = self.first_equation(s, b.value);
                let body = self.id_to_pair(s, b.value, None)?;
                let body = self.id_to_pair(s, self.v1, Some(r.value))?;
                let c = c.as_ref().expect("one of the two");
                let from = if layers.same { 2 } else { 0 };
                let head = family::inverted(s, &p.data, c, &p.q, &target, kappa, at)?;
                let head = s.heads_at_once(layers, kappa);
                let q2_ty = self.second_equation(s, u1, u_rest, q1.value)?;
                let r = Bound::fresh(s, at_v1, Hint::Nothing);
                let sides = [layers.target, layers.scrutinee, layers.count];
                let target: Vec<V<S>> = p.target_fields.iter().map(|b| b.value).collect();
                let u_rest = self.later_of(s, u)?;
                motive,
                None
                Ok(lam_all(s, [b.var, blank.var].into_iter(), body))
                Ok(lam_all(s, [r.var, blank.var].into_iter(), body))
                q1,
                refl,
                refl,
                rest_level,
                self.level,
                self.level,
                Side::Scrutinee => s.id_type(level, ty, y.value, z.value),
                Side::Target => s.id_type(level, ty, z.value, y.value),
                Some(Bound::fresh(s, q2_ty, Hint::Equation))
                to,
                ty,
                u1,
                v1,
                }
            (lam_all(s, [y, blank].into_iter(), body), s.lam(y, y_tm))
            (None, c) => {
            (Some(layers), _) => {
            ));
            );
            // n = 1: J A₁ v₁ (λ b _. Id T v ⟨b⟩) refl u'₁ q₁
            a,
            a1,
            a1,
            a1: s.tele_type(shape.tele, &[])?,
            ap.tm.clone(),
            args.push(s.var(p.q.q.var));
            args.push(y_tm.clone());
            b_tm,
            base,
            base,
            base,
            c,
            e,
            e,
            family,
            family,
            fields[layer.position] = inner;
            first_level,
            first_level,
            form,
            h_tm,
            id,
            JForm::J,
            JForm::J,
            JForm::JPrime,
            kappa,
            kappa_prime,
            lam_all(s, [y.var, blank.var].into_iter(), body)
            let (refl, to, along) = (s.refl(), s.var(r.var), s.var(e2.var));
            let (ty, from) = (s.quote(at_v1)?, s.quote(v_rest)?);
            let [y, blank] = [(); 2].map(|_| s.fresh(e.ty, Hint::Nothing).0);
            let alpha = Bound::fresh(s, alpha_ty, Hint::Coherence);
            let alpha_ty = s.id_type(self.level, id, e, ap);
            let ap = s.eval(&ap)?;
            let ap = self.ap(s, u, q1.value, q2.map(|q2| q2.value))?;
            let b = Bound::fresh(s, self.a1, first);
            let binders: Vec<_> = [Some(q1), q2, Some(alpha)].into_iter().flatten().collect();
            let blank = Bound::fresh(s, blank_ty, Hint::Nothing);
            let blank = Bound::fresh(s, blank_ty, Hint::Nothing);
            let blank = Bound::fresh(s, unit, Hint::Nothing);
            let blank = Bound::fresh(s, unit_value, Hint::Nothing);
            let blank_ty = match p.side {
            let blank_ty = self.first_equation(s, k.value);
            let body = below_at(s, y_tm);
            let body = pi_all(s, &[r, e2], body)?;
            let body = pi_over(s, vec![(p.q.q.var, e.value)], &p.frame.xi, p.frame.goal)?;
            let body = s.app(is, args);
            let body = s.j(
            let body = s.quote(body)?;
            let body = self.id_to_pair(s, b.value, Some(r.value))?;
            let body = self.later_type(s, k.value)?;
            let e = Bound::fresh(s, e_ty, Hint::Equation);
            let e = Bound::fresh(s, id, Hint::Like(p.q.q.var));
            let e2 = Bound::fresh(s, e2_ty, Hint::Equation);
            let e2 = Bound::fresh(s, e2_ty, Hint::Equation);
            let e2_ty = s.id_type(rest_level, at_v1, v_rest, r.value);
            let e2_ty = self.second_equation(s, b.value, r.value, e.value)?;
            let e_ty = self.first_equation(s, b.value);
            let id = s.id_type(self.level, self.ty, self.v, u);
            let inner = s.scope(|s| {
            let k = Bound::fresh(s, self.a1, Hint::Component(self.shape.fields[0]));
            let last = i + 1 == p.path.len();
            let motive = s.scope(|s| {
            let mut fields: Vec<V<S>> = layer.fields.iter().map(|f| f.value).collect();
            let q1 = Bound::fresh(s, q1_ty, Hint::Equation);
            let q1_ty = self.first_equation(s, u1);
            let q2 = if self.rest.is_some() {
            let r = Bound::fresh(s, at_v1, Hint::Nothing);
            let r = Bound::fresh(s, r_ty, Hint::Nothing);
            let r_ty = self.later_type(s, b.value)?;
            let refl = s.refl();
            let u1 = s.project(u, self.shape.fields[0])?;
            let unit = s.eval(&unit)?;
            let unit = s.unit(level);
            let unit = s.unit(level);
            let unit_value = s.eval(&unit)?;
            let y = Bound::fresh(s, ty, Hint::Nothing);
            let y_tm = s.var(y);
            let y_tm = s.var(y.var);
            level,
            level,
            level: q.equation.level,
            motive,
            motive,
            motive_level,
            None => {}
            Ok(lam_all(s, [b.var, e.var].into_iter(), body))
            Ok(lam_all(s, [k.var, blank.var].into_iter(), body))
            Ok(lam_all(s, [r.var, e2.var].into_iter(), body))
            Ok(s.lam(e.var, body))
            Ok(s.pi(blank.var, unit, r))
            part = s.proj_nth(part, 2 * layer.nth + usize::from(!last));
            pi_all(s, &binders, r.clone())
            q1,
            q_tm.clone(),
            record.rest = Some((record.later_of(s, v)?, level));
            rest: None,
            rest_level,
            return Ok(s.j(
            return s.project(w, *only);
            s.con(layer.con, &p.data.levels, &ps_values, &fields)
            shape,
            Side::Scrutinee => s.id_type(level, p.ty, p.witness, w.value),
            Side::Scrutinee => s.id_type(level, ty, c, z),
            Side::Target => s.id_type(level, p.ty, w.value, p.witness),
            Side::Target => s.id_type(level, ty, z, c),
            Some(r) => parts.push(r),
            Some(r) if self.shape.fields.len() > 2 => {
            term = s.lam(blank.var, term);
            ty,
            ty: q.equation.ty,
            u1,
            v,
            v1,
            v1,
            v1: s.project(v, shape.fields[0])?,
            z_tm,
            }
            }
            }
            } else {
            })?;
            })?;
            };
            };
        );
        );
        );
        );
        .flatten()
        .into_iter()
        // `Y.Below {ℓ̄ κ'} …` lands in `Type (κ' ⊔ ℓ_Y)`, which is κ' here: κ' = ℓ_Y ⊔ κ_R.
        // What is generalized is C[z], which stands on the side that x does not.
        // λ b e. (r : L[b]) → Q₂(b, r, e) → Id T v ⟨b , r⟩
        // λ r e₂. J L[v₁] v⁺ (λ r' _. Id T v ⟨v₁ , r'⟩) refl r e₂
        // π: `.(2n+1)` for each layer above, `.(2n)` at the last, n being the layer's `nth` (9.6).
        args.extend(quote_all(s, indices.iter().copied())?);
        args.push(lam_all(s, p.parts.iter().map(|part| part.q.var), beneath));
        args.push(motive.clone());
        args.push(s.scope(|s| -> Ask<Tm<S>> {
        args.push(s.tuple_tm(Vec::new()));
        args.push(y);
        fields: &p.fields,
        first_level: p.parts[0].equation.level,
        for (i, layer) in p.path.iter().enumerate() {
        if let [only] = later {
        if let Some(level) = padding {
        if let Some(level) = shape.rest_level {
        if p.layers.is_some() {
        later: &p.later,
        let (a1, v1) = (s.quote(self.a1)?, s.quote(self.v1)?);
        let (a1, v1) = (s.quote(self.a1)?, s.quote(self.v1)?);
        let (base, b_tm, e) = (s.quote(v_rest)?, s.quote(b)?, s.quote(e)?);
        let (e, a) = (s.var(q.q.var), s.var(alpha.var));
        let (e, kappa) = (&p.q.equation, level_of_the_frame(s, &p.frame));
        let (h_tm, q_tm) = (s.var(h.var), s.var(q.var));
        let (head, mut args) = match (&p.layers, &p.invertible) {
        let (motive, base) = s.scope(|s| {
        let (ty, c) = (s.quote(ty)?, s.quote(c)?);
        let (u1, q1) = (s.quote(u1)?, s.quote(q1)?);
        let (v, u) = (s.quote(e.target.value)?, s.quote(e.scrutinee.value)?);
        let (v_rest, rest_level) = self.rest.expect("Q₂ is stated with two fields or more");
        let alpha = Bound::fresh(s, alpha_ty, Hint::Coherence);
        let alpha_ty = s.id_type(level, id, q.q.value, ap.value);
        let at_v1 = self.later_type(s, self.v1)?;
        let base = s.scope(|s| {
        let beneath = lam_over(s, &p.rebound, rest);
        let blank = Bound::fresh(s, blank_ty, Hint::Nothing);
        let blank_ty = s.id_type(level, id, e.value, ap.value);
        let body = pi_all(s, &[q], r)?;
        let body = pi_over(s, puts, &p.frame.xi, p.frame.goal)?;
        let body = pi_over(s, puts, &p.frame.xi, p.frame.goal)?;
        let body = pi_over(s, vec![(q.q.var, e.value)], &frame.xi, frame.goal)?;
        let body = s.app(k_tm, refls);
        let body = s.app(part, vec![q_tm]);
        let body = s.pi(k.var, k_ty, r.clone());
        let c = around(s, z);
        let c = around(s, z.value);
        let e = Bound::fresh(s, e_ty, Hint::Like(p.q.q.var));
        let e = Bound::fresh(s, id, Hint::Like(q.q.var));
        let e_ty = s.id_type(level, ty, v, u.value);
        let end = Bound::fresh(s, e.ty, Hint::Nothing);
        let family = s.scope(|s| {
        let family = s.scope(|s| {
        let first = Hint::Component(self.shape.fields[0]);
        let first_level = self.shape.first_level;
        let first_level = self.shape.first_level;
        let form = JForm::from(p.side.other());
        let h = Bound::fresh(s, h_ty, Hint::Below);
        let h_ty = below_at(s, z_tm.clone());
        let h_ty = s.eval(&h_ty)?;
        let id = id_of(s, &p.q);
        let id = s.id_type(self.level, self.ty, self.v, pair);
        let id = s.quote(id)?;
        let is = family::is(s, &p.data, p.heads.1, kappa, at)?;
        let j = s.j(
        let j = s.j(JForm::J, e.level, kappa, ty, v, motive, base, u, q);
        let k = Bound::fresh(s, k_ty, Hint::Nothing);
        let k = Bound::fresh(s, k_value, Hint::Nothing);
        let k_tm = s.var(k.var);
        let k_ty = record.continuation_type(s, u.value, e.value, &r)?;
        let k_ty = record.continuation_type(s, v, refl, &r)?;
        let k_ty = s.eval(&k_ty)?;
        let k_value = s.eval(&k_ty)?;
        let kappa = level_of_the_frame(s, &p.frame);
        let later = &self.shape.fields[1..];
        let motive = s.scope(|s| {
        let motive_level = s.lv_join(rest_level, self.level);
        let moved = s.eval(&moved)?;
        let moved = s.j(
        let mut args = ps.clone();
        let mut args = vec![pi_over(s, Vec::new(), &p.frame.xi, p.frame.goal)?];
        let mut part = s.j(
        let mut parts = vec![x];
        let mut record = Record {
        let mut term = s.j(
        let pair = self.pair(s, x, r)?;
        let parts: Vec<V<S>> = later.iter().map(|f| s.project(w, *f)).collect::<Ask<_>>()?;
        let puts = vec![(p.q.q.var, q.value)];
        let puts = vec![(p.w, w.value), (p.q.q.var, q.value)];
        let q = Bound::fresh(s, q_ty, Hint::Equation);
        let q = Bound::fresh(s, q_ty, Hint::Equation);
        let q = Bound::fresh(s, q_ty, Hint::Like(p.q.q.var));
        let q = Bound::fresh(s, q_ty, Hint::Like(p.q.q.var));
        let q = s.var(p.q.q.var);
        let q2 = q2.expect("with two fields or more there is a q₂ (7.2)");
        let q_ty = equation_at(s, z.value);
        let q_ty = equation_at(s, z.value);
        let q_ty = match p.side {
        let q_ty = s.id_type(e.level, e.ty, e.target.value, end.value);
        let refl = s.refl_at(ty, v);
        let refls = (0..=p.parts.len()).map(|_| s.refl()).collect();
        let Some((v_rest, rest_level)) = self.rest else {
        let spine = vec![s.quote(u_rest)?, s.quote(q2)?];
        let ty = s.quote_type(e.ty)?;
        let ty = self.later_type(s, b)?;
        let ty = self.later_type(s, w1)?;
        let u = Bound::fresh(s, ty, Hint::Nothing);
        let u1 = s.project(u, self.shape.fields[0])?;
        let u_rest = self.later_of(s, u)?;
        let v = q.equation.target.value;
        let w = Bound::fresh(s, p.ty, Hint::Like(p.w));
        let w1 = s.project(w, self.shape.fields[0])?;
        let z = Bound::fresh(s, ty, Hint::Like(p.x));
        let z = Bound::fresh(s, ty, Hint::Like(p.x));
        let z_tm = s.var(z.var);
        match p.side {
        match r {
        motive_level = s.lv_join(motive_level, l);
        Ok(lam_all(s, [e.var, blank.var].into_iter(), body))
        Ok(lam_all(s, [end.var, q.var].into_iter(), body))
        Ok(lam_all(s, [u.var, e.var].into_iter(), body))
        Ok(lam_all(s, [w.var, q.var].into_iter(), body))
        Ok(lam_all(s, [z.var, h.var, q.var].into_iter(), body))
        Ok(record)
        Ok(s.app(j, spine))
        Ok(s.id_type(rest_level, ty, moved, r))
        Ok(s.lam(alpha.var, term))
        Ok(s.lam(k.var, body))
        Ok(s.lam(z.var, body))
        Ok(s.tuple(self.ty, &parts))
        Ok(s.tuple(ty, &parts))
        p.path.iter().rev().fold(z, |inner, layer| {
        r = s.scope(|s| {
        rest_level: p.parts.get(1).map(|q2| q2.equation.level),
        return Ok(apply_over(s, head, args, &p.frame.xi));
        return Ok(apply_over(s, j, Vec::new(), &p.frame.xi));
        s.app(below.clone(), args)
        s.id_type(self.shape.first_level, self.a1, self.v1, b)
        s.quote(id)
        s.quote(p.q.equation.scrutinee.value)?,
        s.quote(ty)?,
        s.quote(v)?,
        s.scope(|s| {
        s.tele_rest(self.shape.tele, &[x])
        Step::Conflict(x) => conflict(s, x.parts(), at),
        Step::Cycle(x) => cycle(s, x.parts(), at),
        Step::Heads(x) => heads(s, x.parts(), rest(), at),
        Step::OneElement(x) => one_element(s, x.parts(), rest()),
        Step::Opening(x) => opening(s, x, rest()),
        Step::Record(x) => record(s, x.parts(), rest()),
        Step::Solution(x) => solution(s, x.parts(), rest()),
        tele: &p.tele,
        term = Some(step(s, one, term, at)?);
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
        });
        })?);
        })?;
        })?;
        })?;
        })?;
        };
        };
        };
        };
    );
    // 7.12: `headsⁿ a b n (λ e. Π Ξ[e/q]. G[e/q]) (λ q'' Ξ. rest) q Ξ`, or `sameⁿ n (λ e. …) (λ Ξ. rest) q Ξ`.
    // 7.3 likewise: `J … u q (λ e. Π Ξ[e/q]. G[e/q]) (λ q'' Ξ. rest) Ξ`.
    // 7.3: `J T v (λ y _. Is_c ps (Π Ξ. G) ī y) (λ r. r) u q Ξ`, c being u's head
    // 9.5: the motive binds q₁, q₂ and α, so its level is κ_R joined with the levels of their types.
    // 9.5: κ' is P's own level, ℓ_Y ⊔ κ_R; no padding.
    // `Id T v u` has T's level (9.5).
    // C[z]: t with z at the position that the search found, and there alone.
    /// `(q₁ : Id A₁ v₁ u'₁) (q₂ : Q₂(u'₁, u'⁺, q₁)) (α : Id (Id T v u') e' (ap(u', q₁, q₂))) → R`: the type of
    /// `ap(u', q₁, q₂)`, all by J (9.1).
    /// `Id A₁ v₁ b`.
    /// `Id T v ⟨x , r⟩`, read back.
    /// `L[x]`.
    /// `Q₂(b, r, e) = Id L[b] (J A₁ v₁ (λ k _. L[k]) v⁺ b e) r`. **The carrying stands always**, also where
    /// `⟨x , r⟩`, or `⟨x⟩` at n = 1.
    /// L does not depend on its variable.
    /// the continuation at (u', e').
    /// The fields of T's OWN head form, f₁ … fₙ, n ≥ 1.
    /// The fields of the head form of L, the later fields as one type. Empty with two fields or fewer.
    /// The level of A₁.
    /// The level of L; none at n = 1.
    /// Their types.
    /// v⁺ with L's level; none at n = 1.
    /// w⁺: `w.f₂` at n = 2; otherwise the tuple of the later fields.
    a1: V<S>,
    ap: &Emitted<S::T>,
    apply_over(s, head, args, &frame.xi)
    args.extend([motive, f, s.var(p.x), s.var(p.q.q.var)]);
    args.push(lam_all(s, p.parts.iter().map(|part| part.q.var), end));
    args.push(r);
    args.push(s.quote(q.equation.scrutinee.value)?);
    args.push(s.quote(q.equation.target.value)?);
    args.push(s.var(q.q.var));
    at: At<S>,
    at: At<S>,
    ConflictParts, CycleParts, DataHead, Emitted, Frame, HeadsParts, OneElementParts, RecordParts,
    data: &DataHead<S::T>,
    fn ap(&self, s: &mut S, u: V<S>, q1: V<S>, q2: Option<V<S>>) -> Ask<Tm<S>> {
    fn continuation_type(&self, s: &mut S, u: V<S>, e: V<S>, r: &Tm<S>) -> Ask<Tm<S>> {
    fn first_equation(&self, s: &mut S, b: V<S>) -> V<S> {
    fn id_to_pair(&self, s: &mut S, x: V<S>, r: Option<V<S>>) -> Ask<Tm<S>> {
    fn later_of(&self, s: &mut S, w: V<S>) -> Ask<V<S>> {
    fn later_type(&self, s: &mut S, x: V<S>) -> Ask<V<S>> {
    fn new(s: &mut S, q: &EquationAt<S::T>, shape: &'a RecordShape<'a, S::T>) -> Ask<Self> {
    fn pair(&self, s: &mut S, x: V<S>, r: Option<V<S>>) -> Ask<V<S>> {
    fn second_equation(&self, s: &mut S, b: V<S>, r: V<S>, e: V<S>) -> Ask<V<S>> {
    for l in [Some(shape.first_level), shape.rest_level, Some(level)]
    for one in steps.iter().rev() {
    frame: &Frame<S::T>,
    frame: &Frame<S::T>,
    frame: &Frame<S::T>,
    head: Tm<S>,
    if let Some(indices) = &p.indices {
    if let Some(level) = padding {
    if p.layers.is_some() || p.invertible.is_some() {
    if padding.is_some() {
    let (head, args, padding) = no_confusion(s, &p.q, &p.data, &p.frame, which, at)?;
    let (head, mut args, padding) = no_confusion(s, &p.q, &p.data, &p.frame, which, at)?;
    let (ty, a) = (s.quote_type(p.ty)?, s.quote(p.witness)?);
    let (ty, level) = (p.q.equation.ty, p.q.equation.level);
    let (ty, level, v) = (record.ty, record.level, record.v);
    let (ty, v, u) = (
    let (v, u) = (s.quote(e.target.value)?, s.quote(e.scrutinee.value)?);
    let (w, q) = (s.var(p.w), s.var(p.q.q.var));
    let around = |s: &mut S, z: V<S>| {
    let base = lam_over(s, &p.rebound, rest);
    let base = lam_over(s, &p.rebound, rest);
    let base = lam_over(s, rebound, rest);
    let base = s.scope(|s| {
    let below = s.derived(p.data.sort, Derived::Below, &levels, at)?;
    let below_at = |s: &mut S, y: Tm<S>| {
    let continuation = lam_all(s, p.parts.iter().map(|part| part.q.var), end);
    let e = &p.q.equation;
    let e = &q.equation;
    let end = on_the_coherence(s, &p.q, &p.ap, &p.frame, &p.rebound, rest, None)?;
    let end = on_the_coherence(s, &p.q, &p.ap, &p.frame, &p.rebound, rest, padding)?;
    let equation_at = |s: &mut S, z: V<S>| {
    let f = s.scope(|s| {
    let head = s.derived(data.sort, which, &levels, at)?;
    let head = s.derived(p.data.sort, Derived::RecBelow, &levels, at)?;
    let id = id_of(s, q);
    let j = s.j(JForm::J, e.level, kappa, ty, v, motive, base, u, q);
    let j = s.j(JForm::J, level, motive_level, ty, v, motive, base, u, q);
    let j = s.j(p.side.into(), level, kappa, ty, a, motive, base, w, q);
    let kappa = level_of_the_frame(s, &p.frame);
    let kappa = level_of_the_frame(s, &p.frame);
    let kappa = level_of_the_frame(s, frame);
    let kappa = level_of_the_frame(s, frame);
    let kappa_prime = s.lv_join(p.data.level, kappa_r);
    let kappa_r = level_of_the_frame(s, &p.frame);
    let level = p.q.equation.level;
    let level = q.equation.level;
    let motive = s.scope(|s| {
    let motive = s.scope(|s| {
    let motive = s.scope(|s| {
    let motive = s.scope(|s| {
    let motive = s.scope(|s| {
    let mut args = ps;
    let mut args = quote_all(s, data.ps.iter().map(|p| p.value))?;
    let mut levels = data.levels.clone();
    let mut levels = p.data.levels.clone();
    let mut motive_level = level_of_the_frame(s, &p.frame);
    let mut r = pi_over(s, Vec::new(), &frame.xi, frame.goal)?;
    let mut term = rest;
    let padding = (!s.declared(data.sort, at)?.in_type_zero).then_some(data.level);
    let ps = quote_all(s, ps_values.iter().copied())?;
    let ps_values: Vec<V<S>> = p.data.ps.iter().map(|p| p.value).collect();
    let q = s.var(p.q.q.var);
    let q = s.var(p.q.q.var);
    let r = pi_over(s, Vec::new(), &p.frame.xi, p.frame.goal)?;
    let r = pi_over(s, Vec::new(), &p.frame.xi, p.frame.goal)?;
    let record = Record::new(s, &p.q, &shape)?;
    let record = Record::new(s, q, shape)?;
    let record = Record::new(s, q, shape)?;
    let rest = || rest.expect("a step that does not refute leaves a state, and has its term (7.0)");
    let shape = RecordShape {
    let tm = record.ap(s, u, parts[0].q.value, parts.get(1).map(|q2| q2.q.value))?;
    let ty = s.quote_type(e.ty)?;
    let u = q.equation.scrutinee.value;
    let u = q.equation.scrutinee.value;
    let u1 = s.project(u, shape.fields[0])?;
    let u_rest = record.later_of(s, u)?;
    let value = s.eval(&tm)?;
    let which = Derived::NoConfusion;
    let which = Derived::NoConfusionAt(p.con);
    level: Lv<S>,
    level_over(s, &frame.xi, frame.goal_level)
    levels.push(kappa);
    levels.push(kappa_prime);
    match step {
    mut args: Vec<Tm<S>>,
    Ok((head, args, padding))
    Ok(apply_no_confusion(s, head, args, padding, &p.frame))
    Ok(apply_no_confusion(s, head, args, padding, &p.frame))
    Ok(apply_over(s, head, args, &p.frame.xi))
    Ok(apply_over(s, j, vec![continuation], &p.frame.xi))
    Ok(apply_over(s, j, Vec::new(), &p.frame.xi))
    Ok(apply_over(s, j, Vec::new(), &p.frame.xi))
    Ok(Emitted { tm, value })
    Ok(term.expect("no step and no rest: a case that is neither refuted nor has a subtree (5.3)"))
    padding: Option<Lv<S>>,
    padding: Option<Lv<S>>,
    parts: &[EquationAt<S::T>],
    pub fields: &'a [T::Field],
    pub first_level: T::Lv,
    pub later: &'a [T::Field],
    pub rest_level: Option<T::Lv>,
    pub tele: &'a Tele<T>,
    q1: V<S>,
    q: &EquationAt<S::T>,
    q: &EquationAt<S::T>,
    q: &EquationAt<S::T>,
    q: &EquationAt<S::T>,
    rebound: &[Entry<S::T>],
    record.second_equation(s, u1, u_rest, q1)
    rest: Option<(V<S>, Lv<S>)>,
    rest: Option<Tm<S>>,
    rest: Tm<S>,
    s.id_type(e.level, e.ty, e.target.value, e.scrutinee.value)
    s.scope(|s| {
    s: &mut S,
    s: &mut S,
    s: &mut S,
    s: &mut S,
    s: &mut S,
    s: &mut S,
    shape: &'a RecordShape<'a, S::T>,
    shape: &RecordShape<'_, S::T>,
    shape: &RecordShape<'_, S::T>,
    SolutionParts, Step,
    steps: &[Step<S::T>],
    ty: V<S>,
    v1: V<S>,
    v: V<S>,
    which: Derived<S::T>,
    {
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
    })?;
    })?;
    })?;
    })?;
    })?;
    })?;
    })?;
    };
    };
    };
    };
) -> Ask<(Tm<S>, Vec<Tm<S>>, Option<Lv<S>>)> {
) -> Ask<Emitted<S::T>> {
) -> Ask<Tm<S>> {
) -> Ask<Tm<S>> {
) -> Ask<V<S>> {
) -> Tm<S> {
// ---------------------------------------------------------------------------------------------
// ---------------------------------------------------------------------------------------------
// ---------------------------------------------------------------------------------------------
// ---------------------------------------------------------------------------------------------
// ---------------------------------------------------------------------------------------------
// ---------------------------------------------------------------------------------------------
// ---------------------------------------------------------------------------------------------
// ---------------------------------------------------------------------------------------------
// ---------------------------------------------------------------------------------------------
// ---------------------------------------------------------------------------------------------
// 7.1, 7.9
// 7.2: Record
// 7.4, 7.7: no_confusion
// 7.4: the cycle
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
// The step on a coherence α (7.2, 7.7)
//!
//! **Every step's term has the type `Π Ξ. G` and is applied to Ξ** (7.0), whether or not anything names
//! the new binders that the step's record holds as `rebound`.
//! The terms of the steps (7.1 to 7.9; 8.2's is [`super::nodes::opening`]).
//! what is bound again. *rest* is the term of the state that the step leaves; it stands under `λ Ξ`, over
/// 7.1: `J T v (λ _ q'. Π Ξ[q'/q]. G[q'/q]) (λ Ξ. rest) u q Ξ`. The end that J generalizes is bound and
/// 7.2's `ap(u, q₁, q₂)`, which the deciding code needs as a value before the step is made: the state
/// 7.2's `Q₂(u₁, u⁺, q₁)`: the type at which q₂ is bound. It stands at the scrutinee's side's type, and the
/// 7.2:
/// 7.4, conflict: `Y.no_confusion ps_Y (Π Ξ. G) v u q Ξ`.
/// 7.4, cycle: `Y.rec_below {ℓ̄ κ'} ps_Y P F x q Ξ`, with
/// 7.7's continuation is then `λ q̄'' α _. J' …`, and `record {}` is passed before Ξ. The formulas at `conflict`
/// 7.7: `Y.no_confusion ps_Y (Π Ξ. G) v u q (λ q̄'' α. J' … (λ Ξ. rest) q α) Ξ`. The continuation is
/// 7.9: `J T a' (λ w' q'. Π Ξ[w', q']. G[w', q']) (λ Ξ. rest) w q Ξ`, or J': it goes by where w is
/// `F = λ z H q'. (J' T z (λ y _. Y.Below {ℓ̄ κ'} ps_Y P y) H C[z] q').π q'`
/// `Id T v u`: the target's side is spelled first (5.1).
/// `J T v (λ u' e'. ((q₁ …) (q₂ …) (α …) → R) → R) (λ k. k refl refl refl) u q (λ q₁ q₂ α. J' … q α) Ξ`,
/// `P = λ z. Id T C[z] z → Π Ξ. G` and
/// `Y.no_confusion {ℓ̄ κ}`, its arguments `ps_Y R v u q`, and ℓ_Y if R is padded (9.5): R is
/// `Y.no_confusion` applied to its arguments, to `record {}` if R was padded (9.5), and to Ξ.
/// `λ α. J' (Id T v u) ap (λ e' _. Π Ξ[e'/q]. G[e'/q]) (λ Ξ. rest) q α`: the end of 7.2's and of 7.7's
/// `Π Ξ. G`, κ its level κ_R. If Y is declared in `Type 0`, R is passed as it is. Otherwise `Unit {ℓ_Y} → R` is:
/// and `heads` show the form without padding.
/// carry. It is filled from head forms that the deciding code has asked: the emitting code asks no head
/// continuation. With `padding` the continuation has a last argument `_ : Unit {ℓ_Y}` (9.5).
/// equations these are: derived definitions are asked for on its account.
/// form and no sort.
/// goes through `[ap(u, q₁, q₂)/q]`. `parts` is q₁, and q₂ unless T has one field.
/// never named.
/// One step's term (7.1 to 7.9, 8.2), of type `Π Ξ. G` and applied to Ξ (7.0). `rest` is the term of the state
/// passed even where q̄'' is empty, for a constructor with no field.
/// R being `Π Ξ. G`.
/// spelled.
/// step refutes.
/// target's side's rest is carried forward into it. T has two fields or more.
/// target's. `Π Ξ. G` is not generalized.
/// that the step leaves; a step that refutes takes none. `at` is the span of the split or of the node whose
/// The head form of the record type T at which a Record step stands, with the levels that its terms
/// The steps wrapped round `rest`, the last step innermost. `rest` is `None` exactly where the last
/// What 7.2's formulas are stated over: T, v, A₁, v₁ and v⁺.
/// where x is on the scrutinee's side; the equation the other way round, and J, where it is on the
/// κ_R, the level of `Π Ξ. G` (9.5).
fn apply_no_confusion<S: Sem>(
fn conflict<S: Sem>(s: &mut S, p: &ConflictParts<S::T>, at: At<S>) -> Ask<Tm<S>> {
fn cycle<S: Sem>(s: &mut S, p: &CycleParts<S::T>, at: At<S>) -> Ask<Tm<S>> {
fn heads<S: Sem>(s: &mut S, p: &HeadsParts<S::T>, rest: Tm<S>, at: At<S>) -> Ask<Tm<S>> {
fn id_of<S: Sem>(s: &mut S, q: &EquationAt<S::T>) -> V<S> {
fn level_of_the_frame<S: Sem>(s: &mut S, frame: &Frame<S::T>) -> Lv<S> {
fn no_confusion<S: Sem>(
fn on_the_coherence<S: Sem>(
fn one_element<S: Sem>(s: &mut S, p: &OneElementParts<S::T>, rest: Tm<S>) -> Ask<Tm<S>> {
fn record<S: Sem>(s: &mut S, p: &RecordParts<S::T>, rest: Tm<S>) -> Ask<Tm<S>> {
fn solution<S: Sem>(s: &mut S, p: &SolutionParts<S::T>, rest: Tm<S>) -> Ask<Tm<S>> {
impl<'a, S: Sem> Record<'a, S> {
pub fn record_ap<S: Sem>(
pub fn record_rest_type<S: Sem>(
pub fn step<S: Sem>(s: &mut S, step: &Step<S::T>, rest: Option<Tm<S>>, at: At<S>) -> Ask<Tm<S>> {
pub fn steps<S: Sem>(
pub struct RecordShape<'a, T: Types> {
struct Record<'a, S: Sem> {
use crate::deriv::{
use crate::sem::{Ask, At, Bound, Derived, Hint, JForm, Lv, Sem, Side, Tele, Tm, Types, V};
use crate::state::{Entry, EquationAt};
use super::family;
use super::nodes::opening;
use super::{apply_over, lam_all, lam_over, level_over, pi_all, pi_over, quote_all};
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
