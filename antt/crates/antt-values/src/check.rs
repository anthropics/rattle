



































































                                let (a, b) = (m.eval(cx.env, a), m.eval(cx.env, b));
                                m.agrees(cx, [Val::NONE, a, b], BOUNDARY)
                            (m.subst(family, s), m.subst(u, s), m.eval(cx.env, body));
                            self.ck_under(cx, both, &[(a, false), (b, false)], |m, cx, _| {
                            });
                        "ExpectedDataType",
                        "ExpectedDataType",
                        &self.data(DataId(self.aux(generic))).params,
                        all.len() > 2 + params.len() && self.aux(generic) == self.aux(start),
                        break;
                        break;
                        cx.faces
                        generic.tag() == Tag::Data && start.tag() == Tag::Data,
                        let (cx, _) = m.ck_assume(cx, Val::STAR);
                        let (family, u, ours) =
                        let [r, s, a, cap] = [r, s, a, cap].map(|t| m.eval(cx.env, t));
                        let at_s = m.app(line, s);
                        let back = m.coe(s, r, line, side);
                        let both = [phi, psi].map(|t| self.atomic(cx.env, t));
                        let both = self.cof_and(both[0], both[1]);
                        let first = *own.get_or_insert(this);
                        let held =
                        let held = m.agrees(cx, [a, back, cap], BOUNDARY);
                        let line = m.line_of_form(cx, t, line);
                        let one = want(first == this, NO_TYPE.0);
                        let one = want(own == its, NO_TYPE.0);
                        let side = m.eval(cx.env, side);
                        let this = m.stands_behind(faces[..k].iter().map(|it| &it[1]), a, this)?;
                        let this = m.type_or_pretype(cx, a);
                        let u = m.app(u, Val::STAR);
                        m.agrees(cx, [family, ours, u], BOUNDARY)
                        m.check_behind(before(), cx, side, at_s)?;
                        m.notes(held, |it| it.faces[0] = phi)
                        m.notes(one, |it| it.sorts = Some([(k, first), (k, this)].map(told)))
                        m.type_or_pretype(cx, b).map(drop)
                        return Err(No("ExpectedPath"));
                        self.conv_tele(inner.env.top, env, params, of(all), of(self.parts(start)));
                        self.notes(held, |it| it.faces = [phi, psi])?;
                        self.notes(one, |it| it.sorts = Some([first, (k, own)].map(told)))?;
                        self.parts(generic),
                        self.tick();
                        Val::NONE
                    "ExpectedComposite",
                    "ExpectedDataType",
                    "ExpectedFunction",
                    && !matches!(self.terms.node(a), Node::PrfSort(_))
                    (cx, body) = (next, inner);
                    (cx, env, t, pi) = (inner, self.bind(env, x), body, cod);
                    (cx, t) = (self.ck_assume(cx, a).0, b);
                    (cx, t) = (self.let_bound(cx, a, x)?, body);
                    (self.refused_after.last_mut()).expect("an index").1 += 1;
                    (self.terms.node(t), self.terms.node(pi))
                    );
                    )?;
                    )?;
                    .flatten()
                    .map_or(Sort::Pre, Sort::Kan))
                    .with_level(level, cod)
                    [k, j].map(|k| [(rows[k][1], bound), (rows[k][N - 1], bound && N == 2)]);
                    _ => _ = self.kan_type(inner, line)?,
                    break (dom, cod);
                    continue;
                    cx = self.ck_assume(cx, a).0;
                    cx,
                    dims.push(i);
                    Eq(..) | And(..) | Or(..) | Top | Bot | Sym(_)
                    for &[psi, b] in &faces[..k] {
                    if last < cx.changed {
                    if let (Some(first @ (_, its)), Some(own)) = (sort, own) {
                    if let Binder::Proof(_) = binder {
                    if self.terms.loose(t) == 0 {
                    it.pretype = Some((t, cx.env.top as u32))
                    Kind::HComType,
                    let (base, u, x) = (m.subst(base, s), m.subst(u, s), m.eval(cx.env, x));
                    let (cod, cx) = (m.pi_cod(ty, Val::STAR), m.ck_assume(cx, Val::STAR).0);
                    let (dom, behind) = (self.eval(env, dom), cx.env.top - outer);
                    let (generic, start) = (self.former(generic), self.former(start));
                    let (inner, x) = self.ck_assume(cx, dom);
                    let (next, i) = self.ck_assume(cx, Val::INTERVAL);
                    let (params, all) = (
                    let [b, e, u, v] = [b, e, u, v].map(|t| m.eval(cx.env, t));
                    let [r0, s0, a0, cap0, side0] = [r, s, a, cap, side].map(|t| (t, false));
                    let a = self.eval(cx.env, a);
                    let a = self.eval(cx.env, a);
                    let at_s = m.eval_at(cx, line, s);
                    let before = [a, cap];
                    let before = || before.iter().chain(sides[..k].iter().map(|it| &it[2]));
                    let dom = self.ck_sort_of(cx, a)?;
                    let env = self.frame(Lenv::of(all.get(0)), []);
                    let fits = want(binder == binder_for(self.terms, dom), "ExpectedFunction");
                    let generic = self.eval(inner.env, line);
                    let image = m.equiv_app(e, u);
                    let l = self.kan_type(cx, a)?;
                    let live = want(self.clauses(phi).len() > 0, "ExtBoundaryScope");
                    let mut own = None;
                    let Node::ExtLam(inner) = self.terms.node(body) else {
                    let of = m.eval(cx.env, a);
                    let of = m.eval(cx.env, a);
                    let of = |parts: Run<'h>| parts.from(2).to(params.len());
                    let phi = self.atomic(cx.env, face[0]);
                    let reads = [r0, s0, a0, cap0, side0, (line, true)];
                    let s = m.eval(cx.env, s);
                    let same =
                    let ty = m.subst(ty, s);
                    let u = m.app(u, Val::STAR);
                    level = self.terms.build(&mut self.pen).level_max(level, l);
                    level = self.with_level(level, dom);
                    m.agree(cx, at_s, u, v)
                    m.agrees(cx, [b, image, v], BOUNDARY)
                    m.agrees(cx, [base, x, u], BOUNDARY)
                    m.check(cx, body, cod)
                    m.check_behind(&[a, b, e], cx, u, of)?;
                    m.check_behind([&a], cx, u, of)
                    Node::Coe(_) => self.kan_operand(inner, line)?,
                    old.push((k, was));
                    parts.from(2 + data.params.len()),
                    parts.from(2).to(data.params.len()),
                    premise(m, cx, s, rows[k], rows[j])
                    r == s || face,
                    return Err(No("ExpectedDataType"));
                    return Err(No("IndexMismatch"));
                    return Ok(Sort::Pre);
                    self.check_behind(&fields[..n], cx, fields[n], a)
                    self.ck_under(cx, phi, &[(body, false)], |m, cx, s| {
                    self.entries[k].ty = ty;
                    self.entries[last].name,
                    self.kind_of(dom) == Some(Kind::ProofSort),
                    self.notes(fits, |it| (it.domain, it.behind) = (dom, behind as u32))?;
                    self.notes(live, |it| it.faces[0] = face[0])?;
                    self.notes(want(same, MISMATCH), |it| it.line = [generic, start])?;
                    self.refused.2 = [target, indices].map(|it| self.mk_tuple(it.iter()));
                    self.refused_by.at = ty;
                    self.slot(k).set(value.0);
                    self.sp = mark;
                    self.terms.node(a),
                    self.under_text(cx, phi, &[(a, false)], |m, cx, _| {
                    self.under_text(cx, phi, &[(b, true)], |m, cx, _| {
                    self.under_text(cx, phi, &reads, |m, cx, _| {
                    sort = sort.or(own.map(|it| (k, it)));
                    t,
                    ty,
                    ty.tag() == Tag::Data && self.aux(ty) == con.data.0,
                    unreachable!()
                    unreachable!()
                    Val::NONE,
                    vec![r, s],
                    want(
                    want(
                    want(self.kind_of(ty) == Some(Kind::Ext), "ExpectedPath"),
                    want(term, "ExpectedDimension").map(|()| ty),
                    |f: &[Tm; 2]| terms.loose(f[0]) <= n && terms.flags(f[0]) & term::SYM == 0;
                    }
                    }
                    }
                    }
                    } else {
                    })
                    })?;
                    })?;
                    })?;
                    },
                    };
                (
                (
                (env, ty) = self.notes(opened, |it| it.behind = behind)?;
                (ls, info(self, c.data).cons[c.at as usize].path.as_ref()?.ty)
                (self.blank_type_at(id, at).some()).ok_or(No("CannotInfer"))?
                (vec![r], Kind::V, computes, "ExpectedVType")
                )
                )
                )
                );
                );
                )?;
                )?;
                )?;
                // (the frame is given up before the last field, in which records may nest)
                // (the term stands before them)
                // down the telescope, as far as a hypothesis or a closed rest
                _ => self.notes(Err(No(MISMATCH)), |it| {
                a
                a
                assert!(self.kind_of(start) == Some(Kind::DataPart));
                faces.into_iter().try_for_each(|(phi, u)| {
                false => m.equiv_type(ends.0, ends.1),
                family
                fit?;
                for &a in fields {
                for (k, &[phi, a]) in faces.iter().enumerate() {
                for (k, &[phi, line, side]) in sides.iter().enumerate() {
                for _ in 0..n {
                for face in faces {
                if !self.conv_tele(cx.env.top, env, tele, target, indices) {
                if (was[0].flags() | was[1].flags()) & s.dom == 0 {
                if [ty, value] != was {
                if fit.is_err() && self.refused_within.last().map(|it| it.0) == Some(x) {
                if let Node::FCoe(_) = terms.node(t) {
                if let Node::Pi(dom, cod) = self.terms.node(ty) {
                if let Node::PrfSort(phi) = self.terms.node(a) {
                inner.changed = first.min(cx.changed);
                inner.faces = self.mk(Kind::Entry, 1, [cx.faces, s.word, Val::nat(top as u64)]);
                last.map_or(Ok(()), |a| {
                let ((mut env, mut pi), outer) = (self.open_pi(ty)?, cx.env.top);
                let (_, found) = self.v_formation(cx, [r, a, b, e])?;
                let (_, ty) = self.v_formation(cx, [r, a, b, e])?;
                let (data, parts) = (self.data(con.data), self.parts(ty));
                let (env, family, _) = self.shows(ty, opened)?;
                let (env, family, faces) = self.open_ext(ty, &dims)?;
                let (env, own, tele) = self.open_record(ty)?;
                let (env, t) = self.enter(ty);
                let (head, params) = crate::data::spine(terms, line);
                let (mut cx, mut body, mut dims) = (cx, t, Vec::new());
                let (mut cx, mut level) = (cx, self.terms.build(&mut self.pen).level_nat(0));
                let (mut cx, mut t, mut level) = (cx, t, Some(None));
                let (named, n) = (self.named_later(tele), tele.len().saturating_sub(1));
                let (params, indices) = (
                let (r, cap) = (m.eval(cx.env, r), m.eval(cx.env, cap));
                let (r, s) = (self.eval(cx.env, r), self.eval(cx.env, s));
                let (r, s) = (self.eval(cx.env, r), self.eval(cx.env, s));
                let (record, parts) = (self.record(RecId(self.aux(ty))), self.parts(ty));
                let (sort, lv) = (data.cons[con.at as usize].sort, Lenv::of(parts.get(0)));
                let (text, a) = (a, self.eval(cx.env, a));
                let (text, a) = (a, self.eval(cx.env, a));
                let (ty, con) = (self.former(ty), self.con_ref(c));
                let (ty, inner) = (m.subst(ty, s), m.assume_dims(cx, 1));
                let [a, b] =
                let [base, phi, u] = [0, 1, 2].map(|k| self.part(ty, k));
                let [r, s] = [r, s].map(|t| self.eval(cx.env, t));
                let [ty, value] = was.map(|v| self.subst_later(v, s));
                let at = self.place_in(cx.env, t);
                let at_r = m.eval_at(cx, row[1], r);
                let base = self.eval(cx.env, a);
                let base = self.eval(cx.env, b);
                let both = self.cof_and(faces[k], faces[j]);
                let c = self.con_ref(c);
                let cod = self.eval(env, pi);
                let cod = self.type_or_pretype(cx, t)?;
                let computes = r.atom().is_none() && self.kind_of(ty) != Some(Kind::V);
                let count = |_: &mut _| Set::from_iter(names).len() as u32;
                let cx = self.assume_dims(cx, n);
                let cx = self.let_bound(cx, a, x)?;
                let cx = self.let_bound(cx, a, x)?;
                let data = self.data(d);
                let dims = Vec::from_iter(dims.iter().map(|&r| self.eval(cx.env, r)));
                let distinct = (self.terms.build(&mut self.pen)).again([7, labels.0, 0], count);
                let dom = self.pi_dom(ty);
                let earlier = faces[..k].iter().map(|it| &it[1]);
                let end = matches!(self.terms.node(a), Zero | One);
                let env = self.frame(Lenv::of(parts.get(0)), parts.from(1).iter());
                let env = self.frame(Lenv::of(parts.get(0)), parts.from(2).iter());
                let env = self.frame(lv, params.iter());
                let env = self.frame(lv, params.iter());
                let env = self.tuple(cx, &fields[..n], env, &tele[..n], &named)?;
                let env = self.tuple(cx, fields, env, &info.fields, &info.named)?;
                let face = sides.iter().any(|x| self.atomic(cx.env, x[0]) == Val::TOP);
                let face = |&[phi, u]: &[Tm; 2]| (self.atomic(env, phi), self.delay(env, u));
                let faces = Vec::from_iter(faces.iter().map(face));
                let family = self.eval(env, family);
                let family = self.eval(env, family);
                let fit = self.tuple(cx, indices, env, tele, &vec![true; tele.len()]);
                let fits = params.len() == data.params.len() && !tele.is_empty();
                let fits = self.argument(cx, a, env, dom);
                let fits = self.stands_behind([&f].into_iter().chain(&args[..k]), a, fits);
                let former = matches!(
                let found = self.composite((cx, t), [r, s, a], sides)?;
                let from = self.sp;
                let held = m.agrees(cx, [ty, at_r, cap], BOUNDARY);
                let held = self.ck_under(cx, both, &reads, |m, cx, s| {
                let held = want(end || of(Val::INTERVAL), "ExpectedDimension");
                let held = want(former || of(Val::COF_SORT), "ExpectedCofibration");
                let indices = self.pushed(from);
                let info = &data.info().cons[con.at as usize];
                let inner = self.assume_dims(cx, 1);
                let inner = self.assume_dims(cx, 1);
                let l = self.level_succ(l);
                let last = cx.env.top - 1 - mask.trailing_zeros() as usize;
                let last = tele.last().map(|&a| self.eval(env, a));
                let level = self.kan_type(cx, family)?;
                let level = self.v_formation(cx, v)?.0;
                let line = self.line_of_form(cx, t, line);
                let more = self.eval(env, ty);
                let mut sort = None;
                let names = self.terms.labels(labels);
                let Node::Data(d, sort, _) = terms.node(head) else {
                let Node::Ext(n, ..) = self.terms.node(self.text_in(ty)) else {
                let Node::RecTy(labels, fields) = self.terms.node(t) else {
                let of = self.eval(cx.env, family);
                let opened = self.open_ext(ty, &dims);
                let opened = self.open_pi(more);
                let opened = self.open_pi(ty);
                let own =
                let parts = self.parts(start);
                let r = self.eval(cx.env, r);
                let reads = [a[0], a[1], b[0], b[1], (more, false)];
                let rule = |m: &mut Self| m.check_form(cx, t, ty).map(|()| Val::STAR);
                let star = want(matches!(self.terms.node(a), Star), MISMATCH);
                let start = self.apps(start, indices.iter());
                let start = self.eval_at(cx, line, r);
                let start = self.eval_at(cx, line, r);
                let t = self.instantiate(inner, at);
                let t = self.instantiate(inner, at);
                let t = self.instantiate(inner, at);
                let target = self.values(crate::eval::Args::Terms(env, &info.target));
                let tele = &data.sorts[sort as usize].indices;
                let tele = &data.sorts[sort as usize].indices;
                let term = !matches!(ty, Val::INTERVAL | Val::COF_SORT | Val::STAR);
                let told = |(k, it)| (k, if let Sort::Kan(l) = it { Some(l) } else { None });
                let ty = m.subst(ty, s);
                let ty = self.composite((cx, t), [r, s, a], tubes)?;
                let ty = self.former(ty);
                let ty = self.former(ty);
                let ty = self.former(ty);
                let ty = self.former(ty);
                let ty = self.former(ty);
                let ty = self.infer(cx, e)?;
                let ty = self.infer(cx, f)?;
                let ty = self.infer(cx, t)?;
                let ty = self.infer(cx, x)?;
                let ty = self.tcoe_type(r, s, line, indices);
                let ty = self.type_of_index(cx, ix);
                let was = [self.entries[k].ty, Val(self.slot(k).get())];
                let written = self.atomic(cx.env, written);
                lv: cx.env.lv,
                m.check_behind(before.iter().chain(earlier), cx, u, ty)
                m.check_behind(rows[..k].iter().map(|it| &it[1]), inner, row[1], ty)?;
                m.notes(held, |it| it.faces[0] = row[0])
                match terms.node(t) {
                None => self.infer_cube(cx, t)?,
                Ok(())
                Ok((env, labels, fields))
                Ok((env, record.labels, &record.fields))
                Ok(self
                Ok(sort.expect("a face that holds has a clause").1)
                Ok(Sort::Pre)
                record = m.eval(cx.env, r);
                return Err(No("ExpectedCofibration"));
                return self.blames(cx, a, Val::COF_SORT, held);
                return self.blames(cx, a, Val::INTERVAL, held);
                return self.check(cx, t, ty);
                return self.ck_sort_of(cx, t);
                return self.once(cx, t, ty, rule).map(drop);
                return want(self.atomic(env, phi) == Val::TOP, "CofibrationNotEntailed");
                self.atomic(cx.env, row[0]),
                self.blames(
                self.blames(cx, a, Val::INTERVAL, star)?;
                self.carries(cx, t, found, ty)?;
                self.carries(cx, t, found, ty)?;
                self.check(cx, body, family)?;
                self.check(cx, t, cod)
                self.check(cx, t, ty)
                self.check(cx, x, base)?;
                self.check(cx, x, start)?;
                self.check(cx, x, start)?;
                self.check_behind(&[a, b, e, u], cx, v, base)?;
                self.check_behind(&[a, b, e], cx, x, ty)?;
                self.check_behind([&a], cx, cap, base)?;
                self.check_behind([&a], cx, x, ty)?;
                self.check_behind([&text], cx, cap, a)?;
                self.check_behind([&text], cx, x, a)?;
                self.ck_under(cx, phi, &[(x, false)], |m, cx, s| {
                self.ck_under(cx, written, &[(body, true)], |m, cx, s| {
                self.covered(cx, faces)?;
                self.covered(cx, faces)?;
                self.entries[k].ty = ty;
                self.eval(cx.env, a)
                self.eval(cx.env, b)
                self.eval_at(cx, line, s)
                self.former(ty)
                self.infer(cx, body)?
                self.infer(cx, t)?
                self.infer(inner, line)?;
                self.kan_operand(cx, a)?;
                self.keep(asked);
                self.later(cx.env, a)
                self.later(cx.env, t)
                self.line_of_form(cx, t, row[1]),
                self.notes(fits, |it| it.behind = behind - 1)?;
                self.notes(held, |it| it.faces = [rows[k][0], rows[j][0]])?;
                self.notes(opened, |it| it.behind = args.len() as u32)?
                self.once(cx, t, Val::STAR, form)?
                self.overlaps(cx, sides, (true, s), |m, cx, _, [_, line, u], [.., v]| {
                self.part(ty, 0)
                self.partial_element(cx, &[], faces, ty)
                self.partial_element(cx, &[family], faces, of)?;
                self.shows(
                self.shows(ty, want(self.kind_of(ty) == Some(Kind::Sub), MISMATCH))?;
                self.slot(k).set(value.0);
                self.sp = mark;
                self.sp = mark;
                self.sp = mark;
                self.sp = mark;
                self.sp = mark;
                self.sp = mark;
                self.sp = mark;
                self.tick();
                self.tubes(cx, r, a, tubes, cap)?;
                self.type_or_pretype(cx, a)?;
                self.type_or_pretype(cx, a)?;
                self.type_or_pretype(cx, body)
                self.under_text(cx, phi, &[(t, false)], |m, cx, _| {
                self.under_zero(cx, r, &[t], |m, cx, _| {
                self.universe_at(l)
                self.universe_at(level)
                self.universe_at(level)
                self.universe_at(level)
                Some((lv, ty)) => self.closed(lv, ty),
                Sort::Kan(l) => Ok(self.universe_at(l)),
                top: from as usize,
                true => m.equiv_at(level, ends.0, ends.1),
                ty
                Val::NONE
                Val::NONE
                want(
                want(
                want(distinct as usize == names.len(), "InvalidRecordType")?;
                want(faces.iter().all(own), "ExtBoundaryScope")?;
                want(fits, "ExpectedDataType")?;
                want(indices.len() == tele.len(), "IndexMismatch")?;
                want(labels == own, "FieldMismatch")?;
                want(parts.get(1) == Val::nat(sort.into()), "ExpectedDataType")?;
                want(self.equivalent(written, self.part(dom, 0)), MISMATCH)?;
                want(self.kind_of(ty) == Some(Kind::Ext), "ExpectedPath")?;
                want(self.kind_of(ty) == Some(Kind::Sub), MISMATCH)?;
                want(self.terms.level_constant(l) <= MAX_WRITTEN, "LevelTooLarge")?;
                want(ty.tag() == Tag::Pi, "ExpectedFunction")?;
                while let (Node::Lam(binder, body), Node::Pi(dom, cod)) =
                while let Node::Let(a, x, body) = self.terms.node(t) {
                while let Node::Pi(a, b) = self.terms.node(t)
                {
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
                })
                })
                })
                })
                })
                }),
                });
                })?;
                };
                };
                };
            !same
            !same
            "CofibrationNotEntailed",
            (env, ty) = (self.bind(env, a), cod);
            (None, Sort::Kan(l)) => Some(Some(l)),
            (self.refused.0, self.refused.1) = (t, cx.env.top as u32);
            (self.refused_after).push((self.refused_within.len(), equal.count()));
            (Some(k), Sort::Kan(l)) => Some(Some(self.terms.build(&mut self.pen).level_max(k, l))),
            (types.into_iter()).fold(empty, |cx, ty| self.assume(cx, ty).0),
            );
            ..EMPTY
            ..self.refused_by
            .filter(|read| wide(read) == 0 && phi != Val::TOP);
            .iter()
            // (a blank is given nothing for what has died around it)
            // (its level shows only where values are read)
            // the entries that it changes are changed in place, and put back if the premise holds; after a refusal
            // they stay, for `refused_in`
            0 => (Val::NONE, Val::NONE),
            0 => 0,
            _ => Err(No("ExpectedRecord")),
            _ => match self.small_levels(t).map(|()| self.constant(cx, t))? {
            _ => None,
            _ => Ok(Val::STAR),
            _ => return Err(No("CannotInfer")),
            _ => return None,
            _ => self.blames(cx, t, answer, Err(NO_TYPE)),
            _ => self.blames(cx, t, Val::STAR, Err(NO_TYPE)),
            _ => self.check_cube(cx, t, ty),
            _ => self.eval(env, dom),
            _ => self.infer(cx, t)?,
            _ => self.once(cx, t, Val::NONE, |m| m.infer_other(cx, t)),
            _ => self.var(cx.env.top, ty),
            _ => terms.loose(t) as usize - usize::from(bound),
            _ => unreachable!(),
            _ => unreachable!(),
            _ => unreachable!(),
            _ => {
            asked = self.apart(spelled);
            Both(first, _) => return self.check(cx, first, ty),
            CofSort => {
            compared: self.refused_at,
            cx,
            env = self.bind(env, value);
            env: Env {
            Err(NO_TYPE) => Err(No("NotKan")),
            faces.iter().any(|f| self.atomic(cx.env, f[0]) == Val::TOP),
            false => self.line(cx.env, body),
            flags: (self.cut(env, from).flags()) | self.cut(tys, from).flags(),
            for (k, [ty, value]) in old {
            for j in 0..k {
            for k in named.iter().copied().chain(all_from..top) {
            found => found.map(drop),
            if !matches!((self.node(f), self.node(a)), (Node::Blank(_), Node::Star)) {
            if let Some(&(first, _)) = old.first() {
            if record == Val::NONE {
            if self.meter.spent() >= before + DEAR {
            inner = self.ck_define(inner, if proof { Val::STAR } else { ty }, v);
            inner.env.lv = self.subst_lv(cx.env.lv, s);
            Interval => {
            Lam(..) | Let(..) | Con(..) | Rec(..) | ExtLam(_) | InS(_) | Sys(_) | VIn(_)
            let (dom, cod) = loop {
            let (lv, own) = (Self::trim(cx.env.lv, sym), if sym == 0 { 0 } else { SYM });
            let (phi, line) = (
            let (ty, cx) = (m.subst(ty, s), m.assume_dims(cx, 1));
            let a = if named {
            let a = self.eval(env, a);
            let answer = rule(self);
            let answer = rule(self);
            let answer = self.blames(cx, t, mode, answer)?;
            let before = self.meter.spent();
            let behind = (args.len() - k) as u32;
            let depth = self.refused.1 as usize + 1;
            let depth = self.refused.1 as usize;
            let ends = (m.eval(cx.env, a), m.eval(cx.env, b));
            let env = self.frame(Lenv::of(all.get(0)), []);
            let env = self.frame(Lenv::of(parts.get(0)), params.iter());
            let equal = before.into_iter().filter(|it| **it == t);
            let equiv = match m.names_lines {
            let moved = self.subst(root, s);
            let mut inner = cx;
            let mut old = Vec::new();
            let named = self.terms.mask(cod) & 1 == 1;
            let params = parts.from(2).to(data.params.len());
            let proof = self.kind_of(ty) == Some(Kind::ProofSort);
            let reads = [(row[1], true), (r, false), (cap, false)];
            let root = Val(self.slot(usize::MAX).get());
            let same = self.conv_tele(depth, env, &params[..=k], all.from(2), start.from(2));
            let same = self.conv_tele(depth, env, &tele[..=k], built, asked);
            let sort = m.literal_sort(x).expect("a literal of a bound sort");
            let sym = m.sym(sort.0);
            let ty = m.subst(ty, s);
            let value = if named {
            m.agree(cx, ty, a[1], b[1])
            m.agree(cx, ty, u, v)
            m.check(cx, a, m.universe_at(level))?;
            m.check_behind(&[a, b], cx, e, equiv)
            m.make(Kind::Data, Tag::Data, sort.0, own, [lv.word(), Val::nat(0)])
            m.proj(record, labels[j])
            mask => {
            Moved(inner, at) => {
            Node::App(f, args) => self.once(cx, t, Val::NONE, |m| m.infer_app(cx, f, args)),
            Node::Blank(id) => {
            Node::Both(first, _) => self.infer(cx, first)?,
            Node::Box([r, s, ..], sides) => {
            Node::Box([r, s, a, cap], sides) => {
            Node::Cap([r, s, a, x], tubes) => {
            Node::Char(_) => bound(self, Extension::Char),
            Node::Coe([r, s, line, x]) | Node::FCoe([r, s, line, x]) => {
            Node::Con(c, fields) => {
            Node::Data(d, sort, ls) => (ls, info(self, d).sorts[sort as usize].former_ty),
            Node::Def(d, ls) => (ls, self.type_text(d)),
            Node::Elim(d, sort, ls, ..) => (ls, self.elim_type(d, sort)),
            Node::Eq(..) | Node::And(..) | Node::Or(..) | Node::Top | Node::Bot | Node::Sym(_) => {
            Node::Ext(n, family, faces) => {
            Node::ExtApp(e, dims) => {
            Node::ExtLam(_) => {
            Node::HCom([r, _, a, cap], tubes) => {
            Node::InS(x) => {
            Node::Interval | Node::CofSort | Node::PrfSort(_) => return Ok(Sort::Binder),
            Node::Lam(..) => {
            Node::Lam(Binder::Proof(written), body) => {
            Node::Let(..) => {
            Node::Let(a, x, body) => {
            Node::Let(a, x, body) => {
            Node::Moved(inner, at) => {
            Node::Moved(inner, at) => {
            Node::Nat(_) | Node::Big(_) => bound(self, Extension::Nat),
            Node::OutS(x) => {
            Node::PathCon(c, ls) => {
            Node::Pi(..) => match self.ck_sort_of(cx, t)? {
            Node::Pi(..) | Node::Sub(..) | Node::Sys(_) | Node::Let(..) => {
            Node::Pi(a, b) => {
            Node::Proj(r, label) => self.infer_proj(cx, r, label)?,
            Node::Rec(labels, fields) => {
            Node::Record(r, ls) => (ls, self.record(r).derived.get()?.former_ty),
            Node::RecTy(labels, fields) => {
            Node::Str(_) => bound(self, Extension::String),
            Node::Sub(a, phi, u) => {
            Node::Sys(faces) => {
            Node::Sys(faces) => {
            Node::TCoe([r, s, line, x], indices) => {
            Node::The(a, x) => {
            Node::Type(l) => {
            Node::V(v) => {
            Node::Var(ix) => {
            Node::VIn([r, ..]) => {
            Node::VIn([r, a, b, e, u, v]) => {
            Node::VProj([r, a, b, e, x]) => {
            Node::Zero | Node::One => return Err(No("ExpectedDimension")),
            None => {
            note(&mut self.refused_by);
            premise(self, inner, s)?;
            PrfSort(phi) => {
            return asked;
            return Ok(());
            return self.blames(cx, t, mode, answer);
            self.check_behind(&terms[..k], cx, t, a)?;
            self.frame(Lenv::NONE, [phi, line]);
            self.meter.tick((named.len() + top - all_from) as u64 / 4);
            self.refused.2[0] = self.refused.2[0].some().unwrap_or(ty);
            self.refused_at.1,
            self.refused_within.push((t, cx.env.top as u32));
            self.set_cell(asked, answer);
            self.slot(usize::MAX).set(moved.0);
            self.slot(usize::MAX).set(root.0);
            self.sp = mark;
            self.sp = mark;
            self.under_text(cx, phi, &[(u, false)], |m, cx, s| {
            self.under_text(cx, row[0], &reads, |m, cx, s| {
            Some((Imm::Star, _)) => Ok(Sort::Pre),
            Some((Imm::Type, l)) => Ok(Sort::Kan(self.solved_level(Level(l)))),
            Some((lv, ty)) => (self.frame(lv, []), ty),
            Some(Kind::Record) => {
            Some(Kind::RecTy) => {
            Sort::Binder => view::Sort::Binder,
            Sort::Kan(l) => Ok(l),
            Sort::Kan(l) => Ok(m.universe_at(l)),
            Sort::Kan(l) => view::Sort::Kan(l),
            Sort::Pre => view::Sort::Pre,
            t,
            true => self.line_of(cx.env, t, body),
            unreachable!()
            Val::COF_SORT => Val::cof_var(cx.env.top as u32),
            Val::INTERVAL => Val::dim(cx.env.top as u32),
            Val::STAR => ty,
            Val::STAR,
            Var(ix) if self.type_of_index(cx, ix) == ty => return Ok(()),
            Var(x) => self.fetch(env, x),
            want(sort != Sort::Binder, NO_TYPE.0).map(|()| sort),
            | Box(..) => {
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
            } else {
            } else {
            })?;
            })?;
            },
            },
            },
            };
            };
            };
            };
        &mut self,
        &mut self,
        &mut self,
        &mut self,
        &mut self,
        &mut self,
        &mut self,
        &mut self,
        &mut self,
        (
        (0..n).fold(cx, |cx, _| self.ck_assume(cx, Val::INTERVAL).0)
        (0..params.len()).find(|&k| {
        (bound, more): (bool, Tm),
        (cx, t): (Cx, Tm),
        (free(t).iter().take_while(|&x| x < k)).for_each(|x| named[k - 1 - x] = true);
        (self.ck_define(cx, ty, x), x)
        (self.refused, self.refused_at) = ((Tm(0), cx.depth, [Val::NONE; 2]), (0, Val::NONE));
        )
        )
        )
        // (theory.md, section 5: the bound reaches this level, which no text writes)
        [r, s, a]: [Tm; 3],
        _ => Binder::Term,
        answer
        answer
        answer
        answer.inspect_err(|_| self.refused.2[0] = ty)
        answer: Res<T>,
        assert!(terms.len() == tele.len());
        at: Val::NONE,
        before: impl IntoIterator<Item = &'t Tm>,
        before: impl IntoIterator<Item = &'t Tm>,
        behind: 0,
        carried: false,
        compared: (0, Val::NONE),
        Cx { env, flags, ..cx }
        cx: Cx,
        cx: Cx,
        cx: Cx,
        cx: Cx,
        cx: Cx,
        cx: Cx,
        cx: Cx,
        differs.map(|k| (k, [built.get(k), asked.get(k)]))
        domain: Val::NONE,
        Err(No(if computes { MISMATCH } else { other }))
        faces: [Tm(0); 2],
        for (k, &[phi, u]) in faces.iter().enumerate() {
        for (k, &a) in args.iter().enumerate() {
        for (k, ((&t, &a), &named)) in terms.iter().zip(tele).zip(named).enumerate() {
        for (k, row) in rows.iter().enumerate() {
        for (v, ty) in values.into_iter().zip(types) {
        for k in 0..rows.len() {
        for row in rows {
        for s in clauses {
        held.inspect_err(|_| (self.refused.2, self.refused_at) = ([a, b], (cx.env.top as u32, ty)))
        if !with_eta || self.cell(asked) != Val::NONE {
        if answer.is_err() && self.refused.0 == Tm(0) {
        if answer.is_err() && self.refused.0 == Tm(0) {
        if answer.is_err() {
        if answer.is_err() {
        if self.cell(asked) == Val::NONE {
        if self.conv_ty(cx.env.top, found, ty) {
        if self.terms.weight(t) < WORTH {
        let ([generic, start], mark) = (self.refused_by.line, self.sp);
        let (a, b) = (self.eval(cx.env, a), self.eval(cx.env, b));
        let (a, e) = (self.delay(cx.env, a), self.delay(cx.env, e));
        let (data, parts) = (self.data(DataId(self.aux(ty))), self.parts(ty));
        let (ends, kind, computes, other) = match self.terms.node(t) {
        let (env, t) = self.enter(ty);
        let (k, mut record) = (self.shows(ty, k.ok_or(No("UnknownField")))?, Val::NONE);
        let (levels, ty) = match self.terms.node(t) {
        let (mark, answer) = (self.sp, rule(self, inner));
        let (mut env, mut ty) = match self.constant(cx, f) {
        let (name, faces) = match self.terms.mask(t) {
        let (r, b) = (self.eval(cx.env, r), self.eval(cx.env, b));
        let (terms, mark) = (self.terms, self.sp);
        let (terms, top, clauses) = (self.terms, cx.env.top, self.clauses(phi));
        let (text, a) = (a, self.eval(cx.env, a));
        let (ty, labels) = (self.force(ty), self.terms.labels(labels));
        let (ty, mark) = (self.infer(cx, r)?, self.sp);
        let (ty, mark) = (self.refused_by.at.some()?, self.sp);
        let [a, b, c, d] = [0, 1, 2, 3].map(|k| self.part(asked, k));
        let [all, start] = [generic, start].map(|it| self.parts(it));
        let [built, asked] = self.refused.2.map(|it| self.parts(it));
        let [env, tys] = std::mem::replace(&mut self.checked_in, [Val::NONE; 2]);
        let [r, s, a] = [r, s, a].map(|t| self.eval(cx.env, t));
        let [values, types] = [cx.env.list, cx.tys].map(|it| self.entries_from(it, from));
        let all = (self.terms.levels_at(t)).map_or(&[][..], |it| self.terms.levels(it));
        let all_from = top - reads.iter().map(wide).max().unwrap_or(0);
        let answer = answer?;
        let answer = match self.terms.node(t) {
        let below = self.entries.last().map_or(Val::NONE, |e| e.name);
        let bound = |m: &mut Self, x| {
        let depth = self.refused.1.max(self.refused_at.0) as usize;
        let differs = (0..tele.len()).find(|&k| {
        let dom = match self.terms.node(dom) {
        let empty = scope::Cx::empty(Lenv::NONE);
        let env = self.cx_bind(cx.env, value);
        let exact = exact.flat_map(|&(t, bound)| self.free(t, bound).map(|x| top - 1 - x as usize));
        let exact = reads
        let faces = Vec::from_iter(rows.iter().map(|row| self.atomic(cx.env, row[0])));
        let fits = self.check(cx, t, ty);
        let flags = cx.flags | ty.flags() | value.flags();
        let form = |m: &mut Self| match m.sort_of_form(cx, t)? {
        let found = match self.terms.node(t) {
        let from = same[0].min(same[1]);
        let held = self.agrees(cx, [Val::NONE, found, ty], MISMATCH);
        let held = self.tubes(cx, r, universe, rows, a);
        let held = Self::trim(cx.env.lv, self.terms.flags(t)).held();
        let held = Self::trim(cx.env.lv, self.terms.flags(t)).word();
        let held = want(self.conv(cx.env.top, ty, a, b), kind);
        let info = |m: &Self, d| m.data(d).info();
        let k = labels.iter().position(|&l| l == label);
        let labels = self.shows(ty, opened)?.1;
        let level = self.kan_type(cx, a)?;
        let level = self.kan_type(cx, b);
        let level = self.stands_behind([&a], b, level)?;
        let line = self.line(cx.env, t);
        let mark = self.sp;
        let mark = self.sp;
        let mark = self.sp;
        let mark = self.sp;
        let mut asked = self.apart(spelled);
        let mut inner = Cx {
        let mut named = Vec::from_iter(exact.filter(|&k| k < all_from));
        let name = self.mk(Kind::Entry, 0, [below, ty, value]);
        let Node::Ext(n, family, faces) = self.terms.node(t) else {
        let none = self.terms.build(&mut self.pen).mk(Node::Top);
        let of = |sort| matches!(self.terms.node(a), Var(ix) if self.type_of_index(cx, ix) == sort);
        let opened = self.open_record(ty);
        let params = &self.data(DataId(self.aux(generic.some()?))).params;
        let phi = self.atomic(cx.env, phi);
        let phi = self.cof_eq(r, Val::ZERO);
        let r = self.eval(cx.env, r);
        let reads = Vec::from_iter(reads.iter().map(|&t| (t, false)));
        let same = [(env, cx.env.list), (tys, cx.tys)].map(|(a, b)| self.count(self.common(a, b)));
        let same = self.kind_of(ty) == Some(kind) && self.parts(ty).to(ends.len()).iter().eq(ends);
        let small = |&l: &Level| self.terms.level_constant(l) <= MAX_WRITTEN;
        let sort = self.ck_sort_of(cx, t)?;
        let spelled = self.asked(cx, t, mode);
        let tele = &data.sorts[parts.get(1).as_nat()? as usize].indices;
        let ty = self.eval(env, ty);
        let ty = self.force(ty);
        let ty = self.former(ty);
        let ty = self.former(ty);
        let ty = self.hcom(r, s, universe, a, self.pushed(mark));
        let types = Vec::from_iter(self.entries[..depth].iter().map(|it| it.ty));
        let universe = self.universe_at(level);
        let wide = |&(t, bound): &(Tm, bool)| match terms.flags(t) & term::FUZZY {
        let with_eta = self.by_identity && !self.reads_empty_types && self.has_met_an_empty_type();
        let writable = self.terms.level_constant(level) <= MAX_WRITTEN;
        let x = match ty {
        let x = self.later(cx.env, x);
        line: [Val::NONE; 2],
        lv: Lenv::NONE,
        match (so_far?, more) {
        match answer.as_imm() {
        match self.ck_sort_of(cx, t)? {
        match self.kan_type(cx, t) {
        match self.kind_of(ty) {
        match self.names_lines {
        match self.terms.node(t) {
        match self.terms.node(t) {
        match self.terms.node(t) {
        match self.terms.node(t) {
        mode: Val,
        mut env: Env,
        mut premise: impl FnMut(&mut Self, Cx, Subst) -> Res,
        mut premise: impl FnMut(&mut Self, Cx, Subst, [Tm; N], [Tm; N]) -> Res,
        named.dedup();
        named.sort_unstable();
        named: &[bool],
        Node::CofSort => Binder::Cof,
        Node::Interval => Binder::Dim,
        Node::PrfSort(phi) => Binder::Proof(phi),
        Ok(())
        Ok(())
        Ok((level, self.v_type(r, a, b, e)))
        Ok((self.frame(env.lv, dims.iter().copied()), family, faces))
        Ok(answer)
        Ok(env)
        Ok(match self.laid_in(cx, |m, cx| m.ck_sort_of(cx, t))? {
        Ok(match self.terms.node(t) {
        Ok(match terms.node(t) {
        Ok(self.cell(asked))
        Ok(self.ck_define(cx, a, x))
        Ok(self.enter(ty))
        Ok(self.entry_type(ty, FIELDS, k, |m, j| {
        Ok(ty)
        Ok(ty)
        phi: Tm,
        phi: Val,
        premise: impl FnMut(&mut Self, Cx, Subst) -> Res,
        premise: impl FnMut(&mut Self, Cx, Subst) -> Res,
        pretype: None,
        r: Tm,
        reads: &[(Tm, bool)],
        reads: &[(Tm, bool)],
        reads: &[Tm],
        RefusedBy {
        rows: &[[Tm; N]],
        rows: &[[Tm; N]],
        rule: impl FnOnce(&mut Self) -> Res<Val>,
        self.agrees(cx, [ty, a, b], BOUNDARY)
        self.app(line, x)
        self.blames(
        self.blames(cx, t, Val::NONE, held)
        self.check(cx, a, dom)
        self.check_behind([&text], cx, x, a)?;
        self.checked_in = [cx.env.list, cx.tys];
        self.ck_under(cx, phi, &reads, premise)
        self.ck_under(cx, phi, reads, premise)
        self.cp = cx.env.top;
        self.entries.push(Entry { ty, name });
        self.entries.truncate(cx.env.top);
        self.entries[cx.env.top - 1 - ix as usize].ty
        self.laid_in(cx, |m, cx| m.check(cx, t, ty))
        self.laid_in(cx, |m, cx| m.infer(cx, t))
        self.meter.probe();
        self.meter.probe();
        self.meter.probe();
        self.meter.tick(k as u64 / 16);
        self.mk(Kind::Asked, self.aux(asked), [a, b, c, d, Val::STAR])
        self.mk(Kind::Asked, t.0, [name, faces, mode, held])
        self.notes(held, |it| it.carried = true)?;
        self.overlaps(cx, faces, (false, none), |m, cx, s, [_, u], [_, v]| {
        self.overlaps(cx, rows, (true, r), |m, cx, s, a, b| {
        self.refused.2 = [found, ty];
        self.refused_after.clear();
        self.refused_by = RefusedBy::NOTHING;
        self.refused_within.clear();
        self.shows(ty, want(ty.tag() == Tag::Pi, "ExpectedFunction"))?;
        self.slot(usize::MAX).set(cx.env.list.0);
        self.small_levels(f)?;
        self.sp = mark;
        self.sp = mark;
        self.sp = mark;
        self.sp = mark;
        self.stands_behind(before, t, fits)
        self.tick();
        self.type_or_pretype(cx, a)?;
        self.under_zero(cx, r, &[a, b, e], |m, cx, _| {
        Some((Lenv::new(levels, held), ty))
        sorts: None,
        t: Tm,
        t: Tm,
        t: Tm,
        tele: &[Tm],
        terms: &[Tm],
        top: 0,
        ty: Val,
        use Node::*;
        use Node::*;
        Val(self.slot(usize::MAX).get())
        want(
        want(!same, "AnnotationMismatch")?;
        want(all.iter().all(small), "LevelTooLarge")
        want(n as usize == dims.len(), "ExpectedPath")?;
        want(writable, "LevelTooLarge")?;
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
        })
        })
        })
        })
        })
        })
        }))
        });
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
    #[inline(always)]
    #[inline(always)]
    #[inline(always)]
    #[inline(always)]
    #[inline(always)]
    #[inline(always)]
    ) -> Res {
    ) -> Res {
    ) -> Res {
    ) -> Res {
    ) -> Res {
    ) -> Res<Env> {
    ) -> Res<T> {
    ) -> Res<Val> {
    ) -> Res<Val> {
    /// `before`: what is written before them.
    /// `check` of a text that stands behind these.
    /// A Kan type for `coe` or `hcom`; the refusal is `NotKan`.
    /// a pretype that stands for a term, and its depth
    /// A record type's fields laid open on the stack.
    /// A refusal shows this type.
    /// A Π type laid open on the stack.
    /// An argument at the domain that is written `dom` in `env`.
    /// An extension type laid open on the stack, at these dimensions: its family and faces.
    /// Each component has the type under its face, and every two agree where both faces hold.
    /// If the refusal comes up here, and no text further in is blamed for it.
    /// If the refusal has come out of `t`, which stands behind these texts. (Dimensions and faces of a form do not count.)
    /// innermost variable that the text may name, the hypotheses if they changed an entry there, the expected type or a
    /// mark of the mode, and the symbols that hold if the text reads them.
    /// names the hypotheses that were put into it, which left the entries below `changed` as they were
    /// Of a constructor that was refused for its indices: the first that differs, by its number, as it is built and as it is asked.
    /// Of a formal coercion that was refused for its parameters: the number of the first that varies.
    /// of a λ under `behind` others: the domain that asks for another binder
    /// of an application: how many arguments lie behind the part that is refused; of a λ: how many stand over it
    /// of the types and values of its entries, as they were bound
    /// One more variable of this type or binder sort.
    /// places, of which the second is `bound` or not, and `more`.
    /// so that a check by spelling doesn't take it.
    /// Terms against a telescope that lies open on the stack, which they extend; `named` says whose value is wanted.
    /// text's type, if it is no type.
    /// The cell of this judgment. In a tactic's task, an answer found while two elements of an empty type count as equal has its own cell,
    /// The closed type of a declared constant, and what it is read under.
    /// The composite of the lines in the second places of the rows, over the type A.
    /// The context in which what the last refusal shows can be read back, which extends that of the refused text; and that
    /// the depth at which the two sides were compared, and their type if they are no types
    /// the face of a tube or side that differs from the cap, and `Tm(0)`; or the later and the earlier of two that overlap
    /// The first text at which a refusal comes up is the one that is refused.
    /// The judgment on `t` in this context, as an object whose cell keeps the answer. It is named by the context up to the
    /// The kernel's rules on a term of this context, in which blanks count as constants of their types.
    /// The level of the types so far (`Some(None)`: there is none yet) with one more. `None`: one of them is no Kan type.
    /// The levels at which the term names a constant can be written.
    /// the line of a formal coercion at a new dimension, and where it begins
    /// The line that is part `body` of the form `t`, with its name where values are read.
    /// The premise for every two rows, where the faces in their first places both hold. It reads the rows' other
    /// the premise is one of the type that the text carries
    /// The premise under the hypothesis that is written φ.
    /// The premise under the hypothesis φ. It reads of the context only what these texts name, each under no more
    /// The rule in a context of the elaborator's, of which only what differs from the last one is laid.
    /// The rule's answer, once for each judgment.
    /// The tubes in the second places of the rows have the type, meet the cap at r, and agree with each other.
    /// the type at which a constructor has other indices
    /// The type that a `vin` or a `box` carries is the one that is asked.
    /// The value of a text that stands under one more variable.
    /// The values of the context that was handed in, under the faces around the last refusal.
    /// the values; level parameters stand for themselves
    /// two parts of a system of types, by their numbers, whose sorts differ: each a level, or none for a pretype
    /// V r A B e is a type: its level, and the type.
    /// variables or, if marked, one; and it uses the context that it is handed, not `cx`.
    after: &[Tm],
    Binder,
    changed: usize,
    changed: usize::MAX,
    env: Env {
    env: Env,
    faces: Val,
    faces: Val::NONE,
    flags: 0,
    flags: u64,
    fn agree(&mut self, cx: Cx, ty: Val, a: Tm, b: Tm) -> Res {
    fn agrees(&mut self, cx: Cx, [ty, a, b]: [Val; 3], kind: &'static str) -> Res {
    fn apart(&mut self, asked: Val) -> Val {
    fn argument(&mut self, cx: Cx, a: Tm, env: Env, dom: Tm) -> Res {
    fn asked(&mut self, cx: Cx, t: Tm, mode: Val) -> Val {
    fn assume_dims(&mut self, cx: Cx, n: u32) -> Cx {
    fn blames<T>(&mut self, cx: Cx, t: Tm, ty: Val, answer: Res<T>) -> Res<T> {
    fn carries(&mut self, cx: Cx, t: Tm, found: Val, ty: Val) -> Res {
    fn check(&mut self, cx: Cx, t: Tm, ty: Val) -> Res {
    fn check_behind<'t>(
    fn check_cube(&mut self, cx: Cx, t: Tm, ty: Val) -> Res {
    fn check_form(&mut self, mut cx: Cx, mut t: Tm, ty: Val) -> Res {
    fn ck_assume(&mut self, cx: Cx, ty: Val) -> (Cx, Val) {
    fn ck_define(&mut self, cx: Cx, ty: Val, value: Val) -> Cx {
    fn ck_sort_of(&mut self, cx: Cx, t: Tm) -> Res<Sort> {
    fn ck_under(
    fn composite<const N: usize>(
    fn constant(&mut self, cx: Cx, t: Tm) -> Option<(Lenv, Tm)> {
    fn covered(&mut self, cx: Cx, faces: &[[Tm; 2]]) -> Res {
    fn eval_at(&mut self, cx: Cx, t: Tm, x: Val) -> Val {
    fn infer(&mut self, cx: Cx, t: Tm) -> Res<Val> {
    fn infer_app(&mut self, cx: Cx, f: Tm, args: &'h [Tm]) -> Res<Val> {
    fn infer_cube(&mut self, cx: Cx, t: Tm) -> Res<Val> {
    fn infer_other(&mut self, cx: Cx, t: Tm) -> Res<Val> {
    fn infer_proj(&mut self, cx: Cx, r: Tm, label: Name) -> Res<Val> {
    fn kan_operand(&mut self, cx: Cx, t: Tm) -> Res {
    fn kan_type(&mut self, cx: Cx, t: Tm) -> Res<Level> {
    fn laid_in<T>(&mut self, cx: scope::Cx, rule: impl FnOnce(&mut Self, Cx) -> Res<T>) -> Res<T> {
    fn let_bound(&mut self, cx: Cx, a: Tm, x: Tm) -> Res<Cx> {
    fn line_of_form(&mut self, cx: Cx, t: Tm, body: Tm) -> Val {
    fn notes<T>(&mut self, answer: Res<T>, note: impl FnOnce(&mut RefusedBy)) -> Res<T> {
    fn once(
    fn open_ext(&mut self, ty: Val, dims: &[Val]) -> Res<(Env, Tm, &'h [[Tm; 2]])> {
    fn open_pi(&mut self, ty: Val) -> Res<(Env, Tm)> {
    fn overlaps<const N: usize>(
    fn partial_element(&mut self, cx: Cx, before: &[Tm], faces: &[[Tm; 2]], ty: Val) -> Res {
    fn shows<T>(&mut self, ty: Val, answer: Res<T>) -> Res<T> {
    fn sort_of_form(&mut self, cx: Cx, t: Tm) -> Res<Sort> {
    fn stands_behind<'t, T>(
    fn tubes<const N: usize>(&mut self, cx: Cx, r: Tm, ty: Val, rows: &[[Tm; N]], cap: Tm) -> Res {
    fn tuple(
    fn type_of_index(&self, cx: Cx, ix: u32) -> Val {
    fn type_or_pretype(&mut self, cx: Cx, t: Tm) -> Res<Sort> {
    fn under_text(
    fn under_zero(
    fn v_formation(&mut self, cx: Cx, [r, a, b, e]: [Tm; 4]) -> Res<(Level, Val)> {
    fn with_level(&mut self, so_far: Option<Option<Level>>, more: Sort) -> Option<Option<Level>> {
    for (k, &t) in tele.iter().enumerate().chain(after) {
    Kan(Level),
    let after = after.iter().map(|t| (tele.len(), t));
    let mut named = vec![false; tele.len()];
    line: [Val; 2],
    match terms.node(dom) {
    mut free: impl FnMut(Tm) -> BitSet,
    name: Val,
    named
    Pre,
    pub at: Val,
    pub behind: u32,
    pub carried: bool,
    pub compared: (u32, Val),
    pub domain: Val,
    pub faces: [Tm; 2],
    pub fn check_in(&mut self, cx: scope::Cx, t: Tm, ty: Val) -> Res {
    pub fn index_that_differs(&mut self) -> Option<(usize, [Val; 2])> {
    pub fn infer_in(&mut self, cx: scope::Cx, t: Tm) -> Res<Val> {
    pub fn parameter_that_varies(&mut self) -> Option<usize> {
    pub fn refused_by(&self) -> RefusedBy {
    pub fn refused_in(&mut self) -> (scope::Cx, Val) {
    pub fn refused_under(&self) -> Val {
    pub fn small_levels(&self, t: Tm) -> Res {
    pub fn sort_in(&mut self, cx: scope::Cx, t: Tm) -> Res<view::Sort> {
    pub pretype: Option<(Tm, u32)>,
    pub sorts: Option<[(usize, Option<Level>); 2]>,
    pub(crate) const NOTHING: RefusedBy = RefusedBy {
    pub(crate) fn open_record(&mut self, ty: Val) -> Res<(Env, Labels, &'h [Tm])> {
    tele: &[Tm],
    ty: Val,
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
    },
    };
#[derive(Clone, Copy)]
#[derive(Clone, Copy)]
#[derive(Clone, Copy)]
#[derive(Clone, Copy, PartialEq)]
) -> Vec<bool> {
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//!
//! A premise under a hypothesis runs once for each clause that can hold, with its solution put into all that is in hand.
//! for a dimension or a cofibration holds one, and a reference has its levels; where it is not, the code may panic.
//! The typing rules: introductions are checked, eliminations inferred. A text is taken to be of the grammar of raw terms: a place
/// A context. Its entries lie on a stack: to extend a context ends every longer one that was made from it.
/// A judgment on a smaller text is not remembered.
/// A variable's type, and a word that names the context up to it as it was bound.
/// For each entry of a telescope, whether a later one names it, or a text after them. `free`: the variables of a text.
/// One that has cost so much is found again until the task ends.
/// The binder that a Π's domain asks of a λ.
/// What stands where a type stands: a type in a universe, a pretype, or one of 𝕀, 𝔽 and [φ].
/// What tells the premise that a refusal comes of from the others of its rule, for words.
const BOUNDARY: &str = "BoundaryMismatch";
const DEAR: u64 = 1 << 14;
const EMPTY: Cx = Cx {
const MISMATCH: &str = "TypeMismatch";
const NO_TYPE: No = No("ExpectedType");
const WORTH: u8 = 6;
enum Sort {
impl RefusedBy {
impl<'h> Machine<'h> {
pub struct Entry {
pub struct RefusedBy {
pub(crate) fn binder_for(terms: &term::Terms, dom: Tm) -> Binder {
pub(crate) fn named_later(
struct Cx {
use crate::bitset::BitSet;
use crate::cof::Subst;
use crate::cube::FIELDS;
use crate::globals::{DataId, Extension, RecId};
use crate::hash::Set;
use crate::level::MAX_WRITTEN;
use crate::limit::{No, Res, want};
use crate::machine::Machine;
use crate::term::{self, Binder, Labels, Level, Name, Node, Tm};
use crate::value::*;
use crate::{scope, view};
}
}
}
}
}
}
}
}
};
