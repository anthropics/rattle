

































































                            (m.subst(family, s), m.subst(u, s), m.eval(cx.env, body));
                            let (a, b) = (m.eval(cx.env, a), m.eval(cx.env, b));
                            want(m.conv_ty(cx.env.top, a, b), BOUNDARY)
                        "ExpectedDataType",
                        "ExpectedDataType",
                        &self.data_decl(DataId(self.aux(generic))).params,
                        all.len() > 2 + params.len() && self.aux(generic) == self.aux(start),
                        before = self.part(before, 0);
                        break;
                        break;
                        cx.faces
                        doms,
                        generic.tag() == Tag::Data && start.tag() == Tag::Data,
                        indices(self, inner, at, *sort)?;
                        indices: at,
                        let (cx, _) = m.assume(cx, Val::STAR);
                        let (family, u, ours) =
                        let [phi, psi] = [phi, psi].map(|t| self.eval(cx.env, t));
                        let [r, s, a, cap] = [r, s, a, cap].map(|t| m.eval(cx.env, t));
                        let at_s = m.app(line, s);
                        let back = m.coe(s, r, line, side);
                        let both = self.cof_and(phi, psi);
                        let inner = self.telescope(cx, doms, universe)?;
                        let line = m.line(cx.env, line);
                        let side = m.eval(cx.env, side);
                        let this = m.type_or_pretype(cx, a)?;
                        let u = m.app(u, Val::STAR);
                        m.check(cx, side, at_s)?;
                        m.type_or_pretype(cx, b).map(drop)
                        return Err(No("ExpectedPath"));
                        self.conv_tele(inner.env.top, env, params, of(all), of(self.parts(start)));
                        self.parts(generic),
                        self.tick();
                        self.under(cx, both, &[(a, false), (b, false)], |m, cx, _| {
                        sort,
                        Val::NONE
                        want(*own.get_or_insert(this) == this, NO_TYPE.0)
                        want(m.conv(cx.env.top, a, back, cap), BOUNDARY)
                        want(m.conv(cx.env.top, family, ours, u), BOUNDARY)
                        })?;
                    "ExpectedComposite",
                    "ExpectedDataType",
                    "ExpectedFunction",
                    "IndexMismatch",
                    && !matches!(self.terms.node(a), Node::PrfSort(_))
                    (cx, body) = (next, inner);
                    (cx, env, t, pi) = (inner, self.bind(env, x), body, cod);
                    (cx, t) = (self.assume(cx, a).0, b);
                    (cx, t) = (self.let_bound(cx, a, x)?, body);
                    (self.terms.node(t), self.terms.node(pi))
                    );
                    )?;
                    )?;
                    .flatten()
                    .map_or(Sort::Pre, Sort::Kan))
                    .with_level(level, cod)
                    // (a face of symbols alone goes by all that hold now, so one by one and together give one key)
                    [k, j].map(|k| [(rows[k][1], bound), (rows[k][N - 1], bound && N == 2)]);
                    _ => _ = self.kan_type(inner, line)?,
                    break (dom, cod);
                    continue;
                    cx = self.assume(cx, a).0;
                    dims.push(i);
                    Eq(..) | And(..) | Or(..) | Top | Bot | Sym(_)
                    Field::Ext(a) => cx = self.telescope(cx, std::slice::from_ref(a), universe)?,
                    Field::Rec {
                    for &[psi, b] in &faces[..k] {
                    if before != Val::NONE && self.aux(before) == 2 && self.part(before, 2) == below
                    if last < cx.changed as usize {
                    if let Binder::Proof(_) = binder {
                    if self.terms.closed(t) {
                    Kind::HComType,
                    let (base, u, x) = (m.subst(base, s), m.subst(u, s), m.eval(cx.env, x));
                    let (cod, cx) = (m.pi_cod(ty, Val::STAR), m.assume(cx, Val::STAR).0);
                    let (generic, start) = (self.force(generic), self.force(start));
                    let (inner, x) = self.assume(cx, dom);
                    let (next, i) = self.assume(cx, Val::INTERVAL);
                    let (params, all) = (
                    let [b, e, u, v] = [b, e, u, v].map(|t| m.eval(cx.env, t));
                    let [r0, s0, a0, cap0, side0] = [r, s, a, cap, side].map(|t| (t, false));
                    let a = m.eval(cx.env, a);
                    let a = self.eval(cx.env, a);
                    let a = self.eval(cx.env, a);
                    let at_s = m.eval_at(cx, line, s);
                    let dom = self.eval(env, dom);
                    let dom = self.sort_of(cx, a)?;
                    let env = self.frame(Lenv::of(all.get(0)), []);
                    let generic = self.eval(inner.env, line);
                    let image = m.equiv_app(e, u);
                    let l = self.kan_type(cx, a)?;
                    let mut own = None;
                    let Node::ExtLam(inner) = self.terms.node(body) else {
                    let of = |parts: Run<'h>| parts.from(2).to(params.len());
                    let phi = self.eval(cx.env, face[0]);
                    let reads = [r0, s0, a0, cap0, side0, (line, true)];
                    let s = m.eval(cx.env, s);
                    let same =
                    let ty = m.subst(ty, s);
                    let u = m.app(u, Val::STAR);
                    level = self.level_max(level, l);
                    level = self.with_level(level, dom);
                    m.agree(cx, at_s, u, v)
                    m.check(cx, body, cod)
                    m.check(cx, u, a)?;
                    m.definition(cx, b, body, known)
                    named_later(self.terms, tele, 0),
                    Node::Coe(_) => self.kan_operand(inner, line)?,
                    old.push((k, was));
                    parts.from(2 + data.params.len()),
                    parts.from(2).to(data.params.len()),
                    premise(m, cx, s, rows[k], rows[j])
                    r == s || face,
                    return Ok(Sort::Pre);
                    self.conv_tele(cx.env.top, env, tele, target, indices),
                    self.entries[k].ty = ty;
                    self.entries[last].name,
                    self.kind_of(dom) == Some(Kind::ProofSort),
                    self.mk(Kind::Entry, 1, [before, s.word, below])
                    self.mk(Kind::Entry, 2, [before, inner.env.lv.word(), below])
                    self.slot(k).set(value.0);
                    self.sp = mark;
                    self.terms.node(a),
                    self.under(cx, phi, &[(body, false)], |m, cx, s| {
                    self.under_text(cx, phi, &[(a, false)], |m, cx, _| {
                    self.under_text(cx, phi, &[(b, true)], |m, cx, _| {
                    self.under_text(cx, phi, &reads, |m, cx, _| {
                    sort = sort.or(own);
                    tele.len().saturating_sub(1),
                    ty.tag() == Tag::Data && self.aux(ty) == con.data.0,
                    unreachable!("the class of the line")
                    unreachable!()
                    unreachable!()
                    vec![r, s],
                    want(
                    want(
                    want(binder == binder_for(self.terms, dom), "ExpectedFunction")?;
                    want(m.conv(cx.env.top, b, image, v), BOUNDARY)
                    want(m.conv(cx.env.top, base, x, u), BOUNDARY)
                    want(own.is_none() || sort.is_none() || own == sort, NO_TYPE.0)?;
                    want(same, MISMATCH)?;
                    want(self.clauses(phi).len() > 0, "ExtBoundaryScope")?;
                    {
                    |f: &[Tm; 2]| terms.loose(f[0]) <= n && terms.flags(f[0]) & term::SYM == 0;
                    }
                    }
                    }
                    }
                    }
                    } => {
                    } else {
                    })
                    })?;
                    })?;
                    })?;
                    },
                    };
                "InvalidSignature",
                &data.sorts[sort as usize].indices,
                (
                (
                (env, ty) = self.open_pi(more)?;
                (ls, info(c.data).cons[c.at as usize].path.as_ref()?.ty)
                (ls, self.g.def(d).reference_type(self.terms))
                (vec![r], Kind::V, computes, "ExpectedVType")
                )
                )
                );
                );
                );
                )?;
                )?;
                )?;
                .map(drop)
                // (proofs do not count: they may be bound before or after)
                // (the frame is given up before the last field, in which records may nest)
                // down the telescope, as far as a hypothesis or a closed rest
                _ => Err(No(MISMATCH)),
                a
                a
                assert!(self.kind_of(start) == Some(Kind::DataPart));
                assert!(ty != Val::NONE && ty != Val::STAR, "no mark of a mode");
                bound(self, Extension::Char)
                bound(self, Extension::String)
                break;
                continue;
                cx = self.assume(cx, a).0;
                cx = self.assume(cx, a).0;
                faces.into_iter().try_for_each(|(phi, u)| {
                family
                for &[phi, line, side] in sides {
                for &a in fields {
                for (k, &[phi, a]) in faces.iter().enumerate() {
                for _ in 0..n {
                for face in faces {
                if (was[0].flags() | was[1].flags()) & s.dom == 0 && !cfg!(antt_plain_way) {
                if [ty, value] != was {
                if let Node::FCoe(_) = terms.node(t) {
                if let Node::Pi(dom, cod) = self.terms.node(ty) {
                if let Node::PrfSort(phi) = self.terms.node(a) {
                inner.changed = cx.changed.min(first as u32);
                inner.faces = if s.dom == SYM {
                last.map_or(Ok(()), |a| self.check(cx, fields[n], a))
                let (_, found) = self.v_formation(cx, [r, a, b, e])?;
                let (_, ty) = self.v_formation(cx, [r, a, b, e])?;
                let (cx, phi, [b, body]) = self.hypotheses(cx, ty, t);
                let (data, parts) = (self.data_decl(con.data), self.parts(ty));
                let (env, family, _) = self.open_ext(ty, &dims)?;
                let (env, family, faces) = self.open_ext(ty, &dims)?;
                let (env, own, tele) = self.open_record(ty)?;
                let (env, t) = self.enter(ty);
                let (head, params) = crate::data::spine(terms, line);
                let (mut before, below) = (cx.faces, Val::nat(cx.below.into()));
                let (mut cx, mut body, mut dims) = (cx, t, Vec::new());
                let (mut cx, mut level) = (cx, self.terms.build(&mut self.pen).level_nat(0));
                let (mut cx, mut t, mut level) = (cx, t, Some(None));
                let (mut env, mut pi) = self.open_pi(ty)?;
                let (named, n) = (
                let (params, indices) = (
                let (r, cap) = (m.eval(cx.env, r), m.eval(cx.env, cap));
                let (r, s) = (self.eval(cx.env, r), self.eval(cx.env, s));
                let (r, s) = (self.eval(cx.env, r), self.eval(cx.env, s));
                let (record, parts) = (self.record_decl(RecId(self.aux(ty))), self.parts(ty));
                let (sort, lv) = (data.cons[con.at as usize].sort, Lenv::of(parts.get(0)));
                let (ty, con) = (self.force(ty), self.g.con(c));
                let (ty, inner) = (m.subst(ty, s), m.assume_dims(cx, 1));
                let [a, b] =
                let [base, phi, u] = [0, 1, 2].map(|k| self.part(ty, k));
                let [r, s] = [r, s].map(|t| self.eval(cx.env, t));
                let [ty, value] = was.map(|v| self.subst_later(v, s));
                let a = self.eval(cx.env, a);
                let a = self.eval(cx.env, a);
                let a = self.eval(cx.env, a);
                let a = self.eval(cx.env, a);
                let at_r = m.eval_at(cx, row[1], r);
                let base = self.eval(cx.env, a);
                let base = self.eval(cx.env, b);
                let both = self.cof_and(faces[k], faces[j]);
                let c = self.g.con(c);
                let cod = self.eval(env, pi);
                let cod = self.type_or_pretype(cx, t)?;
                let computes = r.atom().is_none() && self.kind_of(ty) != Some(Kind::V);
                let count = |_: &mut _| Set::from_iter(names).len() as u32;
                let cx = self.assume_dims(cx, n);
                let cx = self.let_bound(cx, a, x)?;
                let cx = self.let_bound(cx, a, x)?;
                let cx = self.moved_here(cx, at);
                let cx = self.moved_here(cx, at);
                let cx = self.moved_here(cx, at);
                let data = self.data_decl(d);
                let dims = Vec::from_iter(dims.iter().map(|&r| self.eval(cx.env, r)));
                let distinct = (self.terms.build(&mut self.pen)).again([7, labels.0, 0], count);
                let dom = self.pi_dom(ty);
                let end = matches!(self.terms.node(a), Zero | One);
                let env = self.frame(Lenv::of(parts.get(0)), parts.from(1).iter());
                let env = self.frame(Lenv::of(parts.get(0)), parts.from(2).iter());
                let env = self.frame(lv, params.iter());
                let env = self.frame(lv, params.iter());
                let env = self.tuple(cx, &fields[..n], env, &tele[..n], &named)?;
                let env = self.tuple(cx, fields, env, &info.fields, &info.named)?;
                let face = sides.iter().any(|x| self.eval(cx.env, x[0]) == Val::TOP);
                let face = |&[phi, u]: &[Tm; 2]| (self.eval(env, phi), self.delay(env, u));
                let faces = Vec::from_iter(faces.iter().map(face));
                let family = self.eval(cx.env, family);
                let family = self.eval(env, family);
                let family = self.eval(env, family);
                let fits = params.len() == data.params.len() && !tele.is_empty();
                let former = matches!(
                let found = self.composite(cx, [r, s, a], sides)?;
                let from = self.sp;
                let indices = self.pushed(from);
                let info = &data.info().cons[con.at as usize];
                let inner = self.assume_dims(cx, 1);
                let inner = self.assume_dims(cx, 1);
                let last = cx.env.top - 1 - mask.trailing_zeros() as usize;
                let last = tele.last().map(|&a| self.eval(env, a));
                let level = self.kan_type(cx, family)?;
                let line = self.line(cx.env, line);
                let more = self.eval(env, ty);
                let mut sort = None;
                let names = self.terms.labels(labels);
                let Node::Data(d, sort, _) = terms.node(head) else {
                let Node::Ext(n, ..) = self.terms.node(Tm(self.aux(ty))) else {
                let Node::RecTy(labels, fields) = self.terms.node(t) else {
                let own =
                let parts = self.parts(start);
                let r = self.eval(cx.env, r);
                let reads = [a[0], a[1], b[0], b[1], (more, false)];
                let rule = |m: &mut Self| m.check_form(cx, t, ty).map(|()| Val::STAR);
                let start = self.apps(start, indices.iter());
                let start = self.eval_at(cx, line, r);
                let start = self.eval_at(cx, line, r);
                let target = self.values(crate::eval::Args::Terms(env, &info.target));
                let tele = &data.sorts[sort as usize].indices;
                let tele = &data.sorts[sort as usize].indices;
                let term = !matches!(ty, Val::INTERVAL | Val::COF_SORT | Val::STAR);
                let ty = m.subst(ty, s);
                let ty = self.composite(cx, [r, s, a], tubes)?;
                let ty = self.force(ty);
                let ty = self.force(ty);
                let ty = self.force(ty);
                let ty = self.force(ty);
                let ty = self.force(ty);
                let ty = self.infer(cx, e)?;
                let ty = self.infer(cx, f)?;
                let ty = self.infer(cx, t)?;
                let ty = self.infer(cx, x)?;
                let ty = self.tcoe_type(r, s, line, indices);
                let ty = self.type_of_index(cx, ix);
                let was = [self.entries[k].ty, Val(self.slot(k).get())];
                let written = self.eval(cx.env, written);
                m.check(cx, u, ty)
                m.check(inner, row[1], ty)?;
                m.frame(cx.env.lv, params.iter().copied()),
                match field {
                match terms.node(t) {
                None => self.infer_cube(cx, t)?,
                Ok(())
                Ok((env, labels, fields))
                Ok((env, record.labels, &record.fields))
                Ok(self
                Ok(sort.expect("a face that holds has a clause"))
                record = m.eval(cx.env, r);
                return Err(No("ExpectedCofibration"));
                return Ok(());
                return self.check(cx, inner, ty);
                return self.once(cx, t, ty, rule).map(drop);
                return self.under(cx, phi, &[(b, false), (body, false)], |m, cx, _| {
                return want(end || of(Val::INTERVAL), "ExpectedDimension");
                return want(former || of(Val::COF_SORT), "ExpectedCofibration");
                return want(self.eval(env, phi) == Val::TOP, "CofibrationNotEntailed");
                self.carries(cx, t, found, ty)?;
                self.carries(cx, t, found, ty)?;
                self.check(cx, body, family)?;
                self.check(cx, cap, a)?;
                self.check(cx, cap, base)?;
                self.check(cx, t, cod)
                self.check(cx, t, ty)
                self.check(cx, v, base)?;
                self.check(cx, x, a)?;
                self.check(cx, x, base)?;
                self.check(cx, x, start)?;
                self.check(cx, x, start)?;
                self.check(cx, x, ty)?;
                self.check(cx, x, ty)?;
                self.count_levels(&[l], Levels::NONE);
                self.covered(cx, faces)?;
                self.covered(cx, faces)?;
                self.entries[k].ty = ty;
                self.eval(cx.env, a)
                self.eval(cx.env, b)
                self.eval_at(cx, line, s)
                self.force(ty)
                self.infer(cx, body)?
                self.infer(cx, inner)?
                self.infer(inner, line)?;
                self.kan_operand(cx, a)?;
                self.keep(asked, 0);
                self.later(cx.env, a)
                self.later(cx.env, t)
                self.meter.many(n as usize);
                self.meter.probe();
                self.once(cx, t, Val::STAR, form)?
                self.open_pi(ty)?
                self.overlaps(cx, sides, (true, s), |m, cx, _, [_, line, u], [.., v]| {
                self.part(ty, 0)
                self.partial(cx, t).map(|()| Sort::Pre)
                self.partial_element(cx, faces, family)?;
                self.partial_element(cx, faces, ty)
                self.reads.note(Read::Text, d.0);
                self.slot(k).set(value.0);
                self.sort_of(cx, a)?;
                self.sp = mark;
                self.sp = mark;
                self.sp = mark;
                self.sp = mark;
                self.sp = mark;
                self.sp = mark;
                self.sp = mark;
                self.tick();
                self.tubes(cx, r, a, tubes, cap)?;
                self.tuple(cx, indices, env, tele, &vec![true; tele.len()])?;
                self.type_or_pretype(cx, a)?;
                self.type_or_pretype(cx, a)?;
                self.type_or_pretype(cx, body)
                self.type_or_pretype(cx, inner)
                self.under(cx, both, &reads, |m, cx, s| {
                self.under(cx, phi, &[(x, false)], |m, cx, s| {
                self.under(cx, written, &[(body, true)], |m, cx, s| {
                self.under_zero(cx, r, &[t], |m, cx, _| {
                Some((lv, ty)) => self.closed(lv, ty),
                Sort::Kan(l) => Ok(Val::imm(Imm::Type, l.0)),
                ty
                universe(level)
                universe(self.terms.build(&mut self.pen).level_succ(l))
                universe.is_none_or(|u| self.terms.fits_in(l, u)),
                unreachable!()
                Val::imm(Imm::Type, level.0)
                Val::NONE
                Val::NONE
                want(
                want(
                want(
                want(distinct as usize == names.len(), "InvalidRecordType")?;
                want(faces.iter().all(own), "ExtBoundaryScope")?;
                want(fits, "ExpectedDataType")?;
                want(indices.len() == tele.len(), "IndexMismatch")?;
                want(labels == own, "FieldMismatch")?;
                want(m.conv(cx.env.top, ty, at_r, cap), BOUNDARY)
                want(matches!(self.terms.node(a), Star), MISMATCH)?;
                want(parts.get(1) == Val::nat(sort.into()), "ExpectedDataType")?;
                want(self.equivalent(written, self.part(dom, 0)), MISMATCH)?;
                want(self.kind_of(ty) == Some(Kind::Ext), "ExpectedPath")?;
                want(self.kind_of(ty) == Some(Kind::Ext), "ExpectedPath")?;
                want(self.kind_of(ty) == Some(Kind::Sub), MISMATCH)?;
                want(self.kind_of(ty) == Some(Kind::Sub), MISMATCH)?;
                want(self.writes_scalars(t), "InvalidLiteral")?;
                want(self.writes_scalars(t), "InvalidLiteral")?;
                want(term, "ExpectedDimension").map(|()| ty)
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
                } else {
                })
                })
                })
                })
                })
                });
                })?;
                };
                };
                };
                };
            "CofibrationNotEntailed",
            && !cfg!(antt_plain_way)
            && (ty == first || symbol(self, phi))
            && binder == Binder::Proof(phi)
            && binder == binder_for(self.terms, a)
            && let Node::Lam(binder, body) = self.terms.node(t)
            && let Node::PrfSort(phi) = self.terms.node(a)
            (all, ty, t) = (self.cof_and(all, face), b, body);
            (cx, rest) = (self.assume(cx, a).0, b);
            (cx, ty, t) = (self.assume(cx, a).0, b, body);
            (env, ty) = (self.bind(env, a), cod);
            (None, Sort::Kan(l)) => Some(Some(l)),
            (self.terms.node(ty), self.terms.node(t))
            (Some(k), Sort::Kan(l)) => Some(Some(self.level_max(k, l))),
            );
            )?;
            ..cx
            .filter(|read| wide(read) == 0 && phi != Val::TOP);
            .iter()
            // the context is not used again
            // the entries that it changes are changed in place, and put back if the premise holds; after a refusal
            0 => (Val::NONE, Val::NONE),
            0 => 0,
            _ => (Val::STAR, Val::NONE),
            _ => Err(No("ExpectedRecord")),
            _ => Err(NO_TYPE),
            _ => Err(NO_TYPE),
            _ => match self.constant(cx, t) {
            _ => None,
            _ => Ok(Val::STAR),
            _ => return Err(No("CannotInfer")),
            _ => return None,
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
            _ if cfg!(antt_plain_way) => top,
            below,
            CofSort => {
            cx = self.assume(cx, a).0;
            cx = self.assume(cx, Val::STAR).0;
            cx = self.define(cx, ty, value);
            cx.below
            env = self.bind(env, value);
            env,
            env.top as u32
            Err(NO_TYPE) => Err(No("NotKan")),
            faces.iter().any(|f| self.eval(cx.env, f[0]) == Val::TOP),
            flags,
            for &a in &info.fields {
            for &a in &rule.fields {
            for (k, [ty, value]) in old {
            for field in &con.fields {
            for j in 0..k {
            for k in named.iter().copied().chain(all_from..top) {
            found => found.map(drop),
            if !known {
            if !symbol(self, phi) {
            if let Binder::Proof(_) = binder {
            if let Some(&(first, _)) = old.first() {
            if record == Val::NONE {
            if self.meter.spent() >= before + DEAR {
            if terms.is_empty() {
            indices(self, cx, &con.indices, con.sort)?;
            inner.env.lv = self.subst_lv(cx.env.lv, s);
            Interval => {
            Lam(..) | Let(..) | Con(..) | Rec(..) | ExtLam(_) | InS(_) | Sys(_) | VIn(_)
            let ([left, right], mut cx) = (rule.sides, cx);
            let (a, b) = (m.eval(cx.env, a), m.eval(cx.env, b));
            let (dom, cod) = loop {
            let (env, tele) = (
            let (lv, own) = (Self::trim(cx.env.lv, sym), if sym == 0 { 0 } else { SYM });
            let (phi, line) = (self.eval(cx.env, row[0]), self.line(cx.env, row[1]));
            let (ty, cx) = (m.subst(ty, s), m.assume_dims(cx, 1));
            let (ty, value) = (self.infer(cx, head)?, self.eval(cx.env, head));
            let a = if named {
            let a = m.eval(cx.env, a);
            let a = self.eval(cx.env, a);
            let a = self.eval(cx.env, a);
            let a = self.eval(cx.env, a);
            let a = self.eval(env, a);
            let answer = rule(self)?;
            let before = self.meter.spent();
            let cx = m.telescope(EMPTY, &record.params, None)?;
            let cx = self.assume_dims(cx, con.dims);
            let elim = self.elim_type(d, sort);
            let equiv = m.equiv_type(a, b);
            let face = self.eval(cx.env, phi);
            let l = self.kan_type(cx, a)?;
            let mut cx = cx;
            let mut cx = cx;
            let mut inner = cx;
            let mut old = Vec::new();
            let named = self.terms.mask(cod) & 1 == 1 || cfg!(antt_plain_way);
            let Node::Pi(a, b) = self.terms.node(rest) else {
            let of_type = m.type_or_pretype(EMPTY, ty).err();
            let reads = [(row[1], true), (r, false), (cap, false)];
            let Some(path) = info.path.as_ref().filter(|_| !con.boundary.is_empty()) else {
            let sort = m.g.sort_of(x).expect("a literal of a bound sort");
            let sym = m.g.sym(sort.0);
            let target = self.eval(cx.env, path.target);
            let ty = m.subst(ty, s);
            let ty = self.infer(cx, right)?;
            let value = if named {
            m.agree(cx, ty, a[1], b[1])
            m.agree(cx, ty, u, v)
            m.check(cx, a, Val::imm(Imm::Type, level.0))?;
            m.check(cx, e, equiv)
            m.check(cx, u, a)
            m.make(Kind::Data, Tag::Data, sort.0, own, [lv.word(), Val::nat(0)])
            m.meter.tick(params.len() as u64);
            m.proj(record, labels[j])
            m.sp = mark;
            m.telescope(cx, &record.fields, Some(record.universe))
            m.tuple(cx, terms, env, tele, &named_later(m.terms, tele, 0))?;
            mask => {
            Moved(inner, at) => {
            Node::App(f, args) => self.once(cx, t, Val::NONE, |m| m.infer_app(cx, f, args)),
            Node::Box([r, s, ..], sides) => {
            Node::Box([r, s, a, cap], sides) => {
            Node::Cap([r, s, a, x], tubes) => {
            Node::Char(_) => {
            Node::Coe([r, s, line, x]) | Node::FCoe([r, s, line, x]) => {
            Node::Con(c, fields) => {
            Node::Data(d, sort, ls) => (ls, info(d).sorts[sort as usize].former_ty),
            Node::Def(d, ls) => {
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
            Node::Pi(..) => match self.sort_of(cx, t)? {
            Node::Pi(..) | Node::Sub(..) | Node::Sys(_) | Node::Let(..) | Node::Moved(..) => {
            Node::Pi(a, b) => {
            Node::Proj(r, label) => self.infer_proj(cx, r, label)?,
            Node::Rec(labels, fields) => {
            Node::Record(r, ls) => (ls, self.record_decl(r).derived.get()?.former_ty),
            Node::RecTy(labels, fields) => {
            Node::Str(_) => {
            Node::Sub(a, ..) => {
            Node::Sys(faces) => {
            Node::Sys(faces) => {
            Node::TCoe([r, s, line, x], indices) => {
            Node::The(a, x) => {
            Node::Type(l) => {
            Node::V(v) => Val::imm(Imm::Type, self.v_formation(cx, v)?.0.0),
            Node::Var(ix) => (self.type_of_index(cx, ix), self.get(cx.env, ix)),
            Node::Var(ix) => {
            Node::VIn([r, ..]) => {
            Node::VIn([r, a, b, e, u, v]) => {
            Node::VProj([r, a, b, e, x]) => {
            Node::Zero | Node::One => (Val::INTERVAL, self.eval(cx.env, t)),
            Node::Zero | Node::One => return Err(No("ExpectedDimension")),
            None => {
            of_type.unwrap_or(no)
            Ok(())
            premise(self, inner, s)?;
            PrfSort(phi) => {
            return Ok(());
            return rule(self);
            self.agree(cx, ty, left, right)
            self.argument(cx, a, env, dom)?;
            self.check(cx, left, ty)?;
            self.check(cx, t, a)?;
            self.frame(Lenv::NONE, [phi, line]);
            self.meter.tick((named.len() + top - all_from) as u64 / 4);
            self.partial_element(cx, &con.boundary, target)?;
            self.set_cell(asked, answer);
            self.telescope(cx, &sort.indices, universe)?;
            self.type_or_pretype(cx, elim)?;
            self.type_or_pretype(cx, info.former_ty)?;
            self.type_or_pretype(cx, path.ty)?;
            self.type_or_pretype(cx, ty)?;
            self.under_text(cx, phi, &[(u, false)], |m, cx, s| {
            self.under_text(cx, row[0], &reads, |m, cx, s| {
            Some((Imm::Star, _)) => Ok(Sort::Pre),
            Some((Imm::Type, l)) => Ok(Sort::Kan(Level(l))),
            Some((lv, ty)) => (self.frame(lv, []), ty),
            Some(Kind::Record) => {
            Some(Kind::RecTy) => {
            Sort::Kan(l) => Ok(l),
            Sort::Kan(l) => Ok(Val::imm(Imm::Type, l.0)),
            unreachable!()
            unreachable!()
            Val::COF_SORT => Val::imm(Imm::CofVar, fresh(cx.flags, cx.env.top, ty)),
            Val::INTERVAL => Val::dim(fresh(cx.flags, cx.env.top, ty)),
            Val::STAR => ty,
            Var(ix) if self.type_of_index(cx, ix) == ty && !cfg!(antt_plain_way) => return Ok(()),
            Var(x) => self.fetch(env, x),
            want(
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
            };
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
        (0..n).fold(cx, |cx, _| self.assume(cx, Val::INTERVAL).0)
        (all.into_iter()).fold(cx, |cx, (ty, value)| self.define(cx, ty, value))
        (bound, more): (bool, Tm),
        (cx, all, [ty, t])
        (self.define(cx, ty, x), x)
        )
        // (theory.md, section 5: the bound reaches this level, which no text writes)
        // a fault of the type is the first
        // the last bit stands for all later variables
        [r, s, a]: [Tm; 3],
        _ => Binder::Term,
        after = (after as i64 >> 1) as u64 | terms.mask(t);
        assert!(terms.len() == tele.len());
        Cx {
        cx: Cx,
        cx: Cx,
        cx: Cx,
        cx: Cx,
        cx: Cx,
        cx: Cx,
        cx: Cx,
        Decl::Data(data) => m.data(EMPTY, data),
        Decl::Def(_) | Decl::Symbol(_) => unreachable!(),
        Decl::Record(record) => {
        Err(No(if computes { MISMATCH } else { other }))
        for &[phi, u] in faces {
        for &a in args {
        for &a in tele {
        for ((&t, &a), &named) in terms.iter().zip(tele).zip(named) {
        for (con, info) in data.cons.iter().zip(&data.info().cons) {
        for (sort, info) in (0..).zip(&data.info().sorts) {
        for _ in 0..data.params.len() + data.sorts.len() + data.cons.len() {
        for con in &data.cons {
        for head in heads {
        for k in 0..rows.len() {
        for path in data.info().cons.iter().flat_map(|con| &con.path) {
        for row in rows {
        for row in rows {
        for s in clauses {
        for sort in &data.sorts {
        if !known {
        if self.cell(asked) == Val::NONE {
        if self.conv_ty(cx.env.top, found, ty) {
        if self.terms.weight(t) < WORTH {
        let (a, b) = (self.eval(cx.env, a), self.eval(cx.env, b));
        let (a, e) = (self.delay(cx.env, a), self.delay(cx.env, e));
        let (data, mut cx) = (self.data_decl(d), EMPTY);
        let (ends, kind, computes, other) = match self.terms.node(t) {
        let (env, t) = self.enter(ty);
        let (flags, kind) = (self.terms.flags(t), Kind::Asked);
        let (heads, rules) = self.rules_of(d);
        let (k, mut record) = (k.ok_or(No("UnknownField"))?, Val::NONE);
        let (levels, ty) = match self.terms.node(t) {
        let (mut all, first) = (Val::TOP, ty);
        let (mut env, mut ty) = match self.constant(cx, f) {
        let (name, faces) = match self.terms.mask(t) {
        let (r, b) = (self.eval(cx.env, r), self.eval(cx.env, b));
        let (terms, mark) = (self.terms, self.sp);
        let (terms, top, clauses) = (self.terms, cx.env.top, self.clauses(phi));
        let (ty, labels) = (self.force(ty), self.terms.labels(labels));
        let (ty, mark) = (self.infer(cx, r)?, self.sp);
        let (universe, mark) = (Some(data.universe), self.sp);
        let [a, b] = [a, b].map(|t| m.eval(EMPTY.env, t));
        let [r, s, a] = [r, s, a].map(|t| self.eval(cx.env, t));
        let a = self.eval(cx.env, a);
        let all = Vec::from_iter(at.iter().map(entry));
        let all_from = top - reads.iter().map(wide).max().unwrap_or(0);
        let answer = match self.terms.node(t) {
        let asked = self.asked(cx, t, mode);
        let below = if ty == Val::STAR {
        let below = self.entries.last().map_or(Val::NONE, |e| e.name);
        let bound = |m: &mut Self, x| {
        let cx = self.telescope(cx, &data.params, None)?;
        let dom = match self.terms.node(dom) {
        let entry = |&t: &Tm| match self.terms.node(t) {
        let env = self.cx_bind(cx.env, value);
        let exact = exact.flat_map(|&(t, bound)| self.free(t, bound).map(|x| top - 1 - x as usize));
        let exact = reads
        let faces = Vec::from_iter(rows.iter().map(|row| self.eval(cx.env, row[0])));
        let flags = cx.flags | ty.flags() | value.flags();
        let form = |m: &mut Self| match m.sort_of_form(cx, t)? {
        let found = match self.terms.node(t) {
        let held = Self::trim(cx.env.lv, flags).word();
        let held = Self::trim(cx.env.lv, self.terms.flags(t)).held();
        let indices = |m: &mut Self, cx: Cx, terms: &[Tm], sort: u32| {
        let info = |d| self.data_decl(d).info();
        let k = labels.iter().position(|&l| l == label);
        let labels = self.open_record(ty)?.1;
        let level = self.kan_type(cx, a)?;
        let level = self.kan_type(cx, b)?;
        let line = self.line(cx.env, t);
        let mark = self.sp;
        let mark = self.sp;
        let mark = self.sp;
        let mark = self.sp;
        let mut named = Vec::from_iter(exact.filter(|&k| k < all_from));
        let mut rest = self.elim_type(d, 0);
        let name = self.mk(Kind::Entry, 0, [below, ty, value]);
        let Node::Ext(n, family, faces) = self.terms.node(t) else {
        let Node::Sub(a, phi, u) = self.terms.node(t) else {
        let none = self.terms.build(&mut self.pen).mk(Node::Top);
        let of = |sort| matches!(self.terms.node(a), Var(ix) if self.type_of_index(cx, ix) == sort);
        let own = if flags & term::SYM != 0 { SYM } else { 0 };
        let params = Vec::from_iter((0..cx.env.top as u32).rev().map(|ix| self.get(cx.env, ix)));
        let phi = self.cof_eq(r, Val::ZERO);
        let phi = self.eval(cx.env, phi);
        let r = self.eval(cx.env, r);
        let reads = Vec::from_iter(reads.iter().map(|&t| (t, false)));
        let same = self.kind_of(ty) == Some(kind) && self.parts(ty).to(ends.len()).iter().eq(ends);
        let sort = self.sort_of(cx, t)?;
        let symbol = |m: &Self, phi| matches!(m.terms.node(phi), Node::Sym(_));
        let ty = self.eval(cx.env, ty);
        let ty = self.eval(env, ty);
        let ty = self.force(ty);
        let ty = self.force(ty);
        let ty = self.force(ty);
        let ty = self.hcom(r, s, universe, a, self.pushed(mark));
        let universe = Val::imm(Imm::Type, level.0);
        let universe = |l: Level| Val::imm(Imm::Type, l.0);
        let wide = |&(t, bound): &(Tm, bool)| match terms.flags(t) & term::FUZZY {
        let writable = self.terms.level_constant(level) <= MAX_WRITTEN;
        let x = match ty {
        let x = self.later(cx.env, x);
        lv: Lenv::NONE,
        m.type_or_pretype(EMPTY, a)?;
        m.type_or_pretype(EMPTY, b)?;
        match (so_far?, more) {
        match answer.as_imm() {
        match self.kan_type(cx, t) {
        match self.kind_of(ty) {
        match self.sort_of(cx, t)? {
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
        named[k] = after & 1 == 1 || cfg!(antt_plain_way);
        Node::CofSort => Binder::Cof,
        Node::Interval => Binder::Dim,
        Node::PrfSort(phi) => Binder::Proof(phi),
        None => m.type_or_pretype(EMPTY, ty).map(drop),
        Ok(())
        Ok(())
        Ok(())
        Ok((level, self.v_type(r, a, b, e)))
        Ok((self.frame(env.lv, dims.iter().copied()), family, faces))
        Ok(cx)
        Ok(env)
        Ok(match self.terms.node(t) {
        Ok(match terms.node(t) {
        Ok(self.cell(asked))
        Ok(self.define(cx, a, x))
        Ok(self.enter(ty))
        Ok(self.entry_type(ty, FIELDS, k, |m, j| {
        Ok(ty)
        Ok(ty)
        phi: Tm,
        phi: Val,
        premise: impl FnMut(&mut Self, Cx, Subst) -> Res,
        premise: impl FnMut(&mut Self, Cx, Subst) -> Res,
        r: Tm,
        reads: &[(Tm, bool)],
        reads: &[(Tm, bool)],
        reads: &[Tm],
        return Ok(m.conv_ty(0, a, b));
        rows: &[[Tm; N]],
        rows: &[[Tm; N]],
        rule: impl FnOnce(&mut Self) -> Res<Val>,
        rules.iter().try_for_each(|rule| {
        self.app(line, x)
        self.check(cx, a, dom)
        self.check(cx, t, ty)
        self.check(cx, x, a)?;
        self.cp = cx.env.top;
        self.entries.push(Entry { ty, name });
        self.entries.truncate(cx.env.top);
        self.entries[cx.env.top - 1 - ix as usize].ty
        self.make(kind, kind.tag(), t.0, own, [name, faces, mode, held])
        self.meter.many(n as usize);
        self.meter.probe();
        self.meter.probe();
        self.meter.probe();
        self.meter.probe();
        self.meter.tick(k as u64 / 16);
        self.meter.words(tele.len());
        self.overlaps(cx, faces, (false, none), |m, cx, s, [_, u], [_, v]| {
        self.overlaps(cx, rows, (true, r), |m, cx, s, a, b| {
        self.sp = mark;
        self.sp = mark;
        self.sp = mark;
        self.terms.ahead(args);
        self.tick();
        self.tubes(cx, r, universe, rows, a)?;
        self.type_or_pretype(cx, a)?;
        self.under(cx, phi, &reads, premise)
        self.under(cx, phi, reads, premise)
        self.under_text(cx, phi, &[(t, false)], |m, cx, _| {
        self.under_zero(cx, r, &[a, b, e], |m, cx, _| {
        Some((Lenv::new(levels, held), ty))
        Some(body) => m.definition(EMPTY, ty, body, false).map_err(|no| {
        t: Tm,
        tele: &[Tm],
        terms: &[Tm],
        top: 0,
        use Node::*;
        use Node::*;
        want(
        want(!same, "AnnotationMismatch")?;
        want(n as usize == dims.len(), "ExpectedPath")?;
        want(self.conv(cx.env.top, ty, a, b), BOUNDARY)
        want(self.conv_ty(cx.env.top, found, ty), MISMATCH)
        want(sort != Sort::Binder, NO_TYPE.0).map(|()| sort)
        want(ty.tag() == Tag::Pi, "ExpectedFunction")?;
        want(writable, "LevelTooLarge")?;
        while let (Node::Pi(a, b), Node::Lam(binder, body)) =
        while let Node::Pi(a, b) = self.terms.node(ty)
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
        })
        })
        })
        })
        })
        })
        }))
        }),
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
        };
        };
        };
    #[inline(always)]
    #[inline(always)]
    #[inline(never)]
    #[inline(never)]
    #[inline(never)]
    #[inline(never)]
    #[inline(never)]
    #[inline(never)]
    #[inline(never)]
    #[inline(never)]
    #[inline(never)]
    #[inline(never)]
    ) -> Res {
    ) -> Res {
    ) -> Res {
    ) -> Res {
    ) -> Res<Env> {
    ) -> Res<Val> {
    ) -> Res<Val> {
    // Checking.
    // Contexts.
    // Data declarations: S1 to S5, S8 and S9.
    // Inference.
    // Sorts.
    // The cube.
    /// `t` is an element of `ty`, a type or pretype, which is not checked if `known`. A binder that both begin with is gone under once.
    /// A Kan type for `coe` or `hcom`; the refusal is `NotKan`.
    /// A record type's fields laid open on the stack.
    /// A Π type laid open on the stack.
    /// An argument at the domain that is written `dom` in `env`.
    /// An extension type laid open on the stack, at these dimensions: its family and faces.
    /// Each component has the type under its face, and every two agree where both faces hold.
    /// Each entry is a type, which fits in the universe if one is given.
    /// Goes past the hypothesis with which type and term begin, and on while each is a symbol: the context with their
    /// how many entries there are but for the proofs at the end
    /// innermost variable that the text may name, the hypotheses if they changed an entry there, the expected type or a
    /// mark of the mode, and the symbols that hold if the text reads them.
    /// names the hypotheses that were put into it, which left the entries below `changed` as they were
    /// Of `Sub A φ u`: u has the type A under φ.
    /// of the types and values of its entries, as they were bound
    /// One more variable of this type or binder sort.
    /// places, of which the second is `bound` or not, and `more`.
    /// proofs, their conjunction, and the rests of both.
    /// S11: what is derived from the declaration is well typed, and each eliminator computes as its rules say, on
    /// Terms against a telescope that lies open on the stack, which they extend; `named` says whose value is wanted.
    /// The closed type of a declared constant, and what it is read under.
    /// The composite of the lines in the second places of the rows, over the type A.
    /// The context of a derived text that has been moved here: its variables over again.
    /// the faces of a constructor too.
    /// The judgment on `t` in this context, as an object whose cell keeps the answer. It is named by the context up to the
    /// The level of the types so far (`Some(None)`: there is none yet) with one more. `None`: one of them is no Kan type.
    /// The premise for every two rows, where the faces in their first places both hold. It reads the rows' other
    /// The premise under the hypothesis that is written φ.
    /// The premise under the hypothesis φ. It reads of the context only what these texts name, each under no more
    /// The rule's answer, once for each judgment.
    /// The tubes in the second places of the rows have the type, meet the cap at r, and agree with each other.
    /// The type that a `vin` or a `box` carries is the one that is asked.
    /// The value of a text that stands under one more variable.
    /// the values; level parameters stand for themselves
    /// V r A B e is a type: its level, and the type.
    /// variables or, if marked, one; and it uses the context that it is handed, not `cx`.
    below: 0,
    below: u32,
    Binder,
    changed: u32,
    changed: u32::MAX,
    env: Env {
    env: Env,
    faces: Val,
    faces: Val::NONE,
    flags: 0,
    flags: u64,
    fn agree(&mut self, cx: Cx, ty: Val, a: Tm, b: Tm) -> Res {
    fn argument(&mut self, cx: Cx, a: Tm, env: Env, dom: Tm) -> Res {
    fn asked(&mut self, cx: Cx, t: Tm, mode: Val) -> Val {
    fn assume(&mut self, cx: Cx, ty: Val) -> (Cx, Val) {
    fn assume_dims(&mut self, cx: Cx, n: u32) -> Cx {
    fn carries(&mut self, cx: Cx, t: Tm, found: Val, ty: Val) -> Res {
    fn check(&mut self, cx: Cx, t: Tm, ty: Val) -> Res {
    fn check_cube(&mut self, cx: Cx, t: Tm, ty: Val) -> Res {
    fn check_form(&mut self, mut cx: Cx, mut t: Tm, ty: Val) -> Res {
    fn composite<const N: usize>(
    fn constant(&mut self, cx: Cx, t: Tm) -> Option<(Lenv, Tm)> {
    fn covered(&mut self, cx: Cx, faces: &[[Tm; 2]]) -> Res {
    fn data(&mut self, cx: Cx, data: &'h Data) -> Res {
    fn define(&mut self, cx: Cx, ty: Val, value: Val) -> Cx {
    fn definition(&mut self, mut cx: Cx, mut ty: Tm, mut t: Tm, known: bool) -> Res {
    fn eval_at(&mut self, cx: Cx, t: Tm, x: Val) -> Val {
    fn hypotheses(&mut self, mut cx: Cx, mut ty: Tm, mut t: Tm) -> (Cx, Val, [Tm; 2]) {
    fn infer(&mut self, cx: Cx, t: Tm) -> Res<Val> {
    fn infer_app(&mut self, cx: Cx, f: Tm, args: &'h [Tm]) -> Res<Val> {
    fn infer_cube(&mut self, cx: Cx, t: Tm) -> Res<Val> {
    fn infer_other(&mut self, cx: Cx, t: Tm) -> Res<Val> {
    fn infer_proj(&mut self, cx: Cx, r: Tm, label: Name) -> Res<Val> {
    fn kan_operand(&mut self, cx: Cx, t: Tm) -> Res {
    fn kan_type(&mut self, cx: Cx, t: Tm) -> Res<Level> {
    fn let_bound(&mut self, cx: Cx, a: Tm, x: Tm) -> Res<Cx> {
    fn moved_here(&mut self, cx: Cx, at: &[Tm]) -> Cx {
    fn once(
    fn open_ext(&mut self, ty: Val, dims: &[Val]) -> Res<(Env, Tm, &'h [[Tm; 2]])> {
    fn open_pi(&mut self, ty: Val) -> Res<(Env, Tm)> {
    fn overlaps<const N: usize>(
    fn partial(&mut self, cx: Cx, t: Tm) -> Res {
    fn partial_element(&mut self, cx: Cx, faces: &[[Tm; 2]], ty: Val) -> Res {
    fn sort_of(&mut self, cx: Cx, t: Tm) -> Res<Sort> {
    fn sort_of_form(&mut self, cx: Cx, t: Tm) -> Res<Sort> {
    fn telescope(&mut self, mut cx: Cx, tele: &[Tm], universe: Option<Level>) -> Res<Cx> {
    fn tubes<const N: usize>(&mut self, cx: Cx, r: Tm, ty: Val, rows: &[[Tm; N]], cap: Tm) -> Res {
    fn tuple(
    fn type_of_index(&self, cx: Cx, ix: u32) -> Val {
    fn type_or_pretype(&mut self, cx: Cx, t: Tm) -> Res<Sort> {
    fn under(
    fn under_text(
    fn under_zero(
    fn v_formation(&mut self, cx: Cx, [r, a, b, e]: [Tm; 4]) -> Res<(Level, Val)> {
    fn with_level(&mut self, so_far: Option<Option<Level>>, more: Sort) -> Option<Option<Level>> {
    for (k, &t) in tele.iter().enumerate().rev() {
    Kan(Level),
    let [a, b] = [a, b].map(|t| m.eval(EMPTY.env, t));
    let mut named = vec![false; tele.len()];
    let Some(ty) = ty else {
    let ty = m.eval(EMPTY.env, ty);
    m.check(EMPTY, a, ty)?;
    m.check(EMPTY, b, ty)?;
    m.definition(EMPTY, ty, t, !cfg!(antt_plain_way))
    m.partial(EMPTY, ty)
    m.type_or_pretype(EMPTY, ty)?;
    match &m.g.item(item.0).decl {
    match body {
    match terms.node(dom) {
    name: Val,
    named
    Ok(m.conv(0, ty, a, b))
    Pre,
    pub(crate) fn derived(&mut self, d: DataId) -> Res {
    pub(crate) fn open_record(&mut self, ty: Val) -> Res<(Env, Labels, &'h [Tm])> {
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
    },
    };
#[derive(Clone, Copy)]
#[derive(Clone, Copy)]
#[derive(Clone, Copy, PartialEq)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//!
//! A premise under a hypothesis runs once for each clause that can hold, with its solution put into all that is in hand.
//! terms, so a place for a dimension or a cofibration holds one, and every reference has its levels.
//! The typing rules: introductions are checked, eliminations inferred. The loader has held every text to the grammar of raw
/// A context. Its entries lie on a stack: to extend a context ends every longer one that was made from it.
/// A judgment on a smaller text is not remembered.
/// A subtype whose base is known to be a type or pretype is a pretype.
/// A variable's type, and a word that names the context up to it as it was bound.
/// Checks `t` against `ty`, which the caller knows to be a type or pretype.
/// For each entry of a telescope, whether a later one names it, or the text after them, which has the mask `after`.
/// One that has cost so much is found again until the task ends.
/// The binder that a Π's domain asks of a λ.
/// Types a data or record declaration.
/// What stands where a type stands: a type in a universe, a pretype, or one of 𝕀, 𝔽 and [φ].
/// Whether `a` and `b` are equal as elements of `ty`, or else as types. Each side is typed first.
const BOUNDARY: &str = "BoundaryMismatch";
const DEAR: u64 = 1 << 14;
const EMPTY: Cx = Cx {
const MISMATCH: &str = "TypeMismatch";
const NO_TYPE: No = No("ExpectedType");
const WORTH: u8 = 6;
enum Sort {
fn binder_for(terms: &term::Terms, dom: Tm) -> Binder {
impl<'h> Machine<'h> {
pub fn definition(m: &mut Machine, ty: Tm, body: Option<Tm>) -> Res {
pub fn element(m: &mut Machine, ty: Tm, t: Tm) -> Res {
pub fn equal(m: &mut Machine, a: Tm, b: Tm, ty: Option<Tm>) -> Res<bool> {
pub fn item(m: &mut Machine, item: ItemId) -> Res {
pub fn named_later(terms: &term::Terms, tele: &[Tm], mut after: u64) -> Vec<bool> {
pub fn subtype(m: &mut Machine, ty: Tm) -> Res {
pub struct Entry {
struct Cx {
use crate::cof::Subst;
use crate::cube::FIELDS;
use crate::globals::{Data, DataId, Decl, Extension, Field, ItemId, RecId};
use crate::hash::Set;
use crate::level::MAX_WRITTEN;
use crate::limit::{No, Res, want};
use crate::machine::Machine;
use crate::reads::Read;
use crate::term::{self, Binder, Labels, Level, Levels, Name, Node, Tm};
use crate::value::*;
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
