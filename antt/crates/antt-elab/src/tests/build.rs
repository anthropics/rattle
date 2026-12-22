





























































































































                                    LamBind::AnnotatedRecord(self.labeled(g, labels, parts, at), ty)
                                    parts.iter().map(|p| self.tuple_pat(g, p, at)).collect(),
                                    ty,
                                ),
                                field: self.name(field.tok),
                                name: self.var(*name),
                                None => LamBind::AnnotatedTuple(
                                Some(labels) => {
                                }
                            ..
                            .collect(),
                            .collect(),
                            .iter()
                            .map(|p| re.arg_pat(gr, p, moved(c.span)))
                            .map(|p| self.arg_pat(g, p, moved(c.con_span)))
                            .pats
                            field: self.name(field.tok),
                            LamBind::Instance {
                            LamBind::Record(self.labeled(g, labels, ps, at))
                            LamBind::Tuple(ps.iter().map(|p| self.tuple_pat(g, p, at)).collect())
                            let ty = self.tm(g, *ty);
                            match labels {
                            name,
                            name: self.var(*name),
                            name: self.var(*name),
                            name: self.var(*name),
                            repeats: true,
                            ty: self.tm(g, *ty),
                            }
                            }
                        "{file}: `{spelling}` is on {n} lines, pinned at {most}: make the new node through a method of `Group` in crates/antt-elab/src/build.rs; if the line builds nothing, or cannot go through the builder yet, change the number in this test and say why in the change"
                        ..
                        .contains("was not made with the same `NameRef`s"),
                        .expect("the scope checker declares the value by a generated name");
                        .for_each(|(n, its)| n.ahead = its.ahead);
                        Argument::Instance(self.name(n.tok), self.tm(g, *a))
                        Argument::Levels(ls.iter().map(|l| self.level(g, l, at)).collect())
                        ast::LamBinder::Annotated { labels, parts, ty } => {
                        ast::LamBinder::Anon(t) => LamBind::Anon(self.blank(*t)),
                        ast::LamBinder::Implicit { field, name } => LamBind::Implicit {
                        ast::LamBinder::Implicit { field, name } if field.instance => {
                        ast::LamBinder::Name(t) => LamBind::Name(self.free(*t)),
                        ast::LamBinder::Record(labels, ps) => {
                        ast::LamBinder::Tuple(ps) => {
                        ast::LamBinder::Typed {
                        ast::LamBinder::Typed { name, ty, .. } => LamBind::Typed {
                        at: moved(c.con_span),
                        body,
                        body: self.tm(g, c.body),
                        con: self.pat_head(&c.con),
                        false => gr.open_value(*record, openee, &[], name),
                        field: re.name(n.field),
                        field: self.name(*field),
                        g.pat_tuple(vec![p, beside], at)
                        g.with_its_own_set(call, *set, name_at)
                        gr.opens_under(&under, &[name(n)]);
                        head_parts: head_parts.iter().map(|at| moved(*at)).collect(),
                        kind,
                        let beside = g.pat_con(PatHead::Con(Vec::new()), Vec::new(), at);
                        let under: Vec<_> = n.under.iter().map(|field| re.name(*field)).collect();
                        LetBind::Record(self.labeled(g, labels, ps, at))
                        LetBind::Tuple(ps.iter().map(|p| self.tuple_pat(g, p, at)).collect())
                        marker: at,
                        name: re.name(n.name),
                        names,
                        of: build::Nested::WhereBlocks,
                        of: self.tm(g, *of),
                        own.inspect(|own| gr.listed_name_has(re.name(n.name), *own));
                        panic!("a where-group is a function")
                        pat,
                        pats: (pats.iter())
                        pats: c
                        src: &w.ast,
                        super::entry::replayed_through_the_builder(&p, &text, stack, dir)
                        true => gr.arguments(openee, name),
                        twin: re.twin,
                        ty,
                        ty,
                        value,
                        wg.set_instance();
                        }
                        }
                        }
                        }
                        } => LamBind::TypedAgain {
                        },
                        },
                        },
                      inner: Vec<build::WhereFunction<'static>>| {
                      levels: &[NameRef<'static>],
                    "deep nesting: checking this declaration's structure needs more stack than is left"
                    "the scope checker makes an opened name's projection only as an operator's head"
                    && m.to_string()
                    &by,
                    &lines,
                    (pool.as_ref()).is_some_and(|pool| pool.how == AtTickets::AllButBodies)
                    (rebuilt.names.iter_mut().zip(&line.names))
                    (self.name(*label), x, self.tm(g, b.ty))
                    )
                    *(pool.given.entry(at)).or_insert_with(|| free.pop().expect("tickets enough"))
                    .collect();
                    .collect();
                    .collect();
                    .collect();
                    .collect();
                    .collect();
                    .contains("is not among the binders around that use"),
                    .finding()
                    .iter()
                    .iter()
                    .iter()
                    .iter()
                    .map(|(l, p)| (self.name(*l), self.pat(g, p, at)))
                    .map(|(n, e)| (self.name(*n), self.tm(g, *e)))
                    .map(|(n, e)| (self.name(*n), self.tm(g, *e)))
                    .map(|(which, n)| (*which as usize, *n))
                    .map(|b| match b {
                    .map(|c| Case {
                    .message
                    // (a host asks nothing ahead, and has no former for the answer)
                    // (the pun `{x}`: the label is the variable's name)
                    0 => g.pat_con(PatHead::Con(Vec::new()), vec![ArgPat::explicit(p)], at),
                    [n.h, n.k].map(|name| n.helper(b, name, Vec::new(), |h| lam_over(h, x, at)));
                    _ => call,
                    _ => {
                    ArgPat::Explicit(Pat::Var(tok(6))),
                    ArgPat::Named(braces(tok(5)), p),
                    assert!(m.to_string().contains("nested deeper"), "{m}");
                    assert!(matches!(m.kind, MisuseKind::TooDeep { .. }), "{m}");
                    assert!(refused, "{m}");
                    ast::Arg::Explicit(a) => Argument::Explicit(self.tm(g, *a)),
                    ast::Arg::Levels(ls) => {
                    ast::Arg::Named(n, a) => Argument::Named(self.name(n.tok), self.tm(g, *a)),
                    ast::Arg::Named(n, a) if n.instance => {
                    ast::Head::Con(cs) => OpHead::Con(cs.clone()),
                    ast::Head::Global(x, passes) => OpHead::GlobalAt(*x, passes.clone()),
                    ast::Head::Local(id) => OpHead::Local(self.used(*id)),
                    ast::Head::ProjOf { of, field } => OpHead::ProjOf {
                    ast::Head::Sibling(t) => OpHead::Sibling(self.name(*t)),
                    ast::Head::Where(t) => OpHead::Where(self.name(*t)),
                    ast::LetPat::Arguments(t) => LetBind::Arguments(self.free(*t)),
                    ast::LetPat::Instance(t) => LetBind::Instance(self.free(*t)),
                    ast::LetPat::Name(t) => LetBind::Name(self.free(*t)),
                    ast::LetPat::Record(labels, ps) => {
                    ast::LetPat::Tuple(ps) => {
                    ast::Pat::Var(x) if f.tok == *x => Pat::var(self.var(*x)),
                    at,
                    at,
                    at,
                    body,
                    body: self.tm(g, *body),
                    body: self.tm(g, *body),
                    body: t,
                    body: t,
                    body: t,
                    c.where_ = c.where_.iter().map(canon).collect();
                    cap,
                    cap,
                    cap: self.tm(g, *cap),
                    cap: self.tm(g, *cap),
                    ClauseLhs::Alias => Lhs::Alias,
                    ClauseLhs::Patterns { pats, head_parts } => Lhs::Patterns {
                    cod,
                    Coercion::Coe => g.coe(parts, at),
                    Coercion::Formal => g.fcoe(parts, at),
                    Coercion::Total => g.tcoe(parts, at),
                    con,
                    counted.0 += n;
                    counted.1 += usize::from(!ok);
                    dim: self.var(*dim),
                    dim: self.var(*dim),
                    dim: x,
                    dim: x,
                    dirs.push(p);
                    dirs.push(p);
                    false => ArgPat::named(self.name(f.tok), p),
                    false,
                    files.get(next.fetch_add(1, std::sync::atomic::Ordering::Relaxed))
                    files.push(p);
                    files.push(p);
                    fix(&mut c.body);
                    for (n, own) in line.names.iter().zip(&line.fixities) {
                    for n in &line.names {
                    format!(
                    format!("{file}: `{spelling}` is on {n} lines, pinned at {most}: lower the number in this test to {n} in this change")
                    from,
                    from,
                    from,
                    from: self.tm(g, *r),
                    from: self.tm(g, *r),
                    from: self.tm(g, *r),
                    gr.last_field_is_opened(line.public);
                    gr.last_field_is_private();
                    group_into(b, names, w, &wre, &mut wg)?;
                    if w.sealing.instance {
                    kind,
                    kind,
                    kind: b.kind,
                    kind: b.kind,
                    LamBind::Typed { name: x, ty },
                    LamBind::TypedAgain { name: n.y },
                    let (n, ok) = antt_terms::with_large_stack(move |stack| {
                    let (p, dir) = (f.clone(), cache.clone());
                    let free = &mut pool.free;
                    let mut counted = counted.lock().unwrap();
                    let mut wg = b.group(&names_of(names, &w.levels), &[]);
                    let name = (names.generated_ref(*name))
                    let name = |n: &crate::scope::OpenedName| build::Opened {
                    let rebuilt = gr.last_line();
                    let ScopedKind::Function { name, ty, .. } = &w.kind else {
                    let text = std::fs::read_to_string(f).expect("readable");
                    let ty = wre.tm(&mut wg, *ty);
                    let wre = Re {
                    let x = self.var(b.name.expect("a binder"));
                    Let {
                    line: self.tm(g, *line),
                    line: self.tm(g, *line),
                    line: t,
                    line: t,
                    m.kind,
                    marker,
                    marker,
                    marker: moved(b.marker.expect("an anonymous binder has its marker")),
                    match opened.is_empty() {
                    MisuseKind::TooDeep {
                    name: var(b, n),
                    other => panic!("an operator's head is {other:?}"),
                    p => self.pat(g, p, at),
                    pat,
                    pat,
                    pat,
                    pats,
                    rebuilt.ahead = line.ahead;
                    Some(Tm::Head(ast::Head::Global(set, ..))) => {
                    tk.span(t),
                    tk.src(),
                    tk.text(t),
                    to,
                    to,
                    to,
                    to: self.tm(g, *s),
                    to: self.tm(g, *s),
                    to: self.tm(g, *s),
                    true => ArgPat::instance(self.name(f.tok), p),
                    tubes,
                    tubes: self.tubes(g, tubes),
                    tubes: self.tubes(g, tubes),
                    tubes: Vec::new(),
                    ty: None,
                    ty: None,
                    ty: second,
                    ty: self.tm(g, b.ty),
                    ty: self.tm(g, b.ty),
                    ty: t,
                    ty: ty.map(|t| self.tm(g, t)),
                    value,
                    value,
                    value: self.tm(g, *val),
                    vec![Bind::Domain {
                    wheres.push(wg.where_function(names.of_token(*name), ty)?);
                    }
                    }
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
                    },
                    },
                    },
                    };
                    };
                    };
                    }],
                !accepted
                "a builder of another entry",
                "for its level names",
                "the session refuses the group as malformed"
                "{:?}",
                "{:?}",
                "{m}"
                "{m}"
                "{refused:?}"
                "{refused:?}"
                "{why}: {m}"
                && record.field_fixities.is_empty()
                && record.field_public.is_empty(),
                ("id", Status::Admitted),
                (d.name.as_str(), d.status),
                (None, _) => Bind::Domain {
                (Some(n), false) => Bind::Named {
                (Some(n), true) => Bind::Again { name: var(b, n) },
                )
                )
                )
                ));
                ),
                ),
                *ms = ms.iter().map(canon).collect();
                .0
                .contains("cannot be the name of a level parameter, escaped or not"),
                .expect("a name")
                .finding()
                .message
                .name(&nm(&src[k..k + 1]), Span::new(k, k + 1))
                // (first, since a twin's variables are made where they are bound, and the `where` block uses them)
                0 => g.cof_and(c, build::Cof::eq(build::Dim::ZERO, build::Dim::ONE), at),
                0 => g.level_max(build::Level::num(0), l, at),
                1 => g.cof_or(build::Cof::eq(build::Dim::ZERO, build::Dim::ONE), c, at),
                1 => g.level_max(l, build::Level::num(0), at),
                ],
                ];
                _ => g.cof_forall(x, c, at),
                _ => g.level_plus(l, 1, at),
                ArgPat::explicit(Pat::anon(blank1)),
                ArgPat::explicit(Pat::anon(blank1)),
                ArgPat::explicit(Pat::anon(blank2)),
                ArgPat::explicit(Pat::anon(blank2)),
                ArgPat::explicit(suc_pat),
                ArgPat::explicit(suc_pat),
                ArgPat::explicit(zero_pat),
                ArgPat::explicit(zero_pat),
                args,
                at,
                at,
                at,
                at,
                at,
                at,
                at,
                at: moved(f.cof_span),
                at: moved(t.cof_span),
                AtTickets::Each | AtTickets::AllButBodies => {
                AtTickets::One => pool.one,
                AtTickets::OneRange => Span::at(0),
                AtTickets::Ranges => at,
                axiom: false,
                axiom: k.is_multiple_of(7),
                Bind::Domain {
                body,
                body: formula,
                body: Paren { open: TokIx(9), inner: Var(TokIx(10)), close: TokIx(11) } })";
                body: self.tm(g, f.body),
                body: self.tm(g, t.body),
                body: t,
                bound_in_the_group: false,
                braces(tok(5)),
                bundle: false,
                bundle: false,
                cap,
                cases,
                clause(k + 1, vec![leaf(k)]),
                clause(k + 2, vec![leaf(k + 1), g]),
                clause(k, Vec::new()),
                close: t(11),
                close: t,
                close: t,
                Coe {
                cof,
                cof: self.cof(g, &f.cof, moved(f.cof_span)),
                cof: self.cof(g, &t.cof, moved(t.cof_span)),
                Com {
                con: ast::PatHead::Sibling(tok(4)),
                continue;
                d.cons.iter_mut().for_each(|c| fix(&mut c.ty));
                d.errors
                d.errors
                d.errors[0]
                d.params.iter_mut().for_each(|b| fix(&mut b.ty));
                dim,
                dim,
                dim: self.var(t.dim),
                dim: x,
                dot: t,
                drop(b.module_group(&[]));
                Err(m) => {
                explicit(g, x, at),
                field: names.given(&nm(field), "this test", at).expect("a name"),
                field: Some(ast::GlobalId(k as u32)),
                fix(&mut d.ty);
                fix(&mut r.ty);
                fix(ty);
                fixity: None,
                for c in clauses {
                for w in &c.where_ {
                Forall { kw: TokIx(6), name: TokIx(7), dot: TokIx(8), \
                g = g.lent();
                g = scoped(k, ScopedKind::Mutual(vec![leaf(k), g, leaf(k + 1)]));
                g.app(f, arg, at)
                g.back(e, at)
                g.clause(Lhs::Alias, body, wheres.into(), at);
                g.clause(Lhs::Alias, t, Vec::new(), at);
                g.clause(Lhs::Alias, t, Vec::new(), at);
                g.clause(Lhs::Alias, t, Vec::new(), at);
                g.clause(Lhs::Alias, t, Vec::new(), at);
                g.clause(Lhs::Alias, t, Vec::new(), at);
                g.clause(Lhs::Alias, t, Vec::new(), n.at);
                g.clause(Lhs::Patterns { pats, head_parts }, body, Vec::new(), at);
                g.clause(Lhs::Patterns { pats, head_parts }, body, Vec::new(), at);
                g.clause(n.patterns(&[x, x]), body, Vec::new(), at);
                g.clause(n.patterns(&[x]), body, vec![h], at);
                g.clause(n.patterns(&[x]), body, vec![outer], at);
                g.clause(n.patterns(&[x]), body, Vec::new(), at);
                g.clause(n.patterns(&[x]), body, Vec::new(), at);
                g.cof(c, at)
                g.cof_and(a, b, at)
                g.cof_forall(self.var(*i), body, at)
                g.cof_or(a, b, at)
                g.com(parts, at)
                g.derived_at(it.sort, it.which, (it.from_outside, it.passes.clone()), at)
                g.elim(scrut, motives, cases, at)
                g.ext(dims, ty, fs, at)
                g.field_decl(x, ty, None);
                g.hcom(parts, at)
                g.hole(name.map(|n| self.name(n)), contents, at)
                g.in_s(e, at)
                g.lam(binds, body, at)
                g.let_(
                g.let_(parts, at)
                g.level_max(a, b, at)
                g.level_plus(l, *n, at)
                g.op_app(op, parts, args, at)
                g.out_s(e, at)
                g.pat_con(self.pat_head(con), pats, span)
                g.pat_record(crate::build::RecordPattern { fields, rest }, moved(*span))
                g.pat_tuple(ps, at)
                g.pi(
                g.pi(binds, cod, at)
                g.prf(c, at)
                g.proj(e, self.name(*f), at)
                g.proj_n(e, *k, at)
                g.record_lit(fs, at)
                g.record_type(vec![(label, first), (last, second)], at)
                g.record_type_as(fields, at)
                g.record_update(of, fs, at)
                g.sub(ty, fs, at)
                g.sys(fs, at)
                g.text(&antt_text::quoted::read(written).expect("one spelling"), at)
                g.times(binds, at)
                g.times(vec![Bind::Named { name, kind, ty }, last], at)
                g.tuple(es, at)
                g.tuple_record(fields, at)
                g.tuple_tuple(ps, at)
                g.unfold_in(unfolding.clone(), body, at)
                g.universe(l, at)
                g.v(a, at)
                g.vin(a, at)
                g.vproj(a, at)
                gr.clause(lhs, body, wheres, moved(c.span));
                gr.constructor_decl(&names_of(names, &c.names), ty);
                gr.field_decl_as(re.name(*f), x, ty, r.field_fixities[k]);
                gr.opens_under(&under, &[build::Opened { field, name }]);
                Hcom {
                head: crate::scope::OpenedFrom::Parameter(k as u32),
                head_parts: vec![nth("id", 1)],
                head_parts: vec![Span::new(k, k + 1)],
                if !r.field_public[k] {
                if let Some(line) = &r.field_opened[k] {
                if n > *most {
                if p.is_dir() {
                if p.is_dir() {
                inner,
                inner.push(w.where_function(z, ty).expect("unlimited"));
                inner: Box::new(Cof::Var(t(10))),
                inner: formula,
                instance: false,
                instance: false,
                instance: true,
                kind,
                kind: ast::BinderKind::Explicit,
                kind: ast::BinderKind::Explicit,
                kind: ast::BinderKind::Explicit,
                kind: ast::BinderKind::Explicit,
                kind: cof,
                kind: cof,
                kw: t,
                labels: vec![k.to_string()],
                LamBind::AnnotatedRecord(Vec::from_iter(labels.into_iter().zip(parts)).into(), ty)
                LamBind::Typed { name: w, ty },
                LamBind::TypedAgain { name: x },
                lent: false,
                let (a, b) = (self.cof(g, a, at), self.cof(g, b, at));
                let (a, b) = (self.cof(g, a, at), self.cof(g, b, at));
                let (a, b) = (self.level(g, a, at), self.level(g, b, at));
                let (bind, cod) = (explicit(g, x, at), g.interval(at));
                let (bs, body) = self.src.whole_lambda(bs, *body, false);
                let (field, name) = (names.of_token(n.field), names.of_token(n.name));
                let (inner, cod) = (explicit(g, x, at), g.interval(at));
                let (inner, cod) = (explicit(g, x, at), g.interval(at));
                let (kind, ty) = (ast::BinderKind::Explicit, g.pi(vec![inner], cod, at));
                let (name, ty, marker) = (label, first, at);
                let (pat, ty, value) = (LetBind::Record(fields.into()), None, g.interval(at));
                let (pats, head_parts) = (vec![ArgPat::explicit(Pat::hyp(x, x))], vec![at]);
                let (pats, head_parts) = (vec![ArgPat::explicit(under)], vec![at]);
                let (tokens, lines) = (tk.tokens(), crate::span::LineMap::new(tk.src()));
                let (ty, cod) = (g.interval(at), g.interval(at));
                let a = a.map(|x| self.tm(g, x));
                let a = a.map(|x| self.tm(g, x));
                let a = a.map(|x| self.tm(g, x));
                let all = g.cof_forall(x, eq, at);
                let arg = match arg {
                let args = args.iter().map(|a| a.map(|a| self.tm(g, a))).collect();
                let args = args.iter().map(|a| self.tm(g, *a)).collect();
                let binds = bs
                let binds = self.binders(g, bs);
                let binds = self.binders_of(g, bs, true);
                let binds = vec![
                let binds = vec![Bind::Named { name: x, kind, ty }, Bind::Again { name: n.y }];
                let bodies_stay = TICKETS.with_borrow(|pool| {
                let body = g.interval(at);
                let body = g.interval(at);
                let body = g.interval(at);
                let body = g.interval(at);
                let body = g.interval(at);
                let body = g.local(x, at);
                let body = kept_in_the_text(bodies_stay, || re.tm(gr, c.body));
                let body = lam_over(g, x, at);
                let body = lam_over(g, x, at);
                let body = lam_over(g, x, at);
                let body = self.cof(g, body, at);
                let body = self.tm(g, *body);
                let body = self.tm(g, body);
                let body = w.interval(at);
                let by = "a twin".into();
                let c = self.cof(g, c, at);
                let c = self.cof(g, c, at);
                let call = g.tactic_with(*tactic, *shape as usize, name_at, args, options, at);
                let cases = cases
                let cod = g.interval(at);
                let cod = self.tm(g, *cod);
                let con = PatHead::Con(vec![ast::GlobalId(0)]);
                let contents = contents.map(|c| self.tm(g, c));
                let dims = dims.iter().map(|d| self.var(*d)).collect();
                let e = self.tm(g, *e);
                let e = self.tm(g, *e);
                let e = self.tm(g, *e);
                let e = self.tm(g, *e);
                let e = self.tm(g, *e);
                let eq = build::Cof::eq(build::Dim::var(x), build::Dim::ZERO);
                let es = es.iter().map(|e| self.tm(g, *e)).collect();
                let f = self.tm(g, *f);
                let fields = (bs.iter().zip(labels)).map(|(b, label)| {
                let fields = (labels.iter().zip(ps))
                let fields = fields.collect();
                let fields = self.labeled(g, labels, ps, at);
                let fs = fs
                let fs = fs
                let fs = self.faces(g, fs);
                let fs = self.faces(g, fs);
                let fs = self.faces(g, fs);
                let h = n.helper(b, n.h, Vec::new(), |h| lam_over(h, x, at));
                let inner = n.helper(b, n.k, Vec::new(), |h| lam_over(h, x, at));
                let kind = ast::BinderKind::Explicit;
                let kind = crate::ast::BinderKind::Explicit;
                let l = self.level(g, l, at);
                let l = self.level(g, l, at);
                let last = Bind::Domain {
                let last = Var::named(&mut names, &nm("z"), Span::new(4, 5)).expect("a name");
                let least = re.level(to, least, Span::default());
                let lhs = match &c.lhs {
                let made = TokIx(tokens.end());
                let motives = motives.iter().map(|m| self.tm(g, *m)).collect();
                let mut w = deep.group(&[], &[]);
                let mut wheres = Vec::new();
                let name_at = moved(*name_at);
                let of = self.tm(g, *of);
                let op = match op {
                let options = (options.iter())
                let outer = n.helper(b, n.h, vec![inner], |h| h.interval(at));
                let p = e.expect("entry").path();
                let p = e.expect("entry").path();
                let p = match p {
                let parts = [bound, other].map(TuplePattern::name);
                let parts = Coe {
                let parts = Com {
                let parts = Hcom {
                let parts = Let {
                let parts = parts.iter().map(|at| moved(*at)).collect();
                let parts = vec![g.prf(all.clone(), at), g.prf(all, at)];
                let parts = vec![lam_over(g, x, at), lam_over(g, x, at)];
                let pat = match pat {
                let pats = pats.iter().map(|p| self.arg_pat(g, p, span)).collect();
                let ps = ps.iter().map(|p| self.pat(g, p, at)).collect();
                let ps = ps.iter().map(|p| self.tuple_pat(g, p, at)).collect();
                let rest = labels.rest;
                let scrut = scrut.map(|s| self.tm(g, s));
                let span = moved(*span);
                let t = form(g, n.x, n.w, under, n.at);
                let t = g.lam(binds, body, at);
                let t = g.pi(binds, cod, at);
                let t = g.pi(vec![bind, Bind::Again { name: x }], cod, at);
                let t = g.tuple(parts, at);
                let t = g.tuple(parts, at);
                let ty = g.interval(at);
                let ty = g.pi(vec![inner], cod, at);
                let ty = re.tm(gr, *ty);
                let ty = re.tm(gr, c.ty);
                let ty = self.tm(g, *ty);
                let ty = self.tm(g, *ty);
                let ty = w.interval(at);
                let under = g.pat_con(con, vec![ArgPat::explicit(Pat::var(x))], at);
                let under = lam_over(g, inner, n.at);
                let under: Vec<_> = n.under.iter().map(|f| names.of_token(*f)).collect();
                let wheres =
                let x = re.var(r.field_binders[k]);
                Let {
                Let {
                limit: build::WHERE_DEPTH_LIMIT,
                line,
                line,
                m.to_string().contains("a function with no clause"),
                marker: at,
                marker: nth("→", 0),
                marker: nth("→", 1),
                match f.instance {
                match kind {
                match own.map(|set| self.src.get(set)) {
                matches!(
                matches!(refused.kind, crate::scope::ScopeErrorKind::ResourceLimit),
                motives,
                name,
                name: a,
                name: i,
                name: k.to_string(),
                name: names.given(&nm(name), "this test", at).expect("a name"),
                name: t,
                name_at,
                nest = vec![helper(&mut unbounded, &[], nest)];
                no_help: false,
                no_help: k.is_multiple_of(2),
                None => gr.open_record(*record, openee, &[]),
                None,
                of: build::Nested::WhereBlocks
                Ok(_) => assert!(!refused, "{} levels were let through", limit + extra),
                ok(src[..*i].chars().next_back()) && ok(src[*i + w.len()..].chars().next())
                ok(src[..*i].chars().next_back()) && ok(src[*i + w.len()..].chars().next())
                opaque: k.is_multiple_of(3),
                opaque: true,
                open: t(9),
                open: t,
                open: t,
                operator: k.is_multiple_of(2),
                options,
                out.refused.is_some(),
                own,
                p = match k % 2 {
                panic!(
                Paren { open: TokIx(4), inner: Num(TokIx(5)), close: TokIx(6) })";
                Pat::Tuple(vec![Pat::Var(tok(2)), Pat::Anon(tok(3))]),
                pats,
                pats: vec![
                pats: Vec::new(),
                pattern: false,
                pattern: false,
                r,
                r,
                r.fields.iter_mut().for_each(|(_, t)| fix(t));
                r.params.iter_mut().for_each(|b| fix(&mut b.ty));
                refused.message.finding().starts_with(
                s,
                s,
                scrut,
                shape,
                Some(name) => {
                span: at,
                t = g.in_s(t, at);
                tactic,
                through: None,
                to.level_at_least(*k, least, Span::default());
                tok: tok(0),
                tokens.grow(crate::token::one_unwritten(
                tubes,
                ty,
                ty,
                ty: dom,
                ty: dom,
                ty: ity,
                ty: type0,
                under: 0,
                unfoldable: false,
                unfoldable: k.is_multiple_of(5),
                unfolding: vec![(Span::new(k, k + 1), ast::GlobalId(k as u32))],
                unfolding: Vec::new(),
                Var::for_test(NameRef::of_name_tok(made), tk.binder_id(made))
                vec![Case {
                vec![helper(&mut b, &[l], Vec::new())],
                vec![helper(&mut other, &[], Vec::new())],
                Vec::new(),
                w.clause(Lhs::Alias, body, std::mem::take(&mut inner), at);
                while let Some(f) =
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
                } else if p.extension().is_some_and(|x| x == "antt") {
                } else if p.extension().is_some_and(|x| x == "antt") {
                } else {
                });
                });
                },
                },
                },
                },
                },
                },
                },
                },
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
                }],
             Anon(TokIx(3))])), Explicit(Hyp(TokIx(0), TokIx(1)))] }}"
             modules: [], fixities: [], opened: [] }}"
            "(x x : 𝕀) →",
            "(x y : (x : 𝕀) → 𝕀) →: the type stands outside x's scope, and a key's walk reads it again for y",
            "[φ]" => g.prf(holds(), at),
            "a cofibration with a ∀, placed twice",
            "a pattern, and a λ of the body",
            "a pattern, and a λ of the clause's where-function",
            "a pattern, and a λ of the where-function's own where-function",
            "a recursive field and its hypothesis",
            "a variable under a constructor's pattern, and a λ of the body",
            "a λ of the body, and of each of the clause's two where-functions",
            "Con {{ con: Sibling(TokIx(4)), span: {at:?}, pats: [Named(ArgLabel {{ tok: TokIx(5), instance: false }}, Tuple([Var(TokIx(2)), \
            "M",
            "M",
            "mem::replace(&mut self.ast",
            "scope.rs and scope/",
            "Scoped {{ ast: {ast:?}, kind: {kind}, private: false, sealing: {sealing:?}, levels: [], \
            "the two components of a tuple",
            "two patterns of one clause",
            "{:?}, private: {}",
            "{digits:?}"
            "{made:?}: {:?}",
            "{made:?}: {said}"
            "{m}"
            "{name}: {groups} groups, driven: {driven}"
            "{own}"
            "{record:?}"
            "{}",
            "λ (x y : (x : 𝕀) → 𝕀): the type stands outside x's scope",
            "𝔽" => g.cofibrations(at),
            "𝕀 → 𝕀" => {
            "𝕀" => g.interval(at),
            && !pool.in_a_block
            && pool.kept == 0
            &[],
            &[],
            &mut NoModules,
            &mut NoModules,
            (
            (
            ("`where` blocks nest deeper", past_the_cap()),
            (clauses.iter().flat_map(|c| &c.where_)).all(|w| a_function(w) && expressible(w))
            (Err(m), Some(said)) => assert!(m.to_string().contains(said), "{m}"),
            (GroupKey::begin(names.toks(), &name_of, b"", unlimited).finish(g.scoped())).0
            (GroupKey::likeness(names.toks(), &name_of, g.scoped(), unlimited).expect("a likeness"))
            (made, _) => panic!("named {named}: {:?}", made.err()),
            (n != *most).then(|| {
            (Ok(_), None) => {}
            )
            )
            )
            )
            )
            )
            ),
            ),
            ),
            ),
            );
            );
            );
            );
            );
            );
            );
            ..group(0)
            ..group(0)
            ..group(0)
            ..group(0)
            ..group(0)
            .0
            .0
            .borrow_mut()
            .collect()
            .collect()
            .collect()
            .collect();
            .collect();
            .collect::<Result<Vec<_>, _>>();
            .count()
            .entry(tk.binder_id(t))
            .expect("a likeness")
            .expect("a name like any other");
            .expect("a name")
            .expect("declared")
            .expect("declared")
            .expect("declared")
            .expect("the text has it");
            .expect("the text has it");
            .filter(|(i, _)| {
            .filter(|(i, _)| {
            .filter(|l| !l.trim_start().starts_with("//") && l.contains(spelling))
            .find(|(m, _)| *m == n)
            .find(|(m, _)| *m == n)
            .find(|(m, _)| *m == n)
            .find(|d| d.name == n)
            .find(|d| d.name == want)
            .finding(),
            .first()
            .iter()
            .map(|(_, id)| *id)
            .map(|(_, id)| *id)
            .map(|(_, id)| *id)
            .map(|(field, name)| build::Opened {
            .map(|(l, p)| (self.name(*l), self.tuple_pat(g, p, at)))
            .map(|b| match (b.name, b.repeats) {
            .map(|f| Face {
            .map(|m| rebuild(b, blocks, names, m, twin))
            .map(|t| Tube {
            .map_or(Span::default(), |x| g.ast.span(x.ty));
            .match_indices(w)
            .match_indices(w)
            .message
            .name(&nm(name), Span::new(at, at + 1))
            .name(&nm(sign), at(sign))
            .nth(n)
            .nth(n)
            .or_insert_with(|| {
            .unwrap_or_else(|| panic!("{n} is reported"))
            .unwrap_or_else(|| panic!("{want} is reported"));
            // (a host has no former for an `open` line of a `where` block)
            // (a leaf is at depth 1: `limit + extra` levels in all)
            0 => ClauseLhs::Alias,
            0 => Cof::And(Box::new(c), leaf()),
            0 => Cof::Joined(formula, t, Box::new(Cof::Var(t))),
            0 => LamBind::AnnotatedRecord(vec![(labels[0], TuplePattern::name(bound))].into(), ty),
            0 => LamBind::Tuple(parts),
            0 => Level::Max(Box::new(Level::Num(7)), Box::new(l)),
            0 => Level::Plus(inner, t, t),
            0 => Pat::Tuple(vec![p, Pat::Var(tok(2))]),
            0 => TuplePat::Tuple(vec![t, TuplePat::Anon(tok(1))]),
            0 => {
            0,
            1 => Cof::Joined(Box::new(Cof::Var(t)), t, formula),
            1 => Cof::Or(leaf(), Box::new(c)),
            1 => LamBind::AnnotatedRecord(vec![(labels[1], TuplePattern::name(bound))].into(), ty),
            1 => LamBind::AnnotatedTuple(parts, g.interval(at)),
            1 => Level::Max(Box::new(l), Box::new(Level::Num(8))),
            1 => Level::Max(inner, t, Box::new(Level::Var(t))),
            1 => Pat::Tuple(vec![Pat::Anon(tok(3)), p]),
            1 => vec![clause(k, vec![g, leaf(k)]), clause(k + 1, Vec::new())],
            2 => Cof::And(leaf(), Box::new(c)),
            2 => Cof::Forall {
            2 => Level::Max(Box::new(Level::Var(t)), t, inner),
            2 => {
            3 => LamBind::AnnotatedTuple([bound, other].map(TuplePattern::name).into(), ty),
            ],
            ],
            ],
            ],
            ],
            ];
            ];
            _ => ClauseLhs::Patterns {
            _ => Cof::Forall(tok(1), Box::new(c)),
            _ => Cof::Paren {
            _ => foreign,
            _ => LamBind::AnnotatedRecord(vec![].into(), ty),
            _ => LamBind::AnnotatedTuple(parts, g.cofibrations(at)),
            _ => Level::Paren {
            _ => Level::Plus(Box::new(l), 9),
            _ => Pat::Con {
            _ => TuplePat::Tuple(vec![TuplePat::Name(tok(2)), t]),
            _ => vec![
            ahead: None,
            ArgPat::Explicit(Pat::Hyp(tok(0), tok(1))),
            ArgPat::explicit(Pat::var(a2)),
            ArgPat::explicit(Pat::var(x)),
            ArgPat::Named(
            arrow,
            assert!(
            assert!(
            assert!(
            assert!(
            assert!(
            assert!(
            assert!(m.to_string().contains(why), "{why}: {m}");
            assert!(out.refused.is_none(), "{:?}", out.refused);
            assert!(text.matches('(').count() > DEEP);
            assert_eq!(
            assert_eq!(*a == b.clone(), i == j, "{a:?} and {b:?}");
            assert_eq!(d.status, Status::Rejected);
            assert_eq!(found, fault, "{what}");
            assert_ne!(key(&all[i]), key(&all[j]), "{i} {j}");
            assert_ne!(likeness(&all[i]), likeness(&all[j]), "{i} {j}");
            assoc: crate::cst::Assoc::Left,
            ast,
            ast::ArgLabel {
            ast::ArgPat::Explicit(p) => ArgPat::explicit(self.pat(g, p, at)),
            ast::ArgPat::Named(f, p) => {
            ast::Cof::And(a, b) => {
            ast::Cof::Eq(r, s) => build::Cof::eq(self.dim(*r), self.dim(*s)),
            ast::Cof::Forall(i, body) => {
            ast::Cof::Or(a, b) => {
            ast::Cof::Var(ast::BinderId::at(Span::new(1, 5))),
            ast::Cof::Var(id) => build::Cof::var(self.used(*id)),
            ast::Dim::One => build::Dim::ONE,
            ast::Dim::Var(id) => build::Dim::var(self.used(id)),
            ast::Dim::Zero => build::Dim::ZERO,
            ast::Head::Con(cs) => g.constructor_ref(cs.clone(), at),
            ast::Head::Derived(it) => {
            ast::Head::FromOutside(x) => g.global_from_outside(*x, at),
            ast::Head::Global(x, passes) => g.global_at(*x, passes.clone(), at),
            ast::Head::Hole { name, contents } => {
            ast::Head::Local(id) => self.var_at(*id, g, at),
            ast::Head::Opened { .. } => panic!("a finished group holds no opened marker"),
            ast::Head::Placeholder => g.placeholder(at),
            ast::Head::ProjOf { .. } => {
            ast::Head::Sibling(t) => g.sibling(self.name(*t), at),
            ast::Head::Where(t) => g.where_ref(self.name(*t), at),
            ast::Level::Blank => build::Level::blank(),
            ast::Level::Max(a, b) => {
            ast::Level::Num(n) => build::Level::num(*n),
            ast::Level::Param(2),
            ast::Level::Param(k) => build::Level::param(*k),
            ast::Level::Plus(l, n) => {
            ast::Pat::Anon(t) => Pat::anon(self.blank(*t)),
            ast::Pat::Con { con, span, pats } => {
            ast::Pat::Hyp(TokIx(0), TokIx(2)),
            ast::Pat::Hyp(x, h) => Pat::hyp(self.var(*x), self.var(*h)),
            ast::Pat::Record(span, labels, ps) => {
            ast::Pat::Tuple(ps) => {
            ast::Pat::Var(t) => Pat::var(self.free(*t)),
            ast::PatHead::Con(cs) => PatHead::Con(cs.clone()),
            ast::PatHead::Def(g) | ast::PatHead::As(g, _) => PatHead::Def(*g),
            ast::PatHead::Rest => PatHead::Rest,
            ast::PatHead::Sibling(t) => PatHead::Sibling(self.name(*t)),
            ast::TuplePat::Anon(t) => TuplePattern::anon(self.blank(*t)),
            ast::TuplePat::Name(t) => TuplePattern::name(self.var(*t)),
            ast::TuplePat::Name(TokIx(1)),
            ast::TuplePat::Record(labels, ps) => {
            ast::TuplePat::Tuple(ps) => {
            at,
            at,
            b.module_group(&own)
            b.module_line(&own)
            binders.iter_mut().for_each(|b| fix(&mut b.ty));
            body = g.pi(vec![bind], body, nth("Type 0 → Type 0", 0));
            body,
            body,
            body: Box::new(Cof::Paren {
            Box::new(Cof::Eq(Dim::End(t(0)), t(1), Dim::Var(t(2)))),
            Box::new(Cof::Eq(Dim::One, Dim::Var(x))),
            Box::new(Cof::Eq(Dim::Zero, Dim::One)),
            Box::new(Cof::Var(t(4))),
            Box::new(Cof::Var(x)),
            c = match k % 3 {
            CheckOptions::on(antt_terms::StackBudget::UNLIMITED),
            CheckOptions::on(antt_terms::StackBudget::UNLIMITED),
            clauses: vec![inner],
            close: t(6),
            closed.fixities,
            closed.fixities.is_empty() && !closed.private,
            closed.private
            cod,
            continue;
            crate::report::is_a_warning(said) && said.contains("`zero` matches every `N` here"),
            crate::session::Status::Admitted,
            deep = far.in_s(deep, at);
            defines,
            dim: y,
            dot: t(8),
            driven && groups >= 10,
            Entry::open("M", &[], &mut NoModules, opts).expect("opens")
            Err(m) => assert!(
            f();
            f,
            false => Bind::Domain {
            false => f,
            false => g.lam(vec![LamBind::Record(fields.into())], body, at),
            false => self.var(n),
            false => {
            field: tok(3),
            fields = vec![(labels[0], g.tuple_record(fields.into(), at))];
            fixities: vec![(tok(0), ast::Fixity { assoc, level })],
            fixities: vec![(TokIx(k as u32), ast::Fixity { assoc, level })],
            for (k, (f, ty)) in r.fields.iter().enumerate() {
            for _ in 0..2 {
            for _ in 0..2 {
            for _ in 0..build::WHERE_DEPTH_LIMIT + 1 {
            for _ in 0..build::WHERE_DEPTH_LIMIT + 1 {
            for _ in 1..limit + extra {
            for _ in counted.next_back().map_or(0, |(k, _)| k.0 + 1)..id.0 {
            for c in &d.cons {
            for c in clauses {
            for e in std::fs::read_dir(&d).unwrap_or_else(|e| panic!("{}: {e}", d.display())) {
            for e in std::fs::read_dir(&d).unwrap_or_else(|e| panic!("{}: {e}", d.display())) {
            for k in 0..DEEP {
            for n in opened {
            format!("{c:?}"),
            format!("{l:?}"),
            format!("{p:?}"),
            format!("{t:?}"),
            from,
            g.clause(Lhs::Alias, body, helpers, at);
            g.clause(Lhs::Alias, body, inner, at);
            g.clause(Lhs::Alias, t, Vec::new(), at);
            g.clause(Lhs::Alias, t, Vec::new(), at);
            g.clause(Lhs::Patterns { pats, head_parts }, body, Vec::new(), at);
            g.coe(
            g.com(
            g.elim(
            g.ext(vec![x], t, Vec::new(), at)
            g.field_decl(n.y, second, None);
            g.field_decl(x, first, None);
            g.hcom(
            g.lam(binds, t, at)
            g.lam(vec![LamBind::Anon(blank)], body, at)
            g.lam(vec![LamBind::Implicit { field, name: x }], t, at)
            g.lam(vec![LamBind::Name(x)], t, at)
            g.lam(vec![LamBind::Tuple(parts)], t, at)
            g.lam(vec![LamBind::Typed { name: x, ty }], t, at)
            g.let_(
            g.let_(
            g.local(a, nth("x", 1))
            g.local(x, nth("x", 1))
            g.op_app(OpHead::Local(x), vec![at], vec![Some(operand)], at)
            g.pi(vec![bind, Bind::Again { name: x }], t, at)
            g.pi(vec![bind], t, at)
            g.times(binds, at)
            gr.axiom(names.of_token(*name), ty)
            gr.bundle(names.of_token(*name), moved(g.ast.span(*ty)))
            gr.data(names.of_token(d.name), params, ty)
            gr.function(names.of_token(*name), ty)
            gr.record(names.of_token(r.name), params, ty)
            gr.ruleset(names.of_token(*name), list)
            h,
            head_parts: vec![nth("f", 1)],
            head_parts: vec![nth("pr", 1)],
            head_parts: vec![nth("pr", 2)],
            head_parts: vec![self.at],
            head_parts: vec![word("match", 0)],
            head_parts: vec![word("pr_1", 1)],
            head_parts: vec![word("pr_1", 2)],
            if lent {
            if of.contains(&(*k as usize)) {
            inner.push(w.where_function(z, ty).expect("no misuse"));
            inner.push(w.where_function(z, ty)?);
            inner: Box::new(Level::Num(t(5))),
            k,
            kind,
            kind: ast::BinderKind::Explicit,
            kind: ast::BinderKind::Explicit,
            kind: ast::BinderKind::Explicit,
            kind: ast::BinderKind::Explicit,
            kind: ast::BinderKind::Explicit,
            kind: ast::BinderKind::Explicit,
            kind: ast::BinderKind::Explicit,
            kind: ast::BinderKind::Explicit,
            kind: ast::BinderKind::Explicit,
            kind: crate::ast::BinderKind::Explicit,
            kind: crate::ast::BinderKind::Implicit,
            kw: t(6),
            l = match k % 3 {
            let (at, _) = src.match_indices(pat).nth(n).expect("the text has it");
            let (body, ty) = (g.local(bound, at), g.interval(at));
            let (from, to, body) = (g.interval(at), g.interval(at), g.interval(at));
            let (from, to, cap) = (g.interval(at), g.interval(at), g.interval(at));
            let (from, to, cap) = (g.interval(at), g.interval(at), g.interval(at));
            let (kind, marker) = (ast::BinderKind::Explicit, at);
            let (mut entry, mut out): (_, Option<Submitted<'static>>) = (open(), None);
            let (pat, value) = (LetBind::Name(x), g.interval(at));
            let (pats, head_parts) = (vec![ArgPat::explicit(whole)], vec![at]);
            let _ = near.interval(at);
            let a_function = |w: &Scoped| !matches!(w.kind, ScopedKind::Open { .. });
            let beside = g.tuple_record(Vec::new().into(), at);
            let bind = Bind::Domain {
            let bind = explicit(g, w, at);
            let bind = explicit(g, x, at);
            let binds = vec![
            let binds = vec![
            let body = g.interval(at);
            let body = g.where_ref(go, at);
            let body = used(g, blank.var(), here);
            let body = w.interval(at);
            let body = w.interval(at);
            let body = w.interval(at);
            let built = for_entry(&entry);
            let cof = build::Cof::eq(build::Dim::ZERO, build::Dim::ZERO);
            let con = PatHead::Con(vec![ast::GlobalId(0)]);
            let dom = g.universe(build::Level::num(0), nth("Type 0", 0));
            let field = x.name().expect("a written name");
            let first = g.interval(at);
            let found = n.of_function(|_, g| {
            let i = src.find(w).expect("the text has it");
            let list = re.tm(&mut gr, *list);
            let m = g.function(f, ty).expect_err("no clause is left");
            let m = g.function(z, ty).expect_err("a foreign nest past the cap");
            let m = g.take_misuse().expect("refused");
            let mut b = Builder::alone(antt_terms::StackBudget::UNLIMITED);
            let mut b = Builder::alone(antt_terms::StackBudget::UNLIMITED);
            let mut counted = blocks.sorted().filter(|it| *it.0 != ModuleId::OF_THE_LINE);
            let mut g = b.group(&[], &[]);
            let mut g = b.group(&[], &[]);
            let mut g = b.group(&[], &[]);
            let mut g = b.group(&[], &[]);
            let mut g = b.group(&[], &[]);
            let mut inner: Vec<build::WhereFunction<'static>> = Vec::new();
            let mut nest = Vec::new();
            let mut p = Pat::var(x);
            let mut t = g.interval(at);
            let mut w = b.group(&[], &[]);
            let mut w = b.group(&[], &[]);
            let mut w = b.group(levels, &[]);
            let n = count(text, spelling);
            let openee = re.tm(&mut gr, *openee);
            let operand = g.interval(at);
            let opts = CheckOptions::on(budget);
            let params = re.binders(&mut gr, &d.params);
            let params = re.binders(&mut gr, &r.params);
            let parts = vec![TuplePattern::name(x), TuplePattern::name(w)];
            let pat = LetBind::Tuple(vec![TuplePattern::name(x), TuplePattern::name(w)]);
            let pats = vec![ArgPat::explicit(Pat::var(x))];
            let refused = out.expect("it ran").refused.expect("refused");
            let second = lam_over(&mut g, x, at);
            let t = lam_over(&mut g, x, at);
            let tubes = vec![Tube {
            let ty = g.interval(at);
            let ty = g.interval(at);
            let ty = g.interval(at);
            let ty = g.interval(at);
            let ty = g.interval(at);
            let ty = g.interval(at);
            let ty = g.interval(at);
            let ty = re.tm(&mut gr, *ty);
            let ty = re.tm(&mut gr, *ty);
            let ty = re.tm(&mut gr, d.ty);
            let ty = re.tm(&mut gr, r.ty);
            let ty = w.interval(at);
            let ty = w.interval(at);
            let ty = w.interval(at);
            let value = g.interval(at);
            let whole = g.pat_record(vec![(label, Pat::var(bound))].into(), at);
            level: 6,
            levels: vec![tok(0)],
            levels: vec![TokIx(k as u32)],
            Lhs::Patterns {
            line,
            m.kind,
            marker: at,
            marker: at,
            marker: nth("→", 0),
            marker: nth("→", 1),
            marker: nth("→", 2),
            marker: word("in", 1),
            marker: word("x", 0),
            marker: word("→", 1),
            marker: word("→", 2),
            match defines {
            match g.function(x, ty) {
            match pool.how {
            matches!(refused(g, ty).kind, MisuseKind::WrongShape(_)),
            MisuseKind::OtherGroup,
            MisuseKind::TooDeep {
            modules: vec![(crate::scope::ModuleId(k as u32), Vec::new(), k as u32)],
            modules: vec![(ModuleId(0), Vec::new(), 0)],
            n.of_function(|_, g| {
            n.of_function(|_, g| {
            n.of_function(|_, g| {
            n.of_function(|_, g| {
            n.of_function(|_, g| {
            n.of_function(|_, g| {
            n.of_function(|_, g| {
            n.of_function(|_, g| {
            n.of_function(|_, g| {
            n.of_function(|b, g| {
            n.of_function(|b, g| {
            n.of_function(|b, g| {
            name: field,
            name: i,
            name: t(7),
            name: tok(4),
            name: TokIx(0),
            names.name(&nm("f"), nth("f", 0)).expect("a name");
            names: opened,
            near.function(x, ty).expect_err("refused").kind,
            nest
            None => g.open_record(record, value, list),
            Ok(_) => assert!(accepted, "{theirs:?}"),
            open: t(4),
            opened: vec![crate::scope::OpenedHere {
            openee,
            other @ (Tm::PatVar(_)
            out.reports[0].errors[0]
            out.reports[0].errors[0].message.finding()
            p
            panic!("another finding: {found:?}")
            panic!("closed as a data declaration")
            panic!("closed as a record declaration")
            panic!("no matter: {:?}", out.reports[0].errors[0])
            panic!("{made:?}: {:?}", pr.notes)
            pats: vec![
            pats: vec![
            pats: vec![
            pats: vec![
            pats: vec![ArgPat::explicit(pat)],
            pats: Vec::new(),
            pats: xs.iter().map(|x| ArgPat::explicit(Pat::var(*x))).collect(),
            pool.moved += 1;
            pool.one = pool.free.pop().expect("tickets enough");
            pr.errors
            pr.status,
            private: k.is_multiple_of(2),
            private: true,
            record,
            record.fields.is_empty()
            return 0;
            return g.axiom(z, ty);
            return g.function(t, ty).expect("closes");
            return r;
            return self.var(t);
            return Var::for_test(NameRef::of_name_tok(t), self.names.toks().binder_id(t));
            scope += &read(file);
            scope,
            scope.spawn(|| {
            ScopedKind::Data(d) => {
            ScopedKind::Function { ty, clauses, .. } => {
            ScopedKind::Mutual(ms) => {
            ScopedKind::Open { openee, .. } => fix(openee),
            ScopedKind::Record(r) => {
            ScopedKind::Ruleset { list, .. } => fix(list),
            scoping_fault(&n.table, &g.record(n.f, Vec::new(), ty).expect("a record"))
            scoping_fault(&n.table, &g.record(n.f, Vec::new(), ty).expect("a record"))
            sealing: crate::scope::Sealing {
            sealing: crate::scope::Sealing {
            Some(name) => g.open_value(record, value, list, name),
            Span::new(at, at + pat.len())
            Span::new(i, i + w.len())
            Span::new(nth("(A", 0).start as usize, nth("A", 2).end as usize),
            Span::new(nth("A", 1).start as usize, nth("A", 2).end as usize),
            Span::new(nth("id", 1).start as usize, src.len() - 1),
            super::entry::replayed_through_the_builder(&file, &text, stack, None)
            t = g.tuple_tuple(vec![t, beside], at);
            t(3),
            table
            table,
            taken(&mut g, why);
            TICKETS.with_borrow_mut(|pool| pool.iter_mut().for_each(|pool| pool.in_a_block = now));
            Tm::App(f, arg) => {
            Tm::Back(e) => {
            Tm::Brought { .. } => unreachable!("the session's own, made after a group is built"),
            Tm::Coe {
            Tm::Cof(c) => {
            Tm::Com {
            Tm::Dim(d) => g.dim(self.dim(*d), at),
            Tm::Elim {
            Tm::Ext(dims, ty, fs) => {
            Tm::F => g.cofibrations(at),
            Tm::Hcom { r, s, cap, tubes } => {
            Tm::Head(h) => self.head(g, h, at),
            Tm::I => g.interval(at),
            Tm::InS(e) => {
            Tm::Lam(bs, body) => {
            Tm::Let { pat, ty, val, body } => {
            Tm::Numeral(digits) => g.numeral(digits, at),
            Tm::OpApp { op, parts, args } => {
            Tm::OutS(e) => {
            Tm::Pi(bs, cod) => {
            Tm::Prf(c) => {
            Tm::Proj(e, f) => {
            Tm::ProjN(e, k, _) => {
            Tm::RecordLit(fs) => {
            Tm::RecordUpdate(of, fs) => {
            Tm::RecTy(bs, labels) => {
            Tm::Refused(refusal) => g.refused((**refusal).clone()),
            Tm::Sub(ty, fs) => {
            Tm::Sys(fs) => {
            Tm::Tactic {
            Tm::Text(written) => {
            Tm::Times(bs) => {
            Tm::Tuple(es) => {
            Tm::Type(l) => {
            Tm::Unfold(unfolding, body) => {
            Tm::V(a) => {
            Tm::Vin(a) => {
            Tm::Vproj(a) => {
            to,
            tok(1),
            true => Bind::Named {
            true => build::mutual(&[], vec![f], false).expect("no misuse"),
            true => self.free(n),
            true => {
            true => {
            ty: a,
            ty: d,
            ty: d1,
            ty: d1,
            ty: d2,
            ty: d2,
            ty: dom,
            ty: dom,
            ty: dom,
            ty: first,
            ty: second,
            ty: TmRef(0),
            under: [].into(),
            vec![Bind::Domain {
            vec![Bind::Named {
            vec![Bind::Named {
            Vec::new(),
            w,
            w.clause(Lhs::Alias, body, inner, at);
            w.clause(Lhs::Alias, body, std::mem::take(&mut inner), at);
            w.clause(Lhs::Alias, body, std::mem::take(&mut inner), at);
            w.where_function(go, ty).expect("closes")
            with_little_left(budget, up, &mut || out = Some(entry.submit(names, &built)));
            word("in_0_t", 4).start as usize,
            word("in_0_t", 5).start as usize,
            word("in_0_t", 6).end as usize,
            word("in_0_t", 6).end as usize,
            x(0),
            x,
            y,
            | Tm::PatAnon(_)
            | Tm::PatHyp(..)
            | Tm::PatNest(_)) => panic!("a pattern transient is reachable: {other:?}"),
            | Tm::PatTuple(_)
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            } => {
            } => {
            } => {
            } => {
            })
            })
            })
            })
            })
            })
            })
            })
            }),
            }),
            }),
            }),
            }),
            }),
            }),
            }),
            }),
            }),
            }),
            }),
            }),
            });
            });
            },
            },
            },
            },
            },
            },
            },
            },
            },
            },
            },
            },
            };
            };
            };
            }],
            }],
            }],
            }],
            }];
        "AMutualBlockUnfoldsAsAWhole",
        "Clause {{ span: {at:?}, lhs: Alias, body: TmRef(3), where_: [{inner_text}, {inner_text}] }}"
        "data N : Type 0 where\n  zero : N\n  suc : N → N\nabbrev pr : N → N → N\npr _ zero = zero\npr _ (suc {v}) = {v}\n"
        "fixtures/surface/accept",
        "fixtures/surface/reject",
        "fixtures/surface/report",
        "lib/src",
        "M",
        "M",
        "M",
        "MutualBlocksInAModuleBlockAndWithHelpers",
        "only {groups} groups rebuilt over {n} files ({skipped} files could not be driven)"
        "only {groups} groups rebuilt over {n} files"
        "Open { record: Some(GlobalId(1)), openee: TmRef(2), names: [OpenedName { under: [], field: TokIx(3), name: TokIx(4), ahead: None }], defines: None }"
        "port/collections/src",
        "port/cubical/src",
        "port/seplogic/src",
        "record `Bad` was not admitted, so what opens one of its values cannot be checked"
        "the scope checker and fixity.rs are being moved onto the surface builder, and the lines that build a scoped tree directly are counted: {off:#?}"
        "this `open` takes a value of the record `R`, but this has type `Type 1`"
        "Tuple([Name(TokIx(0)), Tuple([]), Anon(TokIx(1))])"
        "{:?}",
        "{:?}",
        "{:?}",
        "{m}"
        "{m}"
        "{m}"
        "{skipped} of {n} files could not be driven"
        &[],
        &[],
        &[],
        &mut NoModules,
        &mut NoModules,
        &mut NoModules,
        &self,
        &self,
        &self,
        &self,
        &self,
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        ("(w x : 𝕀) →", |g, x, w, t, at| {
        ("(x : 𝕀) ×", |g, x, _, t, at| {
        ("(x : 𝕀) →", |g, x, _, t, at| {
        ("a case of an elim", |g, x, _, t, at| {
        ("a cofibration", |g, x, at| g.cof(build::Cof::var(x), at)),
        ("a dimension", |g, x, at| g.dim(build::Dim::var(x), at)),
        ("a field, and a λ in a later field's type", {
        ("a term", |g, x, at| g.local(x, at)),
        ("a tube", |g, x, _, t, at| {
        ("an extension type's dimension", |g, x, _, t, at| {
        ("an operator's head", |g, x, at| {
        ("fixity.rs", fixity, "ast.push(", 5),
        ("fixity.rs", fixity, "ast.replace(", 1),
        ("fixity.rs", fixity, "Binder {", 1),
        ("let (x , w)", |g, x, w, t, at| {
        ("let x", |g, x, _, t, at| {
        ("scope.rs and scope/", scope, ".node(", 8),
        ("scope.rs and scope/", scope, "ast.graft(", 0),
        ("scope.rs and scope/", scope, "ast.push(", 0),
        ("scope.rs and scope/", scope, "ast.replace(", 0),
        ("scope.rs and scope/", scope, "Ast::default()", 0),
        ("scope.rs and scope/", scope, "Binder {", 6),
        ("scope.rs and scope/", scope, "Case {", 3),
        ("scope.rs and scope/", scope, "Clause {", 9),
        ("scope.rs and scope/", scope, "close_group(", 0),
        ("scope.rs and scope/", scope, "ConDecl {", 1),
        ("scope.rs and scope/", scope, "DataDecl {", 1),
        ("scope.rs and scope/", scope, "Face {", 1),
        ("scope.rs and scope/", scope, "mem::take(&mut self.ast)", 0),
        ("scope.rs and scope/", scope, "placed(", 16),
        ("scope.rs and scope/", scope, "raw_ast()", 6),
        ("scope.rs and scope/", scope, "raw_faces(", 1),
        ("scope.rs and scope/", scope, "raw_level(", 1),
        ("scope.rs and scope/", scope, "raw_node(", 24),
        ("scope.rs and scope/", scope, "raw_push(", 1),
        ("scope.rs and scope/", scope, "raw_take(", 2),
        ("scope.rs and scope/", scope, "raw_take_here(", 2),
        ("scope.rs and scope/", scope, "RecordDecl {", 2),
        ("scope.rs and scope/", scope, "Scoped {", 12),
        ("scope.rs and scope/", scope, "Tube {", 1),
        ("the line of a coe", |g, x, _, t, at| {
        ("the line of a com", |g, x, _, t, at| {
        ("two fields", {
        ("λ (w x : 𝕀)", |g, x, w, t, at| {
        ("λ (x , w)", |g, x, w, t, at| {
        ("λ (x : 𝕀)", |g, x, _, t, at| {
        ("λ x", |g, x, _, t, at| {
        ("λ {x}", |g, x, _, t, at| {
        (&[("f", "a"), ("f", "a")][..], "brings the name `a` twice"),
        (&[("g", "g")][..], "has no field `g`"),
        (false, "[φ]", None),
        (false, "another group's [φ]", Some("another group")),
        (false, "𝔽", Some(NO_PROOF)),
        (false, "𝕀 → 𝕀", Some(NO_PROOF)),
        (false, "𝕀", Some(NO_PROOF)),
        (fin.report.decls.iter())
        (GroupKey::begin(names.toks(), &name_of, b"", unlimited).finish(g.scoped())).0
        (GroupKey::begin(names.toks(), &name_of, b"", unlimited).finish(g.scoped())).0
        (GroupKey::begin(names.toks(), &name_of, b"", unlimited).finish(g.scoped())).0
        (GroupKey::begin(names.toks(), &name_of, b"", unlimited).finish(group.scoped())).0
        (GroupKey::begin(names.toks(), &name_of, b"", unlimited).finish(group.scoped())).0
        (GroupKey::likeness(names.toks(), &name_of, g.scoped(), unlimited).expect("a likeness")).0
        (GroupKey::likeness(names.toks(), &name_of, g.scoped(), unlimited).expect("a likeness")).0
        (out.minted.iter())
        (out.minted.iter())
        (out.minted.iter())
        (text.lines())
        (true, "[φ]", Some(NAMED)),
        (true, "𝕀", Some(NAMED)),
        )
        )
        )
        )
        )
        )),
        )),
        )),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        );
        );
        );
        );
        );
        );
        );
        );
        );
        );
        );
        );
        );
        )]),
        *twin
        *var(0),
        *var(1),
        ..Default::default()
        .clone();
        .collect();
        .collect();
        .collect();
        .data(f, Vec::new(), ty)
        .expect("a data type with no constructor");
        .expect("a header")
        .expect("a name");
        .expect("a name");
        .expect("a name");
        .expect("opens");
        .expect("opens");
        .expect("pr is reported")
        .expect_err("not begun as a header");
        .filter_map(|(file, text, spelling, most)| {
        .find(|d| d.name == "pr")
        .join("../../fixtures/surface/accept/opaque");
        .map(|(id, _, _)| id.0)
        .map(|e| e.message.finding())
        .module_header(Vec::new(), at)
        .name(&nm("count_plus"), word("count_plus", 0))
        .name(&nm("in_0_t"), word("in_0_t", 0))
        .name(&nm("up_in_1"), word("up_in_1", 0))
        // (a binder that the scope checker itself generated, for a nested action `(← t)`, is taken over as it is, token and all)
        // (a block's wrapper lists only the enclosing modules' level names: the members' are their own)
        // (a number the scope checker gave to a block no group of which is rebuilt here, a refused
        // (a use is made from a `Var`; the test makes one whose id is the use's own)
        // (all but one build nothing: they match on `Item::SigmaBinder`)
        // (an entry takes what its own builder made: the one tree is made each entry's in turn)
        // (and as data)
        // (block numbers are compared: the builder numbers blocks by their headers, as the scope
        // (both: on the left of the clause)
        // (Here, and of `Case {` and `Clause {`, one builds nothing: `shared_names` takes it apart. Nor do the five `Scoped {` and five `Clause {` of scope/nested.rs, which compares and shows groups and clauses.)
        // (no former met a misuse, so each gave what it was asked for and no placeholder)
        // (the type and its `impl`)
        // (the unbound twin uses the SIGNATURE's A in the body, which the clause does not bind)
        // (three names first, so that `f`'s number is past the end of an empty table)
        // 65 frames up there is room for `submit` itself, not for 10,000 levels; one frame up, for nothing
        // `f : Type 1`, `f = Type 0 → Type 0 → …`, 10,000 arrows deep
        // `go : 𝕀 ; go = 𝕀`, over the `where`-functions `inner`
        // a clause, for each reason for which one of its `where`-functions is refused
        // a constructor line with no name
        // a field whose name is generated
        // a nest made under an unlimited builder, given to a limited builder's group. (They are one
        // checker does, and a key hashes the number)
        // entry's, as two builders of a recording session can be.)
        // header's for one: begin and drop a header for each, so that this block takes its own)
        // nor does a nest that was refused count toward the cap
        // the builder under test, one of the same entry that bounds no nesting, and one of another entry
        // the clause: its body first, then the patterns that bind what it uses
        // the misuse is taken off, and is the one whose words hold `why`
        // the signature, from the inside out
        // what refuses nothing itself, called after a refused call: a fixity, and that the group is private
        [(x.tok(), x.tok()), (y.tok(), z.tok())]
        ] {
        ] {
        ],
        ];
        _ => at,
        _ => true,
        a2,
        a2,
        ahead: None,
        alias(vec![]),
        alias(vec![group(0), group(0)]),
        alias(vec![group(0)]),
        alias(vec![group(1)]),
        assert!(
        assert!(
        assert!(
        assert!(
        assert!(
        assert!(
        assert!(blocks != wheres(DEEP / 10, TmRef(1)));
        assert!(blocks == wheres(DEEP / 10, TmRef(0)));
        assert!(build::Identity::new() != share);
        assert!(data.cons.is_empty(), "{data:?}");
        assert!(format!("{:?}", c.clone()) == format!("{c:?}"));
        assert!(format!("{:?}", l.clone()) == format!("{l:?}"));
        assert!(made == trees(DEEP));
        assert!(made.0 != other.0 && made.1 != other.1 && made.2 != other.2 && made.3 != other.3);
        assert!(matches!(none, MisuseKind::WrongShape(_)));
        assert!(near_the_top.refused.is_none(), "{:?}", near_the_top.refused);
        assert!(out.refused.is_none(), "{:?}", out.refused);
        assert!(told.contains(refusal), "{told}");
        assert_eq!(
        assert_eq!(
        assert_eq!(
        assert_eq!(*at, Span::new(within, within + "zero".len()), "{made:?}");
        assert_eq!(d.status, Status::Admitted, "{want}: {:?}", d.errors);
        assert_eq!(format!("{blocks:?}").matches("Mutual(").count(), DEEP / 10);
        assert_eq!(found, None, "{what}");
        assert_eq!(found, Some(NoKey::UsesABlank(here)), "{what}");
        assert_eq!(found, UNDER_ITSELF, "{what}");
        assert_eq!(made.clone(), made, "{deep}");
        assert_eq!(made.clone(), made, "{deep}");
        assert_eq!(name.text(), Some(sign));
        assert_eq!(out.reports[0].status, Status::Rejected);
        assert_eq!(scoping_fault(&n.table, &built), None);
        assert_eq!(scoping_fault(&n.table, &built), UNDER_ITSELF);
        assert_ne!(built[one], built[other]);
        assert_ne!(key(&all[i]), key(&all[j]), "{i} {j}");
        assert_ne!(key(&one), key(&other), "{nested} {in_a_let}");
        assert_ne!(keys[one], keys[other]);
        assert_ne!(likeness(&all[i]), likeness(&all[j]), "{i} {j}");
        assert_ne!(likeness(&one), likeness(&other), "{nested} {in_a_let}");
        ast.push(Span::new(k, k + 1), projected);
        ast: Ast::default(),
        ast::Pat::Con { con, span, pats },
        ast::Pat::Tuple(empty),
        ast::Pat::Tuple(Vec::new()),
        ast::TuplePat::Tuple(vec![ast::TuplePat::Tuple(Vec::new())]),
        at,
        at: Span,
        at: Span,
        axiom: true,
        b.module_group(&[]).misuse().cloned()
        b: &mut Builder<'static>,
        below + 1
        Bind::Domain {
        Bind::Named {
        blocks.insert(*id, h.module_header(params, moved(at))?);
        body,
        body,
        body,
        body1,
        body1,
        body2,
        body2,
        body: TmRef(3),
        body: TmRef(k as u32),
        bounds(&mut h, lev - *nlev as usize..lev);
        Box::new(Cof::Forall {
        Box::new(Cof::Forall(
        Box::new(Cof::Joined(
        Box::new(Cof::Or(
        Box::new(Level::Num(7)),
        Box::new(Level::Paren {
        Box::new(Level::Plus(Box::new(Level::Param(1)), 9)),
        Box::new(Level::Plus(Box::new(Level::Var(t(0))), t(1), t(2))),
        bs.iter()
        bs: &[ast::Binder],
        build::Blank::for_test(self.var(t))
        build::Cof::eq(build::Dim::var(i), build::Dim::ONE),
        build::Cof::eq(build::Dim::var(i), build::Dim::ZERO),
        c = match k % 4 {
        c = match k % 4 {
        c0(vec![]),
        c0(vec![ArgPat::Explicit(x(0)), ArgPat::Explicit(x(0))]),
        c0(vec![ArgPat::Explicit(x(0))]),
        c0(vec![ArgPat::Explicit(x(1))]),
        c0(vec![ArgPat::Named(
        c0(vec![ArgPat::Named(braces(tok(0)), x(0))]),
        c0(vec![ArgPat::Named(braces(tok(0)), x(1))]),
        c0(vec![ArgPat::Named(braces(tok(1)), x(0))]),
        CheckOptions::on(antt_terms::StackBudget::UNLIMITED),
        CheckOptions::on(antt_terms::StackBudget::UNLIMITED),
        CheckOptions::on(antt_terms::StackBudget::UNLIMITED),
        clause(at, ClauseLhs::Alias, TmRef(1), vec![]),
        clause(at, patterns, TmRef(0), vec![]),
        clause(Span::new(0, 4), ClauseLhs::Alias, TmRef(0), vec![]),
        clause(TmRef(0), vec![scoped(ScopedKind::Mutual(vec![f]))])
        clauses(&mut b, &mut g);
        clauses: impl FnOnce(&mut Builder<'static>, &mut Group<'static>),
        clauses: vec![clause],
        cod,
        cod,
        cod,
        Cof::And(var(0), var(0)),
        Cof::And(var(0), var(1)),
        Cof::And(var(1), var(0)),
        Cof::Eq(Dim::One, Dim::Zero),
        Cof::Eq(Dim::Zero, Dim::One),
        Cof::Eq(Dim::Zero, Dim::Zero),
        Cof::Forall(tok(0), var(0)),
        Cof::Forall(tok(0), var(1)),
        Cof::Forall(tok(1), var(0)),
        Cof::Or(var(0), var(0)),
        Cof::Or(var(0), var(1)),
        Cof::Or(var(1), var(0)),
        con(PatHead::Con(vec![]), at, vec![]),
        con(PatHead::Sibling(tok(0)), Span::new(0, 4), vec![]),
        con(PatHead::Sibling(tok(1)), at, vec![]),
        con: PatHead::Sibling(tok(4)),
        cons: Vec::new(),
        crate::build::RecordPattern { fields, rest }
        crate::session::Status::Admitted,
        crate::session::Status::Admitted,
        decl("in").errors
        decl("in").status,
        defines,
        defines: None,
        drop((t, l, c));
        drop(deep_pattern(&mut g, x));
        drop(g.function(z, ty).expect("no misuse"));
        drop(inner);
        drop(wheres(DEEP / 10, TmRef(0)));
        else {
        entry.submit(&names, &built).reports[0].errors[0]
        explicit(&mut g, n.y, at),
        explicit(&mut g, x, at),
        field: tok(field),
        field: x,
        field_binders: Vec::new(),
        field_fixities: Vec::new(),
        field_opened: Vec::new(),
        field_public: Vec::new(),
        fields: Vec::new(),
        fixities: Vec::new(),
        fixity: None,
        for (_, binders, _) in out.modules.iter_mut() {
        for (extra, refused) in [(0usize, false), (1, true)] {
        for (inner, fault) in [(n.x, UNDER_ITSELF), (n.y, None)] {
        for (j, b) in all.iter().enumerate() {
        for (k, least) in g.ast.level_bounds() {
        for (up, names) in [(64, &names), (0, &foreign)] {
        for (why, helpers) in [
        for _ in 0..10_000 {
        for _ in 0..3 {
        for _ in 0..8 {
        for _ in 0..DEEP / 10 {
        for _ in 0..levels {
        for _ in 0..own {
        for _ in 0..workers {
        for file in (files.map(|it| it.expect("an entry").path())).filter(|it| it.is_file()) {
        for j in 0..i {
        for k in 0..DEEP {
        for lent in [false, true] {
        for text in [
        foreign_ty = big.in_s(foreign_ty, at);
        format!(
        format!(
        format!("And(Or(Eq(Zero, One), Var({x:?})), Forall(TokIx(1), Eq(One, Var({x:?}))))")
        format!("Data({d:?})")
        format!("Function {{ name: TokIx(0), ty: TmRef(1), clauses: [{clause_text}] }}");
        format!("Mutual([{}])", group(&function_text))
        format!("Record({r:?})")
        format!("{:?}", ScopedKind::Data(d.clone())),
        format!("{:?}", ScopedKind::Record(r.clone())),
        format!("{block:?}"),
        format!("{c:?}"),
        format!("{open:?}"),
        format!("{p:?}"),
        format!("{t:?}"),
        fs.iter()
        function(tok(0), TmRef(0), vec![]),
        function(tok(0), TmRef(0), vec![alias(vec![]), alias(vec![])]),
        function(tok(0), TmRef(0), vec![alias(vec![])]),
        function(tok(0), TmRef(0), vec![alias(vec![group(0)])]),
        function(tok(0), TmRef(1), vec![]),
        function(tok(1), TmRef(0), vec![]),
        g = scoped(k, ScopedKind::Function { name, ty, clauses });
        g.clause(
        g.clause(build::Lhs::Alias, body, Vec::new(), at("def"));
        g.clause(lhs, body, Vec::new(), nth("f = Type 0 → Type 0", 0));
        g.clause(Lhs::Alias, body, past_the_cap(), at);
        g.clause(Lhs::Alias, body, vec![helper], at);
        g.clause(Lhs::Alias, body, Vec::new(), at);
        g.clause(Lhs::Alias, body, Vec::new(), at);
        g.clause(Lhs::Alias, coercion, Vec::new(), at);
        g.clause(Lhs::Alias, t, Vec::new(), at);
        g.clause(Lhs::Alias, t, Vec::new(), at);
        g.clause(Lhs::Alias, t, Vec::new(), at);
        g.clause(Lhs::Alias, t, Vec::new(), at);
        g.clause(Lhs::Alias, t, Vec::new(), n.at);
        g.clause(Lhs::Alias, term, Vec::new(), at);
        g.clause(Lhs::Alias, term, Vec::new(), at);
        g.clause(Lhs::Alias, term, Vec::new(), at);
        g.clause(Lhs::Alias, ty, Vec::new(), at);
        g.clause(Lhs::Patterns { pats, head_parts }, body, Vec::new(), at);
        g.constructor_decl(&[], ty);
        g.constructor_decl(&[], ty);
        g.constructor_decl(&[con], ty);
        g.data(z, Vec::new(), ty).expect("no misuse")
        g.field_decl(made_up, ty, None);
        g.fixity(f, fixity);
        g.function(t, ty).expect("closes")
        g.function(t, ty).expect("closes")
        g.function(t, ty).expect("closes")
        g.function(t, ty).expect("closes")
        g.function(x, ty).expect("closes")
        g.function(z, ty)
        g.interval(at),
        g.local(self.used(id), at)
        g.no_unfolding_help();
        g.set_private();
        g.tuple(vec![first, second], at)
        g: &mut Group<'static>,
        g: &mut Group<'static>,
        g: &mut Group<'static>,
        gr.fixity(names.of_token(*n), *f);
        gr.no_unfolding_help();
        gr.set_abstract();
        gr.set_instance();
        gr.set_pattern();
        gr.set_private();
        gr.set_unfoldable();
        gr.unfold(*unfolded, *at);
        group(0),
        group(1),
        GroupKey::likeness(names.toks(), &name_of, g.scoped(), unlimited)
        groups > 1_000,
        groups > 5_000,
        h.clause(Lhs::Alias, t, wheres, self.at);
        h.module_header(
        h.module_header(vec![param], at).expect("a header")
        h.where_function(name, ty).expect("a where-function")
        head_parts: Vec::new(),
        held.iter().map(toks).collect::<Vec<_>>(),
        helper.clause(Lhs::Alias, body, Vec::new(), at);
        if axiom {
        if below == up {
        if blocks.contains_key(id) {
        if budget.exhausted() {
        if by_patterns {
        if let Some(pool) = pool
        if let Some(r) = memo[t.0 as usize] {
        if nested && in_a_let {
        if nested {
        if self.names.generated_ref(t).is_some() {
        if unbound {
        in_a_block(false);
        in_a_block(true);
        kind(build::mutual(&[], vec![axiom], false)),
        kind(build::mutual_with(&[], Vec::new(), false, said)),
        kind(g.data(z, Vec::new(), ty)),
        kind,
        kind: ast::BinderKind::Explicit,
        kind: crate::ast::BinderKind::Implicit,
        kind: crate::session::entry::DeclaredKind::Record,
        kind: Default::default(),
        l = match k % 3 {
        l = match k % 4 {
        labels: &ast::Labels,
        let (_, mut names) = tiny();
        let (assoc, level) = (crate::cst::Assoc::Left, k as u32);
        let (ast, sealing) = (Ast::default(), crate::scope::Sealing::default());
        let (at, _) = src
        let (at, _) = src
        let (at, _) = src.match_indices(pat).nth(n).expect("the text has it");
        let (at, _) = src.match_indices(pat).nth(n).expect("the text has it");
        let (field, cod) = (explicit(&mut g, x, at), g.interval(at));
        let (first, second) = (g.interval(at), g.local(label, at));
        let (groups, driven) = antt_terms::with_large_stack(move |stack| {
        let (inner, formula) = (Box::new(l), Box::new(c));
        let (l, c) = parsers_trees(200_000);
        let (name, list) = (TokIx(k as u32), TmRef(0));
        let (name, ty) = (TokIx(k as u32), TmRef(k as u32));
        let (p, t, l, c) = &made;
        let (param, cod) = (explicit(&mut g, x, at), g.interval(at));
        let (src, pr) = pr_is_built("zero", made);
        let [(at, said)] = &pr.notes[..] else {
        let [from, to, line, body] = [(); 4].map(|()| g.interval(at));
        let [one, other] = labels.map(|label| built(label, nested, in_a_let));
        let [x, y, w, f, h, k] = [0, 2, 4, 6, 8, 10].map(&mut name);
        let [x, y, w] = [x, y, w].map(|n| Var::of(&table, n));
        let _ = far;
        let _ = g.where_function(go, ty).expect("one level");
        let _ = whole;
        let a = Var::named(&mut names, &nm("A"), nth("A", 0)).expect("a name");
        let a2 = Var::named(&mut names, &nm("A"), nth("A", 3)).expect("a name");
        let arrow = g.pi(
        let at = binders
        let at = moved(self.src.span(t));
        let at = Span::new(0, 5);
        let at = Span::new(0, src.len());
        let at = Span::new(at, at + word.len());
        let at = src.find(w).expect("the text has it");
        let at = |w: &str| {
        let below = with_little_left(budget, up, f);
        let bind = match named {
        let binder = match which {
        let binder = match which {
        let blocks = wheres(DEEP / 10, TmRef(0));
        let body = g.interval(at);
        let body = g.interval(at);
        let body = g.interval(at);
        let body = g.interval(at);
        let body = g.interval(at);
        let body = g.interval(at);
        let body = g.local(bound, at);
        let body = g.local(x, at);
        let body = g.local(x, at);
        let body = g.universe(build::Level::num(0), at("Type"));
        let body = g.where_ref(go, at);
        let body = helper.interval(at);
        let body = if unbound {
        let body = near.in_s(deep, at);
        let bottom = (
        let budget = StackBudget::at_thread_entry(STACK);
        let built = g.data(f, Vec::new(), ty).expect("closes");
        let built = g.data(f, Vec::new(), ty).expect("closes");
        let built = g.function(f, ty).expect("no misuse");
        let built = g.function(f, ty).expect("the builder takes it");
        let built = g.function(id, ty).expect("no misuse");
        let built = g.function(n.f, ty).expect("the builder takes it");
        let built = g.function(n.f, ty).expect("the builder takes it");
        let built = g.function(self.f, ty).expect("the builder takes it");
        let built = g.open_record(record, openee, &opened).expect("closes");
        let built = g.record(f, Vec::new(), ty).expect("closes");
        let clauses = match k % 3 {
        let closed = built.scoped();
        let cod = g.interval(at);
        let cod = g.local(a, nth("A", 2));
        let coercion = former(&mut g, parts, at);
        let crate::matter::scope::Finding::SignOfLevelsAsALevelParameter { name } = &**found else {
        let d = &fin.report.decls[0];
        let d = (fin.report.decls.iter())
        let deep_pattern = |g: &mut Group<'static>, x: Var<'static>| {
        let dom = g.local(a, nth("A", 1));
        let entry = build::Identity::new();
        let entry = build::Identity::new();
        let eq = build::Cof::eq(build::Dim::var(n.x), build::Dim::ZERO);
        let f = g.function(u, ty).expect("no misuse");
        let f = match in_a_mutual_block {
        let f = names.name(&nm("f"), nth("f", 0)).expect("a name");
        let f = scoped(ScopedKind::Function {
        let fields = (labels.iter().zip(ps))
        let file = dir.join(format!("{name}.antt"));
        let files = std::fs::read_dir(src.join(folder)).expect("a folder");
        let fin = entry.finish(&names);
        let first = g.lam(vec![LamBind::Anon(blank)], body, at);
        let fixity = ast::Fixity {
        let for_entry = |e: &Entry<'static>| Built::from_scoper(built.scoped().clone(), e.identity());
        let foreign = b.group(&[], &[]).prf(holds(), at);
        let foreign = NameTable::unbranded("");
        let found = fault(&names, &under_it);
        let head_parts = vec![at];
        let helper = helper.where_function(x, ty).expect("a where-function");
        let helper = |b: &mut Builder<'static>,
        let holds = || build::Cof::eq(build::Dim::ZERO, build::Dim::ZERO);
        let id = names.name(&nm("id"), nth("id", 0)).expect("a name");
        let in_a_block = |now: bool| {
        let inner = g.cof_forall(n.x, eq, n.at);
        let ity = h.interval(at);
        let key = |g: &Built<'static>| {
        let level = names
        let levels = names_of(names, &g.levels);
        let lhs = Lhs::Patterns {
        let likeness = |g: &Built<'static>| {
        let limit = (stack.bytes() - antt_terms::StackBudget::MARGIN) / build::DEPTH_BYTES;
        let m = nest(&mut b, build::WHERE_DEPTH_LIMIT + 1).expect_err("past the cap");
        let made = groups(deep);
        let made = trees(DEEP);
        let made = trees(deep);
        let members = ms
        let mut ast = Ast::default();
        let mut b = Builder::alone(antt_terms::StackBudget::UNLIMITED);
        let mut b = Builder::alone(antt_terms::StackBudget::UNLIMITED);
        let mut b = Builder::alone(antt_terms::StackBudget::UNLIMITED);
        let mut b = Builder::alone(budget);
        let mut b = Builder::alone(stack);
        let mut b = Builder::nth(antt_terms::StackBudget::UNLIMITED, nth, entry.clone());
        let mut b = Builder::nth(stack, 0, entry.clone());
        let mut b = Builder::nth(stack, 0, entry.clone());
        let mut b = entry.builder();
        let mut b2 = Builder::alone(antt_terms::StackBudget::UNLIMITED);
        let mut b3 = Builder::alone(antt_terms::StackBudget::UNLIMITED);
        let mut body = g.universe(build::Level::num(0), nth("Type 0", 1));
        let mut c = build::Cof::eq(build::Dim::ZERO, build::Dim::ONE);
        let mut deep = Builder::nth(antt_terms::StackBudget::UNLIMITED, 1, entry);
        let mut deep = far.interval(at);
        let mut dirs = vec![root.join(dir)];
        let mut dirs = vec![root.join(dir)];
        let mut entry = Entry::open(
        let mut entry = Entry::open(
        let mut entry = open();
        let mut far = b2.group(&[], &[]);
        let mut fields = vec![(label, TuplePattern::name(bound))];
        let mut fix = |r: &mut TmRef| *r = go(&g.ast, *r, &mut new, &mut memo);
        let mut g = b.group(&[], &[]);
        let mut g = b.group(&[], &[]);
        let mut g = b.group(&[], &[]);
        let mut g = b.group(&[], &[]);
        let mut g = b.group(&[], &[]);
        let mut g = b.group(&[], &[]);
        let mut g = b.group(&[], &[]);
        let mut g = b.group(&[], &[]);
        let mut g = b.group(&[], &[]);
        let mut g = b.group(&[], &[]);
        let mut g = b.group(&[], &[]);
        let mut g = b.group(&[], &[]);
        let mut g = b.group(&[], &[]);
        let mut g = b.group(&[], &[]);
        let mut g = b.group(&[], &[]);
        let mut g = b.group(&[], &[]);
        let mut g = b.group(&[], &[]);
        let mut g = b.group(&[], &[]);
        let mut g = b.group(&[], &[]);
        let mut g = b.group(&[], &[]);
        let mut g = b.group(&[], &blocks);
        let mut g = b.group(&[level], &[]);
        let mut g = b.group(&[level], &[]);
        let mut g = entry.builder().group(&[], &[]);
        let mut h = b.group(&[], &[]);
        let mut h = b.module_group(&[]);
        let mut h = b.module_group(&[]);
        let mut h = if *id == ModuleId::OF_THE_LINE {
        let mut helper = b.group(&theirs, &[]);
        let mut inner: Vec<build::WhereFunction<'static>> = Vec::new();
        let mut inner: Vec<build::WhereFunction<'static>> = Vec::new();
        let mut l = build::Level::num(0);
        let mut name = |k: usize| {
        let mut names = NameTable::unbranded(&src);
        let mut names = NameTable::unbranded(src);
        let mut names = NameTable::unbranded(src);
        let mut near = b3.group(&[], &[]);
        let mut other = Builder::alone(stack);
        let mut past_the_cap = || {
        let mut t = TuplePattern::name(x);
        let mut table = NameTable::unbranded(src);
        let mut tm = old.get(t).clone();
        let mut unbounded = Builder::nth(antt_terms::StackBudget::UNLIMITED, 1, entry);
        let near_the_top = entry.submit(&names, &for_entry(&entry));
        let none = open(declared, &[], defines).expect_err("refused").kind;
        let nth = |pat: &str, n: usize| -> Span {
        let ok = |c: Option<char>| c.is_none_or(|c| !c.is_alphanumeric() && c != '_');
        let ok = |c: Option<char>| c.is_none_or(|c| matches!(c, ' ' | '\n' | '(' | ')'));
        let open = || {
        let opened: Vec<build::Opened<'_>> = (list.iter())
        let openee = g.global(record, at);
        let other = trees_over(bottom, DEEP);
        let out = entry.submit(&names, &built);
        let out = entry.submit(&names, &f);
        let outer = g.cof_forall(n.x, inner, n.at);
        let own = names_of(names, &g.levels[lev..lev + *nlev as usize]);
        let pad = std::hint::black_box([0u8; 1024]);
        let param = explicit(&mut h, x, at);
        let params = re.binders(&mut h, binders);
        let parts = Coe {
        let parts = vec![TuplePattern::name(x), TuplePattern::name(y)];
        let pats = vec![
        let pats = vec![ArgPat::explicit(deep_pattern(&mut g, y))];
        let projected = Tm::ProjN(TmRef(0), k as u32, crate::ast::Label::default());
        let r = new.push(old.span(t), tm);
        let refused = entry.submit(&names, &built).refused.expect("malformed");
        let rest = labels.rest;
        let result = g.interval(at);
        let ScopedKind::Data(data) = &built.scoped().kind else {
        let ScopedKind::Record(record) = &built.scoped().kind else {
        let second = g.lam(vec![LamBind::Name(x)], body, at);
        let Some(crate::matter::Matter::Scope(found)) = out.reports[0].errors[0].message.matter()
        let Some(twin) = self.twin else {
        let src = "abbrev f : Type 1\nf = Type 0 → Type 0\n";
        let src = "x y w f h k";
        let src = format!("def u<{sign}> = Type");
        let t = g.numeral(digits, at);
        let t = g.pi(vec![bind], cod, at);
        let t = g.prf(outer, n.at);
        let t = lam_over(&mut g, body_binds, at);
        let t = t(&mut g);
        let t = t(&mut h);
        let taken = |g: &mut Group<'static>, why: &str| {
        let term = g.lam(vec![binder], body, at);
        let term = g.lam(vec![binder], body, at);
        let term = match in_a_let {
        let text = std::fs::read_to_string(&file).expect("readable");
        let tk = self.names.toks();
        let told = refused.message.finding();
        let twin = self.twin.and_then(|twin| twin.0.borrow().get(&id).copied());
        let ty = g.interval(at);
        let ty = g.interval(at);
        let ty = g.interval(at);
        let ty = g.interval(at);
        let ty = g.interval(at);
        let ty = g.interval(at);
        let ty = g.interval(at);
        let ty = g.interval(at);
        let ty = g.interval(at);
        let ty = g.interval(at);
        let ty = g.interval(at);
        let ty = g.interval(at);
        let ty = g.interval(at);
        let ty = g.interval(at);
        let ty = g.interval(at);
        let ty = g.interval(at);
        let ty = g.interval(at);
        let ty = g.interval(at);
        let ty = g.interval(at);
        let ty = g.interval(self.at);
        let ty = g.pi(
        let ty = g.pi(vec![field], cod, at);
        let ty = g.pi(vec![param], cod, at);
        let ty = g.universe(build::Level::num(0), Span::new(0, 5));
        let ty = g.universe(build::Level::num(1), at("Type"));
        let ty = g.universe(build::Level::num(1), nth("Type 1", 0));
        let ty = h.interval(self.at);
        let ty = helper.interval(at);
        let ty = match record {
        let ty = match ty {
        let ty = near.interval(at);
        let type0 = g.universe(zero, nth("Type 0", 0));
        let u = names.name(&nm("u"), at("u")).expect("a name");
        let under_it = |g: &mut Group<'static>| {
        let unlimited = antt_terms::StackBudget::UNLIMITED;
        let unlimited = antt_terms::StackBudget::UNLIMITED;
        let value = g.global(ast::GlobalId(1), at);
        let var = |b: &ast::Binder, n: TokIx| match of_a_pi && b.kind == ast::BinderKind::Explicit {
        let within = src.find("(suc zero)").expect("the text has it") + "(suc ".len();
        let x = Var::named(&mut names, &nm("x"), nth("x", 0)).expect("a name");
        let x = Var::named(&mut names, &nm("x"), Span::new(0, 1)).expect("a name");
        let y = Var::named(&mut names, &nm("y"), Span::new(2, 3)).expect("a name");
        let z = names.name(&nm("z"), Span::new(4, 5)).expect("a name");
        let zero = build::Level::num(0);
        lev += *nlev as usize;
        Level::Max(num(0), num(0)),
        Level::Max(num(0), num(1)),
        Level::Max(num(1), num(0)),
        Level::Num(0),
        Level::Num(1),
        Level::Param(0),
        Level::Param(1),
        Level::Plus(num(0), 1),
        Level::Plus(num(0), 2),
        Level::Plus(num(1), 1),
        levels: Vec::new(),
        lhs,
        lhs: ClauseLhs::Alias,
        lhs: ClauseLhs::Alias,
        lhs: match k % 2 {
        Lhs::Patterns {
        Lhs::Patterns {
        Lhs::Patterns {
        Lhs::Patterns {
        Lhs::Patterns {
        Lhs::Patterns {
        list: TmRef(2),
        m.contains("a written `_` where a named binder is said"),
        m.to_string().contains("an implicit binder with no name"),
        m.to_string().contains("an implicit component of a product"),
        Made::Generated => Var::generated(&mut names, &nm(v), "this test", n_at),
        Made::Given => Var::given(&mut names, &nm(v), "this test", n_at),
        Made::Named => Var::named(&mut names, &nm(v), n_at),
        marker: at,
        match &mut out.kind {
        match (g.function(x, result), said) {
        match c {
        match d {
        match defines {
        match g.function(x, ty) {
        match h {
        match h {
        match l {
        match p {
        match p {
        match p {
        match self.src.get(t) {
        memo[t.0 as usize] = Some(r);
        message: "refused".into(),
        MisuseKind::WrongShape(_)
        MisuseKind::WrongShape(_)
        MisuseKind::WrongShape(_)
        modules: Vec::new(),
        name(0),
        name(1),
        name,
        name,
        name,
        name: bad,
        name: blank.var(),
        name: NameRef<'static>,
        name: tok(0),
        name: tok(1),
        name: tok(name),
        names
        Names {
        names,
        names.name(&nm(word), at).expect("a name")
        names: names.iter().copied().map(named).collect(),
        names: vec![crate::scope::OpenedName {
        near.clause(Lhs::Alias, body, Vec::new(), at);
        nest(&mut b, build::WHERE_DEPTH_LIMIT).expect("at the cap");
        None => std::thread::available_parallelism().map_or(4, |n| n.get().min(16)),
        nth(&format!("(suc {v})"), 0),
        of_a_pi: bool,
        off.is_empty(),
        Ok(())
        open(0, 0, 0),
        open(0, 0, 1),
        open(0, 1, 0),
        open(1, 0, 0),
        opened: Vec::new(),
        openee: TmRef(2),
        openee: TmRef(openee),
        opening(0, 0, &[(0, 0), (1, 1)], None),
        opening(0, 0, &[(0, 0)], Some(tok(0))),
        opening(0, 0, &[(0, 0)], Some(tok(1))),
        opening(0, 0, &[(1, 0)], None),
        out.reports[0].errors[0].message.finding(),
        p = match k % 3 {
        p: &ast::TuplePat,
        panic!("an `open` was closed");
        params: Vec::new(),
        params: Vec::new(),
        Pat::Anon(tok(0)),
        Pat::Anon(tok(1)),
        Pat::Hyp(tok(0), tok(0)),
        Pat::Hyp(tok(0), tok(1)),
        Pat::Hyp(tok(1), tok(0)),
        Pat::Tuple(vec![]),
        Pat::Tuple(vec![x(0), x(0)]),
        Pat::Tuple(vec![x(0)]),
        Pat::Tuple(vec![x(1)]),
        PatHead::Con(vec![suc_id]),
        PatHead::Con(vec![suc_id]),
        pats: vec![
        pats: Vec::new(),
        pr.errors
        pr.errors
        pr.status,
        pr.status,
        private: false,
        private: false,
        ps: &[ast::TuplePat],
        r
        r,
        r,
        r,
        raw("(up_in_1 x_2)"),
        raw("(x_0 : in_0_t) → in_0_t"),
        record: Some(ast::GlobalId(1)),
        record: Some(ast::GlobalId(record)),
        return build::mutual_with(&levels, members?, g.private, g.sealing.clone());
        ruleset(tok(0), TmRef(0)),
        ruleset(tok(0), TmRef(1)),
        ruleset(tok(1), TmRef(0)),
        Scoped {
        Scoped {
        Scoped {
        Scoped {
        Scoped {
        Scoped {
        Scoped { ast, ..group(0) },
        scoped(k, ScopedKind::Ruleset { name, list })
        ScopedKind::Data(d) => {
        ScopedKind::Data(d) => {
        ScopedKind::Data(data(tok(0))),
        ScopedKind::Data(data(tok(1))),
        ScopedKind::Function { clauses, .. } => {
        ScopedKind::Function { clauses, .. } => {
        ScopedKind::Function { name, ty, .. } => {
        ScopedKind::Function { name, ty, .. } if g.sealing.axiom => {
        ScopedKind::Function { name, ty, .. } if g.sealing.bundle => {
        ScopedKind::Mutual(_) => unreachable!("taken apart above"),
        ScopedKind::Mutual(ms) => ms.iter().all(expressible),
        ScopedKind::Mutual(vec![]),
        ScopedKind::Mutual(vec![group(0), group(0)]),
        ScopedKind::Mutual(vec![group(0)]),
        ScopedKind::Mutual(vec![group(1)]),
        ScopedKind::Open {
        ScopedKind::Open { .. } | ScopedKind::Ruleset { .. } | ScopedKind::Mutual(_) => {}
        ScopedKind::Record(r) => {
        ScopedKind::Record(r) => {
        ScopedKind::Record(record(tok(0))),
        ScopedKind::Record(record(tok(1))),
        ScopedKind::Ruleset { name, list } => {
        scoping_fault(&self.table, &built)
        scoping_fault(names, &built)
        sealing: crate::scope::Sealing::default(),
        self.binders_of(g, bs, false)
        self.names.of_token(t)
        skipped * 4 < n,
        Some(_) => 1,
        Some(pool) if pool.kept == 0 => {
        span,
        span: at,
        span: at,
        span: at,
        span: Span::new(0, 5),
        span: Span::new(k, k + 5),
        Span::new(
        Span::new(
        Span::new(at, at + pat.len())
        Span::new(at, at + pat.len())
        Span::new(at, at + w.len())
        Span::new(at, at + w.len())
        Span::new(at, at + w.len())
        Span::new(nth("N", 2).start as usize, nth("N", 3).end as usize),
        Span::new(nth("N", 4).start as usize, nth("N", 6).end as usize),
        Span::new(nth("N", 5).start as usize, nth("N", 6).end as usize),
        Span::new(nth("pr", 1).start as usize, nth("zero", 2).end as usize),
        Span::new(nth("pr", 2).start as usize, src.len() - 1),
        Span::new(word("in", 2).start as usize, word("in", 3).end as usize),
        Span::new(word("let", 1).start as usize, word("let", 2).end as usize),
        Span::new(word("pr_1", 1).start as usize, word("n_0", 2).end as usize),
        Span::new(word("pr_1", 2).start as usize, src.len() - 1),
        src: &g.ast,
        Status::Admitted,
        std::hint::black_box(&pad);
        t = match k % 2 {
        t(3),
        t(5),
        t: impl FnOnce(&mut Group<'static>) -> Node,
        taken(&mut g, "`where` blocks nest deeper");
        taken(&mut g, "a constructor line with no name");
        taken(&mut g, "a constructor line with no name");
        taken(&mut g, "needs a written or a given name");
        tm.map_refs(&mut |r| *r = go(old, *r, new, memo));
        ts.iter()
        TuplePat::Anon(tok(0)),
        TuplePat::Anon(tok(1)),
        TuplePat::Anon(tok(1)),
        TuplePat::Name(tok(0)),
        TuplePat::Tuple(vec![]),
        TuplePat::Tuple(vec![name(0), name(0)]),
        TuplePat::Tuple(vec![name(0)]),
        TuplePat::Tuple(vec![name(1)]),
        TuplePat::Tuple(vec![TuplePat::Tuple(vec![])]),
        TuplePat::Tuple(Vec::new()),
        twin,
        twin.unwrap_or_else(|| Var::for_test(self.name(TokIx(0)), id))
        ty: dom,
        ty: g.interval(at),
        ty: TmRef(0),
        ty: TmRef(0),
        ty: TmRef(1),
        under: [].into(),
        Var::generated(&mut names, &nm("x"), "this test", Span::new(7, 8)).expect("a name");
        Var::named(&mut names, &nm("x"), Span::new(0, 1)).expect("a name"),
        Var::named(&mut names, &nm("y"), Span::new(2, 3)).expect("a name"),
        Var::of(self.names, self.name(t))
        vec![ArgPat::explicit(Pat::var(n))],
        vec![ArgPat::explicit(Pat::var(x))],
        vec![Bind::Domain {
        vec![Bind::Domain {
        vec![Bind::Domain {
        vec![Bind::Domain {
        vec![Bind::Domain {
        vec![Bind::Domain {
        vec![Bind::Domain {
        vec![Bind::Domain {
        vec![Bind::Named {
        Vec::new(),
        Vec::new(),
        Vec::new(),
        Vec::new(),
        Vec::new(),
        where_,
        where_,
        where_,
        where_: vec![inner.clone(), inner],
        wheres: Vec<build::WhereFunction<'static>>,
        while let Some(d) = dirs.pop() {
        while let Some(d) = dirs.pop() {
        word("count_plus", 0),
        x(0),
        x(1),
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
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        } => {
        } else {
        } else {
        } else {
        } else {
        })
        }),
        }),
        }),
        }),
        }),
        }),
        }),
        }),
        }),
        }),
        }),
        }),
        }),
        }),
        }),
        }),
        }),
        }),
        }),
        }),
        });
        });
        },
        },
        },
        },
        },
        },
        },
        },
        },
        },
        },
        },
        },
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
        };
        };
        };
        };
        };
        };
        }],
        }],
        }],
        }],
        }],
        }],
        }],
        }],
        }],
        }],
    (0..deep).fold(clause(body, Vec::new()), |inner, _| {
    (groups, skipped, files.len())
    (l, c)
    (p, t, l, c)
    (src, NameTable::unbranded(src))
    (text, d)
    )
    )
    )
    ) -> build::WhereFunction<'static> {
    ) -> crate::build::RecordPattern<'static> {
    ) -> Option<NoKey> {
    ) -> TuplePattern<'static> {
    ) -> Vec<Bind<'static>> {
    ));
    ));
    ));
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    .expect("a name");
    .expect("opens");
    .expect("opens");
    .expect("opens");
    // (`y as z` against `z`: the field counts, and not the name that it gets)
    // (a file that does not lex, lay out or parse has no groups to rebuild)
    // (a header begun and dropped, as a front end does with one it refuses, keeps its number)
    // (a worker that panics fails the test: the scope panics once the others have ended)
    // (an axiom's closer says all of it, and so does a bundle's)
    // (An id is a place's first byte. So a name that a host puts where a `_` of its own begins has that `_`'s id, and is no `_`: `(λ _. 𝕀, λ _x. _x)`)
    // (each group has a ticket of its own; a `mutual` block is one group)
    // (each is the atom of its characters)
    // (every field is filled and changes from level to level, so that a copy which drops one differs)
    // (file, its text, spelling, lines today)
    // (groups made between take no number)
    // (no other closer takes such names)
    // (so too in `λ {x = _}` and `∀ _. φ`, which no text can write)
    // (the names are the tokens of a text that antt's lexer read, as the scope checker's are)
    // (the scope checker reads them off its text, for what is printed: no front end gives them)
    // a binder of kind `Cof` at what is no `[φ]`, and one with a name (the elaborator would take the first, and the
    // a cofibration nested by a group that holds a misuse, placed in a clean group
    // a function with no clause
    // a header closed on a group that was not begun as one
    // a node of ANOTHER builder's first group, given to this builder's first group, which has so
    // a node of another group
    // a node of another group given to a closer (its number is past this group's arena)
    // a numeral that is not decimal digits
    // a parameter of a data type or a record, and a λ in a constructor's or a field's type
    // a parameter of an enclosing block, bound again by a λ in a group of its body, then by a
    // a record that the front end has refused has no fields: its `open` is well formed, and skipped
    // a shape the tree does not have
    // a value that is not of the record which the front end names
    // a where-function's group made with other level names than its clause's group: none, or the
    // a written `_` where a name is said
    // an axiom with a clause; one that is said to be abstract; one in a `mutual` block; a block that is said to be one
    // an implicit binder with no name, wherever it stands; an implicit component of a product (in a
    // an instance binder that is a `_`
    // another group is still told that it is another group's
    // as a pattern, the variable of a `_` is the `_` pattern
    // Bind::Again first in a telescope; LamBind::TypedAgain first in a λ
    // clauses given to a group that is closed as a data declaration
    // data f (y : 𝕀) : (x : 𝕀) → 𝕀 with two constructors `(x : 𝕀) → 𝕀`
    // data N : Type 0 where zero : N; suc : N → N
    // f : (x : 𝕀) → 𝕀 with two clauses `f x`, and with `f = λ x. 𝕀`
    // f : in → in, with the one clause `f let = let`: the case of `count_plus` is missing
    // from the term that is to stand in `x`'s scope, the term that binds `x` around it
    // many nodes of its own
    // no advice on unfolding: a function's group holds it, and an axiom has no line to advise on
    // parameter of a block within it
    // pr : N → N → N
    // pr _ (suc n) = n: the VARIABLE first, the blank after it
    // pr _ zero = zero
    // record R : Type 1 where f : Type 0
    // same spelling at the same place made a name a second time; with the very same, accepted
    // second at no `[φ]`, for an ordinary binder without a word); at a `[φ]` and with no name it is accepted. A `[φ]` of
    // signature's telescope, and in any product, the elaborator would take it for an explicit one
    // the enclosing module blocks, each built once as a header of its own
    // the recorded call is the front end's own line, through the array formers too
    // without a word)
    // ∀ x. ∀ x. x = 0
    /// [`Re::var`] for a binder that may be a generated one.
    /// [`Var::generated`]: no text names it, and what it shows is a hint
    /// [`Var::given`]: it stands in no text, and text may cite it by its spelling
    /// [`Var::named`]
    /// `of_a_pi`: they are a Π's, whose explicit ones may be generated.
    /// `Some` while a text is rebuilt at tickets.
    /// all at one range of the text, its beginning
    /// all of a group at one ticket
    /// as [`AtTickets::Each`], but that the clauses' right sides stay where the text has them: a host's signature and patterns round an
    /// author's body
    /// budget is exhausted. Returns how many frames are below its own.
    /// each place of the text at a ticket of its own
    /// each place where the text has it, and no ticket, under a table that is marked as one that a host made
    /// how many places have been given as tickets
    /// in how many things that keep their places in the text the rebuilding stands: a body
    /// place gives the same variable.
    /// Runs `f` `up` + 1 frames, of 1 KiB or more each, above the frame of this recursion at which the
    /// scoped tree holds the binder's id, the place of that occurrence; any occurrence at that
    /// The fault of `f : 𝕀` with the clauses that `clauses` files.
    /// the group's one ticket
    /// the rebuilding stands in a `mutual` block, whose members share the block's one ticket
    /// the ticket of each place of the text that has one
    /// The variable a use names: the builder makes a use from the binder's occurrence, and the
    /// The variable that a use of `id` names.
    /// The where-function `name = t`.
    /// those not yet used, the least last
    /// when set, binders are generated in the place of written ones ([`Twin`])
    ] {
    ] {
    ] {
    ] {
    ] {
    ]);
    ]);
    ]);
    ]);
    ]);
    ]);
    ]);
    ]);
    ];
    ];
    ];
    ];
    ];
    ];
    ];
    ];
    AllButBodies,
    antt_terms::with_large_stack(move |stack| {
    antt_terms::with_large_stack(move |stack| {
    antt_terms::with_large_stack(move |stack| {
    assert!(
    assert!(
    assert!(
    assert!(
    assert!(
    assert!(
    assert!(
    assert!(!said.contains(" plus"), "{said}");
    assert!(axiom.scoped().sealing.axiom && axiom.scoped().sealing.opaque);
    assert!(block.derives_nothing().scoped().ast.derives_nothing());
    assert!(dirty.misuse().is_some());
    assert!(files.len() > 50, "found only {} files", files.len());
    assert!(g1.misuse().is_some());
    assert!(header(127).is_none());
    assert!(m.caller.file().ends_with("tests/build.rs"), "{}", m.caller);
    assert!(m.to_string().contains("already held a misuse"), "{m}");
    assert!(m.to_string().contains("blocks do not nest"), "{m}");
    assert!(m.to_string().contains("Builder::module_group"), "{m}");
    assert!(m.to_string().contains("say it of the block"), "{m}");
    assert!(m.to_string().contains(NO_NAME), "{m}");
    assert!(m.to_string().contains(NO_NAME), "{m}");
    assert!(matches!(
    assert!(matches!(
    assert!(matches!(
    assert!(matches!(&out.reports[..], [d] if d.status == Status::Rejected && !d.assumed));
    assert!(matches!(kind(g.axiom(z, ty)), MisuseKind::WrongShape(_)));
    assert!(matches!(kind(g.axiom(z, ty)), MisuseKind::WrongShape(_)));
    assert!(matches!(kind(g.function(z, ty)), MisuseKind::WrongShape(_)));
    assert!(matches!(kind(g.function(z, ty)), MisuseKind::WrongShape(_)));
    assert!(matches!(kind(unhelped(true)), MisuseKind::WrongShape(_)));
    assert!(matches!(m.kind, MisuseKind::WrongShape(_)), "{m}");
    assert!(matches!(m.kind, MisuseKind::WrongShape(_)), "{m}");
    assert!(matches!(refused(g, ty).kind, MisuseKind::WrongShape(_)));
    assert!(matches!(refused(g, ty).kind, MisuseKind::WrongShape(_)));
    assert!(matches!(refused(g, ty).kind, MisuseKind::WrongShape(_)));
    assert!(matches!(stray, MisuseKind::WrongShape(_)));
    assert!(n > 300, "found only {n} files");
    assert!(out.refused.is_none(), "{:?}", out.refused);
    assert!(out.refused.is_none(), "{:?}", out.refused);
    assert!(out.refused.is_none(), "{:?}", out.refused);
    assert!(out.refused.is_none(), "{:?}", out.refused);
    assert!(out.refused.is_none(), "{:?}", out.refused);
    assert!(out.refused.is_none(), "{:?}", out.refused);
    assert!(out.refused.is_none(), "{:?}", out.refused);
    assert!(owner == share);
    assert!(pr.notes.is_empty(), "{:?}", pr.notes);
    assert!(refused.at_a_limit());
    assert!(said.contains("f (count_plus "), "{said}");
    assert!(unhelped(false).is_ok_and(|f| f.scoped().sealing.no_help));
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(fault(&names, &side_by_side), None);
    assert_eq!(fault, key.finish_checked(group.scoped()).err());
    assert_eq!(format!("{:?}", c.clone()), text);
    assert_eq!(format!("{:?}", l.clone()), text);
    assert_eq!(format!("{block:#?}"), format!("{block:?}"));
    assert_eq!(format!("{c:?}"), text);
    assert_eq!(format!("{clause:?}"), clause_text);
    assert_eq!(format!("{function:?}"), function_text);
    assert_eq!(format!("{inner:?}"), inner_text);
    assert_eq!(format!("{l:?}"), "Max(Plus(Param(1), 9), Num(7))");
    assert_eq!(format!("{l:?}"), text);
    assert_eq!(format!("{p:#?}"), format!("{p:?}"));
    assert_eq!(found, UNDER_ITSELF, "∀");
    assert_eq!(ids, [0, 2]);
    assert_eq!(kind(g1.function(x, ty)), MisuseKind::OtherGroup);
    assert_eq!(kind(small.function(x, foreign_ty)), MisuseKind::OtherGroup);
    assert_eq!(likeness(&products[0]), likeness(&products[1]));
    assert_eq!(m.caller.line(), line, "{}", m.caller);
    assert_eq!(m.kind, MisuseKind::NoNumberLeft);
    assert_eq!(m.kind, MisuseKind::OtherGroup);
    assert_eq!(made.clone(), made);
    assert_eq!(numbers.len(), 3);
    assert_eq!(Pat::var(blank.var()), Pat::anon(blank));
    assert_eq!(refused.limit, Some(crate::elab::error::Limit::Ids));
    assert_eq!(said, [crate::session::Status::Skipped]);
    assert_eq!(scoping_fault(&n.table, &data), None);
    assert_eq!(scoping_fault(&n.table, &data), UNDER_ITSELF);
    assert_eq!(scoping_fault(&n.table, &record), UNDER_ITSELF);
    assert_eq!(skipped, 0, "every port module can be driven");
    assert_eq!(super::entry::replayed_text(src), 3);
    assert_eq!(TuplePattern::name(blank.var()), TuplePattern::anon(blank));
    assert_ne!(key(&one), key(&two));
    assert_ne!(key(&products[0]), key(&products[1]));
    assert_ne!(key(&records[0]), key(&records[1]));
    assert_ne!(likeness(&records[0]), likeness(&records[1]));
    assert_ne!(one, two);
    assert_ne!(x_alone, key(&one));
    assert_ne!(x_alone, key(&under_y));
    assert_ne!(x_alone, x_and_y);
    assert_ne!(x_and_y, x_and_z);
    ast.push(at, Tm::I);
    at: Span,
    b: &mut Builder<'static>,
    b: &mut Builder<'static>,
    Bind::Named {
    blocks: &mut Blocks,
    bounds(&mut gr, lev..g.levels.len());
    cache: Option<std::path::PathBuf>,
    clean.clause(Lhs::Alias, t, Vec::new(), at);
    close(names, g, &re, gr)
    const DEEP: usize = 200_000;
    const DEEP: usize = 200_000;
    const NAMED: &str = "a named binder of kind `Cof`";
    const NO_NAME: &str = "a written `_` where a named binder is said";
    const NO_PROOF: &str = "a binder of kind `Cof` whose type is no `[φ]`";
    const STACK: usize = 64 << 20;
    copied.expect("a thread").join().expect("no panic");
    copied.expect("a thread").join().expect("no panic");
    DataDecl {
    drop((b.group(&[], &[]), b.group(&[], &[&first])));
    drop(b.module_group(&[]));
    drop(owner);
    Each,
    each_differs(&[
    each_differs(&[
    each_differs(&[
    each_differs(&[
    each_differs(&[
    each_differs(&[
    each_differs(&[
    f: NameRef<'static>,
    fault
    files.sort();
    fn arg_pat(&self, g: &mut Group<'static>, p: &ast::ArgPat, at: Span) -> ArgPat<'static> {
    fn binders(&self, g: &mut Group<'static>, bs: &[ast::Binder]) -> Vec<Bind<'static>> {
    fn binders_of(
    fn blank(&self, t: TokIx) -> build::Blank<'static> {
    fn cof(&self, g: &mut Group<'static>, c: &ast::Cof, at: Span) -> build::Cof<'static> {
    fn dim(&self, d: ast::Dim) -> build::Dim<'static> {
    fn faces(&self, g: &mut Group<'static>, fs: &[ast::Face]) -> Vec<Face<'static>> {
    fn free(&self, t: TokIx) -> Var<'static> {
    fn go(old: &Ast, t: TmRef, new: &mut Ast, memo: &mut [Option<TmRef>]) -> TmRef {
    fn head(&self, g: &mut Group<'static>, h: &ast::Head, at: Span) -> Node {
    fn helper(
    fn labeled(
    fn level(&self, g: &mut Group<'static>, l: &ast::Level, at: Span) -> build::Level {
    fn name(&self, t: TokIx) -> NameRef<'static> {
    fn new() -> Names<'static> {
    fn of_function(
    fn pat(&self, g: &mut Group<'static>, p: &ast::Pat, at: Span) -> Pat<'static> {
    fn pat_head(&self, h: &ast::PatHead) -> PatHead<'static> {
    fn patterns(&self, xs: &[Var<'static>]) -> Lhs<'static> {
    fn tm(&self, g: &mut Group<'static>, t: TmRef) -> Node {
    fn tubes(&self, g: &mut Group<'static>, ts: &[ast::Tube]) -> Vec<Tube<'static>> {
    fn tuple_pat(
    fn used(&self, id: ast::BinderId) -> Var<'static> {
    fn var(&self, t: TokIx) -> Var<'static> {
    fn var_at(&self, id: ast::BinderId, g: &mut Group<'static>, at: Span) -> Node {
    fn with_little_left(budget: StackBudget, up: usize, f: &mut dyn FnMut()) -> usize {
    for (at, unfolded) in &g.sealing.unfolding {
    for (blocks, body_binds) in [(vec![&outer], x), (vec![&outer, &inner], n.y)] {
    for (i, a) in all.iter().enumerate() {
    for (i, j) in [(0, 1), (0, 2), (1, 2)] {
    for (id, binders, nlev) in &g.modules {
    for (list, refusal) in [
    for (n, f) in &g.fixities {
    for (named, ty, said) in [
    for (nested, in_a_let) in [(false, false), (true, false), (false, true), (true, true)] {
    for (one, other) in [(0, 1), (0, 2), (1, 2)] {
    for (sign, in_a_mutual_block) in [("+", false), ("⊔", false), ("+", true)] {
    for (theirs, accepted) in [(vec![], false), (vec![again], false), (vec![level], true)] {
    for (what, form) in forms {
    for (what, found) in cases {
    for (what, found) in side_by_side {
    for (what, used) in uses {
    for _ in 0..10_000 {
    for _ in 0..8 {
    for by_patterns in [true, false] {
    for con in [n.h, n.k] {
    for deep in [0, 1, 2, 3, 4, 5, 40] {
    for deep in [0, 1, 2, 3, 4, 5, 6, 40] {
    for defines in [None, Some(z)] {
    for digits in ["", "1x", "-1", "١"] {
    for dir in [
    for dir in [
    for folder in ["scope", "scope/named"] {
    for i in 0..5 {
    for k in 0..deep {
    for k in 0..deep {
    for k in 1..=deep {
    for made in [Made::Named, Made::Given] {
    for name in [
    for own in [0, 16] {
    for unbound in [false, true] {
    for want in ["in_0_t", "pr_1"] {
    freed.expect("a thread").join().expect("no panic");
    freed.expect("a thread").join().expect("no panic");
    g
    g.clause(
    g.clause(
    g.clause(
    g.clause(
    g.clause(
    g.clause(build::Lhs::Alias, body, Vec::new(), at);
    g.clause(Lhs::Alias, body, Vec::new(), at);
    g.clause(Lhs::Alias, body, Vec::new(), at);
    g.clause(Lhs::Alias, body, Vec::new(), at);
    g.clause(Lhs::Alias, one, Vec::new(), at);
    g.clause(Lhs::Alias, t, Vec::new(), at);
    g.clause(Lhs::Alias, t, Vec::new(), at);
    g.clause(Lhs::Alias, t, Vec::new(), at);
    g.clause(Lhs::Alias, t, Vec::new(), at);
    g.clause(Lhs::Alias, t, Vec::new(), at);
    g.clause(Lhs::Alias, t, Vec::new(), at);
    g.clause(Lhs::Alias, t, Vec::new(), at);
    g.clause(Lhs::Alias, t, Vec::new(), at);
    g.clause(Lhs::Alias, t, Vec::new(), at);
    g.constructor_decl(&[let_n], t0);
    g.constructor_decl(&[n.h], con);
    g.constructor_decl(&[plus_n], arrow);
    g.constructor_decl(&[suc_n], arrow);
    g.constructor_decl(&[suc_n], arrow);
    g.constructor_decl(&[zero_n], t0);
    g.constructor_decl(&[zero_n], t0);
    g.field_decl(n.y, field, None);
    g.field_decl(Var::of(&names, f), ty, None);
    g.lam(vec![LamBind::Name(x)], body, at)
    g.opens_under(&[y], &[bare(x)]);
    g.opens_under(&[y], &[bare(x)]);
    g.set_abstract();
    g1.clause(Lhs::Alias, body, Vec::new(), at);
    g: &Scoped,
    g: &Scoped,
    g: &Scoped,
    Generated,
    Given,
    gr.set_opened(g.opened.clone());
    gr: &mut Group<'static>,
    group_into(b, names, g, &re, &mut gr)?;
    h: NameRef<'static>,
    held.expect("a thread").join().expect("no panic");
    held.expect("a thread").join().expect("no panic");
    if g.private {
    if g.sealing.instance {
    if g.sealing.no_help {
    if g.sealing.opaque && !g.sealing.axiom && !g.sealing.bundle {
    if g.sealing.pattern {
    if g.sealing.unfoldable && !g.sealing.bundle {
    if let ScopedKind::Mutual(ms) = &g.kind {
    k: NameRef<'static>,
    let (_, mut names) = tiny();
    let (_, mut names) = tiny();
    let (_, mut names) = tiny();
    let (_, mut names) = tiny();
    let (_, mut names) = tiny();
    let (_, mut names) = tiny();
    let (_, mut names) = tiny();
    let (_, mut names) = tiny();
    let (_, pr) = pr_is_built("n", Made::Named);
    let (_, pr) = pr_is_built("zero", Made::Generated);
    let (assoc, level) = (crate::cst::Assoc::Non, 0);
    let (at, here) = (Span::new(0, src.len()), Span::new(0, 1));
    let (at, tok) = (Span::new(0, 5), TokIx);
    let (d, r) = (data(tok(0)), record(tok(0)));
    let (dom, cod) = (g.interval(at), g.interval(at));
    let (first, second) = (g.interval(at), g.interval(at));
    let (groups, skipped) = counted.into_inner().unwrap();
    let (groups, skipped, n) = replay_all(files, None);
    let (groups, skipped, n) = replay_all(files, Some(cache.clone()));
    let (labels, bound) = ([x, y], Var::of(&names, z));
    let (labels, bound, other) = ([x, y], Var::of(&names, z), Var::of(&names, w));
    let (mut g1, mut g2) = (b.group(&[], &[]), b.group(&[], &[]));
    let (mut l, mut c) = (Level::Num(t), Cof::Var(t));
    let (n_id, zero_id, suc_id) = (id_of(nn), id_of(zero_n), id_of(suc_n));
    let (n_id, zero_id, suc_id) = (id_of(nn), id_of(zero_n), id_of(suc_n));
    let (name, kind) = (blank.var(), crate::ast::BinderKind::Instance);
    let (one, other) = (g.interval(at), g.interval(at));
    let (outer, inner) = (header(&mut b), header(&mut b));
    let (p, q) = (
    let (param, index, cod) = (
    let (param, ty) = (explicit(&mut g, x, at), g.interval(at));
    let (param, ty) = (explicit(&mut g, x, at), g.interval(at));
    let (r, a2, stray) = (g.interval(at), g.interval(at), elsewhere.interval(at));
    let (span, pats) = (Span::new(0, 5), Vec::new());
    let (tok, at) = (TokIx, Span::new(0, 5));
    let (tok, at) = (TokIx, Span::new(0, 5));
    let (tok, at) = (TokIx, Span::new(0, 5));
    let (ty, cod) = (g.interval(at), g.interval(at));
    let (ty_id, let_id) = (id_of(ty_n), id_of(let_n));
    let (x, at) = (n.x, n.at);
    let (x, at) = (n.x, n.at);
    let (x, y) = (Var::of(&names, x), Var::of(&names, y));
    let [bad, m] = ["Bad", "m"].map(|it| names.given(&nm(it), "this test", at).expect("a name"));
    let [f, go, l] = [("f", 0), ("go", 2), ("l", 5)].map(|(word, at)| {
    let [one, two, _] = lists.map(|list| open(declared, list, None).expect("closes"));
    let [r, f] = ["R", "f"].map(|name| names.given(&nm(name), "this test", at).expect("a name"));
    let [t, x, y, z, w] = [0, 1, 2, 3, 4].map(|tok| names.of_token(TokIx(tok)));
    let [t, x, y, z] = [0, 1, 2, 3].map(|tok| names.of_token(TokIx(tok)));
    let [t, x, y] = [0, 1, 2].map(|tok| names.of_token(TokIx(tok)));
    let [ty, body] = [0, 0].map(|level| g.universe(build::Level::num(level), at));
    let [x, y, z] = [("x", 0), ("y", 2), ("z", 4)].map(|(name, at)| {
    let [x_alone, x_and_y, x_and_z] = with_no_name.each_ref().map(key);
    let _ = big;
    let _ = dirty.in_s(foreign, at);
    let _ = elsewhere;
    let _ = g2;
    let _ = other;
    let _ = std::fs::remove_dir_all(&cache);
    let _ = std::fs::remove_dir_all(&cache);
    let a = g.interval(at);
    let a2 = g.pi(
    let a2 = g.pi(
    let again = names.name(&nm("j"), Span::new(2, 3)).expect("a name");
    let alias = |where_| clause(at, ClauseLhs::Alias, TmRef(0), where_);
    let all = [0, 1, 2, 3, 4].map(&mut built);
    let all = [0, 1, 2].map(&mut built);
    let all = g.cof_forall(blank.var(), build::Cof::var(i), at);
    let arrow = g.pi(
    let arrow = g.pi(
    let arrow = g.pi(
    let at = ast::BinderId::at(Span::new(0, 5));
    let at = Span::default();
    let at = Span::default();
    let at = Span::new(0, 1);
    let at = Span::new(0, 1);
    let at = Span::new(0, 5);
    let at = Span::new(0, 5);
    let at = Span::new(0, 5);
    let at = Span::new(0, 5);
    let at = Span::new(0, 5);
    let at = Span::new(0, 5);
    let at = Span::new(0, 5);
    let at = Span::new(0, 5);
    let at = Span::new(0, 7);
    let at = Span::new(0, 7);
    let at = Span::new(0, 7);
    let at = Span::new(0, 9);
    let at = Span::new(0, src.len());
    let axiom = g.axiom(z, ty).expect("an axiom closes");
    let bad = entry.submit_refused(&names, &[declared], why).minted[0].1;
    let bare = |name| build::Opened { field: name, name };
    let blank = build::Blank::at(&mut names, here).expect("a blank");
    let blank = build::Blank::at(&mut names, Span::new(6, 7)).expect("a blank");
    let blank1 = build::Blank::at(&mut names, nth("_", 0)).expect("a blank");
    let blank1 = build::Blank::at(&mut names, word("_", 0)).expect("a blank");
    let blank2 = build::Blank::at(&mut names, nth("_", 1)).expect("a blank");
    let blank2 = build::Blank::at(&mut names, word("_", 1)).expect("a blank");
    let block = build::mutual(&[], vec![data()], false).expect("a block");
    let block = build::mutual(&[], vec![member], false).expect("a block of one function");
    let block = ScopedKind::Mutual(vec![scoped(function)]);
    let body = g.constructor_ref(vec![let_id], word("let", 2));
    let body = g.interval(at);
    let body = g.interval(at);
    let body = g.interval(at);
    let body = g.interval(at);
    let body = g.interval(at);
    let body = g.interval(at);
    let body = g.interval(at);
    let body = g1.app(foreign, Argument::Explicit(ty), at);
    let body = small.interval(at);
    let body1 = g.constructor_ref(vec![zero_id], nth("zero", 2));
    let body1 = g.constructor_ref(vec![zero_id], word("n_0", 2));
    let body2 = g.local(n, Span::new(src.len() - 1 - v.len(), src.len() - 1));
    let body2 = g.local(x, word("x_2", 1));
    let bounds = |to: &mut Group<'static>, of: std::ops::Range<usize>| {
    let built = formers.map(|former| {
    let built = g
    let built = g.function(f, ty).expect("closes");
    let built = g.function(f, ty).expect("no misuse");
    let built = g.function(pr, ty).expect("no misuse");
    let built = g.function(pr, ty).expect("no misuse");
    let built = g.open_record(bad, openee, &[m.into()]).expect("closes");
    let built = g.open_record(record, openee, &[f.into()]).expect("closes");
    let built = g.record(r, Vec::new(), ty).expect("closes");
    let by = u32::from(keep);
    let c = Cof::And(
    let c = Cof::Joined(
    let c0 = |pats| con(PatHead::Sibling(tok(0)), at, pats);
    let cache = std::env::temp_dir().join(format!("antt-builder-replay-{}", std::process::id()));
    let cases: [(&str, Option<NoKey>); 9] = [
    let clause = Clause {
    let clause = |body, where_| Clause {
    let clause = |k: usize, where_: Vec<Scoped>| crate::scope::Clause {
    let clause = |span, lhs, body, where_| Clause {
    let clause_text = format!(
    let cod = g.interval(at);
    let cod = g.sibling(nn, nth("N", 3));
    let cod = g.sibling(nn, word("in_0_t", 3));
    let cod = g.sibling(ty_n, word("count_plus", 0));
    let cof = crate::ast::BinderKind::Cof;
    let components = vec![
    let con = ast::PatHead::Con(Vec::new());
    let con = lam_over(&mut g, x, at);
    let con = |con, span, pats| Pat::Con { con, span, pats };
    let copied = on_a_small_stack.spawn(|| drop(groups(20_000).clone()));
    let copied = on_a_small_stack.spawn(|| drop(trees(200_000).clone()));
    let count = |text: &str, spelling: &str| -> usize {
    let counted = std::sync::Mutex::new((0usize, 0usize));
    let d = (fin.report.decls.iter())
    let d = g.global(ty_id, word("in", 2));
    let d1 = g.global(n_id, nth("N", 4));
    let d1 = g.global(n_id, word("in_0_t", 4));
    let d2 = g.global(n_id, nth("N", 5));
    let d2 = g.global(n_id, word("in_0_t", 5));
    let data = g.data(n.f, vec![param], ty).expect("a data type");
    let data = g.data(n.f, vec![param], ty).expect("a data type");
    let data = g.data(nn, Vec::new(), type0).expect("no misuse");
    let data = g.data(nn, Vec::new(), type0).expect("no misuse");
    let data = g.data(ty_n, Vec::new(), type0).expect("no misuse");
    let decl = |n: &str| {
    let declared = crate::session::entry::Declared {
    let declared = Some(ast::GlobalId(0));
    let dir = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
    let dom = g.sibling(nn, nth("N", 2));
    let dom = g.sibling(nn, word("in_0_t", 2));
    let dom = g.sibling(ty_n, word("in", 1));
    let empty = vec![
    let entry = build::Identity::new();
    let f = names.given(&nm("f"), "this test", at).expect("a name");
    let f = names.given(&nm("f"), "this test", at).expect("a name");
    let f = names.name(&nm("f"), Span::new(3, 4)).expect("a name");
    let f = names.name(&nm("f"), Span::new(4, 5)).expect("a name");
    let f = names.name(&nm("f"), word("f", 0)).expect("a name");
    let fault = GroupKey::scoping_fault(names.toks(), &name_of, group.scoped(), unlimited);
    let fault = |names: &NameTable<'_, 'static>, t: &dyn Fn(&mut Group<'static>) -> Node| {
    let field = lam_over(&mut g, x, at);
    let field = Var::named(&mut names, &nm("x_0"), word("x_0", 0)).expect("a name");
    let fin = entry.finish(&names);
    let fin = entry.finish(&names);
    let fin = entry.finish(&names);
    let first = header(&mut b, i);
    let fixity = include_str!("../fixity.rs");
    let foreign = g2.placeholder(at);
    let foreign = other.interval(at);
    let formers: [Former; 3] = [Group::coe, Group::fcoe, Group::tcoe];
    let forms: [(&str, Form); 15] = [
    let found = n.of_function(|_, g| {
    let freed = on_a_small_stack.spawn(|| drop(parsers_trees(200_000)));
    let freed = on_a_small_stack.spawn(|| {
    let function = ScopedKind::Function {
    let function = |name, ty, clauses| ScopedKind::Function { name, ty, clauses };
    let function_text =
    let group = |kind: &str| {
    let group = |k| scoped(ruleset(tok(k), TmRef(0)));
    let header = |b: &mut Builder<'static>, name: Var<'static>| {
    let header = |b: &mut Builder<'static>| {
    let header = |nth| {
    let held = on_a_small_stack.spawn(|| {
    let held = on_a_small_stack.spawn(|| {
    let i = Var::named(&mut names, &nm("i"), Span::new(0, 1)).expect("a name");
    let i = Var::named(&mut names, &nm("i"), Span::new(0, 1)).expect("a name");
    let i = Var::named(&mut names, &nm("i"), Span::new(0, 1)).expect("a name");
    let id_of = |n: crate::names::NameRef<'static>| {
    let id_of = |n: crate::names::NameRef<'static>| {
    let id_of = |n: crate::names::NameRef<'static>| {
    let ids: Vec<u32> = (built.scoped().modules.iter())
    let implicit = LamBind::Implicit {
    let inner = scoped(ScopedKind::Ruleset {
    let inner_text = group("Ruleset { name: TokIx(1), list: TmRef(2) }");
    let j = Var::named(&mut names, &nm("j"), Span::new(2, 3)).expect("a name");
    let key = GroupKey::begin(names.toks(), &name_of, b"", unlimited);
    let key = |g: &Built<'static>| {
    let key = |g: &Built<'static>| {
    let key = |g: &Built<'static>| {
    let key = |group: &Built<'static>| {
    let keys = built.each_ref().map(|group| {
    let kind = |r: Result<Built<'static>, Misuse>| r.expect_err("refused").kind;
    let l = Level::Max(
    let l = Level::Max(
    let labels = [
    let leaf = |k: usize| {
    let leaf = || Box::new(Cof::Eq(Dim::Zero, Dim::One));
    let let_n = names.name(&nm("let"), word("let", 0)).expect("a name");
    let level = names.name(&nm("j"), Span::new(2, 3)).expect("a name");
    let likeness = |g: &Built<'static>| {
    let likeness = |g: &Built<'static>| {
    let likeness = |g: &Built<'static>| {
    let line = line!() + 1;
    let list = g.global(ast::GlobalId(1), at);
    let lists: [&[_]; 3] = [&[bare(x)], &[bare(x), renamed], &[bare(x), bare(z)]];
    let m = build::mutual(&[], vec![block], false).expect_err("a block in a block");
    let m = build::mutual(&[], vec![data().derives_nothing()], false).expect_err("of a member");
    let m = clean.function(x, ty).expect_err("refused");
    let m = g.function(x, ty).expect_err("refused");
    let m = header(128).expect("no number");
    let m = plain
    let m = refused(g, ty).to_string();
    let m = refused(g, ty);
    let m = refused(g, ty);
    let m = refused(g, ty);
    let m = refused(g, ty);
    let made = (
    let made = made();
    let made_up =
    let member = g.function(z, ty).expect("no misuse");
    let mods: Vec<&Module<'static>> = g.modules.iter().map(|(id, _, _)| &blocks[id]).collect();
    let mut ast = Ast::default();
    let mut b = Builder::alone(antt_terms::StackBudget::UNLIMITED);
    let mut b = Builder::alone(antt_terms::StackBudget::UNLIMITED);
    let mut b = Builder::alone(antt_terms::StackBudget::UNLIMITED);
    let mut b = Builder::alone(antt_terms::StackBudget::UNLIMITED);
    let mut b = Builder::alone(antt_terms::StackBudget::UNLIMITED);
    let mut b = Builder::alone(antt_terms::StackBudget::UNLIMITED);
    let mut b = Builder::alone(antt_terms::StackBudget::UNLIMITED);
    let mut b = Builder::alone(antt_terms::StackBudget::UNLIMITED);
    let mut b = Builder::alone(antt_terms::StackBudget::UNLIMITED);
    let mut b = Builder::alone(antt_terms::StackBudget::UNLIMITED);
    let mut b = Builder::alone(antt_terms::StackBudget::UNLIMITED);
    let mut b = Builder::alone(antt_terms::StackBudget::UNLIMITED);
    let mut b = Builder::alone(antt_terms::StackBudget::UNLIMITED);
    let mut b = Builder::alone(antt_terms::StackBudget::UNLIMITED);
    let mut b = Builder::alone(antt_terms::StackBudget::UNLIMITED);
    let mut b = entry.builder();
    let mut b = entry.builder();
    let mut b = entry.builder();
    let mut b = entry.builder();
    let mut b = entry.builder();
    let mut big = b.group(&[], &[]);
    let mut built = |label: NameRef<'static>, nested: bool, in_a_let: bool| {
    let mut built = |label: Var<'static>, record: bool| {
    let mut built = |which: u8| {
    let mut built = |which: u8| {
    let mut clean = b.group(&[], &[]);
    let mut data = || {
    let mut dirty = b.group(&[], &[]);
    let mut elsewhere = b.group(&[], &[]);
    let mut entry = Entry::open(
    let mut entry = Entry::open(
    let mut entry = Entry::open(
    let mut entry = Entry::open("M", &[], &mut NoModules, opts).expect("opens");
    let mut entry = Entry::open("M", &[], &mut NoModules, opts).expect("opens");
    let mut files: Vec<std::path::PathBuf> = Vec::new();
    let mut files: Vec<std::path::PathBuf> = Vec::new();
    let mut foreign_ty = big.interval(at);
    let mut g = b.group(&[], &[&first, &third]);
    let mut g = b.group(&[], &[]);
    let mut g = b.group(&[], &[]);
    let mut g = b.group(&[], &[]);
    let mut g = b.group(&[], &[]);
    let mut g = b.group(&[], &[]);
    let mut g = b.group(&[], &[]);
    let mut g = b.group(&[], &[]);
    let mut g = b.group(&[], &[]);
    let mut g = b.group(&[], &[]);
    let mut g = b.group(&[], &[]);
    let mut g = b.group(&[], &[]);
    let mut g = b.group(&[], &[]);
    let mut g = b.group(&[], &[]);
    let mut g = b.group(&[], &[]);
    let mut g = b.group(&[], &[]);
    let mut g = b.group(&[], &[]);
    let mut g = b.group(&[], &[]);
    let mut g = b.group(&[], &[]);
    let mut g = b.group(&[], &[]);
    let mut g = b.group(&[], &[]);
    let mut g = b.group(&[], &[]);
    let mut g = b.group(&[], &[]);
    let mut g = b.group(&[], &[]);
    let mut g = b.group(&[], &[]);
    let mut g = b.group(&[], &[]);
    let mut g = b.group(&[], &[]);
    let mut g = b.group(&[], &[]);
    let mut g = b.group(&[], &[]);
    let mut g = b.group(&[], &[]);
    let mut g = b.group(&[], &[]);
    let mut g = b.group(&[], &[]);
    let mut g = b.group(&[], &[]);
    let mut g = leaf(0);
    let mut gr = b.group(&names_of(names, &g.levels), &mods);
    let mut lev = 0usize;
    let mut memo = vec![None; g.ast.len()];
    let mut names = NameTable::unbranded("");
    let mut names = NameTable::unbranded("");
    let mut names = NameTable::unbranded(src);
    let mut names = NameTable::unbranded(src);
    let mut names = NameTable::unbranded(src);
    let mut names = NameTable::unbranded(src);
    let mut names = NameTable::unbranded(src);
    let mut names = NameTable::unbranded(src);
    let mut names = NameTable::unbranded(src);
    let mut names = NameTable::unbranded(src);
    let mut new = Ast::default();
    let mut numbers = vec![one.number(), other.number()];
    let mut open = |record, list: &[build::Opened<'static>], defines: Option<NameRef<'static>>| {
    let mut opts = CheckOptions::on(antt_terms::StackBudget::UNLIMITED);
    let mut other = b.group(&[], &[]);
    let mut out = g.clone();
    let mut scope = read(src.join("scope.rs"));
    let mut small = b.group(&[], &[]);
    let mut unhelped = |axiom: bool| {
    let mut unlimited = Builder::alone(antt_terms::StackBudget::UNLIMITED);
    let n = match made {
    let n = Names::new();
    let n = Names::new();
    let n = Names::new();
    let n_at = nth(&format!("{v})"), 0);
    let n_at = Span::new(n_at.start as usize, n_at.start as usize + v.len());
    let name = |k| TuplePat::Name(tok(k));
    let name_of = |_: ast::GlobalId| -> std::sync::Arc<str> { "".into() };
    let name_of = |_: ast::GlobalId| -> std::sync::Arc<str> { "".into() };
    let name_of = |_: ast::GlobalId| -> std::sync::Arc<str> { "".into() };
    let name_of = |_: ast::GlobalId| -> std::sync::Arc<str> { "".into() };
    let name_of = |_: ast::GlobalId| -> std::sync::Arc<str> { "".into() };
    let name_of = |_: ast::GlobalId| -> std::sync::Arc<str> { "".into() };
    let name_of = |_: ast::GlobalId| -> std::sync::Arc<str> { "".into() };
    let named = |(field, name)| crate::scope::OpenedName {
    let nameless = Bind::Domain {
    let names: NameTable<'_, 'static> = NameTable::from_toks(crate::scope::Toks::new(src, &toks));
    let names: NameTable<'_, 'static> = NameTable::from_toks(crate::scope::Toks::new(src, &toks));
    let names: NameTable<'_, 'static> = NameTable::from_toks(crate::scope::Toks::new(src, &toks));
    let nest = move |b: &mut Builder<'static>, levels: u32| -> Result<(), Misuse> {
    let next = std::sync::atomic::AtomicUsize::new(0);
    let nn = names
    let nn = names.name(&nm("N"), nth("N", 0)).expect("a name");
    let nothing = dirty.cof_or(p, q, at);
    let nth = |pat: &str, n: usize| -> Span {
    let nth = |pat: &str, n: usize| -> Span {
    let num = |n| Box::new(Level::Num(n));
    let off: Vec<String> = (pinned.iter())
    let on_a_small_stack = std::thread::Builder::new().stack_size(256 << 10);
    let on_a_small_stack = std::thread::Builder::new().stack_size(256 << 10);
    let on_a_small_stack = std::thread::Builder::new().stack_size(256 << 10);
    let on_a_small_stack = std::thread::Builder::new().stack_size(256 << 10);
    let on_a_small_stack = std::thread::Builder::new().stack_size(256 << 10);
    let on_a_small_stack = std::thread::Builder::new().stack_size(256 << 10);
    let on_this_stack = std::thread::Builder::new().stack_size(STACK);
    let one = g.times(
    let open = ScopedKind::Open {
    let open = |record, openee, name| opening(record, openee, &[(name, name)], None);
    let openee = g.global(record, at);
    let openee = g.global(record, at);
    let opening = |record, openee, names: &[(u32, u32)], defines| ScopedKind::Open {
    let opts = CheckOptions::on(antt_terms::StackBudget::UNLIMITED);
    let out = entry.submit(&names, &built);
    let out = entry.submit(&names, &built);
    let out = entry.submit(&names, &built);
    let out = entry.submit(&names, &built);
    let out = entry.submit(&names, &built);
    let out = entry.submit(&names, &data);
    let out = entry.submit(&names, &data);
    let out = entry.submit(&names, &data);
    let owner = build::Identity::new();
    let p = ast::Pat::Hyp(TokIx(0), TokIx(1));
    let p = Pat::Con {
    let pat = g.pat_con(PatHead::Con(vec![let_id]), Vec::new(), word("let", 1));
    let patterns = ClauseLhs::Patterns {
    let pinned: &[(&str, &str, &str, usize)] = &[
    let plain = b.group(&[], &[]);
    let plus_n = names
    let pr = names.name(&nm("pr"), nth("pr", 0)).expect("a name");
    let pr = names.name(&nm("pr_1"), word("pr_1", 0)).expect("a name");
    let products = labels.map(|label| built(label, false));
    let r = g.global(n_id, nth("N", 6));
    let r = g.global(n_id, word("in_0_t", 6));
    let r = g.global(ty_id, word("in", 3));
    let raw = |w: &str| -> Span {
    let re = Re {
    let read = |file: std::path::PathBuf| std::fs::read_to_string(file).expect("a source file");
    let record = entry.submit(&names, &built).minted[0].1;
    let record = g.record(n.f, vec![param], ty).expect("a record");
    let records = labels.map(|label| built(label, true));
    let refused = crate::elab::error::ElabError::from(refused);
    let refused = crate::scope::ScopeError::from(crate::plugin::Refusal::from(m));
    let refused = |g: Group<'static>, ty: Node| g.function(x, ty).expect_err("refused");
    let renamed = build::Opened { field: y, name: z };
    let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    let ruleset = |name, list| ScopedKind::Ruleset { name, list };
    let run = on_this_stack.spawn(|| {
    let said = crate::scope::Sealing {
    let said = said.join("\n");
    let said: Vec<_> = out.reports.iter().map(|d| d.status).collect();
    let said: Vec<String> = (decl("f").errors.iter())
    let scope = &*scope;
    let scoped = |k: usize, kind: ScopedKind| {
    let ScopedKind::Open { names: held, .. } = &two.scoped().kind else {
    let share = owner.clone();
    let side_by_side = |g: &mut Group<'static>| {
    let side_by_side: [(&str, Option<NoKey>); 5] = [
    let src = "_x f";
    let src = "abbrev id : (A : Type 0) → A → A\nid A x = x\n";
    let src = "data in_0_t : Type 0 where\n  n_0 : in_0_t\n  up_in_1 : (x_0 : in_0_t) → in_0_t\nabbrev pr_1 : in_0_t → in_0_t → in_0_t\npr_1 _ n_0 = n_0\npr_1 _ (up_in_1 x_2) = x_2\n";
    let src = "data ℕ : Type 0 where\n  zero : ℕ\n\n\
    let src = "enum in { let, count_plus(in) }\nfn f(x: in) -> in { match x { let => let } }\n";
    let src = "f go l x";
    let src = "i j f";
    let src = "i j x _";
    let src = "i j x _";
    let src = "t x y z w";
    let src = "t x y z";
    let src = "t x y";
    let src = "x y z";
    let src = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("src");
    let src = text.as_str();
    let stray = g.ruleset(z, list).expect_err("refused").kind;
    let suc_n = names
    let suc_n = names.name(&nm("suc"), nth("suc", 0)).expect("a name");
    let suc_pat = g.pat_con(
    let suc_pat = g.pat_con(
    let t = ast::TuplePat::Name(TokIx(0));
    let t = clean.prf(nothing, at);
    let t = g.cof(all, at);
    let t = g.lam(vec![implicit], body, at);
    let t = g.lam(vec![LamBind::Name(blank.var())], body, at);
    let t = g.lam(vec![LamBind::TypedAgain { name: i }], body, at);
    let t = g.pi(vec![Bind::Again { name: i }], cod, at);
    let t = g.pi(vec![Bind::Named { name, kind, ty }], cod, at);
    let t = g.pi(vec![nameless], cod, at);
    let t = g.times(components, at);
    let t = g.vin([r, a2, stray], at);
    let t = names.name(&nm("x"), Span::new(0, 1)).expect("a name");
    let t = TokIx(0);
    let t = TokIx;
    let t = TuplePat::Tuple(vec![
    let t0 = g.sibling(nn, nth("N", 1));
    let t0 = g.sibling(nn, word("in_0_t", 1));
    let t0 = g.sibling(ty_n, word("let", 0));
    let text = "Joined(Joined(Eq(End(TokIx(0)), TokIx(1), Var(TokIx(2))), TokIx(3), Var(TokIx(4))), TokIx(5), \
    let text = "Max(Plus(Var(TokIx(0)), TokIx(1), TokIx(2)), TokIx(3), \
    let text = format!(
    let third = header(&mut b, j);
    let toks = crate::token::lex(src).expect("lexes");
    let toks = crate::token::lex(src).expect("lexes");
    let toks = crate::token::lex(src).expect("lexes");
    let toks = |n: &crate::scope::OpenedName| (n.field, n.name);
    let ty = clean.interval(at);
    let ty = g.interval(at);
    let ty = g.interval(at);
    let ty = g.interval(at);
    let ty = g.interval(at);
    let ty = g.interval(at);
    let ty = g.interval(at);
    let ty = g.interval(at);
    let ty = g.interval(at);
    let ty = g.interval(at);
    let ty = g.interval(at);
    let ty = g.interval(at);
    let ty = g.interval(at);
    let ty = g.interval(at);
    let ty = g.interval(at);
    let ty = g.interval(at);
    let ty = g.interval(at);
    let ty = g.interval(at);
    let ty = g.pi(
    let ty = g.pi(
    let ty = g.pi(
    let ty = g.pi(vec![index], cod, at);
    let ty = g.universe(build::Level::num(0), at);
    let ty = g.universe(build::Level::num(1), at);
    let ty = g1.interval(at);
    let ty = g1.interval(at);
    let ty_n = names.name(&nm("in"), word("in", 0)).expect("a name");
    let type0 = g.universe(build::Level::num(0), nth("Type 0", 0));
    let type0 = g.universe(build::Level::num(0), raw("Type 0"));
    let type0 = g.universe(build::Level::num(0), word("enum", 0));
    let under_y = g.open_record(None, value, &[]).expect("closes");
    let unlimited = antt_terms::StackBudget::UNLIMITED;
    let unlimited = antt_terms::StackBudget::UNLIMITED;
    let unlimited = antt_terms::StackBudget::UNLIMITED;
    let unlimited = antt_terms::StackBudget::UNLIMITED;
    let unlimited = antt_terms::StackBudget::UNLIMITED;
    let uses: [(&str, Use); 4] = [
    let value = g.global(ast::GlobalId(1), at);
    let var = |k| Box::new(Cof::Var(ast::BinderId::at(Span::new(k, k + 1))));
    let whole = Span::new(0, src.len());
    let why = crate::scope::ScopeError {
    let with_no_name = lists.map(|list| open(None, list, None).expect("closes"));
    let word = |w: &str, n: usize| -> Span {
    let word = |w: &str, n: usize| -> Span {
    let workers = match cache {
    let x = ast::BinderId::at(at);
    let x = names.name(&nm("x"), Span::new(0, 1)).expect("a name");
    let x = names.name(&nm("x"), Span::new(0, 1)).expect("a name");
    let x = names.name(&nm("x"), Span::new(0, 1)).expect("a name");
    let x = names.name(&nm("x"), Span::new(4, 5)).expect("a name");
    let x = names.name(&nm("x"), Span::new(4, 5)).expect("a name");
    let x = Var::named(&mut names, &nm("_x"), Span::new(0, 2)).expect("a name");
    let x = Var::named(&mut names, &nm("x_2"), word("x_2", 0)).expect("a name");
    let x = |k| Pat::Var(tok(k));
    let y = Var::named(&mut names, &nm("y"), Span::new(2, 3)).expect("a name");
    let z = names.name(&nm("z"), Span::new(4, 5)).expect("a name");
    let z = names.name(&nm("z"), Span::new(4, 5)).expect("a name");
    let z = names.name(&nm("z"), Span::new(4, 5)).expect("a name");
    let z = names.name(&nm("z"), Span::new(4, 5)).expect("a name");
    let zero_n = names.name(&nm("n_0"), word("n_0", 0)).expect("a name");
    let zero_n = names.name(&nm("zero"), nth("zero", 0)).expect("a name");
    let zero_pat = g.pat_con(PatHead::Con(vec![zero_id]), Vec::new(), nth("zero", 1));
    let zero_pat = g.pat_con(PatHead::Con(vec![zero_id]), Vec::new(), word("n_0", 1));
    LetBind, Lhs, Misuse, MisuseKind, Module, Node, OpHead, Pat, PatHead, Tube, TuplePattern, Var,
    made
    match &g.kind {
    match &g.kind {
    match &g.kind {
    mut files: Vec<std::path::PathBuf>,
    mut gr: Group<'static>,
    Named,
    names: &'n NameTable<'s, 'static>,
    names: &NameTable<'_, 'static>,
    names: &NameTable<'_, 'static>,
    names: &NameTable<'_, 'static>,
    nest(&mut unlimited, build::WHERE_DEPTH_LIMIT + 1).expect("an unlimited budget bounds nothing");
    numbers.dedup();
    numbers.push(g.app(one, Argument::Explicit(other), at).number());
    numbers.sort_unstable();
    Ok(())
    One,
    OneRange,
    opts.allow_holes = true;
    out
    out.ast = new;
    pub free: Vec<Span>,
    pub given: crate::hash::Map<Span, Span>,
    pub how: AtTickets,
    pub in_a_block: bool,
    pub kept: u32,
    pub moved: usize,
    pub one: Span,
    pub(super) static TICKETS: std::cell::RefCell<Option<Pool>> = const { std::cell::RefCell::new(None) };
    Ranges,
    re: &Re<'_, '_, '_>,
    re: &Re<'_, '_, '_>,
    RecordDecl {
    run.expect("a thread").join().expect("no panic");
    Scoped {
    self, ArgPat, Argument, Bind, Builder, Case, Coe, Com, Face, Group, Hcom, LamBind, Let,
    small.clause(Lhs::Alias, body, Vec::new(), at);
    src: &'a Ast,
    std::thread::scope(|scope| {
    table: NameTable<'s, 'static>,
    TICKETS.with_borrow_mut(|pool| match pool {
    TICKETS.with_borrow_mut(|pool| pool.iter_mut().for_each(|pool| pool.kept += by));
    TICKETS.with_borrow_mut(|pool| pool.iter_mut().for_each(|pool| pool.kept -= by));
    TICKETS.with_borrow_mut(|pool| {
    toks.iter().map(|t| names.of_token(*t)).collect()
    trees_over((p, t, ast::Level::Param(1), ast::Cof::Var(at)), deep)
    twin: Option<&'a Twin>,
    twin: Option<&Twin>,
    type Form = fn(&mut Group<'static>, Var<'static>, Var<'static>, Node, Span) -> Node;
    type Former = fn(&mut Group<'static>, Coe<'static>, Span) -> Node;
    type Use = fn(&mut Group<'static>, Var<'static>, Span) -> Node;
    use antt_terms::StackBudget;
    use ast::{ArgPat, Cof, Dim, Level, Pat, PatHead, TuplePat};
    use ast::{ArgPat, Cof, Dim, Level, Pat, PatHead, TuplePat};
    use ast::{ArgPat, Cof, Dim, Level, Pat, TuplePat};
    use crate::cst::{Cof, Dim, Level};
    use crate::cst::{Cof, Level};
    use crate::session::entry::Entry;
    use crate::session::entry::Entry;
    use crate::session::entry::Entry;
    use crate::session::entry::Entry;
    use crate::session::entry::Entry;
    use crate::session::entry::Entry;
    use crate::session::entry::{Entry, Submitted};
    use crate::session::{CheckOptions, NoModules, Status, entry::Entry};
    use crate::session::{CheckOptions, NoModules, Status};
    use crate::session::{CheckOptions, NoModules, Status};
    use crate::session::{CheckOptions, NoModules, Status};
    use crate::session::{CheckOptions, NoModules, Status};
    use crate::session::{CheckOptions, NoModules};
    use crate::session::{CheckOptions, NoModules};
    use crate::session::{CheckOptions, NoModules};
    w: Var<'static>,
    x: Var<'static>,
    y: Var<'static>,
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
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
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
    });
    });
    });
    });
    });
    });
    });
    });
    });
    });
    });
    });
    });
    });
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
    };
    };
    };
    };
#[derive(Clone, Copy, PartialEq, Debug)]
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[derive(Default)]
#[ignore = "a minute or more: devloop.sh runs it without --landing"]
#[ignore = "about 48 minutes: run by name when build.rs or the scoped tree changes"]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
) -> (usize, usize, usize) {
) -> Result<(), Misuse> {
) -> Result<Built<'static>, Misuse> {
) -> Result<Built<'static>, Misuse> {
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! checker makes of a text is built again through the builder's public formers and must come out
//! scope checker's own. Whatever the builder cannot express shows here at once.
//! the same tree, and a module checked with the rebuilt groups must be reported as it is with the
//! The surface builder (src/build.rs) held against antt's own scope checker: every group the scope
/// (`cargo test -p antt-elab --lib -- --ignored every_group_of_the_ported`).
/// (No builder puts a `mutual` block in a `where` block: put together by hand.)
/// (refused past it and not at it), and none under an unlimited one, which bounds nothing (antt's
/// [`trees`] with these four at the bottom.
/// `+` and `⊔` are the signs of level expressions: a group with a level parameter so named is rejected,
/// `data N`, and `pr : N → N → N` by the clauses `pr _ zero = zero` and `pr _ (suc v) = v`, handed over through the builder, with `v` the name of
/// `Entry::submit` checks a group by recursion on its caller's stack. Called with little of the
/// `g` built again through the builder's formers.
/// `g` with its arena in a fixed order (each root's nodes after their children, the roots in the
/// `mod _` blocks are numbered 0, 1, 2 … in the order their header groups are BEGUN, whatever
/// `placed(`) say what it still writes directly, or hands on as a raw reference (`close_group(` is kept at 0: nothing closes raw). The numbers are EXACT: a step of the move lowers them in the same change, and a
/// `where` blocks nested in one another have a flat cap of their own under a limited stack budget
/// `λ x. 𝕀`
/// A `mutual` block is no member of a `mutual` block: refused where it is made, since nothing counts
/// a `where` block): functions with several clauses and `mutual` blocks, the deep group now first among
/// a binder's name is left out. The name of a `×` type's component is a binder's and no label: two keys, one likeness.
/// A builder with no number left for a block has met a limit, and is told so.
/// A clause `f = body` under `deep` levels, each a `where` block that holds a `mutual` block that holds a function.
/// A copy of each, 200,000 deep, is made on a 256 KiB thread. (The derived `Clone` of any of the
/// A copy of groups 20,000 deep is made on a 256 KiB thread. (The derived `Clone` overflows this
/// A front end may number a clause's binders as it likes. `pr _ (suc n) = n` is built with the variable `n`,
/// A front end's clause binds what it says that it binds: no scope checker reads its names. Where it calls a variable as a constructor of the type
/// A front end's names that antt's own text writes escaped, or reads as an operator's: `in` and `let`
/// A group is copied by a loop too: a copy is equal to what it was made from.
/// A group that a front end builds does not stand in by its signature where its body is refused.
/// A group with an empty arena.
/// A level and a cofibration of the parser's, `deep` levels deep, every variant that nests among them.
/// a level, a cofibration and `where` blocks in one another, each nested far deeper than the thread
/// A pattern, a tuple pattern, a level and a cofibration `deep` levels deep, every variant among
/// a record of two fields, a tuple with the same two parts, and a record with no field. No two have one key or one likeness.
/// A written `_` takes a slot, and nothing can mention it. The builder hands out its variable, for a telescope ([`build::Blank::var`]): each way to use a variable is a
/// aborts the test run.)
/// again, and must say the same.
/// An `open` is closed with its whole list, which has at least one name. The session holds the value's type to each listed field, so each enters the key,
/// An identity is equal to its shares and to nothing else, and while a share lives no new owner is
/// and the third is applied by prefix: this program has no operator notation.
/// and what stays within it is not: a front end has descended nothing, and the walkers over a
/// antt's own scope checker and operator resolver are being moved onto the surface builder in steps:
/// any other here, and reported as they are; in what antt PRINTS the first two are written escaped,
/// anywhere is fine, and a use of a variable that nothing binds is what the session refuses.
/// are reserved words of antt's, `count_plus` is spelled like a closed operator. They are names like
/// as the text's mistake (`refused` stays `None`), in the words antt's own scope checker has for it.
/// binder denotes something once must take the binders in the patterns' order and not in token order. (One
/// blocks of every kind, by name, so that this is seen whatever else the test above reads.
/// budget left, it refuses a deep group whole, as a resource limit and not as the front end's bug.
/// built again through the builder: every rebuilt group is the same tree, and the two runs report
/// cache keys, and antt's own scope checker numbers blocks so); and a header is closed only on a
/// Called near the top of the same stack, it takes the same group. With the budget spent it refuses in the
/// clause whose patterns are all variables is elaborated without the clause compiler and would show nothing.)
/// closed, submitted to the session's entry and admitted; a use made before its binder exists
/// cofibration (two shapes, one under a disjunction with an outer variable used beneath it), so
/// could not be driven, and how many files there were. Without a cache folder no file's run depends
/// crate-private raw doors (every `raw_` row,
/// Each file driven with and without the builder; how many groups were rebuilt, how many files
/// Each of `all` is equal to its own copy and to the copy of no other.
/// elaborated once and loaded from their checked form after that (the module driven is itself
/// every declaration alike.
/// Every surface fixture and library module, scoped by antt's own scope checker and submitted
/// For a rebuilding in which each λ's plain binder, each `let`'s, each explicit named binder of a Π and each variable of an explicit
/// for any of the five overflows this thread, which ends the test run.)
/// For each form of a term that binds `x`: a λ in `x`'s scope may bind another occurrence, `y`, and
/// four overflows this thread, which aborts the test run.)
/// four times as long as any other test of this crate that runs by default. With a cache folder they
/// front end's text and the Rust call, and only the closer reports it.
/// given the same one, though the first owner is gone and its memory could be given out again.
/// go one after another, since there a file is meant to find its imports checked by the files before it.
/// group begun as one.
/// group by group to the session's entry, once as the scope checker made each group and once
/// Groups in one another, `deep` levels deep, put together by hand (no builder puts a `mutual` block in
/// has frames for, and a closed group that holds such a pattern. (The drop that the compiler writes
/// held a misuse stands for nothing, and placing it in a CLEAN group is refused there too; a node
/// holds the spelling, such as the `struct`'s own declaration, counts too, so not every row can
/// How [`pr_is_built`] makes the second clause's variable.
/// how deep blocks nest in one another.
/// it is written at all, have two keys and two likenesses.
/// it when the move is done.
/// its neighbors, now last, now between two.
/// lent to antt's scope checker.
/// made from its codomain outward and its clause's body before its patterns, the group is
/// may not bind `x` again.
/// modules import one another deeply, so the runs share a cache directory: a module's imports are
/// More of the builder's refusals. A comment in the body says what each is.
/// more. antt takes a plug-in's misuse off a host's group, and the host goes on with the group. So here
/// must agree on.
/// Names with a part that is a numeral or a reserved word, handed over by a front end: a data type
/// Nesting past what the checking thread's stack can follow is refused where the node is made,
/// never cached, so each is scoped, rebuilt and elaborated in full both times). 48 minutes: not part of every run; run it by name when `build.rs` or the scoped tree changes
/// new direct construction shows as a rise. A change detector over source text, by design: delete
/// no name is brought twice.
/// of another builder's first group is refused by this builder's first group, whether its place is
/// on another's, so they are driven at most 16 at a time: one after another they took seven minutes,
/// once and every group of its body is given it.
/// One occurrence binds as often as a front end likes where no binder stands in another's scope.
/// order the group lists them) and nodes no root reaches dropped: what two makers of the same tree
/// other groups are made between and whether or not a header is then closed (the number goes into
/// own front end, which probes the stack as it goes, has no such cap); and a nest made under an
/// past this group's nodes or among them; and the Rust call a misuse records is the front end's,
/// pattern is GENERATED, with the written name as its hint: the variable made for each written binder.
/// reach zero). The scope checker owns a builder, and the rows that name the builder's
/// same words even a group whose name another table made: it indexes no token that it has not checked.
/// scoped tree do not probe.
/// scoping fault at that one, though its binder is in force.
/// So are a group, its kind and a clause.
/// So do the labels of an annotated record's pattern, and whether it is a record's or a tuple's. Five binders with one type: two records that differ in a label alone,
/// So for a name that it gives. Not for a binder that it generates: no text names that, and nobody chose its hint as a name.
/// so named, with such constructors and a named field, and a function by clauses, all admitted under
/// spellings by which the two still construct a piece of a scoped tree directly, each with
/// submitted). The walk that takes a group's cache key also reads a repeated binder's shared type
/// that `cof_forall` and the registration of its binder where the cofibration is placed run.
/// that call nor any after it was made.
/// that the variable is matched at, `pr _ (suc zero) = zero`, the clause is admitted, and the warning stands at the variable.
/// The builder used as a front end uses it, bottom-up: the polymorphic identity's signature is
/// The clauses, constructor lines, fields and the rest of `g` put into `gr` (its closer follows).
/// The four are compared by loops: two that differ in a variant, a field or a length are not equal.
/// The four are copied by loops: a copy is equal to what it was made from.
/// The four, 200,000 deep, and `where` blocks 20,000 deep in one another are compared and printed on a 256 KiB
/// The function's clauses need a split, so they go through the clause compiler, whose check that every
/// The labels of a record type with no name are a part of the type. So two groups that differ in a label alone have two keys, and two likenesses, where
/// The labels of a record's pattern say which field each part is. So two groups that differ in a pattern's label alone have two keys and two likenesses.
/// The level names of `g` that its module blocks do not account for, as name occurrences.
/// The loops print what the derived `Debug` prints for `{:?}`, and `{:#?}` prints the same one line.
/// The loops print what the derived `Debug` prints, and a copy has every token in its place.
/// the misuse is taken off after each refused call, and the group then closes as one on which neither
/// The module blocks built so far, by the scope checker's number for each: a block's header is built
/// the names as spelled.
/// The names of the tests below: `x` at byte 0, which is bound again, and others.
/// the number of source lines that hold it today (whole-line comments aside; a line that merely
/// The parser's own trees of levels and cofibrations are freed by loops too.
/// The same over the three ported libraries, the largest body of realistic antt there is. Their
/// the second clause's variable, or its hint. Returns the text that the places are of, and the report of `pr`.
/// The session holds the list of an `open` to what `Entry::term` holds a `GuestOpen`'s to: each entry names a field of the record, and
/// The tickets of a rebuilding that places what it builds at tickets.
/// The type of an annotated pattern after a λ is held to the function's domain. So two groups that differ in that type alone, or in whether
/// them, each level now in a first place of the next, now in a last.
/// these are the main
/// They are copied and printed by loops. (The derived `Clone` and `Debug` of either overflow this thread, which
/// thread, which aborts the test run.)
/// thread. (The derived `==` and `Debug` of any of the five overflow this thread, which aborts the test run.)
/// Three groups that differ only in which coercion they hold are three trees with three keys.
/// through `v`/`vin`/`vproj` too.
/// unlimited builder is refused by a limited builder's group that is given it, also while that group is
/// What `made` builds keeps its places in the text, if `keep`.
/// What a `mutual` block says of unfolding goes through the builder too (`build::mutual_with`): the two fixtures that hold
/// What a call is refused for does not stay in the group, and a group that holds a misuse takes nothing
/// What a declaration binds has its scope too: a clause's patterns over the body and the
/// What a front end holds outside a group's arena is freed in constant stack: a pattern, a tuple pattern,
/// What no fixture or library module writes, replayed from a text of its own: a `∀` in a
/// What stands outside any one group: a cofibration, level or pattern made by a group that already
/// What the builder refuses as nodes are made: the first misuse sticks, with the place in the
/// What the session's walk says of a finished group (`check_group` asks it of every group
/// Where a rebuilding places what it builds, if not where the text has it ([`moved`]).
/// Where the rebuilding places what the text has at `at`.
/// where-functions, a field over the later fields, parameters and enclosing blocks over all.
/// Whether the builder can say `g`.
/// which stands later in the patterns, made BEFORE the clause's blank, so the blank has the greater token.
/// with the groups that it stands in.
abbrev allFace : (i : 𝕀) → [ ∀ j. (i = 0 ∨ j = 1) ] → ℕ\nallFace i = zero\n\n\
abbrev allFace2 : (i : 𝕀) (k : 𝕀) → [ (k = 0) ∨ (∀ j. (i = j ∨ k = 1)) ] → ℕ\nallFace2 i k = zero\n";
const UNDER_ITSELF: Option<NoKey> = Some(NoKey::BoundUnderItself(Span { start: 0, end: 1 }));
enum Made {
fn a_builder_with_no_number_for_a_block_has_met_a_limit() {
fn a_built_clauses_variable_that_is_spelled_like_a_constructor_draws_the_warning() {
fn a_built_group_that_is_refused_does_not_stand_in() {
fn a_clauses_binders_may_be_numbered_in_any_order() {
fn a_copy_of_groups_in_one_another_is_equal_to_them() {
fn a_copy_of_what_nests_is_equal_to_it() {
fn a_forall_in_a_cofibration_is_rebuilt_the_same() {
fn a_front_ends_reserved_words_and_operator_spellings_are_plain_names() {
fn a_function_built_bottom_up_is_admitted() {
fn a_group_differs_from_what_differs_from_it_in_one_place() {
fn a_group_submitted_with_little_stack_left_is_refused_for_its_depth() {
fn a_label_of_a_record_type_enters_the_key_and_the_likeness() {
fn a_label_of_a_records_pattern_enters_the_key_and_the_likeness() {
fn a_level_parameter_is_not_named_like_a_sign_of_level_expressions() {
fn a_misuse_sticks_and_the_closer_reports_it() {
fn a_mutual_block_in_a_mutual_block_is_refused_where_it_is_made() {
fn an_identity_is_no_later_owners() {
fn an_occurrence_binds_again_outside_its_own_scope() {
fn an_open_holds_its_whole_list_and_its_key_each_field() {
fn close(
fn data(name: TokIx) -> DataDecl {
fn direct_constructions_in_the_scope_checker_are_counted() {
fn each_differs<T: Clone + PartialEq + std::fmt::Debug>(all: &[T]) {
fn every_group_of_the_fixtures_and_the_library_is_rebuilt_the_same() {
fn every_group_of_the_ported_libraries_is_rebuilt_the_same() {
fn explicit(g: &mut Group<'static>, name: Var<'static>, at: Span) -> Bind<'static> {
fn group_into(
fn groups(deep: usize) -> Scoped {
fn groups_in_one_another_are_copied_on_a_small_stack() {
fn kept_in_the_text<T>(keep: bool, made: impl FnOnce() -> T) -> T {
fn lam_over(g: &mut Group<'static>, x: Var<'static>, at: Span) -> Node {
fn module_blocks_are_numbered_in_the_order_their_headers_are_begun() {
fn more_misuses_are_refused() {
fn moved(at: Span) -> Span {
fn names_of(names: &NameTable<'_, 'static>, toks: &[TokIx]) -> Vec<NameRef<'static>> {
fn names_with_parts_that_are_not_names_go_through_the_builder() {
fn nesting_deeper_than_the_stack_allows_is_refused() {
fn no_form_of_a_term_binds_an_occurrence_again_in_its_own_scope() {
fn no_part_of_a_declaration_binds_an_occurrence_again_in_its_own_scope() {
fn no_use_of_a_variable_may_be_of_a_written_underscore() {
fn parsers_trees(deep: usize) -> (crate::cst::Level, crate::cst::Cof) {
fn pr_is_built(v: &str, made: Made) -> (String, crate::session::DeclReport) {
fn record(name: TokIx) -> RecordDecl {
fn replay_all(
fn scoped(kind: ScopedKind) -> Scoped {
fn scoping_fault(names: &NameTable<'_, 'static>, group: &Built<'static>) -> Option<NoKey> {
fn that_nothing_is_derived_is_said_of_a_block() {
fn the_labels_of_an_annotated_pattern_enter_the_key_and_the_likeness() {
fn the_list_of_an_open_is_checked_at_submit() {
fn the_nodes_of_a_group_have_different_numbers() {
fn the_parsers_trees_are_copied_and_printed_on_a_small_stack() {
fn the_parsers_trees_are_freed_on_a_small_stack() {
fn the_parsers_trees_are_printed_as_the_derived_debug_prints_them() {
fn the_type_of_an_annotated_pattern_enters_the_key_and_the_likeness() {
fn tiny() -> (&'static str, NameTable<'static, 'static>) {
fn trees(deep: usize) -> Trees {
fn trees_over((mut p, mut t, mut l, mut c): Trees, deep: usize) -> Trees {
fn what_a_block_says_of_unfolding_is_rebuilt_the_same() {
fn what_a_call_is_refused_for_does_not_stay_in_the_group() {
fn what_belongs_to_no_group_cannot_carry_a_misuse_into_a_clean_one() {
fn what_nests_deep_is_compared_and_printed_on_a_small_stack() {
fn what_nests_deep_is_copied_on_a_small_stack() {
fn what_nests_deep_is_freed_on_a_small_stack() {
fn what_nests_differs_from_what_differs_from_it_in_one_place() {
fn what_nests_is_printed_as_the_derived_debug_prints_it() {
fn where_blocks_nest_to_a_cap_under_a_limited_budget_only() {
fn wheres(deep: usize, body: TmRef) -> Clause {
fn which_coercion_a_group_holds_enters_its_key() {
impl Names<'_> {
impl Re<'_, '_, '_> {
pub(super) enum AtTickets {
pub(super) fn canon(g: &Scoped) -> Scoped {
pub(super) fn expressible(g: &Scoped) -> bool {
pub(super) fn rebuild(
pub(super) struct Pool {
pub(super) struct Twin(std::cell::RefCell<crate::hash::Map<ast::BinderId, Var<'static>>>);
pub(super) type Blocks = crate::hash::Map<crate::scope::ModuleId, Module<'static>>;
struct Names<'s> {
struct Re<'a, 'n, 's> {
thread_local! {
type Trees = (ast::Pat, ast::TuplePat, ast::Level, ast::Cof);
use crate::ast::{self, Ast, Coercion, Tm, TmRef};
use crate::build::{
use crate::incr::key::{GroupKey, NoKey};
use crate::names::{NameRef, NameTable};
use crate::scope::{Clause, ClauseLhs, DataDecl, ModuleId, RecordDecl, Scoped, ScopedKind};
use crate::session::entry::Built;
use crate::span::Span;
use crate::token::TokIx;
use super::clauses_depth::braces;
use super::nm;
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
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
