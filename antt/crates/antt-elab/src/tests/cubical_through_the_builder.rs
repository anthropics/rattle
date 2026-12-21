


























































































































































                                .name(&nm(p.atom().0), p.at())
                                .name(&nm(x), x_at)
                                .names
                                .names
                                .unwrap_or_else(|e| panic!("{e}"))
                                .unwrap_or_else(|e| panic!("{e}"));
                            ArgPat::named(v.name().expect("a written name"), Pat::var(*v))
                            Argument::Levels(n[1..].iter().map(|l| self.level(g, l)).collect())
                            Argument::Named(field, self.term(g, &n[2]))
                            assert_eq!(imp[0].atom().0, "imp");
                            Blank::at(&mut self.names, *at).unwrap_or_else(|e| panic!("{e}")),
                            false => Denotes::Global(*id),
                            front
                            head_parts: vec![name_at],
                            installed.push(r.name.clone());
                            LamBind::Implicit { field, name }
                            LamBind::Typed { name, ty }
                            let (x, x_at) = n[1].atom();
                            let field = name.name().expect("a written name");
                            let field = self
                            let name = self.bind(&imp[1]);
                            let name = self.bind(&t[1]);
                            let ty = self.term(g, &t[2]);
                            pats,
                            t[1..].iter().map(|p| self.tuple_pattern(g, p)).collect(),
                            true => Denotes::Cons(vec![*id]),
                        !done.reports.is_empty() || d[0].atom().0 == "open",
                        "{name}: every group here but an accepted `open` declares something, and is reported"
                        ),
                        ),
                        .collect();
                        .collect();
                        .collect();
                        .collect();
                        .insert(i.spelling.clone(), Denotes::Cons(vec![i.global])),
                        .insert(i.spelling.clone(), Denotes::Global(i.global)),
                        .iter()
                        .map(|e| format!("the session refused the group: {e:?}"));
                        .map(|n| front.names.text(*n).to_string())
                        .map(|p| ArgPat::explicit(self.pat(&mut g, p)))
                        .map(|p| ArgPat::explicit(self.pat(g, p)))
                        .map(|p| {
                        .map(|w| self.where_function(builder, &level_names, w, &mut declared));
                        .name(&nm(cn), c_at)
                        .name(&nm(x), x_at)
                        .names
                        .names
                        .unwrap_or_else(|e| panic!("{e}"));
                        .unwrap_or_else(|e| panic!("{e}"));
                        // (imp x): the implicit argument named x, bound as x
                        // (levels ℓ …): the level arguments
                        // (named x e): an implicit argument, by its name
                        // (the whole error, for its kind and marks, and then its words in one piece)
                        // (tup x y …): the components of a tuple   (: x A): λ (x : A)
                        _ => ArgPat::explicit(Pat::var(*v)),
                        _ => Argument::Explicit(self.term(g, a)),
                        at: c[0].at(),
                        BinderKind::Implicit => {
                        block.unwrap_or_else(|m| panic!("a misuse of the builder: {m}")),
                        body,
                        body,
                        body,
                        c.at(),
                        cap,
                        cap,
                        con,
                        dim,
                        dim,
                        earlier: &packs.iter().map(Vec::as_slice).collect::<Vec<_>>(),
                        from,
                        from,
                        from,
                        front.table.insert(text, denotes);
                        g.op_app(OpHead::Global(ids[0]), vec![l[1].at()], args, at)
                        if done.installed {
                        kind: BinderKind::Cof,
                        kind: BinderKind::Explicit,
                        kind: BinderKind::Explicit,
                        kind: BinderKind::Implicit,
                        let args = l[2..].iter().map(|a| Some(self.term(g, a))).collect();
                        let denotes = match cons.contains(&text) {
                        let errors = (r.errors.iter()).map(|e| format!("{e:?}\n{}", e.words()));
                        let errors: Vec<String> = errors.chain(refused.clone()).collect();
                        let text = front.names.text(*n).to_string();
                        LetBind::Tuple(t[1..].iter().map(|p| self.tuple_pattern(g, p)).collect())
                        levels,
                        Lhs::Patterns {
                        line,
                        line,
                        marker: l[0].at(),
                        marker: l[0].at(),
                        name: self.bind(&l[0]),
                        name: self.bind(&l[1]),
                        out.push((r.name.clone(), r.status, errors.join("\n")));
                        pats,
                        pats.push(ArgPat::explicit(self.pat(&mut g, p)));
                        Sx::Atom(..) => LamBind::Name(self.bind(x)),
                        Sx::Atom(a, at) if a == "_" => LamBind::Anon(
                        Sx::List(imp, _) => {
                        Sx::List(n, _) if matches!(&n[0], Sx::Atom(w, _) if w == "levels") => {
                        Sx::List(n, _) if matches!(&n[0], Sx::Atom(w, _) if w == "named") => {
                        Sx::List(t, _) if t[0].atom().0 == ":" => {
                        Sx::List(t, _) if t[0].atom().0 == "tup" => LamBind::Tuple(
                        to,
                        to,
                        to,
                        tubes,
                        tubes,
                        ty,
                        ty,
                        ty,
                        ty,
                        Vec::new(),
                        whole.push(r);
                        }
                        }
                        }
                        }
                        }
                        }
                        })
                        },
                        };
                    "as-global" => g.global(ids[0], at),
                    "elim" => 2,
                    "elim-with" => 3,
                    "elim-with" => vec![self.term(g, &l[1])],
                    &entry,
                    &found.unwrap_or_else(|why| panic!("{}: {why}", line.module)),
                    (
                    ("0", ..) => g.dim(Dim::ZERO, at),
                    ("1", ..) => g.dim(Dim::ONE, at),
                    ("?", ..) => g.hole(None, None, at),
                    ("_", ..) => g.placeholder(at),
                    ("F", ..) => g.cofibrations(at),
                    ("I", ..) => g.interval(at),
                    ("rw", 1)
                    ("rw⁻¹", 0)
                    (_, _, Some(Denotes::Cons(ids))) => g.constructor_ref(ids, at),
                    (_, _, Some(Denotes::Global(id))) => g.global(id, at),
                    (_, _, Some(Denotes::Sibling(n))) => g.sibling(n, at),
                    (_, _, Some(Denotes::Where(n))) => g.where_ref(n, at),
                    (_, Some(Denotes::Cons(ids))) => OpHead::Con(ids),
                    (_, Some(Denotes::Global(id))) => OpHead::Global(id),
                    (_, Some(Denotes::Sibling(n))) => OpHead::Sibling(n),
                    (_, Some(Denotes::Where(n))) => OpHead::Where(n),
                    (_, Some(x), _) => g.local(x, at),
                    (Some(x), _) => OpHead::Local(x),
                    )
                    );
                    );
                    .0
                    .collect();
                    .collect();
                    .iter()
                    .iter()
                    .last_mut()
                    .map(|q| ArgPat::explicit(self.pat(g, q)))
                    .map(|x| match x {
                    .name(&nm(f), f_at)
                    .name(&nm(x), x_at)
                    .names
                    .names
                    .push(Sx::Atom(src[k..end].into(), Span::new(k, end)));
                    .unwrap()
                    .unwrap_or_else(|e| panic!("{e}"));
                    .unwrap_or_else(|e| panic!("{e}"));
                    // a hole with no name, and a term left for antt to find
                    // what the group declared, for the groups after it
                    _ => 1,
                    _ => None,
                    _ => panic!("{a} is not in scope"),
                    _ => panic!("{f} is not in scope"),
                    _ => Vec::new(),
                    _ => {
                    a.as_str(),
                    assert!(
                    at,
                    at,
                    at,
                    Bind::Domain {
                    Bind::Domain {
                    Bind::Named {
                    Bind::Named {
                    Bind::Named { name, kind, .. } => Some((*name, *kind)),
                    blocks: section.iter().map(|(_, block)| block).collect(),
                    body,
                    cases.push(Case {
                    chars.next_if(|&(_, d)| !d.is_whitespace() && !"();".contains(d))
                    Coe {
                    Com {
                    cons.push(cn.into());
                    continue;
                    end = j + d.len_utf8();
                    Entry::open_recording(home.module, &lines, &mut *modules, opts, records)
                    f = g.app(f, arg, Span::new(at.start as usize, a.at().end as usize));
                    fields.push((field, self.term(g, &f[1])));
                    for (n, id) in &done.minted {
                    for p in cl[0].list() {
                    for r in done.reports {
                    front.levels = levels
                    g.clause(
                    g.clause(lhs, body, wheres.into_iter().collect(), c.at());
                    g.constructor_decl(&[n], cty);
                    g.field_decl(self.bind(&f[0]), fty, None);
                    g.level_max(a, b, *at)
                    Hcom {
                    let (cn, c_at) = c[0].atom();
                    let (x, x_at) = f[0].atom();
                    let arg = match a {
                    let b = self.level(g, &parts[2]);
                    let block = header.module_header(params, d[2].at());
                    let body = self.term(&mut g, &cl[1]);
                    let body = self.term(&mut g, &cl[1]);
                    let body = self.term(g, &c[c.len() - 1]);
                    let built = front.declaration(&mut builder, &around, d, &mut cons);
                    let by_name = params[..keep].iter().map(|(v, kind)| match kind {
                    let c = c.list();
                    let c = c.list();
                    let c = self.cof(g, &l[1]);
                    let cl = c.list();
                    let cl = c.list();
                    let con = self.pat_head(c[0].atom().0);
                    let cty = self.term(&mut g, &c[1]);
                    let d = d.list();
                    let done = entry.submit(&front.names, &built);
                    let f = f.list();
                    let f = f.list();
                    let field = self
                    let fty = self.term(&mut g, &f[1]);
                    let head_parts = vec![name_at];
                    let inner = self.locals.len();
                    let keep = params.len() - cl[0].list().len();
                    let levels: Vec<_> = (d[1].list().iter())
                    let lhs = Lhs::Patterns { pats, head_parts };
                    let mut header = builder.module_group(&levels);
                    let mut pats: Vec<ArgPat<'t>> = by_name.collect();
                    let n = self
                    let name = front.declared_name(d).0.to_string();
                    let next = entry.next_module(d[1].atom().0);
                    let params = front.binders(&mut header, d[2].list());
                    let pats = (c[1..c.len() - 1].iter())
                    let pats = (cl[0].list().iter())
                    let records = Records {
                    let refused = (done.refused.iter())
                    let ty = g.prf(c, l[1].at());
                    let ty = self.term(g, &l[1]);
                    let ty = self.term(g, &l[1]);
                    let ty = self.term(g, &l[2]);
                    let wheres = helper
                    levels: section.as_ref().map_or(&[], |(levels, _)| levels),
                    locals: front.locals.len(),
                    next.unwrap_or_else(|why| panic!("{why}"));
                    None => std::slice::from_ref(whole_d),
                    panic!("no constructor")
                    panic!("no such name")
                    panic!("no {:?}", d[2]);
                    panic!("no {:?}", l[1]);
                    panic!("the prelude exports {name}")
                    pat,
                    self.local(a),
                    self.locals.truncate(around.locals + keep);
                    self.locals.truncate(around.locals);
                    self.locals.truncate(inner);
                    self.table
                    self.table
                    self.table.get(a.as_str()).cloned(),
                    self.table.insert(cn.into(), Denotes::Sibling(n));
                    Some(_) => &d[3..],
                    Sx::List(t, _) => {
                    ty,
                    value,
                    Var::named(&mut self.names, &nm(text), at).unwrap_or_else(|e| panic!("{e}"));
                    x => LetBind::Name(self.bind(x)),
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
                    });
                    });
                    },
                    },
                    },
                    };
                    };
                   (h (-> (x A) (op ◌≡◌ (f x) (g x)))))
                  (imp u (times (x A) (dom (B x)))) (imp v (times (x A) (dom (B x))))
                  (p (op ◌≡◌ (proj 0 u) (proj 0 v))) (q (PathP (fn i (B (p i))) (proj 1 u) (proj 1 v))))
                "+" => g.level_plus(a, parts[2].atom().0.parse().unwrap(), *at),
                "cof" => {
                "dom" => {
                "imp" => {
                "max" => {
                "must be a type in `Type 0`, but the one found for it is in `Type 1`"
                "{number}: {errors}"
                "{number}: {errors}"
                ("here", Status::Rejected),
                (false, _) => drop(
                (false, Some(Fixity { assoc, level }), &[][..], d[2].list())
                (name.as_str(), *status),
                (text, v)
                (true, _) => drop(
                (true, Some(Denotes::Cons(ids))) => ids.push(i.global),
                )
                )
                )
                ) {
                ),
                ),
                );
                .collect(),
                .collect(),
                .flat_map(|id| [g.iface_hash(id), g.body_hash(id)])
                .into_iter()
                .map(|h| h.expect("held").to_hex())
                .map(|t| print.term(&[], t))
                // (module M): the declarations from here on are module M's
                // (section (ℓ …) (binder …) declaration …): `mod _ {ℓ …} (binder …) where`. The header is a group of its
                // (the place is where the constructor's name stands)
                // (the tactic is the prelude's, found by its name like any other; of `rw`'s two shapes the second is `rw L t`)
                // own, closed once; each declaration of the body is given the block, and the block's level names before its own
                _ => {
                a => a.atom(),
                admitted(&format!("{BASE}{S1}{}", place.replace("END", end)));
                admitted.push(name.clone());
                assert!(errors.contains("TypeMismatch"), "{sl}: {errors}");
                assert_eq!(*status, Status::Admitted, "{name}: {errors}");
                assert_eq!(d.status, Status::Admitted, "{}: {:?}", d.name, d.errors);
                assert_eq!(l[2].atom().0, "no_confusion");
                assert_eq!(status, Status::Admitted, "{sl}: {name}: {errors}");
                assert_eq!(status, Status::Rejected, "{sl}: {name}");
                at: d.at(),
                at: f[0].at(),
                at: t[0].at(),
                at_once: whole,
                at_the_end: finished.report.decls,
                Blank::at(&mut self.names, *at).unwrap_or_else(|e| panic!("{e}")),
                body,
                body,
                cof,
                cof,
                continue;
                dim,
                entry.global(i.global).map(|g| &g.kind),
                Entry::open("Importer", &[line], &mut modules, opts).expect("the entry opens");
                errors.contains("TypeMismatch") && errors.contains(&words),
                exports: exported(&finished.exports),
                f
                fared: out,
                first: BTreeMap::new(),
                for a in &l[1..] {
                for c in &d[3..] {
                for c in &d[4 + usize::from(helper.is_some())..] {
                for c in &d[4..] {
                for c in &l[first..] {
                for d in body {
                for f in &d[4..] {
                for f in &l[1..] {
                front.enter(
                front.locals.clear();
                g.clause(Lhs::Alias, body, Vec::new(), d[3].at());
                g.coe(
                g.cof(c, at)
                g.cof_and(a, b, at)
                g.cof_forall(i, body, at)
                g.cof_or(a, b, at)
                g.com(
                g.data(own, params, ty)
                g.derived(sort, Derived::NoConfusionFn, at)
                g.elim(scrut, motives, cases, at)
                g.ext(dims, ty, faces, at)
                g.function(own, ty)
                g.function(own, ty)
                g.function(own, ty)
                g.hcom(
                g.hole(None, Some(contents), at)
                g.hole(Some(x), None, at)
                g.in_s(e, at)
                g.lam(binds, body, at)
                g.let_(parts, at)
                g.op_app(head, vec![f_at], args, at)
                g.open_record(record, value, &[own.into()])
                g.out_s(e, at)
                g.pat_con(head, pats, l[0].at())
                g.pat_tuple(ps, *at)
                g.pi(binds, cod, at)
                g.prf(c, at)
                g.proj(e, field, at)
                g.proj_n(e, l[1].atom().0.parse().unwrap(), at)
                g.record(own, params, ty)
                g.record_lit(fields, at)
                g.sub(ty, faces, at)
                g.sys(faces, at)
                g.tactic(tactic, shape, l[0].at(), args, at)
                g.tactic(x, shape, l[1].at(), args, at)
                g.times(binds, at)
                g.tuple(es, at)
                g.tuple_tuple(ps, *at)
                g.universe(level, at)
                g.v(p, at)
                g.vin(p, at)
                g.vproj(p, at)
                if d[0].atom().0 == "module" {
                installed,
                let (a, b) = (self.cof(g, &l[1]), self.cof(g, &l[2]));
                let (a, b) = (self.cof(g, &l[1]), self.cof(g, &l[2]));
                let (f, f_at) = l[1].atom();
                let (f, f_at) = l[1].atom();
                let (from, to) = (self.term(g, &l[1]), self.term(g, &l[2]));
                let (from, to) = (self.term(g, &l[1]), self.term(g, &l[2]));
                let (from, to) = (self.term(g, &l[1]), self.term(g, &l[2]));
                let (items, from) = stack.pop().expect("a ( for this )");
                let (name, shape) = if head == "rw" {
                let (x, x_at) = l[1].atom();
                let args = l[2..].iter().map(|a| Some(self.term(g, a))).collect();
                let args = l[3..].iter().map(|a| self.term(g, a)).collect();
                let args = vec![self.term(g, &l[1]), self.term(g, &l[2])];
                let around = Around {
                let assoc = Assoc::Left;
                let binds = l[1..l.len() - 1]
                let binds = self.binders(&mut g, d[2].list());
                let binds = self.binders(g, &l[1..]);
                let binds = self.binders(g, &l[1..l.len() - 1]);
                let body = match &section {
                let body = self.cof(g, &l[2]);
                let body = self.term(&mut g, &d[3]);
                let body = self.term(g, &l[5]);
                let body = self.term(g, &l[l.len() - 1]);
                let body = self.term(g, &l[l.len() - 1]);
                let c = self.cof(g, &l[1]);
                let c = self.cof(g, &l[1]);
                let cap = self.term(g, &l[3]);
                let cap = self.term(g, &l[5]);
                let cod = self.term(&mut g, &d[3]);
                let cod = self.term(g, &l[l.len() - 1]);
                let contents = self.term(g, &l[1]);
                let d = whole_d.list();
                let depth = self.locals.len();
                let dim = self.bind(&l[3]);
                let dim = self.bind(&l[3]);
                let dims = l[1].list().iter().map(|i| self.bind(i)).collect();
                let e = self.term(g, &l[1]);
                let e = self.term(g, &l[1]);
                let e = self.term(g, &l[2]);
                let e = self.term(g, &l[2]);
                let es = l[1..].iter().map(|e| self.term(g, e)).collect();
                let faces = self.faces(g, &l[1..]);
                let faces = self.faces(g, &l[2..]);
                let faces = self.faces(g, &l[3..]);
                let field = self
                let first = match head {
                let found = entry.import(&line.module).expect("a line names it").clone();
                let head = match (self.local(f), self.table.get(f).cloned()) {
                let head = self.pat_head(l[0].atom().0);
                let helper = matches!(d[4].list()[0], Sx::Atom(..)).then_some(&d[4]);
                let i = self.bind(&l[1]);
                let level = d[1].atom().0.parse().unwrap();
                let level = self.level(g, &l[1]);
                let line = self.term(g, &l[4]);
                let line = self.term(g, &l[4]);
                let list = Sx::List(items, Span::new(from, k + 1));
                let motives = match head {
                let mut cases = Vec::new();
                let mut cons: Vec<String> = Vec::new();
                let mut declared = BTreeMap::from([(name.to_string(), own)]);
                let mut end = k + c.len_utf8();
                let mut f = self.term(g, &l[0]);
                let mut fields = Vec::new();
                let named = |b: &Bind<'t>| match b {
                let p = [1, 2, 3, 4].map(|k| self.term(g, &l[k]));
                let p = [1, 2, 3].map(|k| self.term(g, &l[k]));
                let p = [1, 2, 3].map(|k| self.term(g, &l[k]));
                let p = self.names.name(&nm(p.atom().0), p.at());
                let params = self.binders(&mut g, d[2].list());
                let params = self.binders(&mut g, d[2].list());
                let params: Vec<(Var<'t>, BinderKind)> = binds.iter().filter_map(named).collect();
                let parts = Let {
                let pat = match &l[1] {
                let pats = l[1..]
                let ps = l[1..].iter().map(|q| self.pat(g, q)).collect();
                let ps = l[1..].iter().map(|q| self.tuple_pattern(g, q)).collect();
                let scrut = (head != "cases").then(|| self.term(g, &l[first - 1]));
                let section = (d[0].atom().0 == "section").then(|| {
                let shape = l[2].atom().0.parse().expect("a number");
                let Some(Denotes::Cons(ids)) = self.table.get(l[1].atom().0).cloned() else {
                let Some(Denotes::Global(record)) = self.table.get(d[2].atom().0).cloned() else {
                let Some(Denotes::Global(sort)) = self.table.get(l[1].atom().0).cloned() else {
                let Some(Denotes::Global(tactic)) = self.table.get(name).cloned() else {
                let Some(Denotes::Global(x)) = self.table.get(l[1].atom().0).cloned() else {
                let tubes = self.tubes(g, &l[4..]);
                let tubes = self.tubes(g, &l[6..]);
                let ty = (l.len() == 5).then(|| self.term(g, &l[2]));
                let ty = g.pi(binds, cod, whole);
                let ty = self.term(&mut g, &d[2]);
                let ty = self.term(&mut g, &d[2]);
                let ty = self.term(&mut g, &d[3]);
                let ty = self.term(&mut g, &d[3]);
                let ty = self.term(g, &l[1]);
                let ty = self.term(g, &l[2]);
                let v =
                let value = self.term(&mut g, &d[3]);
                let value = self.term(g, &l[l.len() - 2]);
                let whole = Span::new(d[2].at().start as usize, d[3].at().end as usize);
                let written = format!("{}.{}", row.spelling.characters(), i.spelling);
                let x = self
                let x = self.bind(&l[1]);
                level_names.push(p.unwrap_or_else(|e| panic!("{e}")));
                levels: Vec::new(),
                locals: Vec::new(),
                made: then(&finished.globals),
                match head {
                module: d.list()[1].atom().0.into(),
                names: NameTable::new(&src, brand),
                None => Entry::open(home.module, &lines, &mut *modules, opts),
                other => panic!("no level {other}"),
                panic!("no definition {name}");
                Pat::anon(Blank::at(&mut self.names, *at).unwrap_or_else(|e| panic!("{e}")))
                Pat::hyp(x, self.bind(&l[2]))
                records: finished.records,
                return match (
                self.first.entry(text.into()).or_insert(v);
                self.locals.truncate(around.locals);
                self.locals.truncate(around.locals);
                self.locals.truncate(around.locals);
                self.locals.truncate(depth);
                self.table.insert(written, Denotes::Global(i.global));
                Some(GlobalKind::Con { .. })
                Some(packs) => {
                stack
                stack.last_mut().expect("a ( for this )").0.push(list);
                Sx::List(l, _) => l[0].atom(),
                table: BTreeMap::new(),
                while let Some((j, d)) =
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
                } else {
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
             (dom (◌==◌ (get (PosShare.op (PosShare.left q) (PosShare.right q)) h) q))))
            "!" => {
            "(def wrong Nat (tactic Nat 0 zero zero))",
            "(def wrong Nat (tactic rw 1 zero))",
            "(def wrong Nat (tactic rw 3 zero zero))",
            "(def wrong Nat rw)",
            "->" => {
            "0" => Dim::ZERO,
            "1" => Dim::ONE,
            "=" => Cof::eq(self.dim(&l[1]), self.dim(&l[2])),
            "?" => {
            "`Nat` is called as a tactic (`Group::tactic`), but it is not one",
            "`rw` is a tactic, and is named here the way a definition is",
            "a call of the tactic `rw` names its shape number 1, counted from 0, and has 1 argument(s)",
            "a call of the tactic `rw` names its shape number 3, counted from 0, and has 2 argument(s); the tactic has 3 shape(s)",
            "all" => {
            "and" => {
            "as-global" | "op-global" => {
            "coe" => {
            "com" => {
            "data" => {
            "def" => {
            "derived" => {
            "elim" | "elim-with" | "cases" => {
            "ext" => {
            "field" => {
            "fn" => {
            "fn" => {
            "fun" => {
            "hcom" => {
            "in_s" => {
            "infixl" => {
            "infixl" | "unfolding" => self.declared_name(d[2].list()),
            "let" => {
            "num" => g.numeral(l[1].atom().0, at),
            "op" => {
            "open" => {
            "or" => {
            "out_s" => {
            "prf" => {
            "private" => (true, None, &[][..], d[1].list()),
            "private" | "mutual" => self.declared_name(d[1].list()),
            "proj" => {
            "record" => {
            "record" => {
            "rw" | "rw-back" => {
            "std" => "Lib",
            "sub" => {
            "sys" => {
            "tactic" => {
            "the-cof" => {
            "times" => {
            "tuple" => {
            "Type" => {
            "unfolding" => (false, None, d[1].list(), d[2].list()),
            "V" => {
            "vin" => {
            "vproj" => {
            "where-by-one-name" => *declared.entry(h.into()).or_insert(mint),
            "wrong" => "TypeMismatch",
            "wrong-universe" => {
            "{BASE}
            "{decl}: {:?}",
            "{errors}"
            "{errors}"
            "{errors}"
            "{name}"
            "{within}"
            "{within}: {errors}"
            "{within}: {errors}"
            &d.sorts[0].name,
            '(' => stack.push((Vec::new(), k)),
            ')' => {
            ';' => while chars.next_if(|&(_, c)| c != '\n').is_some() {},
            ("f", Status::Rejected),
            ("wrong", Status::Rejected),
            ("wrong", Status::Rejected),
            (&a.module, a.dropped, a.made, a.installed),
            (&b.module, 0, 0, b.made)
            (exports, entry.finish(&NameTable::new(module, brand)))
            (name.as_str(), *status),
            (name.as_str(), *status),
            (name.as_str(), *status),
            (trust, held(g))
            (trust.assumed).retain(|name| !BUILT_IN_AXIOMS.contains(&&**name));
            ),
            );
            );
            );
            ..CheckOptions::on(stack)
            .collect();
            .collect();
            .collect();
            .find(|(y, _)| y == x)
            .iter()
            .iter()
            .map(|(_, v)| *v)
            .map(|(m, own)| self.member(builder, around, m.list(), own, cons))
            .map(|d| ImportLine {
            .map(|n| self.names.text(*n).to_string())
            .name(&nm(h), at)
            .name(&nm(name), at)
            .names
            .names
            .rev()
            .unwrap_or_else(|e| panic!("{e}"));
            .unwrap_or_else(|e| panic!("{e}"));
            .unwrap_or_else(|m| panic!("a misuse of the builder: {m}"))
            .unwrap_or_else(|m| panic!("{h}: {m}"))
            // (-> binder … B)
            // (? x): a hole named x. (! e): a hole with contents, which antt tries and reports on
            // (`V 1 A B e` is refused with either node: its first type stands under a face that cannot hold)
            // (as-global c)   (op-global c a …): a front end's MISTAKE, a constructor named the way a
            // (coe r s i A a)
            // (com r s i A cap (φ j u) …)
            // (data D (binder …) T (c T) …): a path constructor's type ends in an (ext (i …) D face …): its
            // (def f T e)
            // (derived D no_confusion): a definition that antt derives for the data type D, `D.no_confusion`
            // (elim e (c x … body) …): a path constructor's case binds its dimensions like fields
            // (elim-with M e case …): with its motive   (cases case …): a function, with no scrutinee
            // (ext (i j) A (φ u) …): the extension type; paths, lines and squares are these
            // (f a b …): one application for functions and paths
            // (field f e): e .f, a field of a declared record, named by the f written here
            // (fn f (binder …) T ((p …) e) …): ONE parameter list, which is the signature's telescope. A clause
            // (fn f (binder …) T (where h T' e' …) ((p …) e) …): one written where-function, built under each clause
            // (fn x … body): one λ for terms, dimensions and cofibrations
            // (fun f T ((p …) e) …): by clauses
            // (hcom r s cap (φ j u) …)
            // (let x e b)   (let x T e b)   and (tup x y …) for x
            // (num 104): a number, read by the type expected. (A bare 0 or 1 is `Group::dim`'s.)
            // (op _+_ a b): an operator applied, once the front end has settled precedence; _+_ stands where its one name part does
            // (open x R e): the record value e, an R, is opened, and its field x brought
            // (prf φ): [φ] as a type    (the-cof φ): a cofibration where a term stands
            // (record (f e) …): a literal of a declared record, each field by its name
            // (record R (binder …) T (f T) …): each field is in scope in the types of the fields after it
            // (rw e t)   (rw-back e t): rewrite the goal along a path, left to right and right to left
            // (sub A (φ u) …)   (in_s e)   (out_s e)
            // (sys (φ u) …): a partial element
            // (tactic x k e …): a call of `x` by the shape numbered k, whatever `x` is and however many arguments follow
            // (the imported modules of the ports hold declarations that rest on the built-in axioms)
            // (the importer's whole text is the module's name, where the import line points)
            // (times binder … ): a × chain    (tuple a b …)    (proj k e)
            // (V r A B e)   (vin r a b)   (vproj r v e)
            // definition is, as a head and as an operator's head
            // dimensions, its target and its boundary. (A Π over I into a (sub D …) is rejected.)
            // the prelude's names and each import's, as any front end gets them
            // writes patterns for its LAST parameters only, and binds the others again from the same `Var`s.
            _ => "",
            _ => (false, None, &[][..], d),
            _ => match &d[1] {
            _ => mint,
            _ => module.strip_prefix("std.")?,
            _ => panic!("no constructor {c}"),
            _ => {
            _ => {
            _ => {
            admission,
            admission: d.admission,
            allow_holes,
            assert!(
            assert!(a.bytes == b.bytes, "{}", a.module);
            assert!(m.stopped.is_none(), "{}: {:?}", m.name, m.stopped);
            assert_eq!(
            assert_eq!(a.module, b.module);
            assert_eq!(status, Status::Admitted, "{name}: {errors}");
            at: Span::new(0, module.len()),
            c if c.is_whitespace() => {}
            d.admission,
            digests: [g.lookup(&d.name).expect("held")]
            digests: vec![hash.to_hex()],
            errors.contains("a binder twice, the second time inside the scope of the first"),
            errors.contains("is a constructor, and is named here the way a definition is"),
            errors.contains("the session refused the group"),
            for d in &m.decls {
            for i in &row.table.names {
            for line in &lines {
            for p in &l[1..] {
            for whole_d in text.iter().filter(|d| !is_import(d)) {
            front.enter(&entry, &prelude);
            g.data_hash(d.id).expect("held"),
            g.fixity(own, f);
            g.set_private();
            g.unfold(*id, at);
            i => Dim::var(self.local(i).unwrap_or_else(|| panic!("no dimension {i}"))),
            if !(place.contains("(V END") && end == "1") {
            if name == "wrong" {
            let (mut out, mut whole, mut installed) = (Vec::new(), Vec::new(), Vec::new());
            let (name, at) = name.atom();
            let (name, status, errors) = reports.last().unwrap();
            let a = self.level(g, &parts[1]);
            let body = self.term(g, &f[1]);
            let body = self.term(g, &t[2]);
            let cof = self.cof(g, &f[0]);
            let cof = self.cof(g, &t[0]);
            let con = matches!(
            let depth = self.locals.len();
            let dim = self.bind(&t[1]);
            let entry =
            let exports = exported(found.expect("the module is loaded"));
            let f = f.list();
            let finished = entry.finish(&front.names);
            let found = entry.import(module).expect("a line names it").as_ref();
            let item = |(name, held): (&String, &Held)| (name.clone(), held.digests.clone());
            let l = b.list();
            let mut builder = entry.builder();
            let mut entry = opened.expect("the entry opens");
            let mut front = Front {
            let mut trust = antt_elab::session::trust_but_for_idle_axioms(g);
            let number = place.replace("END", &format!("(num {end})"));
            let opened = match &earlier {
            let own = self.declare(d);
            let prelude = entry.prelude().clone();
            let reports = check(&format!("{BASE}{S1}{number}"));
            let Some(Denotes::Global(id)) = self.table.get(name) else {
            let t = t.list();
            let words = format!("is expected here, and this `{end}` is a number");
            library: None,
            match (con, self.table.get_mut(&i.spelling)) {
            module: module.into(),
            name: name.into(),
            None => Level::num(l.parse().unwrap_or_else(|_| panic!("no level {l}"))),
            None => {
            of(&told.at_once, name),
            of(&told.at_the_end, name),
            other => panic!("no cofibration {other}"),
            other => panic!("no declaration {other}"),
            out.push(Face {
            out.push(match l[0].atom().0 {
            out.push(Tube {
            path: Some(path),
            plugin: None,
            r.made.1.iter().map(item).collect()
            report.errors
            report.status,
            return Cof::var(self.local(c.atom().0).expect("a cofibration variable"));
            return match parts[0].atom().0 {
            return self.member(builder, around, d, own, cons);
            self.locals.truncate(depth);
            Some(Denotes::Cons(ids)) => PatHead::Con(ids.clone()),
            Some(Denotes::Sibling(n)) => PatHead::Sibling(*n),
            Some(k) => Level::param(k as u32),
            Some(x) => (x, self.first[x]),
            src: src.into(),
            Status::Admitted
            Status::HasHoles,
            Status::Rejected
            Sx::Atom(..) => panic!("a list was wanted: {self:?}"),
            Sx::Atom(..) => Pat::var(self.bind(p)),
            Sx::Atom(..) => TuplePattern::name(self.bind(p)),
            Sx::Atom(_, at) | Sx::List(_, at) => *at,
            Sx::Atom(a, _) => {
            Sx::Atom(a, _) if self.local(a).is_none() => a.as_str(),
            Sx::Atom(a, at) => (a, *at),
            Sx::Atom(a, at) if a == "_" => TuplePattern::anon(
            Sx::Atom(a, at) if a == "_" => {
            Sx::List(..) => panic!("a name was wanted: {self:?}"),
            Sx::List(l, _) => l,
            Sx::List(l, _) => l,
            Sx::List(l, _) => {
            Sx::List(l, _) if matches!(&l[0], Sx::Atom(w, _) if w == "ih") => {
            Sx::List(l, at) => {
            Sx::List(l, at) if matches!(&l[0], Sx::Atom(w, _) if w == "tup") => {
            text: ([d.ty].into_iter().chain(d.body.term()))
            text: Vec::new(),
            Under {
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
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
            });
            });
            });
            },
            };
            };
            };
            };
          (PosShare.op (PosShare.left q) (PosShare.left q)) (some q)))
          (PosShare.op (PosShare.left q) (PosShare.right q)) (some q)))
        "
        "
        "
        "
        "
        "
        "
        "
        "
        "(? rest)"
        "(data S1 () (Type 0) (base S1) (loop (ext (i) S1 ((= i 0) base) ((= i 1) base))))
        "(def f (-> (dom Nat) (dom Nat) Nat) (fn x (fn @x x)))",
        "(def here (-> (A (Type 0)) (B (Type 0)) (e (Equiv A B)) (Type 0)) (fn A B e (V END A B e)))",
        "(def here (-> (n Nat) Nat) (fn n (coe 0 END i Nat n)))",
        "(def here (-> (n Nat) Nat) (fn n (coe END 1 i Nat n)))",
        "(def here (-> (n Nat) Nat) (fn n (com 0 END i Nat n)))",
        "(def here (-> (n Nat) Nat) (fn n (com END 1 i Nat n)))",
        "(def here (-> (n Nat) Nat) (fn n (hcom 0 END n)))",
        "(def here (-> (n Nat) Nat) (fn n (hcom END 1 n)))",
        "(def here (-> (p (Path Nat zero zero)) Nat) (fn p (p END)))",
        "(def here Nat (along END))",
        "(def here S1 (loop END))",
        "(def inside (-> (i I) (sub Bool ((= i 0) true))) (fn i (in_s true)))",
        "(def outside (-> (i I) (s (sub Bool ((= i 0) true))) Bool) (fn i s (out_s s)))",
        "(def wrong (-> (A (Type 0)) (a A) (∥◌∥₁ A)) (fn A a (op-global ∣◌∣₁ a)))",
        "(def wrong (Path S1 base base) (fn i ((as-global loop) i)))",
        "(def wrong S1 (as-global base))",
        "(fn f ((n Nat) (m Nat)) Nat ((@n @n) n))",
        "(fn f ((n Nat)) (-> (dom Nat) Nat) (() (fn @n n)))",
        "(fn f ((n Nat)) Nat (where go (-> (dom Nat) Nat) (fn @n n)) (() (go n)))",
        "(fn k ((a Nat) (b Nat)) Nat (() a))",
        "\nabbrev pub k : (a : Nat) (b : Nat) → Nat\nk a b = b\n",
        "{BASE}
        "{BASE}
        "{BASE}
        "{BASE}
        "{BASE}
        "{BASE}
        "{BASE}
        "{BASE}
        "{BASE}
        "{BASE}
        "{BASE}
        "{errors}"
        "{errors}"
        "{}(fn k ((A (Type 0)) (a A)) (-> (b A) A) (() (fn b ?)))",
        &mut self,
        &mut self,
        &mut self,
        &src[goal.span.start as usize..goal.span.end as usize],
        (
        (
        (
        (
        (d.name.to_string(), held)
        (false, Some(ElabErrorKind::BoundaryMismatch))
        (false, Some(ElabErrorKind::ConstructorOfWrongType))
        (four, told.made)
        (held(&finished.globals), exports)
        (name.to_string(), held)
        (Path L ((field apply (OrdCont.bind le (OrdCont.pure le a) (fn x (OrdCont.pure le x)))) Q) (Q a)))
        (probe.fits, probe.refusal.map(|r| r.kind))
        (r.status, r.assumed, r.depends_on_holes.clone())
        (Some(x), Some(y)) => x.admission == y.admission && x.digests == y.digests,
        )
        ));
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
        .collect();
        .collect();
        .collect();
        .filter(|name| name.starts_with(&own))
        .map(|e| (&*e.name, e.ty.as_ref().map(|t| &*t.glued)))
        .map(|f| (&*f.face, f.term.as_ref().map(|t| &*t.glued)))
        .map(|r| signature(&r.name, r.admission, g.record_hash(r.id).expect("held")));
        // (an accepted `open` has no report: the counts tell of it)
        // (import M): the import lines go to Entry::open, with their places in this text
        // (private declaration)   (infixl n declaration)
        // (unfolding (g …) declaration): its body computes with the definitions g …. The lists in the programs below name
        // a module that this one passes on: its names are written behind its own, `OrdCont.bind`
        // all that a body computes with, abbreviations too: a name that unfolds everywhere already is idle on such a list,
        // so a list holds whichever of its names a library makes abstract. (An abstract one must be `unfoldable` there.)
        // the section's level names, then its own
        [""; 0]
        _ => false,
        around: &Around<'_, 't>,
        around: &Around<'_, 't>,
        assert!(
        assert!(
        assert!(
        assert!(!errors.contains("Internal"), "{errors}");
        assert!(!errors.contains("Internal"), "{errors}");
        assert!(!errors.contains(theirs), "{theirs}: {errors}");
        assert!(a.bytes == b.bytes, "{}", a.module);
        assert!(digests(a) == digests(b));
        assert!(errors.contains("NotYetSupported"), "{name}: {errors}");
        assert!(errors.contains("the session refused the group"), "{errors}");
        assert!(errors.contains("the session refused the group"), "{errors}");
        assert!(errors.contains(said), "{errors}");
        assert!(errors.contains(why), "{name}: {errors}");
        assert!(fared.iter().any(|(name, ..)| name != "wrong"));
        assert!(fared.iter().any(|(name, ..)| name == "wrong"));
        assert!(r.errors.is_empty(), "{name}: {:?}", r.errors);
        assert!(told.made.is_empty(), "nothing is assumed: {:?}", told.made);
        assert!(under.records.iter().all(|m| m.dropped == 0));
        assert_eq!(
        assert_eq!(
        assert_eq!(
        assert_eq!(
        assert_eq!(
        assert_eq!(
        assert_eq!((r.status, r.assumed), (Status::HasHoles, false), "{name}");
        assert_eq!((r.status, r.assumed), (Status::HasHoles, true), "{name}");
        assert_eq!((x.goals.len(), x.assumed), (1, false), "{:?}", x.goals);
        assert_eq!((x.name.as_str(), x.status), ("x", Status::HasHoles));
        assert_eq!(*status, Status::Rejected, "{name}");
        assert_eq!(*status, Status::Rejected, "{name}");
        assert_eq!(*status, Status::Unsolved, "{name}");
        assert_eq!(a.fared, b.fared);
        assert_eq!(a.records.len(), b.records.len());
        assert_eq!(half.status, Status::HasHoles, "{:?}", half.errors);
        assert_eq!(r.goals.len(), 1, "{name}");
        assert_eq!(r.goals.len(), 1, "{name}");
        assert_eq!(status, Status::Admitted, "{name}: {errors}");
        assert_eq!(status, Status::Admitted, "{name}: {errors}");
        assert_eq!(status, wanted, "{name}: {errors}");
        assumed.iter().map(|n| n.to_string()).collect()
        Box::new(ProjectModules::new(project, root))
        branded(|brand| {
        builder: &mut Builder<'t>,
        builder: &mut Builder<'t>,
        builder: &mut Builder<'t>,
        built.unwrap_or_else(|m| panic!("{name}: a misuse of the builder: {m}"))
        check_as(home, src, true, Some(packs.collect()), held)
        cons: &mut Vec<String>,
        cons: &mut Vec<String>,
        context(earlier),
        d: &[Sx],
        d: &[Sx],
        declared: &mut BTreeMap<String, NameRef<'t>>,
        entries.map(|e| (e.name.clone(), e.in_scope)).collect()
        errors.contains("CannotInfer") && errors.contains("a numeral takes its meaning"),
        errors.contains("one `NameRef` declares the `where`-function `go` more than once"),
        for (a, b) in a.records.iter().zip(&b.records) {
        for (name, status, errors) in fared {
        for (name, status, errors) in reports {
        for b in bs {
        for end in ["0", "1"] {
        for f in fs {
        for i in &exports.names {
        for m in &finished.imported {
        for name in unfolded {
        for row in &exports.modules {
        for t in ts {
        g.clause(Lhs::Alias, body, nested, w[3].at());
        g.context.iter().map(|e| e.name.clone()).collect()
        g.where_function(own, ty)
        h : Nat → Nat
        h : Nat → Nat
        h = λ y. k
        h = λ y. k
        held
        held.iter().map(item).collect()
        if d[0].atom().0 != "mutual" {
        if let Some(f) = fixity {
        if let Sx::List(l, _) = &d[1] {
        if let Sx::List(parts, at) = l {
        if private {
        let (bound, ty) = (self.locals.len(), self.term(&mut g, &w[2]));
        let (exports, finished) = branded(|brand| {
        let (h, at) = w[1].atom();
        let (name, at) = self.declared_name(d);
        let (name, name_at) = self.declared_name(d);
        let (name, status, errors) = reports.last().expect("f");
        let (name, status, errors) = reports.last().unwrap();
        let (name, status, errors) = reports.last().unwrap();
        let (name, status, errors) = reports.last().unwrap();
        let (private, fixity, unfolded, d) = match d[0].atom().0 {
        let (reports, held) = check_then(src, held);
        let (text, at) = x.atom();
        let (text, v) = match text.strip_prefix('@') {
        let assumed = antt_elab::session::trust_but_for_idle_axioms(g).assumed;
        let at = c.at();
        let at = t.at();
        let below = match module {
        let body = self.term(&mut g, &w[3]);
        let built = match d[0].atom().0 {
        let depth = self.locals.len();
        let digests = |r: &Run| -> Vec<(String, Vec<String>)> {
        let entries = report.goals[0].context.iter();
        let fared = check_at(home, &text.replace("@SL.", sl), false, |_| ()).fared;
        let file = antt().join("port/seplogic/antt-project.json");
        let four = [of("half"), of("uses"), of("further"), of("apart")];
        let half = reports.last().expect("reported");
        let head = match &l[0] {
        let held = Held {
        let held = Held {
        let home = OVER_THE_PORT_AND_THE_LIBRARY;
        let is_import = |d: &&Sx| d.list()[0].atom().0 == "import";
        let item = |(name, held): (&String, &Held)| (name.clone(), held.digests.clone());
        let l = l.atom().0;
        let l = match t {
        let line = ImportLine {
        let lines: Vec<ImportLine> = (text.iter().filter(is_import))
        let members = (d[1..].iter().zip(owns))
        let mint = self
        let mut g = builder.group(&level_names, &around.blocks);
        let mut g = builder.group(levels, &[]);
        let mut level_names: Vec<NameRef<'t>> = around.levels.to_vec();
        let mut modules = (home.modules)();
        let mut modules = MemoryModules([(module.into(), text.into())].into_iter().collect());
        let mut out = Vec::new();
        let mut out = Vec::new();
        let mut out = Vec::new();
        let nested = nested.map(|n| self.where_function(builder, levels, n, declared));
        let nested = w[4..].iter();
        let nested: Vec<WhereFunction<'t>> = nested.collect();
        let node = match head {
        let of = |name| of(&told.at_the_end, name);
        let opts = CheckOptions {
        let opts = CheckOptions::on(stack);
        let own = match w[0].atom().0 {
        let own = self
        let owns: Vec<NameRef<'t>> = d[1..].iter().map(|m| self.declare(m.list())).collect();
        let packs = earlier.iter().map(|m| m.bytes.clone().expect("a pack"));
        let packs = earlier.iter().map(|m| m.bytes.clone().expect("a pack"));
        let path = (self.file(name)).ok_or_else(|| format!("`{name}` is no module of `std`"))?;
        let probe = half.goals[0].probe.clone().expect("a hole with contents");
        let project = Project::read(&file).unwrap_or_else(|why| panic!("{why}"));
        let r = of(name);
        let r = of(name);
        let r = reports.iter().find(|r| r.name == name).expect("reported");
        let report = under.at_once.last().expect("the declaration");
        let reports = check(&format!(
        let reports = check(&format!("{BASE}\n{wrong}"));
        let reports = check(&format!("{BASE}{written}"));
        let reports = check(&format!("{}{within}", NUMBERS[0]));
        let reports = check_with_holes(&src, false).at_once;
        let root = project.library("seplogic").expect("the file declares it");
        let src = format!("{BASE}(def half (-> (b Bool) (Path Bool b b)) (fn b i (! {contents})))");
        let src = std::fs::read_to_string(&path).map_err(|e| format!("{}: {e}", path.display()))?;
        let Sx::List(l, _) = c else {
        let text = read(&src);
        let told = check_with_holes(&src, allowed);
        let told = check_with_holes(src, allowed);
        let under = check_as(home, text, true, Some(packs.collect()), |g| {
        let under = check_with_holes(&format!("{}{decl}", NUMBERS[0]), false);
        let w = w.list();
        let wanted = if name == "wrong" {
        let why = match name.as_str() {
        let x = told.at_the_end.last().expect("reported");
        levels: &[NameRef<'t>],
        match c {
        match d[0].atom().0 {
        match l[0].atom().0 {
        match p {
        match p {
        match r.atom().0 {
        match self {
        match self {
        match self {
        match self.levels.iter().position(|p| p == l) {
        match self.table.get(c) {
        moved(&one, &held_of_antt_text("Cubical", IN_ANTT).0),
        moved(&second.made, &first.made).iter().collect::<Vec<_>>(),
        mutual(around.levels, members, false)
        names.iter().map(|(n, s)| (n.to_string(), *s)).collect()
        node
        NUMBERS[0]
        of(&[("x", true), ("y'", false), ("y", true)])
        Ok(ModuleText {
        on_trust
        one["Cubical.two"].digests[0],
        other["Cubical.two"].digests[0]
        out
        out
        out
        own
        own: NameRef<'t>,
        panic!("one hole, one goal: {:?}", half.goals);
        self.first.clear();
        self.levels = level_names
        self.locals
        self.locals.push((text.into(), v));
        self.locals.truncate(bound);
        self.locals.truncate(depth);
        self.table.insert(h.into(), Denotes::Where(own));
        self.table.insert(name.into(), Denotes::Sibling(own));
        signature(
        Some(self.0.join(below.replace('.', "/")).with_extension("antt"))
        tried("true"),
        tried("zero"),
        under
        v
        w: &Sx,
        |item: &std::sync::Arc<str>| modules.iter().any(|m| item.starts_with(&format!("{m}.")));
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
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
      ((field Entails (field base B)) ((field and (field base B)) P Q) ((field and (field base B)) Q P)))";
      (e (-> (x A) (Id B (f x) (h x))))
      (e (-> (x A) (Path B (f x) (h x))))
      (Frameable S (OrdCont.pure (fn P Q (Entails P Q)) a)))
      (Id (-> (dom A) B) f h))
      (Id (Part PosShare)
      (Id (Part PosShare)
      (Path (-> (dom A) B) f h))
      (Path L ((field apply (OrdCont.pure le Q)) Q) (Q a)))
      (times (h (Dom (PosShare.op (PosShare.left q) (PosShare.right q))))
      (◌==◌ (PosShare.op (PosShare.left q) (PosShare.right q)) (some q)))
      fc : T → Fo → Fo
      fn0 : Fo
      h : Nat → A
      h = λ m. a
      tn : A → Fo → T
      where
      where
    "
    "
    "
    "
    "(data Bool () (Type 0) (true Bool) (false Bool))
    "pub data Bool : Type 0 where
    (-> (L (Type u)) (le (-> (dom L) (dom L) (Type k))) (A (Type v)) (a A) (Q (-> (dom A) L))
    (data Fo () (Type l) (fn0 Fo) (fc (-> (dom T) (dom Fo) Fo)))))
    (data T () (Type l) (tn (-> (dom A) (dom Fo) T)))
    (fn L le A a Q refl)))
    (Name::read(text).or_else(|_| Name::atom(text))).unwrap_or_else(|e| panic!("{e}"))
    (names.into_iter().filter(|n| !alike(n)).cloned()).collect()
    (p : u.0 ≡ v.0) (q : PathP (λ i. B (p i)) u.1 v.1) → u ≡ v
    (Path BinTree (proj 0 (left top)) (node (leaf true) (leaf false))) refl))
    (Path BinTree (proj 0 (sup left_half right_half)) (leaf false)) refl))
    (Path BinTree (proj 0 (sup left_half right_half)) (leaf true)) refl))
    (under.fared, under.made)
    ) -> Built<'t> {
    ) -> Built<'t> {
    ) -> WhereFunction<'t> {
    ));
    ));
    ));
    ));
    ));
    ));
    ));
    ));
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
    // (a blank that nothing decides)
    // (a module's children the session reads off the `mod` lines of the text handed over above)
    // (the comparison can fail: here the text returns the other variable)
    // (the kernel holds the text's own items on trust, where in the first run it checked them)
    // a hole in it is a goal for each clause, both at the one written `?`
    // A pack made under no import line serves under these.
    // end can ask whether what it built is what the antt text of it would give.
    // f (suc m) m = ?: the arm's m is bound first, and is written after the parameter's place in the list
    // Handed the first run's packs, a run installs all that was admitted.
    // it computes: 1 + 2 is 3 and not 2
    // Nor does anything move for the program in antt's own syntax, read by antt's parser. So a front
    // of the right type, and not the path's ends
    // On trust is what was installed. What was imported the kernel checked, in this run too.
    // One body changed: here its digest moves, alone. `four` mentions `two` by name and keeps its
    // other spellings: both can be written
    // own, so a comparison has to cover every item.
    // programs above.)
    // the body's λ binds again the y inside x's type, which is written before the parameter y
    // the elaborator's rule is not. (When the rule is written, move these two among the admitted
    // the family as antt prints it, the face's value left open
    // The printed text does keep the names of bound variables.
    // the same program laid out and ordered otherwise, with a comment and other names for what is bound
    // the same with each name at a place of its own, in the order of the patterns
    // The two runs fared alike, gave the same packs, and left the same items in the kernel.
    // where the node must say its own type, it cannot, and the words are the numeral's
    // WRITTEN, they are rejected, in antt's own text as through the builder: the formers are there,
    /// (= r s)  (and φ ψ)  (or φ ψ)  (all i φ)  and a cofibration variable
    /// (ih x h), in a case of an `elim`, binds a recursive field and its induction hypothesis
    /// (private …), (infixl n …) and (unfolding (g …) …) it is the inner declaration's, and of a (mutual …) the
    /// (where h T e nested …): the where-function `h : T ; h = e`, with where-functions of its own.
    /// (x A): explicit   (imp x A): implicit   (cof φ): a [φ] that binds nothing   (dom A): A →
    /// (φ j u) …
    /// (φ u) …
    /// `x` binds at its own place. `@x` binds again the occurrence that first bound an `x`.
    /// a `where`-function of the clause that is being read, declared by this `NameRef`
    /// a definition's type and body as the plain printer writes them
    /// a definition, a data type: admitted by an earlier group, or the prelude's
    /// a number, or a level parameter by its place in the declaration's list; (+ ℓ n); (max ℓ ℓ')
    /// a pattern: a name binds; _ binds nothing; (c p …) matches a constructor; (tup p q …) a tuple;
    /// again, at the one written place. (`where-by-one-name` breaks that rule, by way of `declared`.)
    /// and as `Entry::finish` did
    /// as [`check`] has it
    /// block. The names of a data type's constructors are added to `cons`.
    /// declared by the group that is being built, at this occurrence
    /// Each DECLARATION takes a `NameRef` of its own: built again under another clause, `h` is minted
    /// each declaration's report as `Entry::submit` gave it
    /// each module's records, of an entry that records
    /// Enter an export set: what each spelling denotes, constructors of one spelling together.
    /// first member's.
    /// One declaration, whose name `own` is declared already: a group of its own, or a member of a `mutual`
    /// One group. (mutual declaration …): every member's name is declared before any member is built.
    /// One part of the tuple pattern of a λ or a `let`. x: a name   _: no name   (tup p q …): a tuple inside it
    /// parameters, and of its body. A data type or a record has one, of its whole signature.
    /// the admitted constructors of that name
    /// The declaration's name is minted, and from here on denotes a member of the group being built.
    /// the declarations whose groups were installed from a record and not elaborated
    /// the first binder of each spelling in the declaration being read
    /// The item's content hashes (SHA-256). A definition has two: of its type with the number of its level
    /// the level parameters of the declaration being read, in order
    /// The name that a declaration goes by, and its place: f, or (f ℓ …) with its level parameters. Under
    /// what `then` made of the kernel session
    /// what the text exports
    /// whether the kernel checked it, or took it by its type alone or on trust
    ] {
    ] {
    ] {
    ] {
    ] {
    admission: antt_terms::trust::Admission,
    admitted(
    admitted(
    admitted(
    admitted(
    admitted(
    admitted(
    admitted(&format!(
    admitted(&format!(
    admitted(&format!(
    admitted(&format!(
    admitted(&format!(
    admitted(&format!(
    admitted(&format!(
    admitted(&format!("{}{}", NUMBERS[0], THE_REST[0]));
    admitted(OVER_PATHS[0]);
    alike(&second, &first);
    alike(&third, &first);
    allow_holes: bool,
    allow_holes: bool,
    allow_holes: bool,
    antt_terms::with_large_stack(move |stack| {
    antt_terms::with_large_stack(move |stack| {
    ArgPat, Argument, Bind, Blank, Builder, Case, Coe, Cof, Com, Dim, Face, Group, Hcom, LamBind,
    assert!(
    assert!(
    assert!(!reports.is_empty());
    assert!(!trust.on_trust.is_empty() && trust.on_trust.iter().all(own));
    assert!(crate::session::kernel::is_clean(&first.made.0));
    assert!(digests(&second.made) == digests(&first.made));
    assert!(errors.contains("[ k = 0 ↦ … ]"), "{errors}");
    assert!(errors.contains("Bool → A"), "{errors}");
    assert!(errors.contains("ExtBoundaryScope"), "{errors}");
    assert!(errors.contains(words), "{errors}");
    assert!(errors.contains(words), "{errors}");
    assert!(r.goals.is_empty() && !r.assumed);
    assert!(trust.assumed.is_empty());
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(&src[goal.span.start as usize..goal.span.end as usize], "?");
    assert_eq!(*status, Status::Rejected);
    assert_eq!(*status, Status::Rejected);
    assert_eq!(*status, Status::Rejected);
    assert_eq!(*status, Status::Rejected, "{errors}");
    assert_eq!(admitted.len() + 2, first.fared.len());
    assert_eq!(apart, (Status::Admitted, false, none()));
    assert_eq!(apart, (Status::Admitted, false, none()));
    assert_eq!(assumed, ["Cubical.half"]);
    assert_eq!(assumed, none());
    assert_eq!(boundary, [("i = 0", Some("b")), ("i = 1", Some("b"))]);
    assert_eq!(context(apart), of(&[("m", true), ("k", true)]));
    assert_eq!(context(one_list), of(&[("m'", false), ("m", true)]));
    assert_eq!(context(two_lists), context(one_list));
    assert_eq!(context, ["A", "a", "b"]);
    assert_eq!(context, [("b", Some("Bool")), ("i", Some("𝕀"))]);
    assert_eq!(contexts, [vec!["j", "k", "x"], vec!["m", "j", "k", "x"]]);
    assert_eq!(error.kind, ElabErrorKind::ExpectedType);
    assert_eq!(error.span.start as usize, src.find("(a A)").unwrap() + 3);
    assert_eq!(first.fared, plain.fared);
    assert_eq!(first.installed, [""; 0]);
    assert_eq!(first.installed, [""; 0]);
    assert_eq!(further, (Status::Admitted, false, vec!["half".to_string()]));
    assert_eq!(further, (Status::Skipped, false, none()));
    assert_eq!(goal.goal.as_ref().map(|t| &*t.glued), Some("Bool"));
    assert_eq!(goal.id, "half/?0");
    assert_eq!(goal.name.as_deref(), Some("rest"));
    assert_eq!(half, (Status::HasHoles, false, none()));
    assert_eq!(half, (Status::HasHoles, true, none()));
    assert_eq!(half.status, Status::HasHoles, "{:?}", half.errors);
    assert_eq!(held_otherwise_than(built, in_antt), [""; 0]);
    assert_eq!(held_otherwise_than(built, in_antt), [""; 0]);
    assert_eq!(held_otherwise_than(built, in_antt), [""; 0]);
    assert_eq!(held_otherwise_than(built, in_antt), [""; 0]);
    assert_eq!(held_otherwise_than(built, in_antt), ["Cubical.k"]);
    assert_eq!(held_otherwise_than(OVER_PATHS[0], OVER_PATHS[1]), [""; 0]);
    assert_eq!(held_otherwise_than(THE_REST[0], THE_REST[1]), [""; 0]);
    assert_eq!(here.exports, exports);
    assert_eq!(last(built).1, Status::Admitted);
    assert_eq!(modules, ["std.Prelude", "std.Theories.Share", "refs.main"]);
    assert_eq!(moved(&first.made, &plain.made), [""; 0]);
    assert_eq!(moved(&one, &again), [""; 0]);
    assert_eq!(moved(&one, &other), ["Cubical.two"]);
    assert_eq!(of("at-it").depends_on_holes, ["value"]);
    assert_eq!(r.status, Status::Unsolved);
    assert_eq!(second.fared, first.fared);
    assert_eq!(second.installed, admitted);
    assert_eq!(second.installed.iter().collect::<Vec<_>>(), declared);
    assert_eq!(second.records.len(), first.records.len());
    assert_eq!(stack.len(), 1, "a ( is not closed");
    assert_eq!(status, Status::Rejected);
    assert_eq!(third.installed, ["◌==◌", "Two", "one-is-one"]);
    assert_eq!(tried("b"), (true, None));
    assert_eq!(uses, (Status::Admitted, false, vec!["half".to_string()]));
    assert_eq!(uses, (Status::Skipped, false, none()));
    assert_ne!(one["Cubical.sym"].text, again["Cubical.sym"].text);
    at_once: Vec<DeclReport>,
    at_the_end: Vec<DeclReport>,
    Atom(String, Span),
    blocks: Vec<&'m Module<'t>>,
    BUILT_IN_AXIOMS, CheckOptions, DeclReport, MemoryModules, ModuleText, Modules, ProjectModules,
    check_as(home, src, allow_holes, None, then)
    check_at(LIB, src, allow_holes, then)
    check_then(src, |_| ()).0
    check_under(src, allowed, |g| {
    Cons(Vec<GlobalId>),
    const COMMUTES: &str = "(-> (PROP (Type u)) (B (BiClass (levels u l) PROP)) (P PROP) (Q PROP)
    const S1: &str =
    defs.chain(datas).chain(records).collect()
    digests: Vec<String>,
    earlier: Option<Vec<Vec<u8>>>,
    exports: Exports,
    fared: Vec<(String, Status, String)>,
    fcons : Tree → Forest → Forest
    first: BTreeMap<String, Var<'t>>,
    fn at(&self) -> Span {
    fn atom(&self) -> (&str, Span) {
    fn bind(&mut self, x: &Sx) -> Var<'t> {
    fn binders(&mut self, g: &mut Group<'t>, bs: &[Sx]) -> Vec<Bind<'t>> {
    fn cof(&mut self, g: &mut Group<'t>, c: &Sx) -> Cof<'t> {
    fn declaration(
    fn declare(&mut self, d: &[Sx]) -> NameRef<'t> {
    fn declared_name<'d>(&self, d: &'d [Sx]) -> (&'d str, Span) {
    fn dim(&self, r: &Sx) -> Dim<'t> {
    fn enter(&mut self, entry: &Entry<'t>, exports: &antt_elab::scope::ModuleExports) {
    fn faces(&mut self, g: &mut Group<'t>, fs: &[Sx]) -> Vec<Face<'t>> {
    fn file(&self, module: &str) -> Option<std::path::PathBuf> {
    fn level(&self, g: &mut Group<'t>, l: &Sx) -> Level {
    fn list(&self) -> &[Sx] {
    fn local(&self, x: &str) -> Option<Var<'t>> {
    fn member(
    fn pat(&mut self, g: &mut Group<'t>, p: &Sx) -> Pat<'t> {
    fn pat_head(&self, c: &str) -> PatHead<'t> {
    fn read(&mut self, name: &str) -> Result<ModuleText, String> {
    fn term(&mut self, g: &mut Group<'t>, t: &Sx) -> Node {
    fn tubes(&mut self, g: &mut Group<'t>, ts: &[Sx]) -> Vec<Tube<'t>> {
    fn tuple_pattern(&mut self, g: &mut Group<'t>, p: &Sx) -> TuplePattern<'t> {
    fn where_function(
    fnil : Forest
    for (a, b) in second.records.iter().zip(&first.records) {
    for (name, status, _) in &fared[fared.len() - 2..] {
    for (name, status, errors) in &first.fared {
    for (name, status, errors) in here.fared {
    for (name, status, errors) in reports {
    for (name, status, errors) in reports {
    for (wrong, said) in [
    for allowed in [false, true] {
    for home in [IN_THE_PORT, OVER_THE_PORT] {
    for name in ["half", "uses", "further", "apart"] {
    for name in ["signature", "codomain"] {
    for name in ["value", "at-it"] {
    for place in [
    for theirs in ["(-> (dom Bool) A)", "(= k 0)", "(fn x a)"] {
    for within in [
    for written in [
    for wrong in [
    from_records_as_fresh(LIB, src);
    Global(GlobalId),
    go : Nat → Nat
    go : Nat → Nat
    go : Nat → Nat
    go : Nat → Nat
    go = λ x. h x
    go = λ x. h x
    go = λ x. k
    go = λ x. k
    home: Home,
    home: Home,
    installed: Vec<String>,
    let ([half, uses, further, apart], assumed) = told(false);
    let ([half, uses, further, apart], assumed) = told(true);
    let (_, status, errors) = fared.last().expect("reported");
    let (_, status, errors) = last(&built.replace("(where ", "(where-by-one-name "));
    let (_, status, errors) = reports.last().expect("f");
    let (_, status, errors) = reports.last().expect("f");
    let (_, status, errors) = reports.last().unwrap();
    let (built, in_antt) = (
    let (one, again, other) = (hold(one), hold(again), hold(&other));
    let (there, exports) = held_of_antt_text("Cubical", in_antt);
    let [goal] = &half.goals[..] else {
    let again = "
    let alike = |a: &Run, b: &Run| {
    let alike = |n: &String| match (a.get(n), b.get(n)) {
    let alone = run(NOTHING_IMPORTED, &[]);
    let apart = "(fn f ((n Nat) (k Nat)) Nat (((zero) @k) k) (((suc m) @k) ?))";
    let boundary: Vec<(&str, Option<&str>)> = (goal.boundary.iter())
    let built = "
    let built = "
    let built = "
    let built = "
    let built = "(fn f ((k Nat)) Nat (where f (-> (dom Nat) Nat) (fn x k)) ((@k) (f k)))";
    let by_one_name = built.replace("(where ", "(where-by-one-name ");
    let by_one_name = built.replace("(where h ", "(where-by-one-name h ");
    let context = |decl: &str| -> Vec<(String, bool)> {
    let context: Vec<&str> = goal.context.iter().map(|e| &*e.name).collect();
    let context: Vec<(&str, Option<&str>)> = (goal.context.iter())
    let contexts: Vec<Vec<String>> = goals.map(names).collect();
    let datas = (g.datas().iter().flatten()).map(|d| {
    let declared: Vec<&String> = first.fared.iter().map(|(name, ..)| name).collect();
    let defs = g.defs().iter().flatten().map(|d| {
    let digests = |held: &BTreeMap<String, Held>| -> Vec<(String, Vec<String>)> {
    let earlier = "(fn f ((x (-> (y Nat) Nat)) (y Nat)) (-> (dom Nat) Nat) (() (fn @y ?)))";
    let error = &under.at_once.last().expect("bad").errors[0];
    let fared = check(&format!(
    let fared = check(&format!(
    let file = antt().join("port/seplogic/antt-project.json");
    let first = run(&[]);
    let first = run(&whole, &[]);
    let front = Library::of_files("front", "no-such-folder", (0..root).collect());
    let goal = &under.at_once.last().expect("k").goals[0];
    let goals = under.at_once.last().expect("f").goals.iter();
    let half = reports.iter().find(|r| r.name == "half").expect("reported");
    let here = check_under(&format!("{}{built}", NUMBERS[0]), false, held);
    let hold = |src: &str| {
    let holed = format!("{}{}", NUMBERS[0], built.replace("(fn x k)", "(fn x ?)"));
    let in_antt = "
    let in_antt = "
    let in_antt = "
    let in_antt = "
    let in_antt: &'static str = format!("{}{in_antt}", NUMBERS[1]).leak();
    let last = |text: &str| check(&format!("{}{text}", NUMBERS[0])).pop().expect("f");
    let modules: Vec<&str> = first.records.iter().map(|m| m.module.as_str()).collect();
    let mut admitted = Vec::new();
    let mut chars = src.char_indices().peekable();
    let mut names: Vec<_> = open.map(|i| (i.spelling.clone(), i.fixity)).collect();
    let mut project = Project::read(&file).unwrap_or_else(|why| panic!("{why}"));
    let mut stack: Vec<(Vec<Sx>, usize)> = vec![(Vec::new(), 0)];
    let names = |g: &antt_elab::report::Goal| -> Vec<String> {
    let names: std::collections::BTreeSet<&String> = a.keys().chain(b.keys()).collect();
    let none = Vec::<String>::new;
    let of = |name: &str| reports.iter().find(|r| r.name == name).expect("reported");
    let of = |names: &[(&str, bool)]| -> Vec<(String, bool)> {
    let of = |reports: &[DeclReport], name: &str| {
    let on_trust: Vec<&String> = (first.made.keys())
    let one = "
    let one_list = "(fn f ((n Nat) (m Nat)) Nat (((zero) @m) m) (((suc m) @m) ?))";
    let open = exports.names.iter().filter(|i| i.public);
    let other = one.replace("(def two Nat (suc (suc zero)))", "(def two Nat (suc zero))");
    let own =
    let own = format!("{}.", home.module);
    let plain = check_at(home, src, false, held);
    let print = antt_text::print::Printer::of(g, antt_terms::StackBudget::UNLIMITED);
    let r = of("domain");
    let records = (g.records().iter().flatten())
    let reports = check(&format!(
    let reports = check(&format!("{BASE}(def here (num 0) zero)"));
    let reports = check(&format!("{}{by_one_name}", NUMBERS[0]));
    let reports = check(&format!("{}{by_one_name}", NUMBERS[0]));
    let reports = check(src);
    let reports = check_with_holes(&src, false).at_once;
    let reports = check_with_holes(&src, true).at_the_end;
    let root = project.libraries.len();
    let run = |earlier: &[ModuleRecords]| {
    let run = |text: &str, earlier: &[ModuleRecords]| {
    let second = run(&first.records);
    let second = run(&whole, &first.records);
    let signature = |name: &str, admission, hash: antt_text::hash::Digest| {
    let sl = "seplogic.";
    let src = "(record R () (Type 0) (x (Unit (levels 0))))(def u R (record (x (tt (levels 0)))))(open x R (! u))";
    let src = format!(
    let src = format!(
    let src = format!("{BASE}{WITH_HOLES}");
    let src = format!("{BASE}{WITH_HOLES}");
    let src = format!("{}(fn bad ((A Nat) (a A)) A (() a))", NUMBERS[0]);
    let src = src.to_string();
    let third = run(&whole, &alone.records);
    let told = check_with_holes(&src, true);
    let told = |allowed: bool| {
    let tried = |contents: &str| {
    let trust = &second.made.0;
    let two_lists = "(fun f (-> (n Nat) (m Nat) Nat) (((zero) m) m) (((suc m) m) ?))";
    let under = check_under(src, false, then);
    let under = check_with_holes(&holed, false);
    let under = check_with_holes(&src, false);
    let under = check_with_holes(&src, false);
    let whole = format!("{NOTHING_IMPORTED}{SHARES}");
    let words = "one `NameRef` declares `f` and a `where`-function in its group";
    let words = "one `NameRef` declares the `where`-function `h` more than once";
    Let, LetBind, Level, Lhs, Module, Node, OpHead, Pat, PatHead, Tube, TuplePattern, Var,
    levels: &'m [NameRef<'t>],
    levels: Vec<String>,
    List(Vec<Sx>, Span),
    locals: usize,
    locals: Vec<(String, Var<'t>)>,
    made: T,
    module: "Cubical",
    module: "Front.Logic",
    module: "Front.Logic",
    module: "std.Prelude",
    module: &'static str,
    module: &'static str,
    modules: fn() -> Box<dyn Modules>,
    modules: || Box::new(Lib(antt().join("lib/src"))),
    modules: || Box::new(over_seplogic()),
    modules: || Box::new(over_seplogic()),
    modules: || {
    moved(&here.made, &there)
    names
    names.sort_by(|a, b| a.0.cmp(&b.0));
    names: NameTable<'s, 't>,
    node : Forest → Tree
    over_the_port(
    over_the_port(
    over_the_port(&format!(
    project.libraries.push(front);
    ProjectModules::new(project, root)
    pub data Fo : Type ℓ where
    pub data T : Type ℓ where
    records: Vec<ModuleRecords>,
    Sibling(NameRef<'t>),
    src: &str,
    src: &str,
    src: &str,
    src: &str,
    stack.pop().unwrap().0
    Status,
    std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../..")
    table: BTreeMap<String, Denotes<'t>>,
    text: &'static str,
    text: Vec<String>,
    then: fn(&antt_terms::Globals) -> T,
    then: fn(&antt_terms::Globals) -> T,
    then: fn(&antt_terms::Globals) -> T,
    then: fn(&antt_terms::Globals) -> T,
    type Run = Under<(antt_terms::globals::TrustReport, BTreeMap<String, Held>)>;
    use antt_elab::names::Name;
    where
    Where(NameRef<'t>),
    WhereFunction, mutual,
    while let Some((k, c)) = chars.next() {
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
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
  (((suc m)) (suc (suc (double m)))))
  (((zero) @k) (go k)) (((suc m) @k) (go m)))";
  (((zero)) zero)
  (() (fn i (hcom 0 1 a ((= i 0) j (p j)) ((= i 1) j a)))))
  (() (fn i (tuple (p i) (q i)))))
  (() (fn i x (h x i))))
  (() (fn j (coe j 1 k B ((proj 0 e) a)))))
  ((A B f (inc a)) (inc (f a)))
  ((A B f (squash x y i)) (squash (map-trunc A B f x) (map-trunc A B f y) i)))
  (-> (A (Type 0)) (B (Type 0)) (f (-> (dom A) B)) (h (-> (dom A) B))
  (-> (A (Type 0)) (B (Type 0)) (f (-> (dom A) B)) (h (-> (dom A) B))
  (-> (L (Type u)) (le (-> (dom L) (dom L) (Type k))) (A (Type v)) (a A) (Q (-> (dom A) L))
  (-> (M (Type l)) (S (Pcs M)) (A (Type v)) (a A)
  (-> (q PosShare)
  (-> (q PosShare)
  (-> (q PosShare)
  (-> (q PosShare)
  (-> (q PosShare) (Id (Part PosShare) (PosShare.op full_share q) none))
  (base S1)
  (data Forest () (Type 0) (fnil Forest) (fcons (-> (dom Tree) (dom Forest) Forest))))
  (data Tree () (Type 0) (node (-> (dom Forest) Tree)))
  (def (pair-a l') (-> (B (Type l')) (dom B) (times (dom A) (dom B))) (fn B b (tuple const-a b)))
  (def (the-unit-law-computes u v k)
  (def const-a A a)
  (def fourteen (◌≡◌ (◌+ᵇ◌ five nine) (b2 (b2 (b2 b0)))) refl))
  (def the-join-computes
  (def the-split-computes
  (def wrong
  (fn (imp A) a b (ext (i) A ((= i 0) a) ((= i 1) b))))
  (fn (twice-a l') ((B (Type l')) (n Nat)) A (where h (-> (dom Nat) A) (fn m a)) (() (h n)))
  (fn A a b (ext (i) A ((= i 0) a) ((= i 1) b))))
  (fn A a b (ext (i) A ((= i 0) a) ((= i 1) b))))
  (fn A a b c p q i (hcom 0 1 (p i) ((= i 0) j a) ((= i 1) j (q j)))))
  (fn A a b p i (hcom 0 1 a ((= i 0) j (p j)) ((= i 1) j a))))
  (fn A a b p i (hcom 0 1 a ((= i 0) j (p j)) ((= i 1) j a))))
  (fn A a i (com 0 1 k A a ((= i 0) j a) ((= i 1) j a))))
  (fn A a k (ext (i) (-> (dom Bool) A) ((= k 0) (fn x a)))))
  (fn A B e a i (vin i a ((proj 0 e) a))))
  (fn A B e i (V i A B e)))
  (fn A B e i (V i A B e)))
  (fn A B e i v (vproj i v e)))
  (fn A B f h e (path_to_id (fun_ext (fn x (id_to_path (e x)))))))
  (fn A B f h e i x (e x i)))
  (fn A B p a (coe 0 1 i (p i) a)))
  (fn A B p a (com 0 1 k (p k) a)))
  (fn A B p a i (com 0 1 k (p k) a ((= i 0) j (coe 0 j m (p m) a)))))
  (fn A n v (elim-with (fn _ _ Nat) v (vnil zero) (vcons m a (ih t h) (suc h)))))
  (fn A x y i (squash x y i)))
  (fn f h e (fun_ext e)))
  (fn f h e i x (e x i)))
  (fn i j (constant (the-cof (or (and (= i 0) (= j 1)) (= i 1))))))
  (fn j (constant (the-cof (all i (or (= i 0) (or (= i 1) (= j 0))))))))
  (fn j (constant (the-cof (all i (or (= i 0) (or (= i 1) (= j 0))))))))
  (fn L le A a Q refl))
  (fn m n e ((derived Nat no_confusion) (levels 0) (Id Nat m n) (suc m) (suc n) e (fn e₁ α e₁))))
  (fn M S A a (pure S a)))
  (fn n b (elim b (true (elim n (zero zero) (suc m m))) (false (elim n (zero zero) (suc @m (suc m)))))))
  (fn P m n e x (rw e x)))
  (fn P m n e x (rw-back e x)))
  (fn PROP B P Q (and_intro B (and_elim_l B) (and_elim_l B))))
  (fn PROP B P Q (and_intro B (and_elim_r B) (and_elim_l B))))
  (fn q (path_to_id (full_share-op q))))
  (fn q (path_to_id (PosShare.left_op_right q))))
  (fn q (path_to_id (PosShare.left_op_right q))))
  (fn q (path_to_id (PosShare.left_op_right q))))
  (fn q (tuple (proj 0 (PosShare.mem_left_op_right q)) (path_to_id (proj 1 (PosShare.mem_left_op_right q))))))
  (fn x (elim x (base base) (loop i (hcom 0 1 base ((= i 0) j (loop j)) ((= i 1) j base))))))
  (fn X x y q k (hcom 0 1 x ((= k 0) l (q l)) ((= k 1) l x))))
  (fun size (-> (dom Tree) Nat) (((node f)) (suc (sizes f))))
  (fun sizes (-> (dom Forest) Nat) (((fnil)) zero) (((fcons t f)) (suc (sizes f)))))
  (Id _ (PosShare.op (PosShare.left full_share) (PosShare.right full_share)) (some full_share))
  (inc (-> (dom A) (Trunc A)))
  (left_op_right full_share))
  (loop (ext (i) S1 ((= i 0) base) ((= i 1) base))))
  (mutual
  (op ◌≡◌ (transport (ua e) a) ((proj 0 e) a))
  (op ◌≡◌ f g)
  (op ◌≡◌ u v)
  (squash (-> (x (Trunc A)) (y (Trunc A)) (ext (i) (Trunc A) ((= i 0) x) ((= i 1) y)))))
  (suc (-> (dom Nat) Nat)))
  (vcons (-> (n Nat) (dom A) (dom (Vec A n)) (Vec A (suc n)))))
  (vnil (Vec A zero))
  (where go (-> (dom Nat) Nat) (fn x (h x)) (where h (-> (dom Nat) Nat) (fn y k)))
  (zero Nat)
  abbrev pub const-a : A
  abbrev pub pair-a {ℓ'} : (B : Type ℓ') → B → A × B
  abbrev pub twice-a {ℓ'} : (B : Type ℓ') (n : Nat) → A
  base : S1
  const-a = a
  false : Bool
  l : Nat → T
  left_half-sup-right_half)
  loop : (i : 𝕀) → S1 [ i = 0 ↦ base | i = 1 ↦ base ]
  mutual
  pair-a = λ B b. (const-a , b)
  pub data Forest : Type 0 where
  pub data Tree : Type 0 where
  pub fst : A
  pub size : Tree → Nat
  pub sizes : Forest → Nat
  pub snd : B fst
  r : Nat → T
  size (node f) = suc (sizes f)
  sizes (fcons t f) = suc (sizes f)
  sizes fnil = zero
  suc : Nat → Nat
  suc : Nat → Nat
  true : Bool
  twice-a B n = h n
  vcons : (n : Nat) → A → Vec A n → Vec A (suc n)
  vnil : Vec A zero
  where
  where
  where
  where
  zero : Nat
  zero : Nat
"
"
"
"
"
"
"
"
"
"
",
",
",
",
",
",
",
",
",
",
",
",
",
";
";
";
";
";
";
";
";
";
";
";
";
";
#[derive(Clone)]
#[derive(Clone, Copy)]
#[derive(Debug)]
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
(data Bool () (Type 0) (true Bool) (false Bool))
(data Bool () (Type 0) (true Bool) (false Bool))
(data M () (Type 0) (o M) (t (-> (dom M) M)))
(data N () (Type 0) (z N) (s (-> (dom N) N)))
(data Nat () (Type 0)
(data Nat () (Type 0) (zero Nat) (suc (-> (dom Nat) Nat)))
(data Nat () (Type 0) (zero Nat) (suc (-> (dom Nat) Nat)))
(data Nat () (Type 0) (zero Nat) (suc (-> (dom Nat) Nat)))",
(data S1 () (Type 0)
(data S1 () (Type 0) (base S1) (loop (ext (i) S1 ((= i 0) base) ((= i 1) base))))
(data S1 () (Type 0) (base S1) (loop (ext (i) S1 ((= i 0) base) ((= i 1) base))))
(data S1 () (Type 0) (base S1) (loop (ext (k) S1 ((= k 0) base) ((= k 1) base))))
(data T () (Type 0) (l (-> (dom Nat) T)) (r (-> (dom Nat) T)))
(data Trunc ((A (Type 0))) (Type 0)
(data Two () (Type 0) (one Two) (two Two))
(data Unit () (Type 0) (tt Unit))
(data Unit () (Type 0) (tt Unit))
(data Vec ((A (Type 0))) (-> (dom Nat) (Type 0))
(def (and-commutes u l) {COMMUTES}
(def (Path l) (-> (A (Type l)) (a A) (b A) (Type l)) (fn A a b (ext (i) A ((= i 0) a) ((= i 1) b))))
(def (pure-frames l v)
(def (refl l) (-> (A (Type l)) (a A) (Path (levels l) A a a)) (fn A a i a))
(def (U l) (Type (+ l 1)) (Type l))
(def (wrong u l) {COMMUTES}
(def (wrong u v k)
(def a_pair (Pair Bool (fn _ Nat)) (record (fst true) (snd zero)))
(def along (-> (A (Type 0)) (a A) (i I) A) (fn A a i a))
(def along (-> (i I) Nat) (fn i zero))";
(def apart Bool true)
(def at-it value ?)
(def at-one (Path (levels 1) (Type 0) Unit Unit) (refl (levels 1) (Type 0) Unit))
(def at-the-full-share
(def at_zero (-> (A (Type 0)) (a A) (b A) (p (Path A a b)) A) (fn A a b p (p 0)))
(def at_zero (Path (levels 0) Unit tt tt) (refl (levels 0) Unit tt))
(def back (-> (a Bool) (b Bool) (p (◌≡◌ a b)) (◌≡◌ b a)) (fn a b p (sym p)))
(def Bin-set (IsSet Bin) (subst IsSet ℕ≡Bin ℕ_set))
(def both (-> (a Bool) (b Bool) (c Bool) (p (◌≡◌ a b)) (q (◌≡◌ b c)) (◌≡◌ a c)) (fn a b c p q (◌∙◌ p q)))
(def by-rw (-> (P (-> (dom Nat) (Type 0))) (m Nat) (n Nat) (e (Path Nat m n)) (x (P n)) (P m))
(def by-rw-back (-> (P (-> (dom Nat) (Type 0))) (m Nat) (n Nat) (e (Path Nat m n)) (x (P m)) (P n))
(def by-ua (◌≡◌ Bool Bool) (ua (id_equiv Bool)))
(def cases (-> (t T) Nat) (fn t (elim t (l m m) (r @m (suc m)))))
(def closed (Eq true true) (fn i true))
(def closed (ext (i) _ ((= i 0) true) ((= i 1) true)) (fn i true))
(def codomain (-> (b Bool) ?) (fn b b))
(def com-const (-> (A (Type 0)) (a A) (Path A a a))
(def com-line (-> (A (Type 0)) (B (Type 0)) (p (Path1 (Type 0) A B)) (a A) B)
(def com-tube (-> (A (Type 0)) (B (Type 0)) (p (Path1 (Type 0) A B)) (a A) (i I) B)
(def commutes (◌≡◌ (◌+ᵇ◌ five nine) (◌+ᵇ◌ nine five)) (+ᵇ_comm five nine))
(def computes (Path Bool (transport Bool Bool (fn i Bool) true) true) (refl Bool true))
(def constant (-> (p F) (cof p) Bool) (fn p true))
(def constant-path (-> (A (Type 0)) (h (IsProp A)) (IsProp A)) (fn A h x y i (h x y i)))
(def domain (-> (x _) Bool) (fn x true))
(def either (Path Nat (num 1) 1) (refl Nat 1))"
(def elims (-> (n Nat) (b Bool) Nat)
(def ends (-> (A (Type 0)) (a A) (b A) (p (Path A a b)) (Path A (p 0) (p 1))) (fn A a b p i (p i)))
(def Eq (-> (imp A (Type 0)) (a A) (b A) (Type 0))
(def every (-> (j I) (cof (all i (or (= i 0) (or (= i 1) (= j 0))))) Bool)
(def every-computes (-> (j I) (cof (= j 0)) Bool)
(def face (-> (i I) (j I) (cof (or (and (= i 0) (= j 1)) (= i 1))) Bool)
(def fast-commutes (◌≡◌ (◌+ᶠ◌ five nine) (◌+ᶠ◌ nine five)) (+ᶠ_comm five nine))
(def five Bin (b1 (b2 b0)))
(def flip (-> (dom S1) S1)
(def found Bool (idi true))
(def four Nat (double two))
(def four Nat (double two))
(def full-op
(def funext
(def further (Path Bool true true) uses)
(def given Bool (idi (named A Bool) true))
(def half (-> (b Bool) (Path Bool b b)) (fn b i (? rest)))
(def id_fun_ext
(def idi (-> (imp A (Type 0)) (a A) A) (fn a a))
(def inner (-> (dom (times (dom Bool) (dom (times (dom Nat) (dom Nat))))) Nat) (fn (tup _ (tup m _)) m))
(def inside (-> (i I) (sub Bool ((= i 0) true))) (fn i true))
(def into (-> (A (Type 0)) (B (Type 0)) (e (Equiv A B)) (a A) (i I) (V i A B e))
(def iso (Iso N M) (record (fun to) (inv from) (rinv to-from) (linv from-to)))
(def its-first Bool (field fst a_pair))
(def left_op_right
(def length (-> (A (Type 0)) (n Nat) (v (Vec A n)) Nat)
(def let-bare Nat (let x zero (suc x)))
(def let-typed Nat (let x Nat zero (suc x)))
(def line (-> (A (Type 0)) (a A) (ext (i) A)) (fn A a i a))
(def loop-path (Path S1 base base) (fn i (loop i)))
(def M-is-set (IsSet M) (subst IsSet same-type N-is-set))
(def moved (-> (A (Type 0)) (B (Type 0)) (p (◌≡◌ A B)) (a A) B) (fn A B p a (transport p a)))
(def N-is-set (IsSet N) (tactic hlevel 1))
(def nine Bin (b1 (b2 (b1 b0))))
(def none (Path Nat zero (num 0)) (refl Nat zero))
(def none-at-length (Path Nat zero (num 000)) (refl Nat zero))
(def one (Path Nat (suc zero) (num 1)) (refl Nat (suc zero)))
(def one-at-length (Path Nat (suc zero) (num 001)) (refl Nat (suc zero)))
(def one-is-one (◌==◌ one one) refl)
(def open (-> (b Bool) (Eq b b)) (fn b i b))
(def open (-> (b Bool) (ext (i) _ ((= i 0) b) ((= i 1) b))) (fn b i b))
(def opened Bool (field fst a_pair))
(def out-of (-> (A (Type 0)) (B (Type 0)) (e (Equiv A B)) (i I) (v (V i A B e)) B)
(def outer (-> (A (Type 0)) (a A) (k I) (Type 0))
(def outside (-> (i I) (s (sub Bool ((= i 0) true))) Bool) (fn i s s))
(def outside Bool (const-a Bool true))
(def pair (times (dom Bool) (dom Nat)) (tuple true zero))
(def partial (-> (i I) (cof (or (= i 0) (= i 1))) Bool) (fn i (sys ((= i 0) true) ((= i 1) false))))
(def Path (-> (A (Type 0)) (a A) (b A) (Type 0))
(def Path (-> (A (Type 0)) (a A) (b A) (Type 0)) (fn A a b (ext (i) A ((= i 0) a) ((= i 1) b))))
(def path (-> (A (Type 0)) (a A) (ext (i) A ((= i 0) a) ((= i 1) a))) (fn @A @a @i a))
(def Path (-> (X (Type 0)) (x X) (y X) (Type 0)) (fn X x y (ext (k) X ((= k 0) x) ((= k 1) y))))
(def Path1 (-> (A (Type 1)) (a A) (b A) (Type 1))
(def pointwise (-> (f (-> (dom Bool) Bool)) (h (-> (dom Bool) Bool)) (e (-> (x Bool) (◌≡◌ (f x) (h x)))) (◌≡◌ f h))
(def pointwise (-> (f (-> (dom Bool) Nat)) (h (-> (dom Bool) Nat)) (e (-> (x Bool) (Eq (f x) (h x)))) (Eq f h))
(def pred (-> (dom Nat) Nat) (cases (zero zero) (suc n n)))
(def prelude-inc (-> (A (Type 0)) (a A) (∥◌∥₁ A)) (fn A a (∣◌∣₁ a)))
(def prelude-squash (-> (A (Type 0)) (IsProp (∥◌∥₁ A))) (fn A x y i (squash₁ x y i)))
(def proof-domain (-> (i I) (dom (prf (= i 0))) Bool) (fn i true))
(def refl (-> (A (Type 0)) (a A) (Path A a a)) (fn A a i a))
(def same (-> (n Nat) Nat) (fn n (elim n (zero zero) (suc (ih m h) (suc h)))))
(def same (◌≡◌ true true) refl)
(def same-type (◌≡◌ N M) (iso_to_path iso))
(def second Nat (proj 1 pair))
(def Sig (Type 1) (times (A (Type 0)) (dom A)))
(def sig Sig (tuple Bool true))
(def signature ? true)
(def square (-> (A (Type 0)) (a A) (ext (i j) A ((= i 0) a) ((= j 1) a))) (fn A a i j a))
(def squashed (-> (A (Type 0)) (x (Trunc A)) (y (Trunc A)) (Path (Trunc A) x y))
(def suc-injective (-> (m Nat) (n Nat) (e (Id Nat (suc m) (suc n))) (Id Nat m n))
(def swap (-> (dom (times (dom Bool) (dom Nat))) (times (dom Nat) (dom Bool))) (fn (tup x y) (tuple y x)))
(def swap-let (-> (p (times (dom Bool) (dom Nat))) (times (dom Nat) (dom Bool))) (fn p (let (tup x y) p (tuple y x))))
(def sym (-> (A (Type 0)) (a A) (b A) (p (Path A a b)) (Path A b a))
(def sym (-> (A (Type 0)) (a A) (b A) (p (Path A a b)) (Path A b a))
(def sym (-> (X (Type 0)) (x X) (y X) (q (Path X x y)) (Path X y x))
(def the-composite-is-defined
(def the-halves-join (◌≡◌ (sup left_half right_half) top)
(def three (Path Nat (sum (suc zero) (suc (suc zero))) (suc (suc (suc zero)))) (refl Nat (suc (suc (suc zero)))))
(def three Nat (op ◌+◌ (suc hidden) (suc (suc zero))))
(def trans (-> (A (Type 0)) (a A) (b A) (c A) (p (Path A a b)) (q (Path A b c)) (Path A a c))
(def transport (-> (A (Type 0)) (B (Type 0)) (p (Path1 (Type 0) A B)) (a A) B)
(def tubes (-> (A (Type 0)) (a A) (i I) A) (fn A a i (hcom 0 1 a ((= i 0) j a) ((= i 1) @j a))))
(def two (Path Nat (suc (suc zero)) (num 2)) (refl Nat (suc (suc zero))))
(def two Nat (suc (suc zero)))
(def two Nat (suc (suc zero)))
(def typed (-> (dom Nat) Nat) (fn (: n Nat) n))
(def ua (-> (A (Type 0)) (B (Type 0)) (e (Equiv A B)) (Path1 (Type 0) A B))
(def uses (Path Bool true true) (half true))
(def V-line (-> (A (Type 0)) (B (Type 0)) (e (Equiv A B)) (i I) (Type 0))
(def value (Type 0) ?)
(def variable (-> (p F) (cof p) Bool) (fn p (constant (the-cof p))))
(def wrong
(def wrong (Path Nat (sum (suc zero) (suc (suc zero))) (suc (suc zero))) (refl Nat (suc (suc zero))))"
(def wrong-universe
(def ◌==◌ (-> (imp A (Type 0)) (dom A) (dom A) (Type 0)) (fn (imp A) a b (Id A a b)))
(fn (fun_ext l l') ((imp A (Type l)) (imp B (-> (dom A) (Type l'))) (imp f (-> (x A) (B x))) (imp g (-> (x A) (B x)))
(fn (PathP l) ((A (-> (dom I) (Type l))) (a (A 0)) (b (A 1))) (Type l) (() (ext (i) (A i) ((= i 0) a) ((= i 1) b))))
(fn (refl' l) ((imp A (Type l)) (imp a A)) (op ◌≡◌ a a) (() (fn _ a)))
(fn (sym l) ((imp A (Type l)) (imp a A) (imp b A) (p (op ◌≡◌ a b))) (op ◌≡◌ b a)
(fn (transport l) ((imp A (Type l)) (imp B (Type l)) (p (op ◌≡◌ A B)) (a A)) B (() (coe 0 1 i (p i) a)))
(fn (ua l) ((imp A (Type l)) (imp B (Type l)) (e (Equiv A B))) (op ◌≡◌ A B) (() (fn i (V i A B e))))
(fn (ua-β l) ((imp A (Type l)) (imp B (Type l)) (e (Equiv A B)) (a A))
(fn (Σ_path l l') ((imp A (Type l)) (imp B (-> (dom A) (Type l')))
(fn apart ((k Nat) (n Nat)) Nat (((zero)) (elim k (zero zero) (suc p p))) (((suc m)) (apart k m)))
(fn dep ((A (Type 0)) (B (-> (dom A) (Type 0))) (a A) (b (B a))) (B a) (() b))
(fn down ((n Nat)) Nat (((zero)) zero) (((suc @n)) (down n)))
(fn f ((n Nat) (j Nat) (k Nat)) Nat (where go (-> (dom Nat) Nat) (fn x k)) (((zero) @j @k) (go j)) (((suc m) @j @k) (go j)))";
(fn f ((n Nat) (k Nat)) Nat
(fn half ((acc Nat) (n Nat)) Nat (((zero)) acc) (((suc (zero))) acc) (((suc (suc m))) (half (suc acc) m)))
(fn id ((A (Type 0)) (a A)) A (() a))
(fn implicit ((imp A (Type 0)) (a A)) A (() a))
(fn partial ((i I) (cof (= i 0)) (n Nat)) Nat (() n))
(fn sum ((acc Nat) (n Nat)) Nat (((zero)) acc) (((suc m)) (sum (suc acc) m)))
(fn sum ((acc Nat) (n Nat)) Nat (((zero)) acc) (((suc m)) (sum (suc acc) m)))
(fun double (-> (dom Nat) Nat)
(fun double (-> (dom Nat) Nat) (((zero)) zero) (((suc n)) (suc (suc (double n)))))
(fun first (-> (dom (times (dom Bool) (dom Nat))) Bool) (((tup b _)) b))
(fun from (-> (dom M) N) (((o)) z) (((t m)) (s (from m))))
(fun from-to (-> (n N) (◌≡◌ (from (to n)) n)) (((z)) refl) (((s n)) (ap s (from-to n))))
(fun map-trunc (-> (A (Type 0)) (B (Type 0)) (f (-> (dom A) B)) (dom (Trunc A)) (Trunc B))
(fun same (-> (dom S1) S1) (((base)) base) (((loop i)) (loop i)))
(fun to (-> (dom N) M) (((z)) o) (((s n)) (t (to n))))
(fun to-from (-> (m M) (◌≡◌ (to (from m)) m)) (((o)) refl) (((t m)) (ap t (to-from m))))
(fun unit-is-prop (IsProp Unit) (((tt) (tt)) (fn i tt)))
(import @SL.Bi.Class)
(import @SL.Ra.TreeShare) (import std.Path) (import std.Bool)
(import @SL.Sem.Wpt) (import @SL.Ra.Pcs) (import @SL.Bi.Basic) (import std.Path)
(import @SL.Sem.Wpt.Frameable)
(import seplogic.Ra.TreeShare) (import collections.Part) (import std.Identity)
(import std.Path) (import std.Equiv) (import std.Univalence)
(import std.Path) (import std.Equiv) (import std.Univalence)
(import std.Path) (import std.Identity)
(import std.Path) (import std.Nat) (import std.Binary)
(infixl 4 (fn (◌≡◌ l) ((imp A (Type l)) (a A) (b A)) (Type l) (() (ext (i) A ((= i 0) a) ((= i 1) b)))))
(infixl 6 (fun ◌+◌ (-> (dom Nat) (dom Nat) Nat) (((zero) n) n) (((suc m) n) (suc (op ◌+◌ m n)))))
(module refs.main)
(module std.Theories.Share)
(mutual
(mutual
(open fst Pair a_pair)
(private (def hidden Nat zero))
(record (Pair l l') ((A (Type l)) (B (-> (dom A) (Type l')))) (Type (max l l')) (fst A) (snd (B fst)))
(section (l) ((A (Type l)) (a A))
(unfolding (left top left_half rel BinTree.rel BinTree.reduce BinTree.mk)
(unfolding (OrdCont.bind OrdCont.pure)
(unfolding (sucᵇ) (def fast-fourteen (◌≡◌ (◌+ᶠ◌ five nine) (b2 (b2 (b2 b0)))) refl))
(unfolding (sup left_half right_half BinTree.sup BinTree.reduce BinTree.mk ◌||◌)
(unfolding (sup left_half right_half BinTree.sup BinTree.reduce BinTree.mk ◌||◌)
(unfolding (transport) (def computes (◌≡◌ (transport by-ua true) true) refl))
(unfolding (transport) (def two-carried (◌≡◌ (transport same-type (s (s z))) (t (t o))) refl))
(unfolding (◌+ᵇ◌ add_along double from_ℕᵇ sucᵇ to_ℕᵇ ℕ≅Bin ◌+◌)
) -> (BTreeMap<String, Held>, Exports) {
) -> (Vec<(String, Status, String)>, T) {
) -> Under<T> {
) -> Under<T> {
) -> Under<T> {
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//!
//!
//! (`antt_elab::session::entry`), as a host's reader does.
//! `Front::member`, `Front::declaration` and `check_as` have those of the declarations: each is the
//! declaration groups through the surface builder (`antt_elab::build`) and the session entry
//! Every cubical form of antt, built by a front end that is not antt's. It uses what is public, and the
//! tests' rig for records (`Entry::open_recording`). It reads a small language of its own and makes
//! The language is s-expressions. `Front::term` has one arm for each form of a term, and
//! the ones antt's own scope checker would make of the same program (`build.rs`, beside
//! Their declarations must be ADMITTED by the kernel, but for the few that a test says must not be.
//! this file, holds the builder to that over the fixtures and the libraries).
//! What it shows: nothing cubical needs antt's parser. What it does not show: that the trees are
//! worked example of that form's builder call. The programs at the end use each arm once or more.
///
///
///
///
/// [`check_at`]. With `earlier` the entry records: it is handed those packs ([`ModuleRecords::bytes`]), installs what it
/// [`check_then`] with or without `CheckOptions::allow_holes`, and with the reports whole as well.
/// [`check_under`] for a module of the name, and with the resolver, that `home` says.
/// [`check_under`], and the definitions that the kernel then holds by their type alone.
/// [`check`], and what `then` makes of the kernel session when the module is finished.
/// `1` too. It is read by the type expected, and refused wherever a dimension is expected, where
/// `a == b` from its two ends alone. `Group::ext` wants the type: a `_` there is a blank, which the ends do not
/// `BASE`'s `Bool` and `Nat`, in this front end's language and in antt's.
/// `Entry::open` import lines and a resolver.
/// `Finished::globals` is the kernel session, and each item in it carries the digests the kernel took
/// `h` under it is not.
/// `hlevel` proves) to the other. A value carried over computes.
/// `laws_carried_from_unary_to_binary_numbers_by_import`. The steps: the maps by clauses,
/// `lib`'s `◌≡◌` does (which has a level parameter too). It is one definition, and needs no import.
/// `node (leaf true) (leaf false)` and `node (leaf false) (leaf true)` is
/// `node (leaf true) (leaf true)`, which `BinTree.reduce` collapses to `leaf true`. And the full share's
/// `std.Identity`'s `path_to_id` takes. One import line for each module whose names are mentioned.
/// A constructor is named by its candidate set, a path constructor too. Named the way a definition
/// a declaration with a hole reaches the kernel, and whoever mentions it is not checked. With the
/// a function into a path type, and the ordinary λ, checked against a path type, binds a
/// A goal stands at its `?` and lists the names as they are written; an error in a parameter's type
/// A hole is a node like any other (`Group::hole`), and what it leaves is in its declaration's
/// A hole with contents: antt tries them against the type and each face, and says whether they
/// A language whose functions have ONE parameter list, `fn id(A: Type 0, a: A) -> A = a`, needs no second
/// A library of the front end's own over the port and over antt's own library, which is named `std`: here
/// A module that mentions nothing of what [`SHARES`] imports. Its equality is `Id` at `Type 0` alone.
/// A name that the module declares comes back as it is written inside the module, `Bool`, as for a
/// A numeral that a front end builds with `Group::numeral` is a number wherever it stands, `0` and
/// A real change of representation, by import: `lib`'s `Binary` has the numbers in bijective base 2,
/// A refusal that spells out what to write instead spells it in antt's syntax, and sets none of
/// A tactic is no term, and a call names a tactic, one of its shapes, and as many arguments as the shape takes. Anything else
/// addition on the digits that inherits them. A front end names them like anything else of `lib`:
/// afterward elaborates the same.
/// an `elim`, a type's binders and its λ's, two tubes.
/// An `open` admits nothing, and the front end builds the opened value again at each use. antt's
/// An s-expression, with its place in the text.
/// and never `refl`. A `J` or a match on it is not stuck: antt's eliminator computes on it, by a
/// antt's folder.
/// antt's own library, found by this front end's own resolver. `Cubical` is no file of it.
/// antt's own library, imported. The path vocabulary, `◌≃◌` with its lemmas and univalence are
/// Asserts that `built`, after [`NUMBERS`], is admitted and exports what `in_antt` does, the same program in antt's
/// Asserts that `src`, which a plain entry admits whole, fares the same in an entry that records. One more run is
/// between the types, and `subst` to carry a fact about the one (that it is a set, which
/// can of them, unchecked, and gives its own packs back.
/// carried across, that the type is a set.
/// coercion in the motive; `fixtures/accept/indexed-families/CanonicityThroughId.core.antt`.)
/// compared with a module that was built it has to bear that module's name.
/// context, the type and the boundary come back as TEXT, in antt's own syntax: a front end that
/// decide, so the definition is not admitted. A definition with the type as an implicit argument finds it, as
/// declaration under which none stands. The reports of `Entry::submit` say it at once.
/// declares the three. The text's module counts as one more module of the library `seplogic`, though
/// definitions of `lib`, not of the prelude, so a front end that wants them by name gives
/// dimension; a dimension variable is mentioned like any local. No `0` or `1`, no path type of
/// do, behind the library's name: `std` is the root, `lib/src/Lib.antt`, and `std.Nat.Fin` is `lib/src/Nat/Fin.antt`.
/// Each exported spelling with its fixity, by spelling. What is private is not among them.
/// elaborate one text differently: compare runs of one build.
/// end's language and in antt's. The bodies are those of `lib/src/Path.antt` and `lib/src/Univalence.antt`. Unlike
/// end's own.
/// entry that declares nothing imports it. Kernel names begin with the module's name, so to be
/// Equal digests under equal names mean equal terms. A digest that differs shows less: the two
/// Every item of a finished module's kernel session, the prelude's and the imports' too, by its
/// fit. The declaration has a hole either way.
/// Forms of a declaration and of a term that are not cubical, in this front end's language and in antt's.
/// found can change (docs/export-format.md, "What a digest identifies"). Two builds of antt may
/// Function extensionality for the INDUCTIVE identity type, `Id`, in which a host's theories may state
/// handed that run's packs. It must install every declaration, give the same packs back and leave items of the same digests.
/// here a law of each addition used at two numerals, a sum computed by each, and one more fact
/// here names, universes, application, λ, Π, data and clauses. The prelude's `IsProp A` unfolds to
/// holes, and holds several modules, named as Rattle names a file's module. But it has import lines, and
/// How `text` fares in each of the two homes. Its `@SL.` stands for the port's `seplogic.`, the
/// How this front end finds antt modules: the files of antt's own library, `lib/src`. (A front end brings its
/// In no digest: which binders are implicit, what an implicit binder is called (`{x = e}` goes by
/// Inside its own binder's scope an occurrence may not bind again: the session refuses the group.
/// interface's projections, applied; the proof, of its laws.
/// is the front end's mistake, and the session says so.
/// is, it is the front end's mistake, and the session says so. (It does not reach the elaborator,
/// It is added to the project as data, and no file is written. The port is a dependency now, so
/// it is no change of representation: for that see
/// It stands so only if its type is whole and its holes are all that is
/// it, and so does which subterms are shared, which writing out an argument that antt would have
/// its modules are `seplogic.…`. Dependencies are strict: to import `std.…` itself
/// kernel name (a `mutual` block of data types is one item, under its first type's name).
/// left part is the left half.
/// Level parameters, and level arguments given outright: one path type for every universe.
/// locals the section's parameters are.
/// module written in antt's own text.
/// modules, `std.…` and `collections.…` for its dependencies'.
/// must be rejected for a type that does not match.
/// name of one that the import lines load.
/// names stand in the text.
/// no file of that name is there: it imports as the port's files do, `seplogic.…` for the port's
/// Nor may it have the `NameRef` of the function that it stands under, though it may have its name.
/// occurrence of `A` and `a`: the signature binds each written name, and every clause binds it again.
/// on it, at whatever remove, and the kernel's own list. So a report that names no hole is of a
/// One item as the kernel holds it.
/// One occurrence may bind twice wherever neither binder stands in the other's scope: two cases of
/// One written where-function of a function that becomes several clauses is built under each of
/// one's own, no Kan operation.
/// option it stands by its type alone, as an assumption, and its users are checked against that.
/// own [`Modules`]; `antt_elab::session` has three: none, a project's, in memory.) It names them as their own `use` lines
/// own text takes only a name and projections there; the builder takes any node. A hole in it is
/// Path types and their first lemmas over every universe, with function extensionality and univalence, in this front
/// Rattle's has none.
/// Read `src`, build and submit each declaration, and say how each fared: (name, status, errors).
/// record's parameters), and name other items by name.
/// report. Here one stands under a dimension, where a path's two ends bound what may fill it. The
/// reported under the first opened name, so that no module with a hole in it reads as whole.
/// satisfies the frame rule's hypothesis at the model's assertions, over any partial commutative
/// semigroup.
/// shows them shows antt's spelling of its user's terms. The hole's name and place are the front
/// stands in the parameter list.
/// statement names nothing cubical; only the proof does. (The proof is a formal coercion in `Id`
/// syntax. Returns the names of the kernel's items that differ between the two.
/// terms may still read the same. It is of the term as elaborated, so the order of faces shows in
/// that library's modules are `std.Identity`, `std.Path` and so on. Rattle's own unit is named `std` too.
/// that), what is private, fixities. So equal digests do not show that text which uses these items
/// The abstract interface of a logic of bunched implications. The statement is made of the
/// The entry is opened the way Rattle opens its own: it records, installs on the caller's grant, allows
/// The first program of the test below, in antt's own syntax.
/// the front end's library declares `std` too.
/// the front end's own text into it. Here a face mentions a dimension bound outside the type.
/// The MECHANISM by which a fact is carried from one representation of the numbers to another.
/// The monad of predicate transformers: its left unit law computes at a postcondition, and `pure`
/// The name that `text` spells in antt's own notation, or else the atom of those characters.
/// The name that a text's module goes by, and how the modules that it imports are found.
/// The names of the items that two sessions do not hold alike.
/// the node of `Group::dim` is taken.
/// the path `ℕ≡Bin`, addition and its laws carried along it from the unary numbers, and a fast
/// The ported separation logic, `port/seplogic` over `lib` and `port/collections`, as the port's own project file
/// the prelude's `Equiv`, not over the library's `◌≃◌`.
/// The resolver of a library `front`, which depends on the port's three libraries.
/// The rule on declared names holds at any depth: here `go` is minted anew for each clause, and the
/// The same port under a library of the front end's own, which holds no antt file and has no folder.
/// The text's first module is `std.Prelude`, which is none of antt's: no module of the text can have the
/// The two types here are both unary, with the constructors renamed, so
/// their equations: across `lib`'s bridge, `id_to_path` and `path_to_id`, with `fun_ext` between. The
/// their round trips by induction, `lib`'s `Iso` by a record literal, `iso_to_path` for the path
/// them. Its binders may be the same; its DECLARED name is minted anew for each, at the one place.
/// there, each binder has a name and a type of its own, each clause names every implicit argument, and `ua` is over
/// Three things then say so: the report of the declaration itself, the report of each that rests
/// too. A `_` there is a blank and no goal. A definition WHOSE VALUE is a type may have a hole for it, and is admitted by its signature.
/// Tree shares. The values on the right were worked out by hand from the port's clauses. The join of
/// Two laws of the port's tree shares, stated by the inductive `Id`. The port proves them as paths, which
/// undetermined: see `CheckOptions::allow_holes`, and the test after the next.
/// What [`check_under`] gives back.
/// What a front end reaches with NO cubical former at all:
/// What a hole does to the declarations after it. Without `CheckOptions::allow_holes` nothing of
/// What a name of the text denotes outside the locals.
/// What stands around a declaration: the level names and the blocks of the section that it is in, and how many
/// What the kernel holds for a module written in antt's own syntax, and what the module exports: an
/// when it admitted the item. They leave out places and the names of bound variables (but not of a
/// Where a TYPE stands, a hole is a goal, and a definition with one in its signature is not admitted, with the option
/// Whether two texts put the same items into the kernel can be asked of the kernel.
/// Which of two binders of one spelling the body can write is the one bound last, wherever their
/// which would blame antt.)
/// whole name, which is read alike in either home. Every declaration must be admitted, but for one named `wrong`, which
; (a clause cannot take the path's dimension as a pattern: it is bound on the right)
; 5 + 9 = 14, by computation, through the unary numbers and on the digits
; 5 + 9 = 9 + 5, from the law that was proved for the unary numbers only
; [φ] standing as a type in an unnamed domain
; [φ] → A: a partial element, by a system. A proof of φ is never written: no λ binds one, no argument gives one
; A [φ ↦ u]: the elaborator puts in_s and out_s in where a subtype meets its base
; a function that takes a dimension
; a lemma of the port, used
; a line with no boundary, a path, its ends by application, a square with a partial boundary
; a mutual block of data types, and one of functions over them
; a path to fill: the goal has a context, a type and a boundary
; a postcondition where a value is wanted
; a recursive function on it by clauses: the path case calls itself on the ends
; a section: its parameters are given outside it. In it: a level of a declaration's own, a where-function, a mutual block
; a value, carried: it computes to its image under the map
; an elim with no motive, and one that is a function
; an indexed family, and an elim over it, its motive given, that names an induction hypothesis
; by clauses
; com along a line that varies, alone and with a tube over the line
; each cofibration former, where a term stands: an argument for a (p : 𝔽)
; elim: the path constructor's case binds its dimension
; Equiv is the prelude's: a front end finds it in Entry::prelude()
; every positive tree share is the composite of its left and right parts
; it computes: coe in a closed data type is the identity
; leading zeros mean nothing
; let, with and without a type; tuple patterns in a λ, a let and a clause; a typed λ
; levels: a successor, a maximum
; mentions it, and has no hole of its own
; not cubical, but arms of this front end: products, implicit arguments found and given by name
; operators are names like any other: ◌≡◌ a b, with its implicit A found
; private, a fixity, an operator applied
; propositional truncation: a recursive path constructor over a parameter
; rests on it at one remove, and does not mention it
; rests on nothing with a hole
; rw: rewrite the goal along a path
; that the unary numbers are a set, carried to the binary ones
; the fact, carried
; the first law gives P where Q is wanted
; the first law in Type 0: the composite is defined, and its value is q
; the full share composes with no share
; the left part twice
; the node of `Group::dim` is the number too, where a term is checked against a type
; the operations compute, where the definitions that they are made of are unfolded
; the prelude's own truncation, by its names
; the record value is opened: a use of an opened name is the projection, built at the use
; the type of partial shares lies in Type 1, and ◌==◌ is for Type 0
; the type of paths
; univalence, and that it computes at a closed type
; what antt derives for a data type
; ∀ computes: the formula above holds just where j = 0
; 𝔽 as a binder's type, a cofibration variable in a [φ]
];
];
];
a_pair = record { fst = true; snd = zero }
abbrev double : Nat → Nat
abbrev four : Nat
abbrev hidden : Nat
abbrev mutual
abbrev Path : (A : Type 0) (a : A) (b : A) → Type 0
abbrev pub a_pair : Pair Bool (λ _. Nat)
abbrev pub apart : (k : Nat) (n : Nat) → Nat
abbrev pub cases : (t : T) → Nat
abbrev pub dep : (A : Type 0) (B : A → Type 0) (a : A) (b : B a) → B a
abbrev pub down : (n : Nat) → Nat
abbrev pub elims : (n : Nat) (b : Bool) → Nat
abbrev pub f : (n : Nat) (j : Nat) (k : Nat) → Nat
abbrev pub f : (n : Nat) (k : Nat) → Nat
abbrev pub first : Bool × Nat → Bool
abbrev pub fun_ext {ℓ ℓ'} : {A : Type ℓ} {B : A → Type ℓ'} {f : (x : A) → B x} {g : (x : A) → B x} (h : (x : A) → f x ≡ g x) → f ≡ g
abbrev pub half : (acc : Nat) (n : Nat) → Nat
abbrev pub id : (A : Type 0) (a : A) → A
abbrev pub implicit : {A : Type 0} (a : A) → A
abbrev pub inner : Bool × (Nat × Nat) → Nat
abbrev pub its-first : Bool
abbrev pub length : (A : Type 0) (n : Nat) (v : Vec A n) → Nat
abbrev pub let-bare : Nat
abbrev pub let-typed : Nat
abbrev pub opened : Bool
abbrev pub outside : Bool
abbrev pub partial : (i : 𝕀) → [ i = 0 ] → (n : Nat) → Nat
abbrev pub path : (A : Type 0) (a : A) → (i : 𝕀) → A [ i = 0 ↦ a | i = 1 ↦ a ]
abbrev pub PathP {ℓ} : (A : 𝕀 → Type ℓ) (a : A 0) (b : A 1) → Type ℓ
abbrev pub pred : Nat → Nat
abbrev pub refl' {ℓ} : {A : Type ℓ} {a : A} → a ≡ a
abbrev pub same : (n : Nat) → Nat
abbrev pub suc-injective : (m : Nat) (n : Nat) (e : Id Nat (suc m) (suc n)) → Id Nat m n
abbrev pub sum : (acc : Nat) (n : Nat) → Nat
abbrev pub swap : Bool × Nat → Nat × Bool
abbrev pub swap-let : (p : Bool × Nat) → Nat × Bool
abbrev pub sym {ℓ} : {A : Type ℓ} {a : A} {b : A} (p : a ≡ b) → b ≡ a
abbrev pub three : Nat
abbrev pub transport {ℓ} : {A : Type ℓ} {B : Type ℓ} (p : A ≡ B) (a : A) → B
abbrev pub tubes : (A : Type 0) (a : A) (i : 𝕀) → A
abbrev pub typed : Nat → Nat
abbrev pub U {ℓ} : Type (ℓ + 1)
abbrev pub ua {ℓ} : {A : Type ℓ} {B : Type ℓ} (e : Equiv A B) → A ≡ B
abbrev pub ua-β {ℓ} : {A : Type ℓ} {B : Type ℓ} (e : Equiv A B) (a : A) → transport (ua e) a ≡ e.0 a
abbrev pub Σ_path {ℓ ℓ'} : {A : Type ℓ} {B : A → Type ℓ'} {u : (x : A) × B x} {v : (x : A) × B x}
abbrev pub ◌+◌ : Nat → Nat → Nat
abbrev pub ◌≡◌ {ℓ} : {A : Type ℓ} (a : A) (b : A) → Type ℓ
abbrev sym : (A : Type 0) (a : A) (b : A) (p : Path A a b) → Path A b a
abbrev two : Nat
apart k (suc m) = apart k m
apart k zero = elim k [ zero ↦ zero | suc p ↦ p ]
cases = λ t. elim t [ l m ↦ m | r m ↦ suc m ]
const BASE: &str = "
const IN_ANTT: &str = "
const IN_THE_PORT: Home = Home {
const LIB: Home = Home {
const NOTHING_IMPORTED: &str = "
const NUMBERS: [&str; 2] = [
const OVER_PATHS: [&str; 2] = [
const OVER_THE_PORT: Home = Home {
const OVER_THE_PORT_AND_THE_LIBRARY: Home = Home {
const SHARES: &str = "
const THE_REST: [&str; 2] = [
const WITH_HOLES: &str = "
data Nat : Type 0 where
data S1 : Type 0 where
dep A B a b = b
double (suc n) = suc (suc (double n))
double zero = zero
down (suc n) = down n
down zero = zero
elims = λ n b. elim b [ true ↦ elim n [ zero ↦ zero | suc m ↦ m ] | false ↦ elim n [ zero ↦ zero | suc m ↦ suc m ] ]
enum Denotes<'t> {
enum Sx {
f (suc m) j k = go j
f (suc m) k = go m
f zero j k = go j
f zero k = go k
first (b , _) = b
fn a_constructor_named_the_way_a_definition_is_is_refused_by_the_session() {
fn a_fact_carried_along_an_isomorphism_of_two_types_of_numbers() {
fn a_goal_marks_the_inner_of_two_binders_of_one_spelling_wherever_they_are_written() {
fn a_hole_comes_back_as_a_goal_with_its_context_its_type_and_its_boundary() {
fn a_hole_in_the_value_that_an_open_opens_is_reported() {
fn a_hole_where_a_type_stands_is_a_goal_and_is_never_admitted() {
fn a_numeral_is_a_number_wherever_it_stands() {
fn a_path_type_from_its_two_ends_alone() {
fn a_remedy_in_antts_syntax_holds_none_of_the_front_ends_text() {
fn a_tactic_misused_is_refused_by_the_session() {
fn a_where_function_is_not_declared_by_its_parents_name() {
fn a_where_function_under_a_where_function_needs_a_name_of_its_own_too() {
fn admitted(src: &str) {
fn an_occurrence_bound_again_beside_its_own_scope_elaborates_as_two_occurrences_do() {
fn an_occurrence_bound_again_in_its_own_scope_is_refused_by_the_session() {
fn antt() -> std::path::PathBuf {
fn check(src: &str) -> Vec<(String, Status, String)> {
fn check_as<T: Send + 'static>(
fn check_at<T: Send + 'static>(
fn check_then<T: Send + 'static>(
fn check_under<T: Send + 'static>(
fn check_with_holes(src: &str, allowed: bool) -> Under<Vec<String>> {
fn cofibrations_partial_elements_and_subtypes() {
fn exported(exports: &antt_elab::scope::ModuleExports) -> Exports {
fn from_records_as_fresh(home: Home, src: &str) {
fn function_extensionality_and_univalence_over_paths_in_every_universe() {
fn function_extensionality_for_the_inductive_identity_type() {
fn held(g: &antt_terms::Globals) -> BTreeMap<String, Held> {
fn held_of_antt_text(
fn held_otherwise_than(built: &str, in_antt: &str) -> Vec<String> {
fn higher_inductive_types() {
fn laws_carried_from_unary_to_binary_numbers_by_import() {
fn level_parameters() {
fn moved(a: &BTreeMap<String, Held>, b: &BTreeMap<String, Held>) -> Vec<String> {
fn nm(text: &str) -> antt_elab::names::Name {
fn one_parameter_list_is_bound_by_the_signature_and_again_by_each_clause() {
fn one_written_where_function_under_several_clauses() {
fn over_seplogic() -> ProjectModules {
fn over_the_port(text: &str) {
fn read(src: &str) -> Vec<Sx> {
fn the_contents_of_a_hole_are_tried_against_its_type_and_its_boundary() {
fn the_interval_dimensions_and_extension_types() {
fn the_kan_operations() {
fn the_librarys_paths_and_univalence_by_import() {
fn the_other_forms_of_a_declaration_and_of_a_term() {
fn the_ported_bi_interface_by_import() {
fn the_ported_predicate_transformers_by_import() {
fn the_ported_tree_share_laws_by_the_inductive_identity_fresh_and_from_records() {
fn the_ported_tree_shares_by_import() {
fn under_allow_holes_a_definition_with_a_hole_stands_by_its_type_and_is_listed() {
fn under_one_parameter_list_a_goal_and_an_error_stand_in_the_written_text() {
fn v_types_and_the_preludes_equivalences() {
fn what_plain_lambda_and_application_reach() {
fn what_the_kernel_holds_can_be_compared_between_two_texts() {
four = double two
fun_ext {A = A} {B = B} {f = f} {g = g} h = λ i x. h x i
half acc (suc (suc m)) = half (suc acc) m
half acc (suc zero) = acc
half acc zero = acc
hidden = zero
id A a = a
impl Lib {
impl Modules for Lib {
impl Sx {
impl<'t> Front<'_, 't> {
impl<'t> Front<'_, 't> {
implicit {A} a = a
infixl 4 ◌≡◌
infixl 6 ◌+◌
inner = λ (_ , (m , _)). m
its-first = a_pair.fst
length = λ A n v. elim v as (λ _ _. Nat) [ vnil ↦ zero | vcons m a (t → h) ↦ suc h ]
let-bare = let x = zero in suc x
let-typed = let x : Nat = zero in suc x
mod _ {ℓ} (A : Type ℓ) (a : A) where
mutual
open a_pair use fst
opened = fst
outside = const-a Bool true
partial i n = n
Path = λ A a b. (i : 𝕀) → A [ i = 0 ↦ a | i = 1 ↦ b ]
path = λ A a i. a
PathP A a b = (i : 𝕀) → A i [ i = 0 ↦ a | i = 1 ↦ b ]
pred = elim [ zero ↦ zero | suc n ↦ n ]
pub data Nat : Type 0 where
pub data T : Type 0 where
pub data Vec (A : Type 0) : Nat → Type 0 where
pub record Pair {ℓ ℓ'} (A : Type ℓ) (B : A → Type ℓ') : Type (ℓ ⊔ ℓ') where
refl' {A = A} {a = a} = λ _. a
same = λ n. elim n [ zero ↦ zero | suc (m → h) ↦ suc h ]
struct Around<'m, 't> {
struct Front<'s, 't> {
struct Held {
struct Home {
struct Lib(std::path::PathBuf);
struct Under<T> {
suc m + n = suc (m + n)
suc-injective = λ m n e. Nat.no_confusion {0} (Id Nat m n) (suc m) (suc n) e (λ e₁ α. e₁)
sum acc (suc m) = sum (suc acc) m
sum acc zero = acc
swap = λ (x , y). (y , x)
swap-let = λ p. let (x , y) = p in (y , x)
sym = λ A a b p i. hcom 0 1 a [ i = 0 ↦ j. p j | i = 1 ↦ j. a ]
sym {A = A} {a = a} {b = b} p = λ i. hcom 0 1 a [ i = 0 ↦ j. p j | i = 1 ↦ j. a ]
three = suc hidden + suc (suc zero)
transport {A = A} {B = B} p a = coe 0 1 (i. p i) a
tubes = λ A a i. hcom 0 1 a [ i = 0 ↦ j. a | i = 1 ↦ j. a ]
two = suc (suc zero)
type Exports = Vec<(String, Option<Fixity>)>;
typed = λ (n : Nat). n
U = Type ℓ
ua {A = A} {B = B} e = λ i. V i A B e
ua-β {A = A} {B = B} e a = λ j. coe j 1 (k. B) (e.0 a)
use antt_elab::ast::{BinderKind, Derived, Fixity, GlobalId};
use antt_elab::build::{
use antt_elab::cst::Assoc;
use antt_elab::elab::error::ElabErrorKind;
use antt_elab::names::{NameRef, NameTable, branded};
use antt_elab::project::{Library, Project};
use antt_elab::scope::GlobalKind;
use antt_elab::session::entry::{Built, Entry, ImportLine, ModuleRecords, Records};
use antt_elab::session::{
use antt_elab::span::Span;
use antt_text::digest::Hashed as _;
use std::collections::BTreeMap;
zero + n = n
{wrong}"
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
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
};
};
Σ_path {A = A} {B = B} {u = u} {v = v} p q = λ i. (p i , q i)
◌≡◌ {A = A} a b = (i : 𝕀) → A [ i = 0 ↦ a | i = 1 ↦ b ]
