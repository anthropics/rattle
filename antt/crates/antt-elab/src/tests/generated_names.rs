






































                        r.errors.clone(),
                        r.goals.clone(),
                        r.name.clone(),
                        r.span,
                        r.status,
                    (
                    )
                    kind,
                    marker,
                    ty: dom,
                !outs[1].installed,
                "{misuse}"
                "{other:?} where the record's was {made:?}"
                ("aux", Status::Admitted, at("aux")),
                ("aux.@generated", Status::Admitted, anchor()),
                ("aux₁.@generated", Status::Admitted, anchor()),
                (pat, apply(&mut g, rec, n))
                (pat, g.constructor_ref(vec![zero], anchor()))
                .1
                .collect()
                .context
                .expect("minted")
                .generated(&nm(given), BY, anchor())
                .last()
                .map(|e| e.in_scope);
                .map(|r| {
                .unwrap_or_else(|e| panic!("{given}: {e}"));
                anchor(),
                anchor: anchor_
                body = apply(g, f, body);
                by,
                cod,
                g.local(used, anchor())
                g.local(used, at("x"))
                head_parts: vec![anchor()],
                kind,
                kind,
                let (rec, n) = (g.sibling(double, anchor()), g.local(n, anchor()));
                let n = generated(&mut names, "n");
                let pat = g.pat_con(PatHead::Con(vec![suc]), pats, anchor());
                let pat = g.pat_con(PatHead::Con(vec![zero]), Vec::new(), anchor());
                let pats = vec![ArgPat::explicit(Pat::var(n))];
                marker,
                marker,
                matches!(misuse.kind, MisuseKind::WrongShape(why) if why.contains("generated name")),
                name: "pick",
                pats: vec![ArgPat::explicit(pat)],
                ty: dom,
                ty: dom,
                vec![Bind::Domain {
                })
                }],
            !f.installed && w.installed,
            "DuplicateDefinition"
            "M.double.@generated",
            "M.double.@generated.@where.twice.@generated",
            "M.double.@generated.@where.twice.@generated.@again-2",
            "M.double.@generated.@where.twice.@generated.@again-2.@where.next.@generated",
            "M.double.@generated.@where.twice.@generated.@where.next.@generated",
            "{:?}",
            "{:?}\n{:?}",
            "{said:?}"
            ("broken", Status::Rejected)
            ("count_0", "count_0"),
            ("h", "h"),
            ("in", "in"),
            ("x₁", "x₁"),
            (context.iter().map(|e| (e.name.as_str(), e.in_scope))).collect();
            (context.iter().map(|e| (e.name.as_str(), e.in_scope))).collect();
            (context.iter().map(|e| (e.name.as_str(), e.in_scope))).collect();
            (entry.exports().names.iter().map(|i| i.spelling.clone())).collect();
            (entry.exports().names.iter().map(|i| i.spelling.clone())).collect();
            (entry.exports().names.iter().map(|i| i.spelling.clone())).collect();
            (goal.context.iter().map(|e| (e.name.as_str(), e.in_scope))).collect();
            (o.reports.iter())
            (out.minted.iter().find(|(m, _)| *m == n))
            (out.reports.iter().map(|r| (r.name.as_str(), r.status))).collect();
            (out.reports[0].name.as_str(), out.reports[0].status),
            (reports.iter().map(|r| (r.name.as_str(), r.status, r.span))).collect();
            )
            );
            );
            .1
            .collect();
            .collect();
            .expect("double");
            .expect("minted")
            .expect_err("refused")
            .flat_map(|o| o.reports.iter().cloned())
            .generated(&nm("double"), BY, anchor())
            .generated(&nm("h"), BY, past)
            .iter()
            .map(|v| v.expect("the kernel holds it").name)
            .to_string();
            // (λ A B x x. x : … → A → B → A holds only of the outer x)
            [
            [("A", true), ("B", true), ("x", true), ("x'", false)]
            ]
            anchor(),
            assert!(
            assert!(
            assert!(antt_elab::names::Name::atom(hint).is_err(), "{hint}");
            assert!(antt_elab::names::Name::read(hint).is_err(), "{hint}");
            assert!(fin.kernel().named(name).is_some(), "{name}");
            assert!(outs[0].installed, "the same declaration");
            assert_eq!((outer.name(), outer.id().place()), (None, None));
            assert_eq!(in_scope, Some(other != Made::Generated), "{other:?}");
            assert_eq!(names.origin(n), Origin::Generated { hint, by, anchor });
            assert_eq!(status(&out), expected, "{:?}", out.reports);
            assert_eq!(status(&out), expected, "{:?}", out.reports);
            assert_eq!(status(out), Status::Admitted, "{:?}", out.reports);
            assert_ne!(outer, inner);
            assert_ne!(outer.id(), inner.id());
            Bind::Named { name: t, kind, ty },
            build(&mut names, &mut g, x);
            cod,
            cod,
            explicit(p, a),
            explicit(q, b),
            f.reports,
            fixity: None,
            g.clause(lhs, body, vec![helper], anchor());
            g.constructor_ref(vec![zero], anchor()),
            g.hole(None, None, anchor())
            g.lam(vec![LamBind::Name(m)], body, anchor())
            g.local(v, anchor()),
            g.pi(
            generated: o.generated.iter().map(|(_, id)| *id).collect(),
            h.clause(Lhs::Alias, lam, Vec::new(), anchor());
            head_parts: vec![at("f")],
            head_parts: vec![at("f")],
            head_parts: vec![at("f")],
            if let Some(f) = inner {
            installed: o.installed,
            kind: DeclaredKind::Def,
            kind: Default::default(),
            LamBind::Implicit { field, name: t2 },
            LamBind::Name(inner),
            LamBind::Name(outer),
            let (by, anchor) = (BY, anchor());
            let (dom, cod) = (g.global(nat, anchor()), g.global(nat, anchor()));
            let (outer, inner) = (generated(&mut names, "v"), generated(&mut names, "v"));
            let (outs, _) = a_run(&slices, other);
            let (pat, arg) = if recursive {
            let body = apply(&mut g, head, arg);
            let body = apply(g, s, body);
            let head = g.where_ref(twice, anchor());
            let helper = w.where_function(twice, ty).expect("well shaped");
            let in_scope = outs[1].reports[0].goals[0]
            let inner = generated(&mut names, "x");
            let inner = w.where_ref(next, anchor());
            let lam = successor(&mut names, &mut h, None);
            let lam = successor(&mut names, &mut w, Some(inner));
            let lhs = Lhs::Patterns {
            let m = generated(names, "n");
            let misuse = g.misuse().expect("a misuse");
            let mut body = g.local(m, anchor());
            let mut builder = entry.builder();
            let mut g = builder.group(&[], &[]);
            let mut h = builder.group(&[], &[]);
            let mut w = builder.group(&[], &[]);
            let n = names
            let nested = h.where_function(next, ty).expect("well shaped");
            let next = names.generated(&nm("next"), BY, anchor()).expect("next");
            let out = submit_choice(&mut entry, &mut names, [outer, inner], |g| {
            let out = submit_choice(&mut entry, &mut names, [x, inner], |g| {
            let s = g.constructor_ref(vec![suc], anchor());
            let twice = names.generated(&nm("twice"), BY, anchor()).expect("twice");
            let ty = endo(&mut h);
            let ty = endo(&mut w);
            let used = if use_generated { inner } else { x };
            let used = if use_inner { inner } else { outer };
            let x = generated(&mut names, "x");
            let x = Var::named(&mut names, &nm("x"), at("x")).expect("x");
            message: "the front end's own refusal".into(),
            name: broken,
            names.generated(&nm("aux"), BY, anchor()).expect("aux"),
            names.generated(&nm("aux₁"), BY, anchor()).expect("aux₁"),
            names.given(&nm(n), BY, anchor()).expect("a name")
            origin,
            Origin::Given {
            out.reports
            panic!("one goal: {:?}", report.goals)
            panic!("one id: {:?}", first.generated)
            pats: vec![ArgPat::explicit(first), ArgPat::explicit(second)],
            pats: vec![ArgPat::explicit(pat)],
            pats: vec![ArgPat::explicit(Pat::var(y))],
            private: false,
            reports: o.reports,
            said,
            said.iter().all(|(_, s)| *s == Status::Admitted),
            said.iter().any(|(n, _)| *n == "double.@generated"),
            second.reports[0].errors[0].kind.name(),
            shown,
            span: anchor(),
            status(&constant(&mut entry, &names, aux, None)),
            Status::Admitted
            Var::given(&mut names, &nm("v"), BY, anchor()).expect("v"),
            Var::given(&mut names, &nm("v"), BY, anchor()).expect("v"),
            vec![Bind::Domain {
            vec![Bind::Domain {
            w.clause(Lhs::Alias, lam, vec![nested], anchor());
            w.reports
            whole(),
            }
            }
            } else {
            });
            });
            };
            };
            }],
            }],
        "M",
        &[],
        &mut NoModules,
        (out.minted.iter().find(|(m, _)| *m == n))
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
        ..CheckOptions::on(antt_terms::StackBudget::UNLIMITED)
        .collect();
        .collect();
        .find(what)
        .map(|o| Out {
        .map(|r| r.bytes.expect("a pack"))
        .unwrap_or_else(|| panic!("{what} is in the text"));
        // (a hint is a name by its type: what is none is refused where the name is made)
        // (a hint with a hole that is no operator's name is the atom of its characters)
        // (the text at the anchor is not read: it need not spell the hint; a reserved word is a name
        // pick : {T : Type 0} → T → T → T ; pick = λ {T = T} v v. ?
        // that antt's own text writes escaped)
        // λ m. suc (inner m), or λ m. suc m
        ] {
        ] {
        ];
        ];
        admitted(&out, get);
        admitted(&out, mk);
        allow_holes: true,
        assert!(
        assert!(
        assert!(
        assert!(first.minted.is_empty() && *n0 == g0);
        assert!(out.generated.is_empty() && out.minted[0].0 == pick);
        assert!(out.refused.is_none() && out.minted[0].0 == broken);
        assert!(out.refused.is_none(), "{:?}", out.refused);
        assert!(out.refused.is_none(), "{:?}", out.refused);
        assert!(out.refused.is_none(), "{:?}", out.refused);
        assert!(out.refused.is_none(), "{:?}", out.refused);
        assert!(out.refused.is_none(), "{:?}", out.refused);
        assert!(outer.id().nameable() && outer.id().place().is_none() && outer.name().is_some());
        assert!(third.generated.is_empty() && third.minted[0].0 == written);
        assert!(why.contains("`stray`") && why.contains(BY), "{why}");
        assert!(why.contains("anchor"), "{why}");
        assert!(why.contains("inside the scope of the first"), "{why}");
        assert_eq!(
        assert_eq!(
        assert_eq!(
        assert_eq!(
        assert_eq!(
        assert_eq!(
        assert_eq!((names.text(pick), names.span(pick)), ("pick", anchor()));
        assert_eq!(exported, ["aux"]);
        assert_eq!(exported, ["D", "R", "broken", "c", "get", "mk"]);
        assert_eq!(exported, ["pick"]);
        assert_eq!(f.generated, w.generated);
        assert_eq!(held, ["M.aux.@generated", "M.aux₁.@generated", "M.aux"]);
        assert_eq!(out.generated.len(), 1, "a where-function has no id");
        assert_eq!(out.reports[0].name, "pick");
        assert_eq!(report.status, Status::Admitted, "{:?}", report.errors);
        assert_eq!(said(f), said(w));
        assert_eq!(shown, [("T", true), ("v'", false), ("v", true)]);
        assert_eq!(shown, [("y", false)]);
        assert_eq!(shown, [("y", false)]);
        assert_eq!(status(&entry.submit(&names, &built)), Status::Admitted);
        assert_eq!(status(&fourth), Status::Rejected);
        assert_eq!(status(&second), Status::Rejected);
        assert_eq!(why.kind.name(), "DuplicateDefinition", "{why:?}");
        assert_ne!(outer.id(), inner.id());
        CheckOptions::on(antt_terms::StackBudget::UNLIMITED),
        explicit(a, ta),
        explicit(b, tb),
        explicit(p, pa),
        explicit(q, qb),
        for (given, hint) in [
        for hint in ["", "_", "a b", "?h", "deriving", "@generated"] {
        for name in [
        for other in all.into_iter().filter(|o| *o != made) {
        for recursive in [false, true] {
        front_end(|entry, mut names| {
        front_end(|mut entry, mut names| {
        front_end(|mut entry, mut names| {
        g.clause(clause(pat), body, Vec::new(), whole());
        g.clause(clause(pat), body, Vec::new(), whole());
        g.clause(clause(pat, Pat::var(second)), body, Vec::new(), whole());
        g.clause(clause(pat, Pat::var(v)), body, Vec::new(), whole());
        g.clause(lhs, body, Vec::new(), whole());
        g.clause(Lhs::Alias, body, Vec::new(), anchor());
        g.clause(Lhs::Alias, body, Vec::new(), whole());
        g.clause(Lhs::Alias, lam, Vec::new(), anchor());
        g.clause(Lhs::Alias, lam, Vec::new(), whole());
        g.constructor_decl(&[c], ty);
        g.constructor_decl(&[con], itself);
        g.field_decl(fld, ty, None);
        g.field_decl(x, ty, None);
        g.hole(None, None, anchor())
        g.local(a, whole()),
        g.local(a, whole()),
        g.local(b, whole()),
        g.set_private();
        let (by, anchor_) = (BY, anchor());
        let (d, c) = (admitted(&out, d), admitted(&out, c));
        let (d, c) = (give(&mut names, "D"), give(&mut names, "c"));
        let (dom, cod) = (g.global(nat, anchor()), g.global(nat, anchor()));
        let (dom, cod) = (g.global(nat, anchor()), g.global(nat, anchor()));
        let (dom, cod) = (g.global(nat, anchor()), g.global(nat, anchor()));
        let (dom, cod) = (g.global(r, anchor()), g.global(d, anchor()));
        let (dom, cod) = (type0(&mut g), g.universe(Level::num(1), whole()));
        let (field, second) = (generated(&mut names, "v"), generated(&mut names, "v"));
        let (fresh, packs) = a_run(&[], made);
        let (function, argument) = (
        let (function, argument) = (g.local(second, anchor()), g.local(field, anchor()));
        let (g0, g1) = (
        let (itself, universe) = (g.sibling(q, whole()), type0(&mut g));
        let (kind, marker) = (BinderKind::Explicit, anchor());
        let (kind, marker) = (BinderKind::Explicit, at("N"));
        let (kind, marker) = (BinderKind::Explicit, at("N"));
        let (kind, marker) = (BinderKind::Explicit, at("N"));
        let (outer, inner) = (
        let (p, q) = (generated(&mut names, "p"), generated(&mut names, "q"));
        let (p, q) = (generated(&mut names, "p"), generated(&mut names, "q"));
        let (ty, cod) = (type0(g), type0(g));
        let [(n0, id0)] = first.generated.as_slice() else {
        let [a, b, c] = [(); 3].map(|()| g.local(t, anchor()));
        let [goal] = report.goals.as_slice() else {
        let [nat, zero, suc] = declare_nat(&mut entry, &mut names);
        let [nat, zero, suc] = declare_nat(&mut entry, &mut names);
        let [nat, zero, suc] = declare_nat(&mut entry, &mut names);
        let [q, con, f] = ["Q", "q", "f"].map(|it| names.given(&nm(it), BY, anchor()).expect(it));
        let _ = g.pi(vec![Bind::Named { name: x, kind, ty }], cod, whole());
        let admitted = |out: &Submitted<'t>, n| {
        let again = names.generated(&nm("aux"), BY, anchor()).expect("aux");
        let apply = |g: &mut Group<'t>, f: Node, a: Node| g.app(f, Argument::Explicit(a), anchor());
        let aux = names.given(&nm("aux"), BY, anchor()).expect("aux");
        let binds = vec![
        let binds = vec![
        let body = g.app(function, Argument::Explicit(argument), anchor());
        let body = g.app(function, Argument::Explicit(argument), anchor());
        let body = g.constructor_ref(vec![out.minted[1].1], whole());
        let body = g.constructor_ref(vec![zero], anchor());
        let body = g.hole(None, None, anchor());
        let body = g.hole(None, None, anchor());
        let body = g.hole(None, None, anchor());
        let body = g.proj(of, label, anchor());
        let body = g.record_lit(vec![(label, value)], anchor());
        let broken = give(&mut names, "broken");
        let built = g.data(q, Vec::new(), universe).expect("well shaped");
        let built = g.function(f, ty).expect("well shaped");
        let clause = |first: Pat<'t>, second: Pat<'t>| Lhs::Patterns {
        let clause = |pat: Pat<'t>| Lhs::Patterns {
        let context = &out.reports[0].goals[0].context;
        let context = &out.reports[0].goals[0].context;
        let context = &out.reports[0].goals[0].context;
        let declared = Declared {
        let domain = |ty: Node| Bind::Domain { kind, ty, marker };
        let double = names
        let endo = g.pi(vec![domain(dom)], cod, whole());
        let endo = |g: &mut Group<'t>| {
        let err = antt_elab::scope::ScopeError {
        let exported: Vec<String> =
        let exported: Vec<String> =
        let exported: Vec<String> =
        let f = names.name(&nm("f"), at("f")).expect("f");
        let f = names.name(&nm("f"), at("f")).expect("f");
        let f = names.name(&nm("f"), at("f")).expect("f");
        let field = names.given(&nm("T"), BY, anchor()).expect("T");
        let fin = entry.finish(&names);
        let first = constant(&mut entry, &names, g0, None);
        let fld = Var::given(&mut names, &nm("fld"), BY, anchor()).expect("fld");
        let fourth = constant(&mut entry, &names, again, None);
        let get = give(&mut names, "get");
        let give = |names: &mut NameTable<'_, 't>, n: &str| {
        let held: Vec<String> = (entry.kernel_views(&reports).into_iter())
        let inner = generated(&mut names, "x");
        let kind = BinderKind::Implicit;
        let kind = BinderKind::Implicit;
        let label = give(&mut names, "fld");
        let label = give(&mut names, "fld");
        let lam = g.lam(binds, body, whole());
        let lam = g.lam(vec![LamBind::Name(x)], body, anchor());
        let lhs = Lhs::Patterns {
        let mk = give(&mut names, "mk");
        let mut builder = entry.builder();
        let mut builder = entry.builder();
        let mut builder = entry.builder();
        let mut builder = entry.builder();
        let mut builder = entry.builder();
        let mut builder = entry.builder();
        let mut builder = entry.builder();
        let mut builder = entry.builder();
        let mut g = builder.group(&[], &[]);
        let mut g = builder.group(&[], &[]);
        let mut g = builder.group(&[], &[]);
        let mut g = builder.group(&[], &[]);
        let mut g = builder.group(&[], &[]);
        let mut g = builder.group(&[], &[]);
        let mut g = builder.group(&[], &[]);
        let mut g = builder.group(&[], &[]);
        let mut g = builder.group(&[], &[]);
        let mut g = builder.group(&[], &[]);
        let mut g = builder.group(&[], &[]);
        let mut names = NameTable::new(SRC, brand);
        let of = g.local(x, anchor());
        let origin = names.toks().origin(pick.tok());
        let out = entry.submit(&names, &built);
        let out = entry.submit(&names, &g.data(d, Vec::new(), ty).expect("well shaped"));
        let out = entry.submit(&names, &g.function(double, ty).expect("well shaped"));
        let out = entry.submit(&names, &g.function(f, ty).expect("well shaped"));
        let out = entry.submit(&names, &g.function(f, ty).expect("well shaped"));
        let out = entry.submit(&names, &g.function(f, ty).expect("well shaped"));
        let out = entry.submit(&names, &g.function(get, ty).expect("well shaped"));
        let out = entry.submit(&names, &g.function(mk, ty).expect("well shaped"));
        let out = entry.submit(&names, &g.function(pick, ty).expect("well shaped"));
        let out = entry.submit(&names, &g.record(r, Vec::new(), ty).expect("well shaped"));
        let out = entry.submit_refused(&names, &[declared], err);
        let out = submit_choice(&mut entry, &mut names, [p, p], |g| g.local(p, anchor()));
        let out = submit_choice(&mut entry, &mut names, [p, q], |g| g.local(stray, anchor()));
        let out = submit_choice(&mut entry, &mut names, [x, inner], |g| {
        let outs = [&first, &second, &third];
        let p = generated(&mut names, "p");
        let past = Span::new(SRC.len(), SRC.len() + 1);
        let pat = g.pat_con(PatHead::Con(vec![suc]), pats, anchor());
        let pat = g.pat_con(PatHead::Con(vec![suc]), pats, anchor());
        let pat = g.pat_con(PatHead::Con(vec![zero]), Vec::new(), anchor());
        let pat = g.pat_con(PatHead::Con(vec![zero]), Vec::new(), anchor());
        let pats = vec![ArgPat::explicit(Pat::var(field))];
        let pats = vec![ArgPat::explicit(Pat::var(y))];
        let pick = names.given(&nm("pick"), BY, anchor()).expect("pick");
        let r = admitted(&out, r);
        let r = give(&mut names, "R");
        let report = &out.reports[0];
        let report = out.reports.last().expect("a report");
        let reports: Vec<_> = outs
        let said = |o: &Out| -> Vec<_> {
        let said: Vec<(&str, Status)> =
        let said: Vec<(&str, Status, Span)> =
        let second = constant(&mut entry, &names, g1, Some(*id0));
        let second = constant(&mut entry, &names, written, None);
        let shown: Vec<(&str, bool)> =
        let shown: Vec<(&str, bool)> =
        let shown: Vec<(&str, bool)> =
        let shown: Vec<(&str, bool)> =
        let slices: Vec<&[u8]> = packs.iter().map(|p| &p[..]).collect();
        let stray = generated(&mut names, "stray");
        let successor = |names: &mut NameTable<'_, 't>, g: &mut Group<'t>, inner: Option<Node>| {
        let t = Var::given(&mut names, &nm("T"), BY, anchor()).expect("T");
        let t2 = Var::given(&mut names, &nm("T"), BY, anchor()).expect("T");
        let third = constant(&mut entry, &names, written, Some(second.generated[0].1));
        let ty = endo(&mut g);
        let ty = g.global(d, anchor());
        let ty = g.global(out.minted[0].1, whole());
        let ty = g.global(r, anchor());
        let ty = g.pi(
        let ty = g.pi(
        let ty = g.pi(binds, c, whole());
        let ty = g.pi(vec![domain(dom), domain(endo)], cod, whole());
        let ty = g.pi(vec![explicit(x, dom)], cod, whole());
        let ty = g.sibling(d, anchor());
        let ty = type0(&mut g);
        let ty = type0(&mut g);
        let ty = type0(&mut g);
        let ty = type0(g);
        let v = generated(&mut names, "v");
        let value = g.constructor_ref(vec![c], anchor());
        let why = &fourth.reports[0].errors[0];
        let why = names
        let why = out.refused.expect("refused").message.finding();
        let why = out.refused.expect("refused").message.finding();
        let written = names.name(&nm("aux"), at("aux")).expect("aux");
        let written = names.name(&nm("aux"), at("aux")).expect("aux");
        let x = generated(&mut names, "x");
        let x = Var::named(&mut names, &nm("x"), at("x")).expect("x");
        let x = Var::named(&mut names, &nm("x"), at("x")).expect("x");
        let y = generated(&mut names, "y");
        let y = generated(&mut names, "y");
        Made::Generated => Var::generated(&mut names, &nm("y"), BY, at("y")),
        Made::Given => Var::given(&mut names, &nm("y"), BY, at("y")),
        Made::Written => Var::named(&mut names, &nm("y"), at("y")),
        None => type0(&mut g),
        same_reports_from_records(&fresh, &a_run(&slices, made).0);
        Some(id) => g.global(id, anchor()),
        Var::named(names, &nm("A"), at("A")).expect("A"),
        Var::named(names, &nm("B"), at("B")).expect("B"),
        }
        }
        }
        }
        }
        })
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
    (Name::read(text).or_else(|_| Name::atom(text))).unwrap_or_else(|e| panic!("{e}"))
    (outs, packs)
    )
    );
    );
    .expect("opens")
    .expect("y");
    // (a group with a hole is recorded only where it is admitted by its signature)
    // (all three at the place of the written `y`, so that nothing but the origin differs)
    /// the ids of the names generated to declare by
    [first, second]: [Var<'t>; 2],
    ];
    ArgPat, Argument, Bind, Group, LamBind, Level, Lhs, MisuseKind, Node, Pat, PatHead, Var,
    assert!(out.refused.is_none(), "{:?}", out.refused);
    assert_eq!(outs[0].generated[0].0, aux);
    assert_eq!(status(&out), Status::Admitted);
    at("[..]")
    Bind::Named { name, kind, ty }
    body: impl FnOnce(&mut Group<'t>) -> Node,
    branded(|brand| a_run_over(NameTable::new(SRC, brand), earlier, inner))
    branded(|brand| test(open(), NameTable::new(SRC, brand)))
    branded(|brand| {
    declared.map(|n| {
    earlier: &[&[u8]],
    entry.submit(names, &built)
    entry.submit(names, &g.function(name, ty).expect("well shaped"))
    entry: &mut Entry<'t>,
    entry: &mut Entry<'t>,
    Entry::open(
    fn test<'t>(mut entry: Entry<'t>, mut names: NameTable<'_, 't>) {
    fn test<'t>(mut entry: Entry<'t>, mut names: NameTable<'_, 't>) {
    fn test<'t>(mut entry: Entry<'t>, mut names: NameTable<'_, 't>) {
    fn test<'t>(mut entry: Entry<'t>, mut names: NameTable<'_, 't>) {
    for (f, w) in fresh.iter().zip(warm) {
    for (use_generated, expected) in [(false, Status::Admitted), (true, Status::Rejected)] {
    for (use_inner, expected) in [(false, Status::Admitted), (true, Status::Rejected)] {
    for made in all {
    front_end(test);
    front_end(test);
    front_end(test);
    front_end(test);
    front_end(|mut entry, mut names| {
    front_end(|mut entry, mut names| {
    front_end(|mut entry, mut names| {
    front_end(|mut entry, mut names| {
    front_end(|mut entry, mut names| {
    front_end(|mut entry, mut names| {
    front_end(|mut entry, mut names| {
    g.clause(Lhs::Alias, body, Vec::new(), whole());
    g.clause(Lhs::Alias, lam, Vec::new(), whole());
    g.constructor_decl(&[suc], ty);
    g.constructor_decl(&[zero], ty);
    g.pi(binds, cod, whole())
    g.universe(Level::num(0), whole())
    Generated,
    generated: Vec<GlobalId>,
    Given,
    inner: Made,
    installed: bool,
    let (a, b) = (
    let (a, b) = (generated(names, "A"), generated(names, "B"));
    let (dom, cod) = (g.sibling(nat, at("N")), g.sibling(nat, at("N")));
    let (p, q) = (generated(names, "p"), generated(names, "q"));
    let (pa, qb, cod) = (
    let (ta, tb) = (type0(g), type0(g));
    let [nat, zero, suc] = declared;
    let all = [Made::Written, Made::Given, Made::Generated];
    let aux = names.generated(&nm("aux"), BY, anchor()).expect("aux");
    let binds = [a, b, first, second].map(LamBind::Name).into();
    let binds = vec![
    let body = body(&mut g);
    let body = match of {
    let built = g.function(f, ty).expect("well shaped");
    let data = g.data(nat, Vec::new(), ty).expect("well shaped");
    let declared = ["N", "zero", "suc"].map(|n| names.name(&nm(n), at(n)).expect(n));
    let f = names.name(&nm("f"), at("f")).expect("f");
    let inner = match inner {
    let kind = BinderKind::Explicit;
    let lam = g.lam(binds, body, whole());
    let mut builder = entry.builder();
    let mut builder = entry.builder();
    let mut builder = entry.builder();
    let mut entry = Entry::open_recording("M", &[], &mut NoModules, opts, records).expect("opens");
    let mut g = builder.group(&[], &[]);
    let mut g = builder.group(&[], &[]);
    let mut g = builder.group(&[], &[]);
    let mut outs = vec![constant(&mut entry, &names, aux, None)];
    let opts = CheckOptions {
    let out = entry.submit(names, &data);
    let outs = (outs.into_iter())
    let packs = (entry.finish(&names).records.into_iter())
    let records = Records { earlier };
    let refused = |build: &dyn for<'t> Fn(&mut NameTable<'_, 't>, &mut Group<'t>, Var<'t>)| {
    let s = SRC
    let ty = first_of_two(names, &mut g);
    let ty = g.pi(vec![explicit(x, dom)], cod, whole());
    let ty = g.sibling(nat, at("N"));
    let ty = g.universe(Level::num(1), whole());
    let ty = type0(&mut g);
    let x = Var::named(&mut names, &nm("x"), at("x")).expect("x");
    let x = Var::named(names, &nm("x"), at("x")).expect("x");
    mut names: NameTable<'_, '_>,
    name: impl Into<antt_elab::build::Declaring<'t>>,
    names: &mut NameTable<'_, 't>,
    names: &NameTable<'_, 't>,
    of: Option<GlobalId>,
    out.reports.last().expect("a report").status
    outs.push(submit_choice(&mut entry, &mut names, [x, inner], |g| {
    refused(&|_, g, x| {
    refused(&|_, g, x| {
    reports: Vec<DeclReport>,
    Span::new(0, SRC.len())
    Span::new(s, s + what.len())
    use antt_elab::names::Name;
    use antt_elab::session::entry::{Declared, DeclaredKind};
    Var::generated(names, &nm(hint), BY, anchor()).unwrap_or_else(|e| panic!("{hint}: {e}"))
    Written,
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
    }));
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
#[derive(Clone, Copy, PartialEq, Debug)]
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
) -> (Vec<Out>, Vec<Vec<u8>>) {
) -> Submitted<'t> {
) -> Submitted<'t> {
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//!
//! Names that stand in no text: what a front end generates as it translates,
//! The "front end" here reads one line of a made-up language. Every generated name is anchored at
//! the bracket `[..]` of that line.
//! through the public API as a front end uses it, and the tests' rig for records (`Entry::open_recording`).
///
///
/// `(A B : Type 0) → A → B → A`, by binders of its own.
/// ```
/// ```
/// ```text
/// ```text
/// `data N : Type 0 where zero : N; suc : (x : N) → N`, by written names: the ids of the three.
/// `f : N → N`, `f zero = zero`, `f (suc y) = ?`, where the constructor calls its field `x`.
/// `name : Type 1`, `name = Type 0`, or a mention of `of` in place of `Type 0`.
/// `shapes_that_no_text_gives_read_back` in src/tests/print.rs builds one under a generated name.)
/// A clause's generated pattern variable is listed under its hint, not under the signature's name
/// A generated binder spelled like a written one around it captures no use of the written one, and
/// A GIVEN name stands in no text and is a name like a written one. It declares and is exported
/// A goal shows a generated binder by its hint, told apart from what else is so spelled, and as
/// A recursive function by clauses, declared by a generated name, whose pattern variable is
/// A second run installs the first run's records and reports the same, goals and all. And a
/// A use of a generated binder outside its scope, and one bound inside its own scope, are refused
/// a use of the generated one means that one.
/// and a goal lists them as in scope, the outer one of a spelling as hidden by the inner.
/// and each report is tied to its own kernel item. A second declaration by one hint is a duplicate.
/// as a written one's are. The first refusal says whose name it is.
/// Call `test` with a new entry and a new name table over `SRC`.
/// data D : Type 0 where c : D          get : R → D ; get = λ x. x .fld
/// Declarations by generated names: two at one anchor and a written one spelled like the first
/// double (suc n) = twice (double n) where twice = λ m. suc (next m) where next = λ m. suc m
/// double zero    = twice zero       where twice = λ m. suc (next m) where next = λ m. suc m
/// for its argument place, and as out of reach: `f : (x : Type 0) → Type 1`, `f y = ?`.
/// generated. Each clause has a `where`-function of the same hint, with one nested in it, all at
/// Given names declare a data type with its constructor and a record with its field, stand as the
/// How the inner binder `y` of [`a_run`] is made.
/// implicit binder and the label that cites one. Two given binders at one anchor are two binders,
/// labels that cite the field, and name what a front end refused itself.
/// misuse: an implicit binder, a record's field. (A product's named component is no label: its components are projected by `.0`, `.1`.
/// name's origin is in the key: those records do not serve the same tree over the same text with
/// One run of a module with a generated declaration and, beneath two binders, a hole.
/// out of the text's reach. The written binder of the same spelling around it stays in reach.
/// record R : Type 0 where fld : D      mk : R ; mk = record { fld = c }
/// shown as: `f : N → (N → N) → N`, `f zero v = v zero`, `f (suc v) v = v v`, where the function is the second `v` and its argument the first.
/// stand side by side; none of the generated is exported; a later group mentions one by its id;
/// Submit `name : (A B : Type 0) → A → B → A`, `name = λ A B first second. body`.
/// that binder of another origin, in the same spelling at the same place.
/// the function's own anchor:
/// The name that `text` spells in antt's own notation, or else the atom of those characters.
/// The rule on private names holds texts alone: a front end's public function may have a private type.
/// Two generated binders of one hint at one anchor are two binders, each in the other's scope.
/// Two generated variables of one hint on one left-hand side are two variables, and the body names each by its binder, whatever they are
/// Under a constructor pattern too a generated variable is listed under its hint, as out of reach:
/// under its spelling, and a written declaration of that spelling is a duplicate. It may be an
/// What is refused as a hint or as an anchor, and what a generated name says of itself.
/// What of a [`Submitted`] outlives the run's name table.
/// Where a binder's name is also a label, which text finds by its spelling, a generated one is a
const BY: &str = "the test's front end";
const SRC: &str = "fn f A B x y = [..] aux N zero suc";
enum Made {
fn a_generated_binder_captures_nothing_of_its_spelling() {
fn a_generated_name_declares_what_no_text_can_cite() {
fn a_generated_name_is_no_label() {
fn a_given_name_is_a_name_that_stands_nowhere() {
fn a_goal_lists_a_generated_binder_as_one_that_cannot_be_written() {
fn a_goal_lists_a_generated_pattern_variable_by_its_hint() {
fn a_goal_lists_a_generated_variable_under_a_constructor_pattern() {
fn a_hint_is_a_name_and_an_anchor_lies_in_the_text() {
fn a_run(earlier: &[&[u8]], inner: Made) -> (Vec<Out>, Vec<Vec<u8>>) {
fn a_run_over(
fn anchor() -> Span {
fn at(what: &str) -> Span {
fn clauses_recursion_and_where_functions_go_by_generated_names() {
fn constant<'t>(
fn declare_nat<'t>(entry: &mut Entry<'t>, names: &mut NameTable<'_, 't>) -> [GlobalId; 3] {
fn explicit<'t>(name: Var<'t>, ty: Node) -> Bind<'t> {
fn first_of_two<'t>(names: &mut NameTable<'_, 't>, g: &mut Group<'t>) -> Node {
fn front_end(test: impl for<'t> FnOnce(Entry<'t>, NameTable<'_, 't>)) {
fn generated<'t>(names: &mut NameTable<'_, 't>, hint: &str) -> Var<'t> {
fn given_names_declare_types_and_stand_as_labels() {
fn nm(text: &str) -> antt_elab::names::Name {
fn open<'t>() -> Entry<'t> {
fn records_serve_the_next_run_and_no_tree_of_another_origin() {
fn same_reports_from_records(fresh: &[Out], warm: &[Out]) {
fn status(out: &Submitted<'_>) -> Status {
fn submit_choice<'t>(
fn the_scoping_checks_hold_a_generated_binder_too() {
fn two_generated_binders_share_a_hint_and_an_anchor() {
fn two_generated_variables_of_one_hint_stand_on_one_left_hand_side() {
fn type0(g: &mut Group<'_>) -> Node {
fn what_is_built_may_show_a_private_type() {
fn whole() -> Span {
struct Out {
use antt_elab::ast::{BinderKind, GlobalId};
use antt_elab::build::{
use antt_elab::names::{NameTable, Origin, branded};
use antt_elab::session::entry::{Entry, Records, Submitted};
use antt_elab::session::{CheckOptions, DeclReport, NoModules, Status};
use antt_elab::span::Span;
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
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
