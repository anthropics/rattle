































                                        info: a.info,
                                        value: pattern(&a.value, under, go),
                                    .collect(),
                                    .map(|a| Arg {
                                    })
                                c.clone(),
                                called.contains(h)
                                db::shift(&db::subst(t, 0, &sigma), r as isize, 0)
                                e.defn = Defn::Function(cs);
                                heads_of_clause(c, &mut called);
                                info: a.info,
                                info: a.info,
                                let mut called = HashSet::new();
                                name: b.name.clone(),
                                name: b.name.clone(),
                                ps.iter()
                                ty: Rc::new(complete(&b.ty)),
                                ty: Rc::new(go(&b.ty, under + i)),
                                value: complete_pattern(&a.value, &complete),
                                value: pattern(&a.value, under + n, &go),
                            && clauses_of(lib, f).unwrap_or(&[]).iter().any(|c| {
                            && f != h
                            ),
                            .collect(),
                            .collect(),
                            .collect(),
                            .collect(),
                            .enumerate()
                            .iter()
                            .iter()
                            .iter()
                            .iter()
                            .map(|(i, b)| Binder {
                            .map(|a| Arg {
                            .map(|a| Arg {
                            .map(|b| Binder {
                            .pats
                            .pats
                            .tel
                            .tel
                            e.ty = Rc::new(ty);
                            if let Some(cs) = clauses {
                            info: pb[i].0.info,
                            other => other.clone(),
                            Pattern::Con(c, ps) => Pattern::Con(
                            Pattern::Dot(t) => Pattern::Dot(Rc::new(go(t, under))),
                            Place::Determined(t) => {
                            Place::Fixed(j) => db::shift(&args[*j].value, r as isize, 0),
                            Place::Varying(s) => Term::Var(r - 1 - s, Vec::new()),
                            value: Rc::new(value),
                            }
                            }
                            })
                            })
                            })
                            })
                            })
                        "the declared type of its copy {} is not, as written, the type its parent declares for that argument once the indices are filled in from it (an index may be inside a defined name, or be written differently in the two types)",
                        .into(),
                        .into(),
                        .into(),
                        .into(),
                        Arg {
                        args,
                        body: c.body.as_ref().map(|b| Rc::new(complete(b))),
                        body: c.body.as_ref().map(|b| Rc::new(go(b, under + n))),
                        depth,
                        e.defn = Defn::Function(gcs);
                        e.ty = Rc::new(ty);
                        f != g
                        gb[*j].1
                        go: &dyn Fn(&Term, usize) -> Term,
                        if let Some(e) = lib.entries.get_mut(&f) {
                        in_pattern_lambda: inside,
                        info: a.info,
                        info: a.info,
                        info: visible,
                        let value = match pl {
                        match p {
                        p: &Pattern,
                        pats: c
                        pats: c
                        tel: c
                        tel: c
                        Term::Lam(pb[i].0.info.visibility, pb[i].1.clone(), Rc::new(acc))
                        under: usize,
                        value: complete_pattern(&a.value, complete),
                        value: Pattern::Var(k - 1 - i),
                        value: Rc::new(go(&a.value, under)),
                        walk(b, f, depth + c.tel.len(), true, out);
                        }
                        }
                        }
                        };
                    "an argument of the call that the with-clause supplies is an interval variable or a cubical primitive's proof"
                    "an argument of the call that the with-clause supplies is irrelevant in the parent's type ('.(x : A)')"
                    "one of its with-clauses matches on the field itself, or its match determines the field (as 'refl' does)"
                    "the call is inside a λ or a pattern-matching λ in one of its clauses".into(),
                    "the call passes a universe level that is not simply one of its arguments (for instance 'lsuc ℓ' or 'ℓ ⊔ κ')"
                    "the call passes more arguments than {}'s type has",
                    && !lib.order.iter().any(|f| {
                    && crate::withs::is_with_function(h)
                    (0..q).map(|k2| args[q - 1 - k2].value.clone()).collect();
                    ) -> Pattern {
                    ));
                    .0
                    .collect(),
                    .collect();
                    .collect();
                    .collect::<Vec<Clause>>(),
                    .count();
                    .enumerate()
                    .enumerate()
                    .filter(|(_, pl)| matches!(pl, Place::Varying(_)))
                    .filter(|(pl, _)| matches!(pl, Place::Varying(_)))
                    .filter(|pl| matches!(pl, Place::Varying(_)))
                    .fold(call, |acc, (i, _)| {
                    .iter()
                    .iter()
                    .iter()
                    .iter()
                    .map(|(_, a)| Arg {
                    .map(|(i, pl)| {
                    .map(|a| Arg {
                    .map(|c| Clause {
                    .rev()
                    .zip(xs)
                    Arg {
                    Clause {
                    fn pattern(
                    for (f, ty, clauses) in others {
                    if let Some(b) = &c.body {
                    if let Some(e) = lib.entries.get_mut(g) {
                    info: a.info,
                    info: a.info,
                    info: visible,
                    let n = c.tel.len();
                    name: x.clone(),
                    out.push(Found {
                    p.text
                    pmatch(lib, &x.value, depth, &y.value, sol);
                    q + i,
                    report.lifted.push((g.clone(), n));
                    return Err(format!(
                    ty: Rc::new(Term::Unknown),
                    value: Rc::new(lam),
                    value: shift_pattern(&a.value, by),
                    value: shift_pattern(&a.value, k),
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
                    });
                    });
                    },
                "with-functions that called their parent on a recursive field they have as an argument of their own: each such call is now made in the parent's clause and passed to the with-function as an extra argument ('rec', or 'rec1', 'rec2', … where there are several) that stands before the matched values, so their argument lists differ from Agda's. Nothing to do unless one of them is a hole, whose text then says why. In parentheses, the number of extra arguments: {}",
                "{} calls its parent on a recursive field that it has as an argument of its own, and the call could not be moved into the parent's clause, so the group stays holes (the hole's text says what can be done): {why}",
                && gcs.iter().all(|c| plain(c, m).is_some())
                && last.is_none_or(|l| l < t)
                && let Some(at) = c.tel.len().checked_sub(1 + x)
                && let Some(t) = bare(&first[m].value, nc, 0)
                ("WithOwnField.with-160".to_string(), 2),
                ("WithOwnField.with-210".to_string(), 1),
                ("WithOwnField.with-96".to_string(), 2),
                (0..n).find(|j| plain(c, *j) == Some(at))
                (Some(new), Defn::Function(old)) => new != old,
                ));
                );
                );
                );
                );
                );
                );
                .0
                .any(|(a, (dom, _))| is_level(&dom.value) && binder_of(&a.value).is_none())
                .any(|(pl, (dom, _))| matches!(pl, Place::Varying(_)) && !dom.info.relevant)
                .any(|(pl, (dom, _))| matches!(pl, Place::Varying(_)) && cubical(&dom.value))
                .any(|c| copy.is_some_and(|j| plain(c, j).is_none()))
                .any(|l| l.contains("so the group stays holes")),
                .as_ref()
                .body
                .cloned()
                .collect()
                .collect(),
                .collect(),
                .collect();
                .collect();
                .collect();
                .expect("the fixture's function")
                .filter(|j| bare(&first[*j].value, nc, 0).is_some_and(|t| fields.contains(&t)))
                .find(|q| q.text.ends_with(last))
                .get(k)
                .into_iter()
                .is_some_and(|a| binder_of(&a.value).is_some_and(|j| own_fields.contains(&j)));
                .iter()
                .iter()
                .iter()
                .iter()
                .iter()
                .iter()
                .iter()
                .iter()
                .lifted
                .lines()
                .map(|(_, x)| x)
                .map(|(g, n)| format!("{} ({n})", g.text))
                .map(|a| Arg {
                .map(|a| Arg {
                .map(|b| Rc::new(lift_in(b, 0, k, p, &through, &lift.recs)));
                .map(|c| {
                .pats
                .zip(&pb)
                .zip(&pb)
                .zip(&pb)
                // at the places read off it; otherwise the call cannot be stated here
                // g's first q arguments, as this call has them: σ[k'] replaces g's argument q-1-k'
                // the copy itself: its declared type must be, word for word, the parameter's type
                _ => false,
                args(xs, out);
                args(xs, out);
                args_of(args, out);
                args_of(args, out);
                bare(&args[2].value, c.tel.len(), 0),
                break 'callers;
                c.clone(),
                c.tel.len().checked_sub(1 + h0)
                called.iter().any(nested)
                calls(b, g, 0, &mut of_g);
                continue;
                continue;
                continue;
                continue;
                continue;
                continue;
                cs.iter()
                cs.iter().for_each(|c| heads_of_clause(c, out));
                for (x, y) in xs.iter().zip(ys) {
                for c in cs {
                format!("{name}{}", i + 1)
                g.text
                h != g
                heads_of_clause(c, &mut called);
                if !fits(*j) {
                if h == f {
                if let Some((ty, gcs, others)) = rewrite(lib, g, &p, ci, &lift) {
                info,
                info: a.info,
                info: a.info,
                info: a.info,
                info: a.info,
                info: dom.info,
                info: visible,
                last = Some(t);
                let at = bare(t, c.tel.len(), d)?;
                let call = Term::Def(p.clone(), call_args);
                let call_args: Vec<Arg<Rc<Term>>> = places
                let lam = places
                let mut called = HashSet::new();
                let n = lift.recs.len();
                let places = classify(lib, &gb, &pb, q, lift.k, c, args).ok()?;
                let r = places
                let sigma: Vec<Rc<Term>> =
                let ty = db::subst(&pb[i].0.value, 0, &sigma(&values, i, depth));
                let varying: Vec<Arg<Rc<Term>>> = recs[at]
                lib.entries.get(f).map(|e| &e.defn),
                lift.recs.iter().position(|(ps, _)| *ps == places)
                m += 1;
                name.clone()
                names.join(", ")
                out.insert(at);
                out.insert(f.clone());
                out.push(Arg {
                panic!("H0 is bound by a plain variable")
                parent = Some((f.clone(), ci, q, k, own_fields));
                pats.insert(
                pis.push((pb[i].0.info, pb[i].1.clone(), ty));
                places.push(Place::Determined(t.clone()));
                places.push(Place::Fixed(*j));
                places.push(Place::Fixed(*j));
                places.push(Place::Varying(varying - 1));
                pmatch(lib, &x.value, depth, &y.value, sol);
                ps.iter()
                return Err(
                return Err(
                return Err(
                return Err(
                return Err(
                return Err(format!(
                return Err(format!("a 'with' is nested in a with-clause of {}", g.text));
                return None;
                Some(Defn::Data { .. } | Defn::Record { .. })
                tel.push(Binder {
                term(&a.value, out);
                term(b, out);
                Term::Var(k - 1 - at, varying)
                value: Rc::new(db::shift(&dom.value, k as isize, t)),
                value: Rc::new(db::shift(ty, i as isize, 0)),
                value: Rc::new(go(&a.value, under)),
                value: Rc::new(go(&a.value, under)),
                value: Rc::new(go(&a.value, under)),
                value: Rc::new(go(&a.value, under)),
                value: Rc::new(ty),
                values.push((db::shift(t, depth as isize, 0), depth));
                values.push((Term::Var(0, Vec::new()), depth + 1));
                values.push((Term::Var(0, Vec::new()), depth + 1));
                values.push((Term::Var(q - 1 - j + depth, Vec::new()), depth));
                values.push((Term::Var(q - 1 - j + depth, Vec::new()), depth));
                varying += 1;
                walk(&a.value, f, depth, inside, out);
                walk(&a.value, f, depth, inside, out);
                walk(b, f, depth + 1, inside, out);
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
            "{:?}",
            && let Some((dom, _)) = pb.get(i)
            (_, Some(t)) => {
            (Some(j), _) if i == k => {
            (Some(j), None) if fits(*j) => {
            ));
            ));
            ),
            ),
            );
            );
            .collect()
            .collect()
            .collect();
            .get(i)
            .iter()
            .lifted
            .map(|(dom, _)| db::subst(&dom.value, 0, &sigma(&values, i, depth)));
            .map(|(g, n)| (g.text.to_string(), *n))
            .map(|a| Arg {
            .map(|a| Arg {
            // a 'with' nested in a with-clause of g (a with-function that g's clauses alone name):
            // a call at other universe levels than the arguments passed on: the new argument's
            // a call ON a copy: the parent's matched argument is one of g's own that holds a field
            // a with-clause that matches on the field itself: the with-function's clauses then
            // an irrelevant argument of a variable's application, which 'rec …' would be
            // an irrelevant argument of the parent at a varying place: the printers never write
            // argument would upset
            // g's argument j's type, over g's first q arguments
            // g's argument that a bare variable of this clause stands for, if it binds it plainly
            // how many leading arguments g takes from the clause: every clause of g binds them by
            // it is arranged against g's clauses as they are (src/withs.rs), which one more
            // it is the call on H0, the with-function's third argument: 'mixed {a} {b} H0 …'
            // likewise an interval variable or an 'IsOne' proof, which they write in their own ways
            // plain variables and the clause's call passes its own variables there, in its order;
            // split on its copy, and its calls on the parts have no hypothesis either
            // then g's own arguments, 'own' of them
            // type would need level arithmetic that the dump does not spell
            // which of the new arguments a call of the parent in this clause goes through, if any
            [
            ["a", "b", "H0", "k", "e", "H1", "rec", "w"]
            ]
            _ => false,
            _ => false,
            _ => None,
            _ => {
            any = true;
            Arg {
            Arg {
            Arg {
            Arg {
            Arg {
            args(xs, under),
            args,
            assert_eq!(
            assert_eq!(e.ty, lib.entries[q].ty, "{}", q.text);
            assert_eq!(found.len(), 1, "one call of 'mixed' is left in each clause");
            binder_names(&lib, &g),
            c.clone(),
            calls(c.body.as_ref().unwrap(), &mixed, 0, &mut found);
            Clause { tel, pats, body }
            continue;
            continue;
            continue;
            cs.iter()
            db::shift(t, k as isize, under)
            Defn::Function(cs) => Some(
            depth: d,
            Err(why) => report.declined.push((g.clone(), why)),
            expected.as_ref() == Some(&have)
            for (places, _) in &lift.recs {
            for (x, y) in xs.iter().zip(ys) {
            for a in args {
            for i in 0..k {
            for x in &names {
            if !on_copy {
            if !own_fields.is_empty() {
            if args
            if args.len() > pb.len() {
            if d != 0 || in_pattern_lambda {
            if f != g || args.len() < q {
            if first.len() < n {
            if gcs
            if gcs.iter().any(|c| {
            if injective {
            if k == 1 {
            if let Pattern::Var(x) = a.value
            if let Some(b) = &cl.body {
            if places
            if places
            if q > n {
            if recs.iter().any(|(ps, _)| *ps == places) {
            in_pattern_lambda,
            let (t, made) = &values[i - 1 - k];
            let args = found[0].args;
            let binder_of = |t: &Term| -> Option<usize> {
            let body = c
            let copy = args.get(k).and_then(|a| binder_of(&a.value));
            let cubical = |t: &Term| matches!(t, Term::Def(d, _) if d.text.contains("Primitive.Cubical") || d.text.contains("Builtin.Cubical"));
            let fields = fields_at(cl, k);
            let have = db::shift(&gb[j].0.value, (q - j + depth) as isize, 0);
            let injective = matches!(
            let is_level = |t: &Term| matches!(t, Term::Def(l, xs) if xs.is_empty() && l.text.ends_with("Agda.Primitive.Level"));
            let mut found = Vec::new();
            let mut last: Option<usize> = None;
            let mut m = 0;
            let mut of_g = Vec::new();
            let mut out: Vec<Arg<Rc<Term>>> = args[..q].to_vec();
            let mut pats: Vec<Arg<Pattern>> = c
            let mut tel = c.tel.clone();
            let names: Vec<String> = self
            let nc = cl.tel.len();
            let nested = |h: &QName| {
            let on_copy = args
            let own_fields: Vec<usize> = (m..q)
            let Pattern::Var(h0) = c.pats[2].value else {
            let places = classify(lib, &gb, &pb, q, k, c, args)?;
            let q = m + own;
            let Some(Found { args: first, .. }) = of_g.first() else {
            let Some(k) = root_split(lib, fcs) else {
            let Term::Def(f, args) = t else { return None };
            let through = |args: &Args| -> Option<usize> {
            let ty = db::shift(&gb[*j].0.value, (q - j) as isize, 0);
            let ty = rec_type(&places, &pb, pres, q);
            lib.entries.get(data).map(|e| &e.defn),
            lib.order
            lifted,
            names[i].clone(),
            None => Term::Def(f.clone(), args(xs, under)),
            Ok(None) => {}
            Ok(Some((p, ci, lift))) => {
            other => other.clone(),
            others.push((f.clone(), new_ty, new_clauses));
            out.extend(args[q..].iter().cloned());
            out.push(format!(
            out.push(format!(
            panic!("a function")
            panic!("one with-function is declined: {:?}", report.declined)
            Pattern::Con(c, _) => data_constructor(c),
            Pattern::Con(c, ps) => Pattern::Con(
            Pattern::Dot(t) => Pattern::Dot(Rc::new(complete(t))),
            Pattern::Lit(crate::syntax::Literal::Nat(_)) => true,
            Place::Determined(t) => values.push((db::shift(t, depth as isize, 0), depth)),
            Place::Fixed(j) => values.push((Term::Var(q - 1 - j + depth, Vec::new()), depth)),
            Place::Varying(_) => {
            pmatch(lib, &dom.value, i, &ty, &mut determined);
            ps.iter()
            Rc::new(acc),
            Rc::new(db::shift(t, (depth - made) as isize, 0))
            Rc::new(go(b, under + 1)),
            Rc::new(go(b, under + 1)),
            recs.push((places, ty));
            report
            report.lines()
            sol.entry(depth - 1 - x).or_insert_with(|| target.clone());
            Some(at) => {
            Some(Defn::Data { .. })
            Some(n - 1 - (*x - under))
            Some(Pattern::Var(x)) => nc.checked_sub(1 + x) == Some(at),
            Some(Term::Def(g.clone(), out))
            spine(&lib.entries[q].ty)
            Term::Def(f, xs) => {
            Term::Def(h, args) => {
            Term::Lam(_, _, b) => term(b, out),
            Term::Lam(_, _, b) => walk(b, f, depth + 1, inside, out),
            Term::PatLam(cs, args) => {
            Term::PatLam(cs, xs) => {
            Term::Pi(a, _, b) => {
            Term::Pi(a, _, b) => {
            Term::Sort(_) | Term::Lit(_) | Term::Unknown => {}
            Term::Sort(_) | Term::Lit(_) | Term::Unknown => {}
            Term::Var(_, args) | Term::Con(_, args) | Term::Meta(_, args) => args_of(args, out),
            Term::Var(_, xs) | Term::Con(_, xs) | Term::Meta(_, xs) => args(xs, out),
            while m < n
            x,
            x.clone(),
            x.clone(),
            x.clone(),
            {
            {
            {
            {
            {
            {
            |xs: &Args, out: &mut HashSet<QName>| xs.iter().for_each(|a| term(&a.value, out));
            || match (&new_clauses, &e.defn) {
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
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
            }) {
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
        && i > k
        && let Some(i) = places.len().checked_sub(1)
        && matches!(places[i], Place::Fixed(_))
        (0..gb.len()).find(|j| match c.pats.get(*j).map(|a| &a.value) {
        (Term::Con(c, xs), Term::Con(d, ys)) if c == d && xs.len() == ys.len() => {
        (Term::Def(f, xs), Term::Def(h, ys)) if f == h && xs.len() == ys.len() => {
        (Term::Var(x, args), _) if args.is_empty() && *x < depth => {
        )
        ));
        ));
        ),
        ),
        ),
        ),
        ),
        );
        );
        );
        .collect()
        .collect();
        .collect();
        .collect();
        .fold(result, |acc, (dom, x)| Term::Pi(dom, x, Rc::new(acc)));
        .into_iter()
        .iter()
        .iter()
        .map(|a| binder_of(&a.value).filter(|j| *j < q))
        .map(|c| {
        .map(|i| {
        .map(|k| {
        .rev()
        // 'size' and 'both' have two fields whose types mention e; 'mixed' has one, beside one
        // and no clause of the with-function calls 'mixed' on H1 any more: only on H0
        // and nothing in the library was touched by this pass
        // that its with-function takes from the clause
        // the new argument stands after the with-function's own arguments, before the matched value
        _ => false,
        _ => None,
        _ => None,
        _ => None,
        _ => {}
        assert!(
        assert!(g.text.ends_with(".with-140"), "{}", g.text);
        assert!(report.declined.is_empty(), "{:?}", report.declined);
        assert!(report.lifted.is_empty(), "{:?}", report.lifted);
        assert!(why.contains("matches on the field itself"), "{why}");
        assert_eq!(
        assert_eq!(
        assert_eq!(before.len(), lib.entries.len());
        binders.push((
        binders.push((
        binders.push((dom.clone(), x.clone()));
        calls(body, p, 0, &mut found);
        cs.iter().all(|c| match &c.pats[k].value {
        for (ci, cl) in fcs.iter().enumerate() {
        for (g, why) in &self.declined {
        for (q, e) in &after_withs {
        for a in ps {
        for c in cs {
        for Found {
        if !self.lifted.is_empty() {
        if changed {
        if f == g {
        if f == g {
        if let Some(j) = f
        include_str!("../fixtures/with-named-type/dumps/WithNamedType.dump");
        let [(g, why)] = report.declined.as_slice() else {
        let after_withs = lib.entries.clone();
        let args =
        let args_of = |args: &'t Args, out: &mut Vec<Found<'t>>| {
        let at = bare(t, nc, 0)?;
        let before = lib.entries.clone();
        let binder_names = |lib: &Library, q: &QName| -> Vec<String> {
        let changed = new_ty != *e.ty
        let Defn::Function(cs) = &lib.entries[&g].defn else {
        let depth = pis.len();
        let depth = varying;
        let e = &lib.entries[f];
        let expected = pb
        let fits = |j: usize| {
        let g = named(&lib, ".with-210");
        let mixed = named(&lib, "WithOwnField.mixed");
        let mut found = Vec::new();
        let mut lib = Library::parse(WITH_NAMED_TYPE).unwrap();
        let mut lib = Library::parse(WITH_OWN_FIELD).unwrap();
        let mut lifted: Vec<(String, usize)> = report
        let mut out = Vec::new();
        let named = |lib: &Library, last: &str| {
        let new_clauses = match &e.defn {
        let new_ty = complete(&e.ty);
        let reordered = crate::withs::reorder(&mut lib);
        let reordered = crate::withs::reorder(&mut lib);
        let report = apply(&mut lib, &reordered.partly);
        let report = apply(&mut lib, &reordered.partly);
        let Some(body) = &c.body else { continue };
        let Some(fcs) = clauses_of(lib, f) else {
        lifted.sort();
        map_term(t, 0, &|t, _| {
        match (f, determined.get(&i)) {
        match p {
        match place {
        match plan(lib, g, own.len()) {
        match t {
        match t {
        name.push('\'');
        omega: true,
        other => other.clone(),
        out
        Pattern::Absurd(x) => Pattern::Absurd(x + by),
        Pattern::Con(c, ps) => Pattern::Con(
        Pattern::Dot(t) => Pattern::Dot(Rc::new(db::shift(t, by as isize, 0))),
        Pattern::Var(x) => Pattern::Var(x + by),
        places[i] = Place::Varying(0);
        relevant: true,
        return None;
        return Ok(None);
        return Ok(None);
        return Ok(None);
        Some(Defn::DataCons { data, .. }) => matches!(
        Some(Defn::Function(cs)) => Some(cs.as_slice()),
        Some(Pattern::Var(x)) => c.tel.len().checked_sub(1 + x),
        t = cod;
        term(b, out);
        Term::Con(c, xs) => Term::Con(c.clone(), args(xs, under)),
        Term::Con(c, xs) => Term::Con(c.clone(), args(xs, under)),
        Term::Def(f, xs) => Term::Def(f.clone(), args(xs, under)),
        Term::Def(f, xs) => Term::Def(f.clone(), args(xs, under)),
        Term::Def(f, xs) if f == p && under == 0 => match through(xs) {
        Term::Lam(v, x, b) => Term::Lam(*v, x.clone(), Rc::new(go(b, under + 1))),
        Term::Lam(v, x, b) => Term::Lam(*v, x.clone(), Rc::new(go(b, under + 1))),
        Term::Meta(m, xs) => Term::Meta(m.clone(), args(xs, under)),
        Term::Meta(m, xs) => Term::Meta(m.clone(), args(xs, under)),
        Term::PatLam(..) | Term::Sort(_) | Term::Lit(_) | Term::Unknown => {
        Term::PatLam(cs, xs) => Term::PatLam(
        Term::Pi(
        Term::Pi(a, x, b) => Term::Pi(
        Term::Pi(a, x, b) => Term::Pi(
        Term::Pi(dom.clone(), x.clone(), Rc::new(acc))
        Term::Sort(_) | Term::Lit(_) | Term::Unknown => t.clone(),
        Term::Var(x, args) if args.is_empty() && *x >= under && *x - under < n => {
        Term::Var(x, xs) => Term::Var(*x, args(xs, under)),
        Term::Var(x, xs) => Term::Var(if *x >= under { x + k } else { *x }, args(xs, under)),
        visibility: crate::syntax::Visibility::Visible,
        xs.iter()
        xs.iter()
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
        } in found
        })
        })
        })
        })
        })
        })
        },
        };
        };
        };
        };
        };
        };
        };
        };
    #[test]
    #[test]
    'callers: for f in &lib.order {
    (0..i)
    (0..width).find(|&k| {
    (binders, t)
    // a name for the new arguments that no argument of g has
    // branch is taken. So the call's LAST argument (no other's type mentions it) varies instead if
    // every mention of g elsewhere, in a body or in a type (Agda writes g into the type of another
    // g's argument that a bare variable of this clause stands for, if the clause binds it plainly
    // g's clauses: for each new argument one more telescope entry (last) and one more pattern
    // g's type: the new arguments stand before argument q
    // In the parent's order. What a type fixes is read off the DECLARED type even where the call
    // it stands after the matched one and is passed on as it is: the with-clause makes the call.
    // of the parent, each built from that mention's own arguments
    // own arguments with a field of the constructor it matches at its function's root split
    // passes an argument on (so a call has the same places in every branch). An argument passed on
    // stays Fixed only if its declared type fits, since the parent's clause is not under the match.
    // the parent's clause: among the clauses whose bodies call g, the first that fills one of g's
    // what is left of the parent's type past the call's arguments
    // With nothing varying, the new argument would be the call itself, made in the clause whichever
    // with-function when a lemma about the parent has the same 'with'): completed with the calls
    /// a with-function and how many arguments it was given
    /// a with-function left as it is though it calls its parent on its copy of a field, and why
    /// anything else: the s-th argument of 'rec'
    /// binds nothing)
    /// fixed by the declared type of an argument passed on: the term, over g's first q arguments
    /// fixtures/with-named-type: 'deep', whose with-clauses match on the recursive field itself.
    /// g's argument j, passed on as it is
    /// of the clause's recursive field mentions.
    /// The fixture's dump: three functions whose with-branch determines a variable that the type
    /// the new arguments stand before g's argument q
    /// the number of binders between the root and it
    /// the parent's root split
    /// whether it stands inside a pattern-matching λ's clause (a binder even where the clause
    args: &Args,
    c: &Clause,
    ci: usize,
    const WITH_NAMED_TYPE: &str =
    const WITH_OWN_FIELD: &str = include_str!("../fixtures/slips/dumps/WithOwnField.dump");
    Determined(Term),
    Fixed(usize),
    fn a_call_on_a_copy_of_the_recursive_field_is_made_in_the_clause() {
    fn a_with_clause_that_matches_on_the_field_itself_is_left_alone_and_the_summary_says_so() {
    fn complete_pattern(p: &Pattern, complete: &dyn Fn(&Term) -> Term) -> Pattern {
    fn term(t: &Term, out: &mut HashSet<QName>) {
    fn walk<'t>(t: &'t Term, f: &QName, depth: usize, inside: bool, out: &mut Vec<Found<'t>>) {
    for (g, own) in partly {
    for (i, (_, ty)) in lift.recs.iter().enumerate() {
    for (i, f) in fixed.iter().enumerate() {
    for (i, f) in fixed.iter().enumerate() {
    for (i, place) in places.iter().enumerate() {
    for (t, (dom, x)) in gb[q..].iter().enumerate() {
    for c in gcs {
    for f in &lib.order {
    g: &QName,
    gb: &[PiBinder],
    if !any {
    if let Some(b) = &c.body {
    if let Some(Pattern::Con(_, ps)) = c.pats.get(k).map(|a| &a.value) {
    if varying == 0
    in_pattern_lambda: bool,
    k: usize,
    k: usize,
    k: usize,
    leaf(&rebuilt, under).unwrap_or(rebuilt)
    leaf: &dyn Fn(&Term, usize) -> Option<Term>,
    let (gb, _) = spine(&ge.ty);
    let (gb, gres) = spine(&ge.ty);
    let (p, ci) = (&p, &ci);
    let (pb, _) = spine(&pe.ty);
    let (pb, pres) = spine(&pe.ty);
    let _ = ci;
    let args = |xs: &Args, under: usize| -> Vec<Arg<Rc<Term>>> {
    let args = |xs: &Args, under: usize| -> Vec<Arg<Rc<Term>>> {
    let binder_of = |t: &Term| -> Option<usize> {
    let complete = |t: &Term| -> Term {
    let data_constructor = |c: &QName| match lib.entries.get(c).map(|e| &e.defn) {
    let Defn::Function(gcs) = &ge.defn else {
    let fixed: Vec<Option<usize>> = args
    let ge = &lib.entries[g];
    let ge = &lib.entries[g];
    let go = |t: &Term, under: usize| lift_in(t, under, k, p, through, recs);
    let go = |t: &Term, under: usize| map_term(t, under, leaf);
    let k = lift.recs.len();
    let l = places.len();
    let mut any = false;
    let mut binders = Vec::new();
    let mut binders: Vec<PiBinder> = gb[..q].to_vec();
    let mut determined: HashMap<usize, Term> = HashMap::new();
    let mut name = String::from("rec");
    let mut others: Vec<(QName, Term, Option<Vec<Clause>>)> = Vec::new();
    let mut out = HashSet::new();
    let mut parent: Option<(QName, usize, usize, usize, Vec<usize>)> = None;
    let mut pis: Vec<(ArgInfo, String, Term)> = Vec::new();
    let mut places = Vec::new();
    let mut recs: Vec<(Vec<Place>, Term)> = Vec::new();
    let mut report = Report::default();
    let mut t = ty;
    let mut values: Vec<(Term, usize)> = Vec::new();
    let mut values: Vec<(Term, usize)> = Vec::new();
    let mut varying = 0;
    let n = gb.len();
    let n = gb.len();
    let names: Vec<String> = (0..k)
    let nc = c.tel.len();
    let new_clauses: Vec<Clause> = gcs
    let pe = &lib.entries[p];
    let pe = &lib.entries[p];
    let plain = |c: &Clause, j: usize| match c.pats.get(j).map(|a| &a.value) {
    let q = lift.q;
    let rebuilt = match t {
    let rest = pb[l..].iter().rev().fold(pres.clone(), |acc, (dom, x)| {
    let result = db::shift(gres, k as isize, n - q);
    let result = db::subst(&rest, 0, &sigma(&values, l, pis.len()));
    let Some((p, ci, q, k, own_fields)) = parent else {
    let Some(gcs) = clauses_of(lib, g) else {
    let ty = binders
    let visible = ArgInfo {
    let width = cs.iter().map(|c| c.pats.len()).min()?;
    lib: &Library,
    lib: &Library,
    lift: &Lift,
    match (pat, target) {
    match lib.entries.get(q).map(|e| &e.defn) {
    match p {
    match t {
    match t {
    Ok(places)
    Ok(Some((p.clone(), *ci, Lift { q, k, recs })))
    out
    p: &QName,
    p: &QName,
    pb: &[PiBinder],
    pis.into_iter().rev().fold(result, |acc, (info, x, ty)| {
    pub declined: Vec<(QName, String)>,
    pub fn lines(&self) -> Vec<String> {
    pub lifted: Vec<(QName, usize)>,
    pub(crate) args: &'t Args,
    pub(crate) depth: usize,
    q: usize,
    q: usize,
    recs: &[(Vec<Place>, Term)],
    recs: Vec<(Vec<Place>, Term)>,
    report
    Some((ty, new_clauses, others))
    t: &Term,
    t: &Term,
    through: &dyn Fn(&Args) -> Option<usize>,
    under: usize,
    under: usize,
    use super::*;
    Varying(usize),
    walk(t, f, depth, false, out);
    while gb.iter().any(|(_, x)| *x == name) {
    while let Term::Pi(dom, x, cod) = t {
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
    })
    })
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
#[cfg(test)]
#[derive(Clone, Debug, PartialEq)]
#[derive(Debug, Default)]
) -> Option<(Term, Vec<Clause>, Vec<Changed>)> {
) -> Result<Vec<Place>, String> {
) -> Term {
) -> Term {
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//!
//!
//!
//!     ... | w = … p y t …          becomes       g y a rec w = … rec t …
//!     p (c y z) a with e                       p (c y z) a = g y a (λ v. p y v) e
//! A with-function's recursive calls on its own copy of a field, made in the clause instead.
//! call, stated over g's arguments before it (rec_type; classify says which places vary). Where
//! g's arguments before the matched values and on what the with-clause supplies, so it can be made
//! inside g is on a COPY of the field, which is no part of the clause's pattern. But the call depends only on
//! its own (a with-clause matches on one, its match determines one, or one's type mentions such a
//! src/withs.rs lets a with-function g keep some of its parent clause's variables as arguments of
//! that type mentions what the with-clause's match determines, the match refines it as it refines
//! the field's own type.
//! This pass rewrites g's type, its clauses and every mention of g so. 'rec' has the type of the
//! variable). Where one of those is a recursive field y of the parent p's clause, a call 'p … y …'
//! where g is called, as a function of what the with-clause supplies, and passed to g:
/// 'leaf', whose answer stands in for it (a mention inside an argument of a mention is done first).
/// 't' (under 'under' binders below a clause's telescope) as it reads once the telescope has k
/// 't' rebuilt from the inside out: every part first has its own parts rebuilt, then is handed to
/// (none at all, or no clause that calls g fills one of its own arguments with a field of the
/// A Π binder: its argument decoration and domain, and its name.
/// An application of a function found inside a term.
/// Another entry that mentions g: its name, its new type, its new clauses if it is a function.
/// arguments and constructors' (both injective); a parameter met twice keeps its first value.
/// binders gb, its new arguments go before argument q, the parent has the binders pb and its
/// bound: σ[k] replaces its variable k. 'values' has each parameter's value and the depth it was
/// call's varying arguments.
/// constructor matched at its function's root split): nothing is said, the hole's own text stands.
/// Every application of f inside t, which stands under 'depth' binders.
/// Every definition that a clause applies or names in its body.
/// First-order matching of a parameter type of the parent ('pat', whose variables 0..depth are
/// g's new type and clauses, and every other entry that mentions g with the mention completed.
/// made at.
/// more entries at its end: every variable of the telescope moves up by k, and a call of the
/// Ok(None): g has no call of its parent on a copy of a recursive field that this pass can see
/// One argument place of a call of the parent inside g.
/// over g's first q arguments): what the parameters must be. Only through a data or record type's
/// parent that 'through' places, not under a binder, becomes the new argument applied to the
/// pattern or a number (as emit/unlift.rs root_split reads it; antt's exact-split choice).
/// places into the parent's type at them.
/// root split at k.
/// telescope of n entries) stands for.
/// the parent's earlier parameters) against the type of the argument that stands there ('target',
/// The parent's root split: the leftmost argument at which every clause has a data constructor's
/// The places of a call 'p args' that stands, not under a binder, in clause c of g: g has the
/// The rewrite of one with-function: where its new arguments go, and each one's places and type.
/// The telescope position that a bare variable at depth 'under' (binders below the clause's
/// The telescope positions of the FIELDS of the constructor that clause c matches at argument k:
/// The type of the call with these places, over g's first q arguments: a Π over the varying
/// the variables that are that pattern's own arguments.
/// What the pass did, for emit-summary.txt.
/// σ for a term under the parent's first i parameters, where 'depth' varying places have been
enum Place {
fn classify(
fn clauses_of<'l>(lib: &'l Library, q: &QName) -> Option<&'l [Clause]> {
fn fields_at(c: &Clause, k: usize) -> HashSet<usize> {
fn heads_of_clause(c: &Clause, out: &mut HashSet<QName>) {
fn lift_in(
fn plan(lib: &Library, g: &QName, own: usize) -> Result<Option<(QName, usize, Lift)>, String> {
fn pmatch(lib: &Library, pat: &Term, depth: usize, target: &Term, sol: &mut HashMap<usize, Term>) {
fn rec_type(places: &[Place], pb: &[PiBinder], pres: &Term, q: usize) -> Term {
fn rewrite(
fn root_split(lib: &Library, cs: &[Clause]) -> Option<usize> {
fn shift_pattern(p: &Pattern, by: usize) -> Pattern {
fn sigma(values: &[(Term, usize)], i: usize, depth: usize) -> Vec<Rc<Term>> {
impl Report {
mod tests {
pub fn apply(lib: &mut Library, partly: &[(QName, Vec<String>)]) -> Report {
pub struct Report {
pub(crate) fn bare(t: &Term, n: usize, under: usize) -> Option<usize> {
pub(crate) fn calls<'t>(t: &'t Term, f: &QName, depth: usize, out: &mut Vec<Found<'t>>) {
pub(crate) fn map_term(
pub(crate) fn spine(ty: &Term) -> (Vec<PiBinder>, &Term) {
pub(crate) struct Found<'t> {
pub(crate) type PiBinder = (Arg<Rc<Term>>, String);
struct Lift {
type Args = [Arg<Rc<Term>>];
type Changed = (QName, Term, Option<Vec<Clause>>);
use crate::emit::Library;
use crate::syntax::{Arg, ArgInfo, Binder, Clause, Defn, Pattern, QName, Term, db};
use std::collections::{HashMap, HashSet};
use std::rc::Rc;
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
