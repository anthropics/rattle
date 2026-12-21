




































                                    _ => false,
                                    Pattern::Con(_, ps) => ps.iter().any(|a| in_pattern(&a.value)),
                                    Pattern::Dot(t) => has_marker(t),
                                .get(t2)
                                .is_some_and(|b| b.ty.mentions(t2 - 1 - t))))
                                match p {
                                || c.body.as_ref().is_some_and(|b| has_marker(b))
                                || c.pats.iter().any(|p| in_pattern(&p.value))
                                }
                            && parent_tel
                            c.tel.iter().any(|b| has_marker(&b.ty))
                            fn in_pattern(p: &Pattern) -> bool {
                            info: a.info,
                            matches!(&*args[t].value, Term::Var(x, xs) if xs.is_empty() && *x == len - 1 - t)
                            seen[len - 1 - x] = true;
                            Some(len - 1 - x)
                            value: pattern(&a.value, len, new_pos, under_all)?,
                            }
                        && (0..len).all(|t| {
                        _ => None,
                        info: a.info,
                        parent_call_short = true;
                        report.halfway.push(g.clone());
                        report.moved.push(g);
                        report.partly.push((g.clone(), p.own.clone()));
                        report.renamed.push(g);
                        short_in_order = Some(c.tel.iter().map(|b| b.name.clone()).collect());
                        Some(Arg {
                        Term::Var(x, xs) if xs.is_empty() && *x < len && !seen[len - 1 - x] => {
                        value: pattern(&a.value, g, order),
                        || (t < t2
                        || clauses.iter().any(|c| {
                        }
                        })
                        })
                        });
                    && ((j < j2 && binders[j2].0.value.mentions(j2 - 1 - j))
                    .any(|h| h != g && mentioned[*h].contains(&withs[*g]))
                    .collect(),
                    .collect();
                    .collect::<Option<_>>()?,
                    .iter()
                    .iter()
                    .map(|a| Arg {
                    .map(|a| match &*a.value {
                    .map(|a| {
                    args(xs)
                    break;
                    continue;
                    has_marker(l)
                    idx: 1,
                    idx: 2,
                    if !every_clause {
                    if !p.binders.is_identity() {
                    if in_order {
                    info: a.info,
                    info: INFO,
                    let in_order = args.len() >= len
                    module_hash: 1,
                    module_hash: 1,
                    name: c.tel[*o].name.clone(),
                    names = c.tel.iter().map(|b| b.name.clone()).collect();
                    parent_tel = c.tel.clone();
                    telescope = Some(of);
                    Term::Meta(LATER.into(), Vec::new())
                    Term::Var(i - 1 - at, Vec::new())
                    text: "N".into(),
                    text: "P".into(),
                    ty: Rc::new(entries.moved(&c.tel[*o].ty, *o, i)?),
                    value: p,
                    value: pattern(&a.value, len, &entries.new_pos, &under_all)?,
                    }
                    }
                    }
                    } else if !p.own.is_empty() {
                    } else if p.renames {
                    } else {
                    })
                    })
                    })
                !left
                "its result is a function type, so its parent calls it with fewer arguments than it takes",
                "with-functions left in Agda's argument order whose with-clauses named the parent clause's variables differently (their clauses now use the parent clause's names; nothing else differs from Agda): {}",
                "with-functions re-ordered to take their clause's variables first and the matched values last (their argument order now differs from Agda's): {}",
                "with-functions that stay holes with their parents, because agda2antt cannot put them under the parent clause's 'where'. A with-clause of each matches on variables of that clause, or its match determines them (as 'refl' does), and either no variable of the clause is free of them or the with-function's result is a function type; or the type of one of the clause's variables there depends on a variable the with-clause binds later. Each hole's text says what can be done: {}",
                "with-functions that take only some of their clause's variables from the clause and have the rest as arguments of their own (a with-clause matches on such a variable, or its match determines it, as 'refl' does, or its type mentions one that is so). Nothing to do unless one of them is a hole, whose text then says why. Each is followed by its own arguments: {}",
                "{} calls its parent back but is left as Agda has it: {why}",
                && !reached.contains(&state)
                &first
                &no_tel,
                &plain_binders,
                .0
                .0
                .any(|c| !matches!(c.pats[*j].value, Pattern::Var(_)))
                .checked_sub(1 + x)
                .cloned()
                .cloned()
                .collect()
                .collect()
                .collect(),
                .collect(),
                .collect();
                .expect("the fixture's with-function")
                .expect("the fixture's with-function")
                .find(|q| q.text.ends_with(last))
                .find(|q| q.text.ends_with(last))
                .into_iter()
                .into_iter()
                .into_iter()
                .is_some_and(|at| c.tel[at].name != names[t]),
                .iter()
                .iter()
                .iter()
                .iter()
                .iter()
                .len()
                .map(|(_, x)| x)
                .map(|(_, x)| x)
                .map(|(g, own)| format!("{} (its own: {})", g.text, own.join(", ")))
                .map(|c| reordered_clause(c, g, order))
                .map(|p| Arg {
                .partly
                .tel
                // (spine() cannot tell a result that is a function type from the with-function's
                // own binders, and the parent's call stops before them; if the call begins with
                // the clause's variables in order, only the clause's names can be wanted)
                ["l", "r", "a", "b", "c", "w"]
                ["l", "r", "a", "b", "w"]
                [false, true, false, true]
                args(xs, out);
                args(xs, out);
                binder_names(&lib, &named(&lib, last)),
                binder_names(&lib, &named(&lib, last)),
                binders: Permutation::new((0..n).collect()),
                c.clone(),
                clause_calls(c, g, depth, out);
                clauses.iter().for_each(|c| heads_of_clause(c, out));
                continue;
                continue;
                each.join("; ")
                entry.name = name.clone();
                Err(why) => report.declined.push((g, why)),
                g.text
                grew = true;
                if *depth != len || args.len() < n {
                if *depth == len && args.len() < n {
                if seen.iter().all(|s| *s) {
                info: a.info,
                info: a.info,
                info: a.info,
                info: dom.info,
                k.clone(),
                let at = self.new_pos[o - 1 - k];
                let j = first[t].1;
                let mut seen = vec![false; len];
                let of: Vec<Option<usize>> = args[..n]
                name: b.name.clone(),
                name: x.clone(),
                name: x.clone(),
                names,
                Ok(every_clause) => {
                out.insert(f.clone());
                out.push((args, depth));
                own: Vec::new(),
                own[t2] = true;
                own[t]
                ps.iter()
                ps.iter()
                QName {
                QName {
                r#"(pats (arg vrw {zero}) (arg vrw (pcon ["Base.Bool.true" 12 11325685553391049916])) (arg vrw {zero}) (arg vrw (pdot (var 0))))"#
                Rc::new(if at < i {
                reached.push(state);
                renames: true,
                Some(Arg {
                Some(Binder {
                sorted(&self.halfway)
                sorted(&self.moved)
                sorted(&self.renamed)
                stays_own(std::slice::from_ref(&dot_i2), bs, tl, &first),
                std::slice::from_ref(&dot_i2),
                telescope: names.len(),
                term(&a.value, out);
                term(b, out);
                Term::Lam(_, _, b) => has_marker(b),
                Term::Meta(m, xs) => &**m == LATER || args(xs),
                Term::PatLam(clauses, xs) => {
                Term::Pi(a, _, b) => has_marker(&a.value) || has_marker(b),
                Term::Sort(_) | Term::Lit(_) | Term::Unknown => false,
                Term::Sort(crate::syntax::Sort::Set(l) | crate::syntax::Sort::Prop(l)) => {
                Term::Var(_, xs) | Term::Con(_, xs) | Term::Def(_, xs) => args(xs),
                ty: a.value.clone(),
                ty: a.value.clone(),
                ty: Rc::new(reordered(&b.ty, g, order)),
                value: pattern(&a.value, g, order),
                value: Rc::new(go(&a.value)),
                value: Rc::new(go(&a.value)),
                value: Rc::new(plan.binders.moved(&dom.value, o, i).ok_or(MENTIONS)?),
                vec![arg(var(x))],
                Vec::new(),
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
                },
                },
            "halfway {:?}, declined {:?}, partly {:?}",
            "the type of one of the clause's variables mentions a matched value ('with' abstracted it out of a later argument's type)",
            &format!(
            (0..o).all(|j| self.new_pos[j] < self.new_pos[o] || !ty(o).mentions(o - 1 - j))
            (2, &["acc".to_string(), "xs".to_string()][..])
            (arg(nat()), "d".into()),
            (arg(nat()), "i".into()),
            (arg(nat()), "n".into()),
            (arg(p_of(1)), "h".into()),
            (p.telescope, p.names.as_slice()),
            )
            )
            ));
            ));
            ));
            ));
            ));
            ),
            ),
            ),
            ),
            );
            );
            );
            );
            *cs = cs.iter().map(|c| reordered_clause(c, g, order)).collect();
            .any(|p| !matches!(p.value, Pattern::Var(_)))
            .collect()
            .collect(),
            .collect(),
            .collect();
            .collect();
            .collect();
            .collect();
            .collect::<Option<_>>()?,
            .collect::<Option<_>>()?,
            .entries
            .entries
            .enumerate()
            .expect("a plan");
            .expect("a plan");
            .expect("a plan");
            .expect("every name of the order has its entry");
            .expect("the with-function has its entry");
            .filter(|names| names_afresh(clauses, names))
            .get_mut(&q)
            .get_mut(g)
            .is_some_and(|n| n.parse::<u64>().is_ok())
            .iter()
            .iter()
            .iter()
            .iter()
            .iter()
            .iter()
            .iter()
            .iter()
            .iter()
            .map(|(_, x)| (arg(nat()), x.clone()))
            .map(|(a, x)| Binder {
            .map(|(a, x)| Binder {
            .map(|(i, o)| {
            .map(|a| Arg {
            .map(|a| Arg {
            .map(|a| {
            .map(|b| Binder {
            .map(|k| {
            .map(|names| Plan {
            .order
            .pats
            .pats
            .position(|g| {
            .take(count)
            .tel
            .unwrap()
            .unwrap()
            .unwrap()
            .unwrap_or(0);
            1,
            1,
            1,
            [false, false]
            [false, true, false, false]
            [false, true, false, true]
            [false; 4]
            [true, false, false, false]
            _ => &[],
            _ => false,
            _ => Vec::new(),
            _ => {}
            _ => {}
            Arg {
            Arg {
            args(xs),
            args_of(args, out);
            args_of(args, out);
            assert_eq!(
            assert_eq!(
            assert_eq!(
            assert_eq!(p.moved(&var(old), 3, 3), Some(var(new)), "{old}");
            body: None,
            break;
            c
            c.pats = permuted(&c.pats, order);
            calls(&a.value, g, depth, out);
            calls(&a.value, g, depth, out);
            calls(b, g, depth + 1, out);
            calls(l, g, depth, out)
            clause_calls(c, g, 0, &mut found);
            clauses
            clauses
            continue;
            Defn::Function(cs) => cs,
            Defn::Function(cs) => cs.clone(),
            each.sort();
            Err(why) => report.declined.push((g, why)),
            every_clause = false;
            first
            for (args, depth) in &found {
            for (entry, name) in first.tel.iter_mut().zip(&plan.names) {
            for c in clauses {
            if f == g {
            if let Some(state) = step(q, passed)
            if mentions_one {
            if own[t2] {
            if q == g || found.is_empty() || telescope.is_some() || !calls_back(lib, clauses, q) {
            info: INFO,
            let args = |xs: &Args| xs.iter().any(|a| has_marker(&a.value));
            let j2 = first[t2].1;
            let len = c.tel.len();
            let mentions_one = (0..count).any(|t| {
            let mut c = reordered_clause(c, g, order);
            let mut each: Vec<String> = self
            let mut found = Vec::new();
            let mut names: Vec<&str> = qs.iter().map(|q| &*q.text).collect();
            lib.order
            lib.order
            match t {
            named(c)
            names.join(", ")
            names.sort();
            new_pos[*o] = i;
            None => None,
            None => x,
            Ok(None) => {}
            Ok(Some(p)) => match apply(lib, &users, &g, &p) {
            omega: true,
            other => other.clone(),
            out.push(format!(
            out.push(format!(
            out.push(format!(
            out.push(format!(
            out.push(format!(
            pats: pats
            Pattern::Absurd(x) => Pattern::Absurd(index(*x)),
            Pattern::Con(_, ps) => ps.iter().for_each(|a| in_pattern(&a.value, g, under, out)),
            Pattern::Con(_, ps) => ps.iter().for_each(|a| pattern(&a.value, out)),
            Pattern::Con(c, ps) => Pattern::Con(
            Pattern::Con(k, ps) => Pattern::Con(
            Pattern::Dot(Rc::new(var(2))),
            Pattern::Dot(Rc::new(var(2))),
            Pattern::Dot(Rc::new(var(2))),
            Pattern::Dot(t) => calls(t, g, under, out),
            Pattern::Dot(t) => Pattern::Dot(Rc::new(reordered(t, g, order))),
            Pattern::Dot(t) => Pattern::Dot(Rc::new(under_all(t)?)),
            Pattern::Dot(t) => term(t, out),
            Pattern::Lit(_) | Pattern::Proj(_) => p.clone(),
            Pattern::Var(0),
            Pattern::Var(0),
            Pattern::Var(0),
            Pattern::Var(0),
            Pattern::Var(1),
            Pattern::Var(1),
            Pattern::Var(1),
            Pattern::Var(1),
            Pattern::Var(2),
            Pattern::Var(2),
            Pattern::Var(2),
            Pattern::Var(2),
            Pattern::Var(3),
            Pattern::Var(x) => c
            Pattern::Var(x) => Pattern::Var(index(*x)),
            r#"(pats (arg vrw (pcon ["Base.ℕ.zero" 4 11325685553391049916])) (arg vrw (pcon ["Base.Bool.true""#,
            r#"(pats (arg vrw (pvar 2)) (arg vrw (pcon ["Base.Bool.true" 12 11325685553391049916])) (arg vrw (pvar 1)) (arg vrw (pvar 0)))"#,
            r#"(pats (arg vrw (pvar 2)) (arg vrw (pcon ["Base.Bool.true""#,
            r#"(pi vrw "as" (def ["WithHelper.List" 14 2773595166618115976] (arg vrw (var 0)))"#,
            r#"(pi vrw "as" (def ["WithHelper.List" 14 2773595166618115976] (arg vrw (var 4)))"#,
            Rc::new(go(b)),
            Rc::new(ty),
            relevant: true,
            report.declined,
            report.halfway,
            report.halfway.is_empty() && report.declined.is_empty() && report.partly.is_empty(),
            report.partly
            return Err(
            return Err("it is not a function");
            return None;
            return None;
            return Ok(None);
            return true;
            short_call |= found.iter().any(|(args, _)| args.len() < n);
            Some(at) => len - 1 - new_pos[at],
            Some(b) => Some(Rc::new(under_all(b)?)),
            spine(&lib.entries[q].ty)
            spine(&lib.entries[q].ty)
            stays_own(
            stays_own(&[dot_first], &all, &all_tel, &[(0, 0), (1, 1)]),
            stays_own(&[plain, dot_n.clone()], &binders, &tel, &first),
            stays_own(&[plain.clone(), dot_i], &binders, &tel, &first),
            stays_own(std::slice::from_ref(&plain), &binders, &tel, &first),
            tel: Vec::new(),
            Term::Def(
            Term::Def(
            Term::Def(f, xs) => {
            Term::Lam(_, _, b) => term(b, out),
            Term::PatLam(clauses, xs) => {
            Term::Pi(a, _, b) => {
            Term::Sort(_) | Term::Lit(_) | Term::Unknown => {}
            Term::Sort(crate::syntax::Sort::Prop(Rc::new(go(l))))
            Term::Sort(crate::syntax::Sort::Set(l) | crate::syntax::Sort::Prop(l)) => term(l, out),
            Term::Sort(crate::syntax::Sort::Set(Rc::new(go(l))))
            Term::Var(_, xs) | Term::Con(_, xs) | Term::Meta(_, xs) => args(xs, out),
            value: Rc::new(t),
            visibility: crate::syntax::Visibility::Visible,
            x.clone(),
            x.clone(),
            {
            |xs: &Args, out: &mut HashSet<QName>| xs.iter().for_each(|a| term(&a.value, out));
            }
            }
            }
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
            })
            })
            })
            }));
            });
            },
            },
            },
        "the type of one of its arguments mentions a matched value inside a pattern-matching λ";
        (!has_marker(&out)).then_some(out)
        (0..names.len().min(c.pats.len())).any(|t| match &c.pats[t].value {
        (0..self.order.len()).all(|o| {
        (false, false, true) => Some((q, true)),
        (true, _, _) => Some((q, passed)),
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
        *clauses = clauses.iter().cloned().map(&mut named).collect();
        .chain((0..count).filter(|t| own[*t]))
        .chain((0..n).filter(|j| telescope[*j].is_none()))
        .cloned()
        .collect();
        .collect();
        .collect();
        .collect();
        .collect();
        .entries
        .enumerate()
        .expect("the with-function has its entry");
        .filter(|q| is_with_function(q))
        .filter(|q| matches!(lib.entries.get(q).map(|e| &e.defn), Some(Defn::Function(_))))
        .filter(|t| !own[*t])
        .filter_map(|(j, t)| t.map(|t| (t, j)))
        .get_mut(g)
        .iter()
        .iter()
        .iter()
        .iter()
        .map(|(_, j)| {
        .map(|c| {
        .map(|t| first[t].1)
        .order
        // 'inner' and 'only3': every level takes the clause's variables first
        // 'only3': of these functions the middle with-378 calls only the innermost with-402, and
        // 'step': with-102 is the outer function, with-120 the one nested in its 'some k' clause
        // (countZ''s with-94 is the third; downZ's with-114 is in the clause's order already and
        // 0) swap, A (index 2) and the outer variable (index 3) stay
        // a clause that determines i: i stays, and h with it; n and d are taken from the clause
        // a function-typed result in the clause's order already: only the names can be wanted
        // already in the wanted order: all that can be wanted is the clause's names; a clause that
        // another function's with-function is not called back
        // binders A B C in that order become A C B: under all three, B (index 1) and C (index
        // C's own type stood under A B and now stands under A alone: A, index 1 there, is
        // clause's acc x xs
        // countZ's: the scrutinee does not need the accumulator, so Agda has x w acc xs for the
        // does not bind them by plain variables goes through too, so that the summary names the
        // filterMap's, as Agda has it: A B f a w as, called 'with-36 A B f a (f a) as'
        // function as it does a re-ordered one
        // function named 'inner', with-248 (outer) calls it only through with-268 (nested)
        // h follows i whether i is mentioned in g's type alone or in the clause's telescope alone
        // index 0 here, the outer variable, index 2 there, is index 1 here, and B cannot be
        // mentioned
        // n : N, i : N, d : N, h : P i (h's type mentions i, index 1 under n i d)
        // names the function as one that stays a hole
        // nothing moves: only g's clauses get the names
        // one that determines n, on which nothing depends: n alone stays
        // only gets its parent clause's name for the variable)
        // place of the variable), 'x' would stay the with-function's own, after 'acc' and 'xs'
        // ready: no with-function still waiting mentions it (the first one, if they form a circle)
        // still reaches its caller with-354: through with-402 and 'only3'
        // the variables l r a of the clause of 'step', then k, which the outer with-clause binds,
        // then the matched value
        // to take from the clause: re-ordered all the same, and named as one that stays a hole
        // under a binder of the term's own the cutoff moves with it
        // where a with-clause of countZ's matched on the parent's 'x' (a constructor pattern in
        // where every variable would stay there is nothing to take: all false, and the caller
        // where that with-clause matched on 'acc' too and determined 'xs', nothing would be left
        // where the type of 'as' mentioned the matched value, filterMap's would be left alone,
        // with the reason
        // with-120 calls 'step', never with-102, and still counts as calling with-102 back; in the
        ]);
        ]);
        ]);
        ]);
        ];
        _ => None,
        assert!(
        assert!(!calls_back(&lib, &clauses(&lib, &inner), &w248));
        assert!(!p.allowed_by(|o| if o == 2 { &mentions_b } else { &Term::Unknown }));
        assert!(calls_back(&lib, &clauses(&lib, &inner), &outer));
        assert!(calls_back(&lib, &clauses(&lib, &w248), &f));
        assert!(calls_back(&lib, &clauses(&lib, &w378), &w354));
        assert!(report.declined[0].1.contains("abstracted it out of"));
        assert!(report.halfway.is_empty() && report.declined.is_empty());
        assert!(report.halfway.is_empty(), "{:?}", report.halfway);
        assert!(report.moved.contains(&g) && report.moved.contains(&h));
        assert!(report.moved.contains(&h) && !report.moved.contains(&g));
        assert!(report.partly.is_empty(), "{:?}", report.partly);
        assert_eq!(
        assert_eq!(
        assert_eq!(
        assert_eq!(
        assert_eq!(
        assert_eq!(
        assert_eq!(binder_names(&lib, &g), ["A", "B", "f", "a", "as", "w"]);
        assert_eq!(binder_names(&lib, &h), ["acc", "x", "xs", "w"]);
        assert_eq!(binder_names(&lib, &h), ["acc", "xs", "x", "w"]);
        assert_eq!(binder_names(&lib, &inner), ["l", "r", "a", "k", "w"]);
        assert_eq!(binder_names(&lib, &outer), ["l", "r", "a", "w"]);
        assert_eq!(order, [outer.clone(), inner.clone()]);
        assert_eq!(p.binders.order, [0, 1, 2, 3, 5, 4]);
        assert_eq!(p.binders.order, [2, 0, 3, 1]);
        assert_eq!(p.binders.order, [2, 3, 0, 1]);
        assert_eq!(p.moved(&lam(var(1)), 3, 3), Some(lam(var(2))));
        assert_eq!(p.moved(&var(0), 2, 1), None);
        assert_eq!(p.moved(&var(1), 2, 1), Some(var(0)));
        assert_eq!(p.moved(&var(2), 2, 1), Some(var(1)));
        assert_eq!(p.telescope, 3);
        assert_eq!(p.telescope, 5);
        assert_eq!(report.declined.len(), 1);
        assert_eq!(report.declined[0].0, g);
        assert_eq!(report.halfway.as_slice(), std::slice::from_ref(&h));
        assert_eq!(report.moved.len(), 2);
        assert_eq!(report.moved.len(), 3);
        assert_eq!(report.partly, vec![(h.clone(), vec!["x".to_string()])]);
        assert_eq!(report.renamed.len(), 1);
        assert_ne!(abstracted, WITH_HELPER);
        assert_ne!(all_matched, WITH_HELPER);
        assert_ne!(matched, WITH_HELPER);
        binders.push((dom.clone(), x.clone()));
        binders: binders_in,
        body: c.body.as_ref().map(|b| Rc::new(reordered(b, g, order))),
        body: match &c.body {
        c.pats
        called.into_iter().filter_map(|q| step(q, false)).collect();
        calls(&b.ty, g, depth + i, out);
        calls(&e.ty, g, 0, &mut in_type);
        calls(b, g, under, out);
        const INFO: crate::syntax::ArgInfo = crate::syntax::ArgInfo {
        const LATER: &str = "agda2antt.withs.later";
        cs.iter().for_each(|c| heads_of_clause(c, &mut out));
        declined.sort_by(|a, b| a.0.text.cmp(&b.0.text));
        e.ty = Rc::new(reordered(&e.ty, g, order));
        fn has_marker(t: &Term) -> bool {
        for (bs, tl) in [(&binders, &no_tel), (&plain_binders, &tel)] {
        for (g, why) in declined {
        for (i, o) in order.iter().enumerate() {
        for (old, new) in [(0, 1), (1, 0), (2, 2), (3, 3)] {
        for a in args {
        for c in cs {
        for last in [".with-248", ".with-268"] {
        for last in [".with-354", ".with-378", ".with-402"] {
        for q in found {
        for t2 in 0..count {
        if !grew {
        if !names_afresh(clauses, &names[..count]) && !matches_a_leading(clauses, count) {
        if !self.halfway.is_empty() {
        if !self.moved.is_empty() {
        if !self.partly.is_empty() {
        if !self.renamed.is_empty() {
        if found.contains(parent) {
        if let Defn::Function(cs) = &mut e.defn {
        if order.contains(&at) {
        if parent_call_short {
        if q == *g {
        in_pattern(&p.value, g, under, out);
        last.strip_prefix("with-")
        len: usize,
        let (at, passed) = reached[next].clone();
        let (dom, x) = &binders[o];
        let (f, w248) = (named(&lib, "WithNested.inner"), named(&lib, ".with-248"));
        let (outer, inner) = (named(&lib, ".with-102"), named(&lib, ".with-120"));
        let (w354, w378) = (named(&lib, ".with-354"), named(&lib, ".with-378"));
        let abstracted = WITH_HELPER.replacen(
        let all: Vec<PiBinder> = vec![(arg(nat()), "n".into()), (arg(p_of(0)), "h".into())];
        let all_matched = WITH_HELPER.replacen(
        let all_tel: Vec<Binder> = all
        let arg = |t: Term| Arg {
        let args =
        let at = left
        let at = len.checked_sub(1 + x)?;
        let binder_names = |lib: &Library, q: &QName| -> Vec<String> {
        let binder_names = |lib: &Library, q: &QName| -> Vec<String> {
        let binders: Vec<PiBinder> = vec![
        let clause = |pats: Vec<Pattern>| Clause {
        let clauses = |lib: &Library, q: &QName| match &lib.entries[q].defn {
        let cs: &[Clause] = match &e.defn {
        let Defn::Function(clauses) = &mut e.defn else {
        let dot_first = clause(vec![Pattern::Dot(Rc::new(var(0))), Pattern::Var(0)]);
        let dot_i = clause(vec![
        let dot_i2 = clause(vec![
        let dot_n = clause(vec![
        let e = &lib.entries[q];
        let e = lib
        let e = lib
        let first: Vec<(usize, usize)> = (0..4).map(|t| (t, t)).collect();
        let found = heads(lib, &at);
        let g = named(&lib, ".with-36");
        let h = named(&lib, ".with-68");
        let index = |x: usize| match len.checked_sub(1 + x) {
        let lam = |b| Term::Lam(crate::syntax::Visibility::Visible, "x".into(), Rc::new(b));
        let matched = WITH_HELPER.replacen(
        let mentions_b = Term::Var(0, Vec::new());
        let mut declined: Vec<&(QName, &'static str)> = self.declined.iter().collect();
        let mut grew = false;
        let mut in_type = Vec::new();
        let mut lib = Library::parse(&abstracted).unwrap();
        let mut lib = Library::parse(&all_matched).unwrap();
        let mut lib = Library::parse(&matched).unwrap();
        let mut lib = Library::parse(WITH_HELPER).unwrap();
        let mut lib = Library::parse(WITH_NESTED).unwrap();
        let mut new_pos = vec![0; order.len()];
        let mut out = Vec::new();
        let named = |lib: &Library, last: &str| {
        let named = |lib: &Library, last: &str| {
        let nat = || {
        let no_tel: Vec<Binder> = Vec::new();
        let o = order[i];
        let order = callers_first(&lib, vec![inner.clone(), outer.clone()]);
        let out = db::subst(&db::shift(t, i as isize, o), 0, &sigma);
        let p = Permutation::new(vec![0, 2, 1]);
        let p = plan(&lib, &Users::of_library(&lib), &g)
        let p = plan(&lib, &Users::of_library(&lib), &h)
        let p = plan(&lib, &Users::of_library(&lib), &h)
        let p_of = |x| {
        let Pattern::Var(x) = p.value else {
        let plain = clause(vec![
        let plain_binders: Vec<PiBinder> = binders
        let report = reorder(&mut lib);
        let report = reorder(&mut lib);
        let report = reorder(&mut lib);
        let report = reorder(&mut lib);
        let report = reorder(&mut lib);
        let sigma: Vec<Rc<Term>> = (0..o)
        let sorted = |qs: &[QName]| {
        let tel: Vec<Binder> = binders
        let var = |x| Term::Var(x, Vec::new());
        let var = |x| Term::Var(x, Vec::new());
        let zero = r#"(pcon ["Base.ℕ.zero" 4 11325685553391049916])"#;
        match p {
        match p {
        match p {
        match plan(lib, &users, &g) {
        match t {
        names: named(&kept),
        new_pos: &[usize],
        next += 1;
        None => {
        order.push(at);
        out
        out.push(withs[left.remove(at)].clone());
        own: named(&own),
        p: &Pattern,
        pats: c
        pats: c
        Permutation { order, new_pos }
        renames,
        return Err(
        return Err("it is not a function");
        return Err("one of its clauses has fewer patterns than it takes arguments");
        return Err("some call of it gives fewer arguments than it takes");
        return None;
        return None;
        return Ok(every_clause);
        return Ok(None);
        return Ok(None);
        return Ok(short_in_order
        return own;
        return true;
        return vec![false; count];
        self.order.iter().enumerate().all(|(i, o)| i == *o)
        short_call |= in_type.iter().any(|(args, _)| args.len() < n);
        Some(match p {
        Some(mut first) => {
        t = cod;
        tel: c
        tel: entries
        telescope: kept.len(),
        term(b, out);
        Term::Con(c, xs) => Term::Con(c.clone(), args(xs)),
        Term::Def(f, args) => {
        Term::Def(f, xs) => Term::Def(f.clone(), args(xs)),
        Term::Def(f, xs) if f == g => Term::Def(f.clone(), permuted(&args(xs), order)),
        Term::Lam(_, _, b) => calls(b, g, depth + 1, out),
        Term::Lam(v, x, b) => Term::Lam(*v, x.clone(), Rc::new(go(b))),
        Term::Meta(m, xs) => Term::Meta(m.clone(), args(xs)),
        Term::PatLam(clauses, args) => {
        Term::PatLam(clauses, xs) => Term::PatLam(
        Term::Pi(a, _, b) => {
        Term::Pi(a, x, b) => Term::Pi(
        Term::Sort(_) | Term::Lit(_) | Term::Unknown => t.clone(),
        Term::Sort(_) | Term::Lit(_) | Term::Unknown => {}
        Term::Sort(crate::syntax::Sort::Prop(l)) => {
        Term::Sort(crate::syntax::Sort::Set(l) | crate::syntax::Sort::Prop(l)) => {
        Term::Sort(crate::syntax::Sort::Set(l)) => {
        Term::Var(_, args) | Term::Con(_, args) | Term::Meta(_, args) => args_of(args, out),
        Term::Var(x, xs) => Term::Var(*x, args(xs)),
        ty = Term::Pi(
        under_all: &dyn Fn(&Term) -> Option<Term>,
        xs.iter()
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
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
    #[test]
    #[test]
    #[test]
    #[test]
    (binders, t)
    ) -> Option<Pattern> {
    // (clause position t, g's binder j that stands for it); every position has one, so after
    // (one walk of each: which of the others it mentions)
    // (putting a function's arguments in another order changes no entry's set of mentioned
    // (users reads every place calls() reads, so an entry it leaves out has no call of g)
    // a 'with' nested in a with-clause: its function is planned against the OUTER with-function's
    // A clause of g with the parent clause's variables first in its telescope, under the
    // clause, which is re-ordered when the outer function is handled below: outer ones first
    // definitions, so one reading serves every with-function)
    // every_clause.
    // function, directly under that clause's telescope: the first bare occurrence of each of
    // g's own type and patterns in the new order, worked out before anything is written
    // parent's names. A clause that cannot take that is returned as it is and clears
    // reached: (a function, whether the walk to it has passed a function that is no with-function)
    // sorting first[t] is (t, j)
    // the clause's variables (a scrutinee that is itself a clause variable comes after it)
    // the parent clause's names, where its short call already gives its variables in order
    // the parent clause's telescope, for what its variables' types mention
    // which arguments are the telescope's is read off a call in the body of a clause of another
    /// A term that stood under the first 'o' binders of the old order, re-expressed under the
    /// afresh ('f n (y ∷ ys) | true = …'), and a lifted helper's clauses carry the parent's names
    /// Does no binder's type mention a binder that comes after it in this order? 'ty(o)' is the
    /// does not bind by plain variables what it would take from the parent clause (or there
    /// first 'i' binders of this one: old binder j is index o-1-j there and index
    /// i-1-new_pos[j] here, and what lies outside the binders stays what it was. None: the term
    /// in the clause's order (moved there, renamed, or already in that order), but a clause of it
    /// in the clause's order already; only given the clause's names for its variables
    /// keeps the others, named here as the clause names them, as arguments of its own: a
    /// mentions a binder that is not among those first i.
    /// some clause of g names one of them differently
    /// takes only some of its parent clause's variables from the clause (they come first) and
    /// The fixture's dump: filterMap and its with-36, countZ and its with-68, countZ' and its
    /// The fixture's dump: six functions with a 'with' nested in a with-clause.
    /// the parent clause's names for the variables g takes from it: a with-clause may name them
    /// the parent clause's variables that stay arguments of g's own, by the clause's names
    /// the type of one mentions such a variable
    /// type of the binder at old position o, standing under the o binders before it.
    /// with-94, downZ and its with-114.
    /// with-clause matches on one of those, or its match on the matched value determines one, or
    /// would be nothing left to take), so it will stay at the top level
    binders: &[PiBinder],
    binders: Permutation,
    c.pats.iter().for_each(|p| pattern(&p.value, out));
    c.tel.iter().for_each(|b| term(&b.ty, out));
    Clause {
    clauses.iter().any(|c| {
    clauses.iter().any(|c| {
    clauses.iter().for_each(|c| heads_of_clause(c, &mut called));
    clauses: &[Clause],
    const MENTIONS: &str =
    const WITH_HELPER: &str = include_str!("../fixtures/slips/dumps/WithHelper.dump");
    const WITH_NESTED: &str = include_str!("../fixtures/slips/dumps/WithNested.dump");
    e.defn = Defn::Function(clauses);
    e.ty = Rc::new(ty);
    false
    first.sort();
    first: &[(usize, usize)],
    fn a_term_moves_with_its_binders() {
    fn a_variable_stays_the_with_function_s_own_with_all_that_mention_it() {
    fn a_with_function_takes_its_clause_s_variables_first_or_says_why_not() {
    fn a_with_nested_in_a_with_clause_takes_the_outer_clause_s_variables_first() {
    fn allowed_by<'t>(&self, ty: impl Fn(usize) -> &'t Term) -> bool {
    fn in_pattern<'t>(p: &'t Pattern, g: &QName, under: usize, out: &mut Vec<(&'t Args, usize)>) {
    fn is_identity(&self) -> bool {
    fn moved(&self, t: &Term, o: usize, i: usize) -> Option<Term> {
    fn new(order: Vec<usize>) -> Permutation {
    fn pattern(
    fn pattern(p: &Pattern, g: &QName, order: &[usize]) -> Pattern {
    fn pattern(p: &Pattern, out: &mut HashSet<QName>) {
    fn term(t: &Term, out: &mut HashSet<QName>) {
    for (i, b) in c.tel.iter().enumerate() {
    for g in withs {
    for i in (0..n).rev() {
    for p in &c.pats {
    for p in c.pats.iter().take(n) {
    for q in &users.in_order(lib, g) {
    for q in users.in_order(lib, g) {
    if !entries.allowed_by(|o| &*c.tel[o].ty) {
    if !own.iter().any(|o| *o) {
    if binders_in.is_identity() {
    if called.contains(parent) {
    if clauses.iter().any(|c| c.pats.len() < n) {
    if let Some(b) = &c.body {
    if let Some(b) = &c.body {
    if let Some(Defn::Function(cs)) = lib.entries.get(q).map(|e| &e.defn) {
    if order.len() < n {
    if own.iter().all(|o| *o) {
    if plan.binders.is_identity() {
    if short_call {
    let (binders, _) = spine(&entry.ty);
    let (binders, result) = spine(&entry.ty);
    let (kept, own): (Vec<usize>, Vec<usize>) = (0..count).partition(|t| !own[*t]);
    let args = |xs: &Args| -> Args {
    let args_of = |args: &'t Args, out: &mut Vec<(&'t Args, usize)>| {
    let binders_in = Permutation::new(order);
    let clauses: Vec<Clause> = clauses
    let count = first.len();
    let count = first.len();
    let Defn::Function(clauses) = &entry.defn else {
    let Defn::Function(clauses) = &entry.defn else {
    let e = lib
    let entries = Permutation::new(order);
    let entry = &lib.entries[g];
    let go = |t: &Term| reordered(t, g, order);
    let len = c.tel.len();
    let may_pass_one = is_with_function(parent);
    let mentioned: Vec<HashSet<QName>> = withs.iter().map(|h| heads(lib, h)).collect();
    let mut binders = Vec::new();
    let mut called = HashSet::new();
    let mut every_clause = true;
    let mut first: Vec<(usize, usize)> = telescope
    let mut left: Vec<usize> = (0..withs.len()).collect();
    let mut named = |c: Clause| match telescope_first(&c, plan.telescope) {
    let mut names: Vec<String> = Vec::new();
    let mut next = 0;
    let mut order: Vec<usize> = Vec::new();
    let mut out = HashSet::new();
    let mut out: Vec<QName> = Vec::new();
    let mut out: Vec<T> = order.iter().map(|o| items[*o].clone()).collect();
    let mut own: Vec<bool> = first
    let mut parent_call_short = false;
    let mut parent_tel: Vec<Binder> = Vec::new();
    let mut reached: Vec<(QName, bool)> =
    let mut report = Report::default();
    let mut short_call = false;
    let mut short_in_order: Option<Vec<String>> = None;
    let mut t = ty;
    let mut telescope: Option<Vec<Option<usize>>> = None;
    let mut ty = plan.binders.moved(result, n, n).ok_or(MENTIONS)?;
    let n = binders.len();
    let n = order.len();
    let named = |ts: &[usize]| ts.iter().map(|t| names[*t].clone()).collect::<Vec<_>>();
    let order = &plan.binders.order;
    let order: Vec<usize> = (0..count)
    let own = stays_own(clauses, &binders, &parent_tel, &first);
    let renames = names_afresh(clauses, &names[..count.min(names.len())]);
    let rest: Vec<usize> = (0..len).filter(|at| !order.contains(at)).collect();
    let Some(entry) = lib.entries.get(g) else {
    let Some(telescope) = telescope else {
    let step = |q: QName, passed: bool| match (is_with_function(&q), passed, may_pass_one) {
    let ty = reordered(&ty, g, order);
    let under = depth + c.tel.len();
    let under_all = |t: &Term| entries.moved(t, len, len);
    let users = Users::of_library(lib);
    let withs = callers_first(lib, withs);
    let withs: Vec<QName> = lib
    loop {
    match t {
    match t {
    names: Vec<String>,
    new_pos: Vec<usize>,
    Ok(every_clause)
    Ok(Some(Plan {
    order.extend(rest);
    order: Vec<usize>,
    out
    out
    out
    out.extend(items[order.len()..].iter().cloned());
    own
    own: Vec<String>,
    parent_tel: &[Binder],
    pub declined: Vec<(QName, &'static str)>,
    pub fn lines(&self) -> Vec<String> {
    pub halfway: Vec<QName>,
    pub moved: Vec<QName>,
    pub partly: Vec<(QName, Vec<String>)>,
    pub renamed: Vec<QName>,
    q.text.rsplit('.').next().is_some_and(|last| {
    renames: bool,
    report
    Some(Clause {
    telescope: usize,
    use super::*;
    while !left.is_empty() {
    while let Term::Pi(dom, x, cod) = t {
    while next < reached.len() {
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    } else if !binders_in.allowed_by(|o| &*binders[o].0.value) {
    })
    })
    })
    })
    }))
    };
    };
    };
    };
    };
    };
    };
    };
#[cfg(test)]
#[derive(Default)]
) -> Vec<bool> {
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//!
//!
//!
//! A 'with' nested in a with-clause makes a function lifted over the OUTER with-function's clause:
//! carry the parent's names); one that is in the clause's order already gets only that.
//! in its clauses' patterns and telescopes, and in every call of it in the library, which is the
//! it is arranged against that clause, after the outer function (callers_first, calls_back).
//! mentions it, after the clause's other variables and before the scrutinees (stays_own).
//! names for its variables (a with-clause may name them afresh, and a lifted helper's clauses
//! one ('… | same refl'), the with-function has that variable, and every variable whose type
//! same function with its arguments in another order. Its clauses also get the parent clause's
//! src/passed.rs leaves a helper's leading arguments alone and adds its new ones after them, so
//! those leading arguments should be the parent clause's variables, in the clause's order. Agda lifts a
//! values (the scrutinees) need, then the scrutinees, then the rest. This pass gives a
//! Where a with-clause matches on one of the parent clause's variables, or its match determines
//! with-function ('f x̄ with e') over the clause's variables in another order: those the matched
//! with-function that calls its parent back the clause's order, the scrutinees last: in its type,
//! With-functions put into the shape of lifted where-helpers.
/// 'f' back)? Where 'parent' is itself a with-function the walk may also pass one function that
/// 't' with the arguments of every call of 'g' in the new order.
/// 'withs' with every with-function after the with-functions whose clauses mention it (a 'with'
/// ('halfway'), and those that call back but were left as Agda has them, each with the reason.
/// A Π binder: its argument decoration and domain, and its name.
/// Agda names a with-function 'with-N' in the module of its parent. The spelling is all there
/// An order of n binders: the old position that stands at each new one, and its inverse.
/// and its body).
/// back calls g with all of that clause's variables as bare arguments, or g's binders are in the
/// bind, in the patterns' order, then the rest. Agda orders a clause's telescope by its patterns
/// clause starts with the parent clause's telescope. None: the first n patterns are not distinct
/// clause's names). A plan whose order is the identity moves none of g's binders: apply only
/// clause's order and names gets them.
/// Do the with-function's clauses reach 'parent', the function whose clause calls it: directly, or
/// Does some clause bind one of its leading variables under another name than 'names' has for
/// Does some clause have something other than a variable among its first 'count' patterns?
/// Every application of 'g' inside 't', with the number of binders between the root and it.
/// Every definition that a clause applies or names (in its telescope's types, its dot patterns
/// first): all of that clause's variables, or, where a with-clause matches on one of them or
/// from left to right, and the scrutinee's pattern stood in the middle; a lifted helper's
/// have one in their type ('own' names the others, which come next and stay g's own).
/// in a form antt takes, so taking it back would turn a hole into a refusal.
/// is not one (with-2 never calls its caller with-1: it calls 'f', whose clause calls with-1).
/// is to go by: a user's own function of that spelling is treated alike. The function Agda
/// its match on the matched value determines one, those that neither are such a variable nor
/// leading patterns are not distinct variables, or its entries' types do not allow the
/// makes for 'rewrite' ('-rewriteN') has the same shape and is left alone: its clause matches
/// names. Err: a function
/// nested in a with-clause comes after the outer one); those that no other one mentions keep their
/// Ok(false): done, but a clause of g could not take the parent clause's telescope first (its
/// order already and its clauses bind the clause's variables by plain variables under the
/// order among themselves.
/// order).
/// position t). All false where all would stay: g is then treated as if none did, and stays a hole.
/// Puts g into the planned order everywhere, or leaves the library untouched and says why.
/// puts the clause's variables first in each clause's telescope, under the parent clause's
/// refl against an equation between a variable and a term, which the emitter cannot yet print
/// Returns 'c' with its telescope re-ordered: first the entries that its first 'n' patterns
/// Rewrites the library: every with-function that calls its parent back and can take the
/// some clause of g does not bind by a plain variable, and those whose type (in g's type or in
/// some of the clause's variables as their own ('partly'), those that will still stay holes
/// that g calls back calls it, another order is wanted or cannot be told, and g cannot take it;
/// that position (a with-clause may name the parent clause's variables afresh)?
/// The binders of a Π-spine, outermost first, and the result under all of them.
/// The definitions that the clauses of the function q mention (none for anything else).
/// The new order of g's binders and how many of them g takes from the parent clause (they come
/// the parent clause's telescope) mentions one that stays. 'first[t]' is (t, g's binder for
/// through with-functions ('f' calls with-1, with-1 calls with-2, with-2 calls 'f': with-1 calls
/// variables, or the entries' types do not allow the order.
/// What the pass did: the with-functions now in the new order, those only renamed, those that have
/// What to do with the with-function g. Ok(None): nothing (no clause of a function that g calls
/// Which of the parent clause's variables stay g's own arguments, by clause position: those that
/// with the reason.
fn apply(lib: &mut Library, users: &Users, g: &QName, plan: &Plan) -> Result<bool, &'static str> {
fn callers_first(lib: &Library, withs: Vec<QName>) -> Vec<QName> {
fn calls<'t>(t: &'t Term, g: &QName, depth: usize, out: &mut Vec<(&'t Args, usize)>) {
fn calls_back(lib: &Library, clauses: &[Clause], parent: &QName) -> bool {
fn clause_calls<'t>(c: &'t Clause, g: &QName, depth: usize, out: &mut Vec<(&'t Args, usize)>) {
fn heads(lib: &Library, q: &QName) -> HashSet<QName> {
fn heads_of_clause(c: &Clause, out: &mut HashSet<QName>) {
fn matches_a_leading(clauses: &[Clause], count: usize) -> bool {
fn names_afresh(clauses: &[Clause], names: &[String]) -> bool {
fn permuted<T: Clone>(items: &[T], order: &[usize]) -> Vec<T> {
fn plan(lib: &Library, users: &Users, g: &QName) -> Result<Option<Plan>, &'static str> {
fn reordered(t: &Term, g: &QName, order: &[usize]) -> Term {
fn reordered_clause(c: &Clause, g: &QName, order: &[usize]) -> Clause {
fn spine(ty: &Term) -> (Vec<PiBinder>, &Term) {
fn stays_own(
fn telescope_first(c: &Clause, n: usize) -> Option<Clause> {
impl Permutation {
impl Report {
mod tests {
pub fn is_with_function(q: &QName) -> bool {
pub fn reorder(lib: &mut Library) -> Report {
pub struct Report {
struct Permutation {
struct Plan {
type Args = Vec<Arg<Rc<Term>>>;
type PiBinder = (Arg<Rc<Term>>, String);
use crate::emit::Library;
use crate::syntax::{Arg, Binder, Clause, Defn, Pattern, QName, Term, db};
use crate::users::Users;
use std::collections::HashSet;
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
}
