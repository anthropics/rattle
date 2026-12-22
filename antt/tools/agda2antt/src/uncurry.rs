







































































                                            .any(|a| a.value.mentions(x)),
                                            .iter()
                                            [(*pars).min(args.len())..]
                                            info: a.info,
                                            value: Pattern::Var(0),
                                        .collect(),
                                        .map(|a| Arg {
                                        _ => u.mentions(x),
                                        Some(Defn::Data { pars, .. }) => args
                                        })
                                    .any(|q| matches!(q, Pattern::Con(k2, _) if *k2 == k))
                                    .iter()
                                    _ => true,
                                    _ => true,
                                    _ => u.mentions(x),
                                    k,
                                    ps.iter()
                                    Some(t) if c < n => p < c && mentioned(t, c - 1 - p),
                                    Some(t) if c < n => q < c && mentioned(t, c - 1 - q),
                                    Term::Def(d, args) => match lib.entries.get(d).map(|e| &e.defn)
                                    touched.push(p);
                                    {
                                    },
                                "agda2antt tried one new function for each constructor at the argument where the record pattern stands under a constructor's pattern, and gave them all up because of {} (which is therefore not in the antt file; it would have had {}'s clauses for one constructor): {w}",
                                && !ks
                                ));
                                *f = *f || (split[q].is_some() && q != c && hit);
                                .map(|times| taken.push((h.clone(), times)))
                                h.text, g.text
                                if hit && !touched.contains(&p) {
                                ks.push(Pattern::Con(
                                let hit = match t {
                                let hit = match t {
                                let u = head_unfolded(lib, t);
                                match &*u {
                                }
                                }
                                };
                                };
                            "{} uses it otherwise than applied to the clause's variables",
                            ));
                            .collect();
                            .collect();
                            .copied()
                            .filter(|i| compatible(&at(&rows[*i], c), k))
                            .filter(|p| matches!(p, Pattern::Con(..)))
                            .iter()
                            .iter()
                            .map(|i| rows[*i].pat)
                            // (a form is frozen if that argument's indices mention its binder)
                            // (an earlier argument's type stands under the binders before it; a
                            // (of a data type only the INDICES count: a match cannot solve what
                            // later one's is given as it was before the record was taken apart,
                            // so its mentions cannot be read here: every earlier binder counts)
                            // stands among its type's parameters)
                            _ => k.clone(),
                            break;
                            ctx_types.get(c)
                            dispatch_on(&mut w, &h, &recs, &mut fresh).map(|more| todo.extend(more))
                            for (q, f) in frozen.iter_mut().enumerate() {
                            for p in 0..n {
                            frozen[c] = true;
                            if let Pattern::Con(k, ps) = at(&rows[*i], c)
                            info: a.info,
                            info: infos[j],
                            later_types.get(c - n - 1)
                            let mentioned = |t: &Rc<Term>, x: usize| {
                            Match::Yes => {}
                            None => return Err(Unsolvable::Branches),
                            Ok(())
                            other => return other,
                            p @ Pattern::Con(..) => p,
                            parts.sort_by(|a, b| a.text.cmp(&b.text));
                            q.text
                            r.ctx.iter().chain(r.later.iter()).any(|p| is_con(p)) || is_con(r.pat)
                            report.dispatched.push((g, parts));
                            report.split.extend(taken);
                            Some(all) => ks = all,
                            take_apart_all(&mut w, &h, &recs, 0, true)
                            value: Pattern::Var(0),
                            value: Pattern::Var(total - 1 - (i + j)),
                            why = Some(format!(
                            {
                            }
                            }
                            }
                            };
                        ""
                        "; if it is a definition of an anonymous 'module _' section that files outside this run call, convert those files in this run: they will not type-check against the new argument list"
                        "one record".to_string()
                        "{}'s own type mentions it, where no where-helper of its clauses is in scope",
                        "{}'s type uses it otherwise than applied to the clause's variables",
                        "{}; its clauses could not be moved to functions of their own either: {}. {ADVICE}",
                        && (is_con(&at(first, *c)) || matches!(at(first, *c), Pattern::Lit(_)))
                        ));
                        ..hidden_info()
                        .all(|a| matches!(a.value, Pattern::Var(_) | Pattern::Dot(_)))
                        .chain(c.pats[i + 1..].iter())
                        .chain(ps[..j].iter())
                        .collect(),
                        .collect(),
                        .collect(),
                        .iter()
                        .iter()
                        .iter()
                        .map(|a| &a.value)
                        .map(|a| &a.value)
                        .map(|j| Arg {
                        // (has the function, as taken apart, a constructor's pattern anywhere?
                        // (splitting an argument of an indexed or computed type may solve the
                        // (the form of that argument in this case: the first clause's own
                        // If not, antt gets one clause of variables with an elim expression)
                        // indices mention, and those binders themselves)
                        // over variables)
                        // pattern where it has the constructor, with its own sub-patterns; else k
                        // variables of the forms, made so far or later, at the binders that its
                        ask(&forms, &frozen, &touched, first, &[first.pat], !by_clauses)?;
                        ask(&forms, &frozen, &touched, first, &cons, false)?;
                        builtin: e.name.is(BUILTIN_SIGMA),
                        dropped_parameter(x, y) || declared(cx, &x.value, &y.value, used, plain)
                        fields.push(Arg {
                        fields: fields.clone(),
                        for i in &play {
                        format!("w{}", j + 1)
                        format!("x{}", j + 1)
                        format!("{n} records")
                        if !t.is_some_and(|t| plain_data(lib, &head_unfolded(lib, t))) {
                        if c < n && touched.contains(&c) {
                        if let Err(w) = step {
                        info: a.info,
                        info: a.info,
                        info: hidden_info(),
                        let (mut frozen, mut touched) = (frozen.clone(), touched.clone());
                        let by_clauses = rows.iter().any(|r| {
                        let cons: Vec<&Pattern> = play
                        let form = match at(&rows[g], c) {
                        let mut row: Vec<Pattern> = r[..col].to_vec();
                        let mut split = split.clone();
                        let play: Vec<usize> = play
                        let Some(&g) = play.first() else { continue };
                        let step = if wants_split(w.lib, &h, &recs) {
                        let t = if c < n {
                        match constructors_at(c) {
                        match one(&p.value, &a.value, sigma) {
                        None => return Err(Unsolvable::Type),
                        None => {
                        None if !ty.mentions(n - 1 - c) => None,
                        npars: n - fields.len(),
                        parts.push(h);
                        q.text
                        q.text
                        record: e.name.clone(),
                        refuse(format!(
                        refuse(format!("another clause of {} uses it", f.text));
                        row.extend(ps.iter().map(|a| a.value.clone()));
                        row.extend(r[col + 1..].iter().cloned());
                        Some(row)
                        Some(t) => Some(t),
                        Some(why) => refused(&mut w, &mut report, g, why),
                        split[c] = Some(form);
                        todo.push((play, split, frozen, touched));
                        value: pattern(&a.value, g, i, fields, npars),
                        value: Rc::new(crate::syntax::db::subst(&a.value, j, &sigma)),
                        value: Rc::new(Term::Unknown),
                        visibility: Visibility::Visible,
                        without_advice(&w)
                        without_advice(np),
                        x.clone()
                        x.clone()
                        }
                        }
                        }
                        }
                        }
                        }
                        }
                        } else if wants_split_under(w.lib, &h, &recs) {
                        } else {
                        } else {
                        })
                        });
                        });
                        };
                        };
                        };
                     constructor, or two clauses for one case)",
                    !record_constructor(lib, k) || ps.iter().any(|a| matches_inside(lib, &a.value))
                    "a component is matched by a constructor or by an absurd pattern, and agda2antt cannot tell that antt will accept that match. It reads the component's type with the patterns put into it that the earlier arguments have in the case where antt meets that match, which gives {} with its indices. It can tell where every index of {} is then a variable bound before the record that occurs once and not in {}'s parameters; or where the indices are then written with constructors, each constructor that a clause matches fits them, and every other constructor (every constructor, beside an absurd pattern) meets a different constructor in them before anything that agda2antt does not follow, such as a variable or a function call (README, 'Translation rules (as built)', has the exact conditions). Fill the hole by hand or with an override file (README, 'The port tree')",
                    "a pattern of the constructor {} does not have one pattern for each of its arguments",
                    "once its records are taken apart, an argument is matched by a constructor or by an absurd pattern, and agda2antt cannot tell that antt will accept that match. It reads the argument's type with the patterns put into it that the earlier arguments have in the case where antt meets that match, which gives {} with its indices. It can tell where every index of {} is then a variable that occurs once (not in the type's parameters, nor as an index of another matched argument); or where the indices are then written with constructors, each constructor that a clause matches fits them, and every other constructor (every constructor, beside an absurd pattern) meets a different constructor in them before anything that agda2antt does not follow, such as a variable or a function call (README, 'Translation rules (as built)', has the exact conditions). {ADVICE}",
                    "once its records are taken apart, following its clauses case by case, as Agda's coverage checker splits them, makes more than 64 cases (or agda2antt could not list the constructors of an argument at which one clause has a constructor and another a variable), and agda2antt, which judges each match once in each case, stops there. {ADVICE}"
                    "once its records are taken apart, it has an argument at which one clause has a constructor's pattern and another clause, which the same arguments can reach, has a variable; or a clause matches an argument by a literal. antt takes clauses only as an exact case split: wherever it splits an argument, every clause that can still apply has a constructor there. agda2antt writes a clause with a variable out for each constructor only at an argument whose type is a data type without indices and where no clause has a dot or a literal. {ADVICE}"
                    "one of the arguments that its clauses match by a constructor, a literal or an absurd pattern '()' has a type that is not a data type once a clause's patterns at the earlier arguments are put into it and names that compute are unfolded (it may be a function stuck on a variable, or a built-in type), so agda2antt cannot see its indices; or one of those earlier patterns has a record's pattern inside a constructor's, which agda2antt cannot put into the type. {ADVICE}"
                    "one record taken apart".to_string()
                    "{module}: {} does not reach antt as an exact case tree (a variable beside a \
                    "{} matches a constructor inside a record pattern: its argument list now differs from Agda's: it takes that record's fields as separate arguments ({} taken apart), and its calls pass the projections{}",
                    "{} uses it, which is neither the function it is a where-helper of (taken to be {}) nor a helper of the same clause",
                    && !self.dispatched.iter().any(|(_, hs)| hs.contains(g))
                    && (!is_con(&at(first, c)) || (!exact(c) && !written_out(c, &play)))
                    && ps
                    && why.contains("cannot tell that antt will accept that match")),
                    (0..n)
                    (x < FORCED && !params.iter().any(|a| a.value.mentions(x))).then_some(x)
                    ));
                    ));
                    ),
                    *slot = Some(t.clone());
                    .all(|(a, b)| compatible(&a.value, &b.value))
                    .all(|(x, y)| dropped_parameter(x, y) || actual(lib, &x.value, &y.value, plain))
                    .any(|(q, why)| *q == g && why.contains("an exact case split")),
                    .any(|a| pair_holds_more_than_variables(&a.value, recs, in_pair || pair))
                    .any(|p| is_con(p) || matches!(p, Pattern::Lit(_)));
                    .as_deref()
                    .collect(),
                    .collect(),
                    .collect();
                    .collect();
                    .dispatched
                    .flat_map(|(g, hs)| std::iter::once(g).chain(hs.iter())),
                    .get(k)
                    .is_some_and(|p| actual(cx.lib, &p.value, t, plain))
                    .iter()
                    .iter()
                    .iter()
                    .iter()
                    .iter()
                    .kept
                    .map(|_| Arg {
                    .map(|a| Arg {
                    .map(|c: &Clause| c.pats.iter().map(|a| a.value.clone()).collect())
                    .map(|c| clause_projected(c, g, i, &fields_q, npars))
                    .unwrap_or(cs)
                    .zip(a2.iter())
                    .zip(qs.iter())
                    // (a record's own pattern refines nothing that antt sees: antt has no such
                    // a new function may itself have the pattern under a constructor's pattern (a
                    // pattern, the argument stays a variable and the type keeps its projections)
                    // sum in a sum): it is taken in its turn; all or nothing over the whole group
                    // the emitter gives up: every clause reaches antt as it is
                    _ => None,
                    a1.iter().zip(a2.iter()).all(|(x, y)| {
                    Arg {
                    break;
                    con.clone(),
                    ctx: c.pats[..i]
                    ctx: c.pats[..p].iter().map(|a| &a.value).collect(),
                    ctx_types.get(c)
                    d.text, d.text
                    d.text, d.text, d.text
                    eligible_param(x)
                    exact_for_antt(&lib, &rows),
                    for (p, a) in ps.iter().zip(ts[ts.len() - ps.len()..].iter()) {
                    for k in ks.iter().rev() {
                    format!(
                    format!("w{}", j + 1)
                    format!("x{}", j + 1)
                    format!("{n} records taken apart")
                    g,
                    g.text,
                    here.push(k);
                    i += 1;
                    if !dry && matches!(first.pat, Pattern::Absurd(_)) {
                    if !dry {
                    if *n == 1 {
                    if crate::withs::is_with_function(g) {
                    if exact(c) {
                    if i >= *pars {
                    if q == f && cj != ci {
                    if untouched(x) { eligible(x) } else { None }
                    if x == "_" {
                    info: a.info,
                    info: a.info,
                    info: a.info,
                    info: ArgInfo {
                    info: dom.info,
                    info: dom.info,
                    info: fq.info,
                    info: hidden_info(),
                    info: hidden_info(),
                    k.clone(),
                    k.text
                    later: c.pats[p + 1..].iter().map(|a| &a.value).collect(),
                    later: ps[j + 1..]
                    later_types.get(c - n - 1)
                    let mut ks: Vec<Pattern> = Vec::new();
                    let mut parts = Vec::new();
                    let mut taken = Vec::new();
                    let mut todo = first;
                    let mut why = None;
                    match why {
                    Match::Yes
                    Match::Yes
                    name: if x == "_" {
                    None
                    None
                    None => None,
                    panic!("{module}: {} is reported and is no function", q.text);
                    pat: &here.value,
                    pat: &ps[j].value,
                    Pattern::Con(c, ps) if c == k => {
                    q.text
                    q.text, f.text
                    raw = true;
                    Rec {
                    refuse(format!(
                    refuse(format!(
                    return Err(Unsolvable::Branches);
                    return Err(Unsolvable::Mixed);
                    self.lib.entries.insert(k.clone(), e);
                    self.lib.entries.remove(&k);
                    Some(p) => match open_form(lib, p, &mut next, forced || frozen[c], frozen[c]) {
                    Some(Pattern::Con(k, _)) if record_constructor(lib, k) => None,
                    split[*c].is_none()
                    t = b;
                    true
                    ty: dom.value.clone(),
                    users_refusal.get_or_insert(why.clone());
                    value: Pattern::Var(total - 1 - j),
                    value: Rc::new(crate::syntax::db::subst(&a.value, j, &sigma)),
                    value: Rc::new(open_form(lib, &a.value, next, dots_forced, vars_forced)?),
                    value: Rc::new(taken_apart(&a.value, p - i - 1, n, k, pars, &infos)),
                    value: Rc::new(Term::Def(fq.value.clone(), pargs)),
                    value: Rc::new(Term::Unknown),
                    value: Rc::new(Term::Unknown),
                    value: Rc::new(Term::Var(width - 1 - j, Vec::new())),
                    value: xs[i].value.clone(),
                    while let Some(h) = todo.pop() {
                    x.clone()
                    x.clone()
                    || matches!(&ps[j].value, Pattern::Lit(_) | Pattern::Absurd(_))
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    } else if !is_prefix_call(args, n, d) {
                    } else {
                    } else {
                    } else {
                    } else {
                    } else {
                    })
                    })
                    })
                    },
                    },
                    },
                    },
                    },
                    },
                    },
                   first: &Row<'_>,
                   fixed: bool|
                   frozen: &[bool],
                   pats: &[&Pattern],
                   touched: &[usize],
                !recs.contains_key(c)
                !self.copied.iter().any(|(_, h)| h == g)
                "its type at the matched argument is not the data type {} applied to its parameters, nor a one-clause name for that",
                "its type at the matched argument is not the record {} applied to its parameters, nor a one-clause name for that",
                "LeftAlone",
                "once its records are taken apart, one of its arguments is still matched inside a record's or pair's pattern, or by a constructor whose own arguments are matched in turn: agda2antt has not looked at the indices of the types matched there. {ADVICE}"
                "PairArg",
                "PairClause",
                "PairGuard",
                "PairUnder",
                "RecordRefl",
                "RecordReflWhere",
                "restored after the second level refused"
                "the dump has no type for the constructor {}",
                "the type of the constructor {} does not end in {}, as a path constructor's does not, and agda2antt does this only for ordinary constructors",
                "WithK",
                "{g} matches a constructor inside a record pattern that stands under another constructor's pattern at one of its arguments. Other files may call it, as far as agda2antt can tell, so it keeps its argument list and now has one clause for each constructor of that argument's data type. Each clause calls a new function ({}; the antt file adds a subscript to such a name if the module already has one spelled so) that has {g}'s clauses for that constructor and takes the constructor's arguments, a record among them as its fields, separately; a new function of the same shape is split the same way. {g} now splits on that argument first, so antt may refuse a lemma that Agda proves by 'refl' about {g} at a variable argument until the lemma splits on that variable (README, 'Translation rules (as built)'). Nothing else to do unless a new function is listed as a hole: then fill that hole by hand or with an override file (README, 'The port tree')",
                "{g} matches a constructor inside a record pattern. Other files may call it, so it keeps its argument list: its clauses are moved to a new function, {h} (the antt file adds a subscript to that name if the module already has one spelled so), which takes the fields of the record ({}) as separate arguments, and {g} now has one clause that calls {h} with the projections. Nothing to do unless {h} is itself listed as a hole: then fill that hole by hand or with an override file (README, 'The port tree')",
                "{last}: {:?}",
                "{last}: {:?}",
                "{last}: {:?}",
                "{} matches a constructor inside a record pattern and is left as Agda has it (its clause stays a hole): {why}",
                "{} matches a constructor inside a record pattern and is left as Agda has it, so its clause is a hole unless agda2antt prints that pattern some other way (the module's line below counts its holes). Other files may call it, so its argument list must stay, and its clauses could not be moved to functions of their own: {}. {ADVICE}",
                && !crate::withs::is_with_function(g)
                && !first
                && !ks.contains(k)
                && !seen.contains(&(p - 1 - x)))
                && !seen.contains(&(x - j)))
                && !t.is_some_and(|t| plain_data(lib, &head_unfolded(lib, t)))
                && !taken.contains(&key)
                && (i + j).checked_sub(1 + x).is_some_and(|at| at >= leading)
                && matches!(private_helper(lib, &users, g), Private::NotAHelper)
                && p - 1 - x >= leading
                && params.iter().all(|a| only_as_itself(&a.value, x))
                && params.iter().all(|p| only_as_itself(&p.value, x))
                && ps
                && ps.len() == qs.len()
                && why.contains("every clause names a constructor there")),
                && why.contains("gave them all up because of LeftAlone.nest-inl")
                && why.contains("it calls itself, directly or through a function it mentions")),
                &d,
                &dargs,
                &eligible,
                &eligible_param,
                (
                )
                )
                )),
                ));
                ));
                ));
                ));
                ));
                ));
                ));
                ),
                );
                );
                .1
                .all(|(_, why)| why.contains("cannot tell that antt will accept that match"))
                .and_then(|k| ctx.len().checked_sub(1 + k))
                .and_then(|p| ctx[p].as_ref());
                .any(|(_, why)| why.contains("a call of it leaves the matched argument out"))
                .any(|(_, why)| why.contains("a dot pattern inside that record pattern"))
                .any(|(c, p)| forcing(p, later_types.get(c)))
                .any(|p| matches!(p, Pattern::Con(c, _) if c == k))
                .any(|q| q.text.starts_with("LeftAlone.nest-")),
                .checked_sub(depth)
                .collect(),
                .collect(),
                .collect(),
                .collect();
                .collect();
                .collect();
                .collect();
                .contains("cannot tell that antt will accept that match")
                .copied
                .declined
                .declined
                .declined
                .enumerate()
                .enumerate()
                .enumerate()
                .filter(|c| {
                .filter_map(|r| match &r[col] {
                .find(|(q, _)| *q == g)
                .find(|(q, _)| q == h)
                .indices
                .insert(k.clone(), self.lib.entries.get(&k).cloned());
                .into(),
                .into(),
                .iter()
                .iter()
                .iter()
                .iter()
                .iter()
                .iter()
                .iter()
                .iter()
                .iter()
                .iter()
                .iter()
                .iter()
                .iter()
                .map(|(j, (dom, _))| Arg {
                .map(|(j, (dom, x))| Binder {
                .map(|_| Arg {
                .map(|_| Arg {
                .map(|c| clause_projected(c, g, i, fields, npars))
                .map(|ix| occurrences(&ix.value, *x))
                .map(|ix| occurrences(&ix.value, x))
                .map_or(1, |(_, n)| *n);
                .split
                .sum::<usize>()
                .sum::<usize>()
                .then(|| p - 1 - x)
                .then(|| x - j)
                .unwrap_or_else(|| panic!("{last} has no copy: {:?}", report.copied));
                // (a constructor TERM carries its type's parameters first, a pattern the fields)
                // another argument: the clauses in play are parted by its constructors (a clause
                // plain data type: no indices, so nothing to ask of it)
                // the first clause has no constructor left at any argument: it takes the whole case
                // the place: the match this guard is about, among the clauses in play here (one
                // with a variable there, written out by the emitter, goes with each)
                // with an absurd pattern can be in play only where the emitter writes it out, at a
                == 1;
                == 1;
                _ => false,
                _ => false,
                _ => false,
                _ => Match::Stuck,
                _ => None,
                _ => Vec::new(),
                _ => Vec::new(),
                a1.iter()
                Arg {
                Arg {
                args.push(Arg {
                assert!(
                assert_eq!(args.len(), 5);
                assert_eq!(old, new, "{}", q.text);
                binder_count(&lib, &q),
                body: c.body.clone(),
                body: c.body.clone(),
                break;
                c.clone(),
                c.pats.get(p).map(|here| Row {
                calls += 1;
                cases += 1;
                clash = true;
                col
                col
                continue;
                continue;
                continue;
                continue;
                continue;
                cs.iter()
                cs[0].body
                cx.fields.get(f).map(|a| &a.value),
                cx.params
                data.text
                eligible(x)
                eligible_param(x)
                Err(Unsolvable::Indices(d))
                Err(why) => refused(&mut w, &mut report, g, why),
                f(xs);
                f(xs, d);
                first: &Row<'_>|
                first_refusal.get_or_insert(why);
                format!(
                frozen: &[bool],
                g = g.text,
                g = g.text,
                g.text
                g.text,
                generic_plain
                h = h.text,
                if !fixed && x < RIGID && untouched(x) {
                if c1 == c2 && a1.len() == a2.len() && injective(lib, c1) =>
                if cases > 64 {
                if col.is_none() && !wanted.is_empty() {
                if fixed {
                if let Some(c) = col
                if n == 1 {
                if q == f {
                if users.contains(&f) {
                if x == "_" {
                include_str!("../fixtures/slips/dumps/PairArg.dump"),
                include_str!("../fixtures/slips/dumps/PairClause.dump"),
                include_str!("../fixtures/slips/dumps/PairGuard.dump"),
                include_str!("../fixtures/slips/dumps/PairUnder.dump"),
                include_str!("../fixtures/slips/dumps/RecordRefl.dump"),
                include_str!("../fixtures/slips/dumps/RecordReflWhere.dump"),
                include_str!("../fixtures/uncurry-left-alone/dumps/LeftAlone.dump"),
                include_str!("../fixtures/uncurry-with-k/WithK.dump"),
                info: a.info,
                info: a.info,
                info: a.info,
                info: a.info,
                info: a.info,
                info: a.info,
                info: a.info,
                info: a.info,
                info: binders[i].0.info,
                info: dom.info,
                info: dom.info,
                info: infos[j],
                k.text
                k.text, data.text
                keys.push(k);
                ks.push(k.clone());
                let (a, x) = &kbinders[pars + j];
                let col = wanted.first().copied();
                let col = wanted.iter().copied().find(|c| exact(*c));
                let k = cx.pars - 1 - (*v - cx.m);
                let mut fields = Vec::new();
                let mut i = 0;
                let mut pargs: Args = (0..npars)
                let mut t: &Term = &lib.entries.get(k)?.ty;
                let pair = recs[c].builtin;
                let rows: Vec<Vec<Pattern>> = written
                let Some(Defn::Function(cs)) = lib.entries.get(q).map(|e| &e.defn) else {
                let t = if c < n {
                let written = em.exact_clauses(cs);
                lib,
                Match::No => continue 'clauses,
                Match::Stuck => return None,
                Match::Yes => {}
                matches!(&ps[j].value, Pattern::Con(d, _) if !recs.contains_key(d))
                matches!(cs[0].body.as_deref(), Some(Term::Def(f, _)) if f == h),
                n += 1;
                n,
                name: b.name.clone(),
                name: if x == "_" {
                names.join(", "),
                None => Match::Stuck,
                None => report.kept.push((g, w)),
                None => Term::Var(*x, args(xs)),
                None => {
                None => {
                Ok(())
                Ok(first) => {
                other,
                out.insert(
                out.push(Arg {
                owners.push((f, ci, cl.tel.len()));
                panic!("{last} is not a function")
                pargs.push(Arg {
                pars,
                pats,
                pats,
                pats,
                pats.extend(ps.iter().cloned());
                pats.push(Arg {
                Pattern::Con(..) | Pattern::Lit(_) | Pattern::Absurd(_)
                Pattern::Con(..) | Pattern::Lit(_) | Pattern::Absurd(_) => true,
                Pattern::Con(_, ps) => Some(Row {
                Pattern::Con(d, _) if recs.get(d).is_some_and(|r| r.builtin) => false,
                Pattern::Con(k, ps) => {
                Pattern::Lit(_) => true,
                Pattern::Var(_) | Pattern::Dot(_) | Pattern::Proj(_) => false,
                ps.iter()
                ps.iter()
                ps.iter().any(|a| matched(&a.value, recs))
                public.push((g.clone(), None));
                q @ Pattern::Con(d, _) if recs.contains_key(d) => needs_split(q, recs),
                Rc::new(Term::Pi(a, x, cod))
                rec.record.text
                refine.push(match p {
                refuse(format!(
                refused(&mut w, &mut report, g, why);
                report
                report
                report.copied.push((g, h));
                report.declined.push((g, why));
                report.kept
                report.kept
                report.kept.iter().any(|(q, why)| *q == g
                report.split.push((h.clone(), times));
                return Err("a component matched by a constructor, a literal or an absurd pattern '()' has a type that is not a data type once a clause's patterns at the earlier arguments are put into it and names that compute are unfolded (it may be a function stuck on a variable, or a built-in type); or one of those earlier patterns has a record's pattern inside a constructor's, which agda2antt cannot put into the type. Fill the hole by hand or with an override file (README, 'The port tree')".into());
                return Err("following its clauses case by case, as Agda's coverage checker splits them, makes more than 64 cases (or agda2antt could not list the constructors of an argument at which one clause has a constructor and another a variable), and agda2antt, which judges the match inside the record's pattern once in each case, stops there. Fill the hole by hand or with an override file (README, 'The port tree')".into());
                return Err("taken apart, it has an argument at which one clause has a constructor's pattern and another clause, which the same arguments can reach, has a variable; or a clause matches an argument by a literal. antt takes clauses only as an exact case split: wherever it splits an argument, every clause that can still apply has a constructor there. agda2antt writes a clause with a variable out for each constructor only at an argument whose type is a data type without indices and where no clause has a dot or a literal. Fill the hole by hand or with an override file (README, 'The port tree')".into());
                return Err(format!(
                return Err(format!(
                return Err(Unsolvable::Type);
                return Err(Unsolvable::Type);
                return false;
                return false;
                return None;
                return None;
                return Some(format!(
                return Some(format!(
                return Some(format!(
                return Some(format!(
                seen += 1;
                short = true;
                Some(c) => crate::syntax::db::apply(c, &args(xs)),
                Some(c) => {
                Some(c) if c == n => {
                Some(Defn::Data { pars, .. }) => dargs[..(*pars).min(dargs.len())].to_vec(),
                Some(Defn::Data { pars, .. }) => dargs[..(*pars).min(dargs.len())].to_vec(),
                Some(e) => {
                Some(k) if !here.contains(&k) => {
                Some(np) => report.declined.push((
                Some(Pattern::Con(k.clone(), fields))
                Some(Pattern::Var(_) | Pattern::Dot(_))
                Some(slot) => {
                t = b;
                t = b;
                t.is_some_and(|t| plain_data(lib, &head_unfolded(lib, t)))
                taken,
                taken.push(k);
                taken.push(k);
                taken.push(key);
                tel: c.tel.clone(),
                tel: c.tel.clone(),
                Term::Con(c2, a2) if c1 == c2 && a1.len() == a2.len() && injective(cx.lib, c1) => {
                Term::Con(k2, _) if k2 != k => Match::No,
                Term::Con(k2, ts) if k2 == k && ts.len() >= ps.len() => {
                true
                ty: dom.value.clone(),
                ty: Rc::new(calls_projected(&b.ty, g, i, fields, npars)),
                used.push(f);
                value: pattern(&a.value, g, i, fields, npars),
                value: Pattern::Con(
                value: Pattern::Var(width - 1 - j),
                value: Rc::new(go(&a.value)),
                value: Rc::new(go(&a.value)),
                value: Rc::new(go(&a.value)),
                value: Rc::new(go(&a.value)),
                value: Rc::new(go(&a.value)),
                value: Rc::new(go(&a.value)),
                value: Rc::new(taken_apart(&a.value, p - i - 1, n, &con, rec.npars, &infos)),
                value: Rc::new(Term::Var(at + n - 1 - j, Vec::new())),
                value: Rc::new(var(j)),
                visit_calls_clause(c, g, f);
                visit_calls_clause_depth(c, g, 0, &mut |args, d| {
                visit_calls_clause_depth(c, g, d, f);
                w.lib.order.insert(at + off, h.clone());
                w.roll_back();
                while let Term::Pi(a, _, b) = t {
                without_advice(why)
                written_out += usize::from(written.is_some());
                x.clone(),
                {
                |(q, why)| *q == half && why.contains("every clause names a constructor there")
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                } else if d < n || !is_prefix_call(args, n, d) {
                } else if x < RIGID {
                } else {
                } else {
                } else {
                } else {
                } else {
                } else {
                })
                })
                })
                })
                })
                })
                })
                }),
                });
                });
                });
                });
                });
                });
                },
                },
                },
                },
                },
                };
                };
            !lib.order
            "._.at-another",
            "._.in-type",
            "._.shared",
            "._.two-clauses",
            ".Out.go",
            "a built-in pair inside that record pattern has something else than variables inside"
            "a new function of 'nest' is still in the library"
            "it looks like a where-helper that Agda lifted out of a clause, but {why}, so it may not be private to that clause. Fill the hole by hand or with an override file (README, 'The port tree')"
            "its type has fewer binders than its clauses have patterns. {ADVICE}"
            "l r a, then X Y and the pair"
            "LeftAlone.again",
            "LeftAlone.doubled",
            "LeftAlone.frozen",
            "LeftAlone.gapA",
            "LeftAlone.gapC",
            "LeftAlone.late",
            "LeftAlone.lateA",
            "LeftAlone.laterA",
            "LeftAlone.laterC",
            "LeftAlone.lonely",
            "LeftAlone.named",
            "LeftAlone.partly",
            "LeftAlone.solved",
            "LeftAlone.spec",
            "LeftAlone.twiceQ",
            "no argument of its own has a record's pattern directly under a constructor's pattern"
            "no clause matches the constructor {} of {} at the argument where the record pattern stands under a constructor's pattern",
            "the clause's own variables first"
            "the record constructor's type does not have one binder per parameter and field".into(),
            "{:?}",
            "{:?}",
            "{:?}",
            "{:?}",
            "{why}"
            "{why}"
            "{why}"
            "{} has indices, and agda2antt does this only for a data type without indices",
            && !undo.entries.contains_key(&k)
            && *v < cx.m
            && eligible(x).is_some()
            && if c == n {
            && indices
            && let Some(ce) = lib.entries.get(con)
            && pats
            && undo.order.is_none()
            && vs.is_empty()
            && xs.is_empty()
            &a.value,
            &binders[..p],
            &binders[p + 1..],
            &ctx_types,
            &eligible,
            &eligible,
            &eligible_param,
            &eligible_param,
            &later_types,
            &mut taken,
            &mut taken,
            &rows,
            &rows,
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (0..3).all(|t| matches!(cs[0].pats[t].value, Pattern::Var(_))),
            (0..rows.len()).collect(),
            (_, Term::Var(x, xs)) if xs.is_empty() => plain(*x, false),
            (binder_count(&lib, &twice), binder_count(&lib, &redex)),
            (Term::Con(c1, a1), Term::Con(c2, a2))
            (Term::Var(y, ys), t) if ys.is_empty() && !t.mentions(*y) => plain(*y, true),
            (x < p
            (x < p && !params.iter().any(|a| a.value.mentions(x)) && !seen.contains(&(p - 1 - x)))
            (x >= j
            (x >= j && !params.iter().any(|p| p.value.mentions(x)) && !seen.contains(&(x - j)))
            )
            ) && !used.contains(&f);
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
            *next += 1;
            *next += 1;
            *next += 1;
            *next += 1;
            .all(|c| matches!(&c.pats[i].value, Pattern::Con(k, ps) if *k == con && ps.len() == recs[&con].fields.len()))
            .any(|(c, p)| forcing(p, ctx_types.get(c)))
            .any(|c| has_dot_inside(&c.pats[i].value, recs))
            .any(|c| matches!(&c.pats[i].value, Pattern::Con(k2, _) if k2 == *k))
            .any(|i| matches!(at(&rows[*i], c), Pattern::Dot(_) | Pattern::Lit(_)))
            .as_ref()
            .body
            .chain(binders[i + 1..].iter())
            .chain(fields[..j].iter())
            .cloned()
            .cloned()
            .collect()
            .collect()
            .collect()
            .collect()
            .collect(),
            .collect(),
            .collect(),
            .collect(),
            .collect();
            .collect();
            .collect();
            .collect();
            .collect();
            .collect();
            .collect();
            .collect();
            .collect();
            .collect();
            .declined
            .enumerate()
            .enumerate()
            .enumerate()
            .expect("the fixture's with-function")
            .filter(|(g, _)| g.text.ends_with("._.go"))
            .filter(|(g, _)| {
            .filter_map(|c| c.pats.get(p).map(|a| &a.value))
            .filter_map(|c| match &c.pats[i].value {
            .filter_map(|c| {
            .find(|(q, _)| *q == both)
            .find(|q| q.text.ends_with(last))
            .fold(Rc::new(new_result), |cod, (a, x)| {
            .iter()
            .iter()
            .iter()
            .iter()
            .iter()
            .iter()
            .iter()
            .iter()
            .iter()
            .iter()
            .iter()
            .iter()
            .iter()
            .iter()
            .iter()
            .iter()
            .iter()
            .iter()
            .iter()
            .iter()
            .iter()
            .map(|(_, n)| *n)
            .map(|(a, _)| a.value.clone())
            .map(|(a, _)| a.value.clone())
            .map(|(g, n)| {
            .map(|(j, (dom, _))| Arg {
            .map(|(j, (dom, x))| Binder {
            .map(|a| Arg {
            .map(|a| Arg {
            .map(|a| Arg {
            .map(|a| Arg {
            .map(|b| Binder {
            .map(|b| Rc::new(calls_projected(b, g, i, fields, npars))),
            .map(|j| {
            .map(|k| {
            .map(|q| ((*q).clone(), binder_count(&lib, q)))
            .pats
            .rev()
            .split
            .split
            .tel
            .then(|| p - 1 - x)
            .then(|| x - j)
            .then_some((i, con))
            .unwrap_or_else(|| panic!("both-ways is not declined: {:?}", report.declined));
            // ('fixed': no clause of the function has a constructor's pattern, so antt compiles no
            // (a constructor's pattern has patterns for its fields, none for the type's parameters)
            // (a declared index that mentions a field, 'id k', may leave antt 'a = a': see the doc
            // (a field at a second index would leave antt an equation between what it took the
            // (a literal wants a split too, which neither the emitter nor this walk can make)
            // (a record's pattern under a data constructor's pattern: an ordinary function only)
            // (a variable of an earlier pattern is the function's own, bound where antt split that
            // (never 0: copy_of found a record pattern to take apart, so the loop ran or refused)
            // (not a lifted where-helper at all: another file may call it)
            // (seven more that antt refuses once they are taken apart, each for a reason of its
            // (the cases in which the place is met, or a clause takes what is left: 64 at most)
            // (two clauses that a LATER argument tells apart do not cover for each other)
            // a parameter of D: compare its actual value
            // antt: one row is left, with nothing in it still to match
            // argument: it may be instantiated once, as a variable of the type may, unless the
            // clauses: 'elim x [ ]' is then an elim EXPRESSION, in which the function's own
            // comment; not where the variable occurs nowhere else: no field's value holds it)
            // first time and this term: 'Diag k k' against 'Diag a a' is 'a = a', which antt
            // g's type is as it was, and g is one clause that calls the copy
            // in a type: a sibling's (or its own) past the clause's variables; never in f's
            // never deletes)
            // own: the comments in LeftAlone.agda say which)
            // the copy takes the pair's two components where g takes the pair
            // the function's own argument on the parameter side, against a term without it
            // type's parameters mention it; it is no key of the caller's)
            // variables cannot be instantiated, matches §12.2)
            1,
            6,
            _ => false,
            _ => false,
            _ => false,
            _ => false,
            _ => in_pair,
            _ => Match::Stuck,
            _ => None,
            _ => return Err("some clause has a variable, or another pattern that is not a constructor's, at the argument where another clause matches the constructor that holds the record's pattern, and agda2antt does this only when every clause names a constructor there; one clause for each constructor in the Agda source, in place of that clause, removes this obstacle".into()),
            _ => Vec::new(),
            _ => Vec::new(),
            _ => {}
            _ => {}
            all(xs, f);
            all(xs, f);
            all(xs, f);
            all(xs, f);
            Arg {
            Arg {
            Arg {
            Arg {
            Arg {
            args(xs),
            assert!(
            assert!(
            assert!(
            assert!(h.text.ends_with("-split"), "{}", h.text);
            assert_eq!(
            assert_eq!(binder_count(&lib, h), binder_count(&lib, &g) + 1, "{last}");
            assert_eq!(cs.len(), 1, "{last}");
            assert_eq!(lib.entries[&g].ty, before[&g].ty, "{last}");
            assert_eq!(lib.entries[q].ty, e.ty, "{}", q.text);
            bad.get_or_insert(why);
            before
            binder_count(&lib, &entry),
            binders[..width]
            body: Some(Rc::new(Term::Def(h.clone(), call))),
            break;
            break;
            break;
            break;
            break;
            break;
            c == d
            call.push(Arg {
            candidates.push((g.clone(), 0));
            cargs.extend((0..n).map(|j| Arg {
            Clause {
            continue;
            continue;
            continue;
            continue;
            continue;
            continue;
            continue;
            continue;
            continue;
            continue;
            continue;
            crate::emit::clauses_refs(cs, &mut todo);
            crate::emit::clauses_refs(cs, &mut todo);
            crate::lifted::unfold_name(lib, f, args).or_else(|| unfold_by_clauses(lib, f, args))
            crate::syntax::db::apply(&Term::Con(con.clone(), cargs), &args(xs))
            cs.iter()
            ctx_types.get(c)?
            data.text
            en.defn = Defn::Function(
            en.defn = Defn::Function(new_clauses.clone());
            en.ty = new_ty.clone();
            Err(Unsolvable::Branches) => {
            Err(Unsolvable::Branches) => {
            Err(Unsolvable::Indices(d)) => {
            Err(Unsolvable::Indices(d)) => {
            Err(Unsolvable::Mixed) => {
            Err(Unsolvable::Mixed) => {
            Err(Unsolvable::Type) => {
            Err(Unsolvable::Type) => {
            Err(why) => refused(&mut w, &mut report, g, why),
            Err(why) => {
            Err(why) => {
            exact_for_antt(lib, &part)
            fields: ps,
            for (c, p) in forms.iter().enumerate() {
            for (cj, c) in clauses_of(lib, q).unwrap_or(&[]).iter().enumerate() {
            for (off, h) in parts.iter().enumerate() {
            for a in ps {
            for c in cs {
            for c in cs {
            for fq in fields {
            for q in taken {
            h.clone(),
            i,
            idx: (1 << 62) + *fresh,
            if !cl.tel.is_empty() && prefix_shape(lib, g, cl) {
            if !declared(&cx, &s.value, &t.value, &mut used, &mut plain) {
            if !taken.contains(&k) {
            if !taken.contains(&k) {
            if args.len() <= i {
            if col.is_none() || col == Some(n) {
            if free {
            if h == g {
            if h == g {
            if j < i || j >= i + n {
            if k2 != k {
            if let (Defn::Function(old), Defn::Function(new)) = (&e.defn, &lib.entries[q].defn) {
            if let Pattern::Con(_, ps) = &c.pats[i].value {
            if let Pattern::Con(k, _) = &r[col]
            if let Some(key) = eligible(x)
            if n >= fields.len() {
            if ps.len() != n {
            if q != f && !sibling {
            if solvable {
            if touched.contains(q) {
            if wants_split_under(lib, g, &recs)
            indices,
            k.text, data.text
            kbinders.push((a.clone(), x.clone()));
            kt = b;
            later_types.get(c - n - 1)?
            let (_, h) = report
            let (a, x) = &cbinders[rec.npars + j];
            let (d, pars, dargs) = read(forms, frozen, first)?;
            let alone = cx
            let closed = x
            let col = if raw {
            let Defn::Function(cs) = &lib.entries[&g].defn else {
            let e = &lib.entries[q];
            let eligible = |x: usize| {
            let eligible_param = |x: usize| {
            let em = Emitter::new(&lib, &names, false);
            let exact = |c: usize| play.iter().all(|i| is_con(&at(&rows[*i], c)));
            let f = cx.m - 1 - *v;
            let first = &rows[f];
            let forced = dots_forced(first);
            let forms: Vec<Option<Pattern>> = split[..n].to_vec();
            let free = matches!(
            let g = named(&lib, last);
            let g = named(&lib, last);
            let g = named(&lib, last);
            let here = head_unfolded(lib, &Rc::new(with_closed(ty, 0, &refine)));
            let key = if through_parameter {
            let mut args: Args = (0..*pars)
            let mut cargs: Args = (0..npars)
            let mut lib = Library::parse(text).unwrap();
            let mut n = 0;
            let mut next = 0;
            let mut out: Args = xs[..i].to_vec();
            let mut pats = c.pats[..i].to_vec();
            let mut pats = c.pats[..i].to_vec();
            let mut refine: Vec<Option<Term>> = Vec::new();
            let mut t: &Term = &ce.ty;
            let mut t: &Term = &ke.ty;
            let mut taken: Vec<&QName> = report.split.iter().map(|(q, _)| q).collect();
            let n = self
            let names = Names::new(vec![]);
            let names: Vec<&str> = parts.iter().map(|h| &*h.text).collect();
            let params = &dargs[..pars.min(dargs.len())];
            let part: Vec<Vec<Pattern>> = rows
            let Pattern::Con(k2, ps) = &c.pats[i].value else {
            let report = apply(&mut lib);
            let sibling = q != f && (q == g || (placed(q, f) && prefix_shape(lib, q, cl)));
            let solvable = indices_solvable(
            let Some(&f) = play.first() else { continue };
            let Some(Defn::Data { pars, .. }) = lib.entries.get(d).map(|e| &e.defn) else {
            let Some(Defn::Data { pars, .. }) = lib.entries.get(data).map(|e| &e.defn) else {
            let Some(Defn::DataCons { data, .. }) = lib.entries.get(k).map(|e| &e.defn) else {
            let Some(ke) = lib.entries.get(k) else {
            let Term::Def(d, dargs) = &*here else {
            let untouched = |x: usize| !(x < n && touched.contains(&(n - 1 - x)));
            let w = why;
            let wanted: Vec<usize> = (0..n + 1 + width)
            let xs = args(xs);
            lib,
            lib,
            lib,
            m,
            match &not_private {
            match closed {
            match col {
            match dispatch_on(&mut w, &g, &recs, &mut fresh) {
            match key {
            match old {
            match one(&p.value, &a.value, &mut sigma) {
            match p {
            matches!(p, Pattern::Con(k, _) if !record_constructor(lib, k))
            matches!(p, Pattern::Con(k, _) if record_constructor(lib, k)) && matches_inside(lib, p)
            matches!(t, Term::Def(h, _) if h == data)
            module_hash: g.module_hash,
            n += 1;
            n += 1;
            new_binders.push((
            new_clauses.push(Clause {
            None => return Private::Yes(n),
            Ok(()) => {}
            Ok(()) => {}
            Ok((d.clone(), *pars, dargs.clone()))
            Ok(0) => {}
            Ok(h) => h,
            Ok(times) => report.split.push((g, times)),
            Ok(times) => {
            other => matches!(
            other => other.clone(),
            other => return other,
            out.extend(xs[i + 1..].iter().cloned());
            out.push(format!(
            out.push(format!(
            out.push(format!(
            out.push(format!(
            p @ Pattern::Con(k, _) if needs_split(p, recs) => Some(k.clone()),
            panic!("entry is a function");
            panic!("with-44 is a function");
            params,
            pars,
            pats,
            pats.extend(c.pats[i + 1..].iter().cloned());
            pats.extend(c.pats[i + 1..].iter().cloned());
            pats.extend(ps.iter().cloned());
            Pattern::Con(_, ps) => ps.iter().for_each(|a| in_pattern(&a.value, g, d, f)),
            Pattern::Con(_, ps) => ps.iter().for_each(|a| in_pattern(&a.value, g, f)),
            Pattern::Con(_, ps) => {
            Pattern::Con(c, ps) => Pattern::Con(
            Pattern::Con(c, ps) => {
            Pattern::Con(c, ps) if recs.contains_key(c) => {
            Pattern::Con(c, ps) if recs.contains_key(c) => {
            Pattern::Con(k, _) if cons.contains(k) => {}
            Pattern::Con(k, ps) => match &**t {
            Pattern::Dot(_) => true,
            Pattern::Dot(t) => Pattern::Dot(Rc::new(calls_projected(t, g, i, fields, npars))),
            Pattern::Dot(t) => visit_calls(t, g, f),
            Pattern::Dot(t) => visit_calls_depth(t, g, d, f),
            Pattern::Lit(_) | Pattern::Absurd(_) | Pattern::Var(_) | Pattern::Dot(_) => true,
            Pattern::Proj(_) => false,
            Pattern::Var(_) => false,
            Pattern::Var(i) => match sigma.get_mut(*i) {
            Private::No(why) => public.push((g.clone(), Some(why))),
            Private::NotAHelper => public.push((g.clone(), None)),
            Private::Yes(n) => candidates.push((g.clone(), n)),
            ps.iter().any(|a| match &a.value {
            q => has_dot_inside(q, recs),
            r#"(def ["Base._≡_" 18 11325685553391049916] (arg hrw (def ["Base.ℕ" 2 11325685553391049916])) (arg vrw (def ["RecordRefl.double" 22 9465162755197659655] (arg vrw (var 1)))) (arg vrw (var 3)))"#,
            r#"(def ["Base._≡_" 18 11325685553391049916] (arg hrw (def ["Base.ℕ" 2 11325685553391049916])) (arg vrw (def ["RecordRefl.double" 22 9465162755197659655] (arg vrw (var 1)))) (arg vrw (var 3)))"#,
            r#"(def ["Base._≡_" 18 11325685553391049916] (arg hrw (def ["Base.ℕ" 2 11325685553391049916])) (arg vrw (var 3)) (arg vrw (def ["RecordRefl.double" 22 9465162755197659655] (arg vrw (var 1)))))"#,
            r#"(def ["Base._≡_" 18 11325685553391049916] (arg hrw (def ["Base.ℕ" 2 11325685553391049916])) (arg vrw (var 3)) (arg vrw (def ["RecordRefl.double" 22 9465162755197659655] (arg vrw (var 3)))))"#,
            r#"(pi vrw "w" (def ["RecordRefl.Inv" 26 9465162755197659655] (arg vrw (def ["Base.ℕ" 2 11325685553391049916])) (arg vrw (lam v "x""#,
            r#"(pi vrw "w" (def ["RecordRefl.Σ′" 6 9465162755197659655] (arg vrw (def ["Base.ℕ" 2 11325685553391049916])) (arg vrw (lam v "x""#,
            r.ctx[c].clone()
            r.later[c - n - 1].clone()
            r.pat.clone()
            Rc::new(go(b)),
            Rc::new(Term::Pi(a, x, cod))
            Rc::new(under(b)),
            Rc::new(under(b)),
            report
            report
            report
            report.copied
            report.copied.len(),
            report.declined[0]
            report.kept
            report.kept
            report.kept
            report.kept.iter().any(
            report.kept.iter().any(|(q, why)| *q == cyc
            report.kept.iter().any(|(q, why)| *q == nest
            return (alone || !(0..cx.m).any(|f| s.mentions(f))) && plain(*x, false);
            return Err("it calls itself, directly or through a function it mentions: the new function and it would call each other, which antt has no form for".into());
            return Err("it calls itself, directly or through a function it mentions: the new functions and it would call each other, which antt has no form for".into());
            return Err(format!(
            return Err(format!(
            return Err(format!(
            return Err(format!(
            return false;
            return false;
            return false;
            return false;
            return false;
            return false;
            return free;
            return None;
            return None;
            return rows.len() == 1
            return Some(format!(
            return Step::Stuck;
            return true;
            return;
            self.lib.order = order;
            self.users.refresh(self.lib, &k);
            solved.push(x);
            Some(k) if !keys.contains(&k) => {
            Some(Term::Con(k.clone(), args))
            Some(Term::Var(FORCED + *next, Vec::new()))
            Some(Term::Var(FORCED + *next, Vec::new()))
            Some(Term::Var(RIGID + *next, Vec::new()))
            Some(Term::Var(RIGID + *next, Vec::new()))
            Some(why) => {
            Step::Conflict
            Step::Conflict => {
            Step::Pass => {}
            Step::Pass => {}
            Step::Stuck
            Step::Stuck => return false,
            t = b;
            t = b;
            taken.dedup();
            taken.extend(
            taken.extend(report.copied.iter().map(|(_, h)| h));
            taken.retain(|k| *k < RIGID);
            taken.sort_by(|a, b| a.text.cmp(&b.text));
            tel: new_binders[..total]
            Term::Con(c1, a1) => match t {
            Term::Def(d, dargs) => match lib.entries.get(d).map(|e| &e.defn) {
            Term::Def(d, dargs) => match lib.entries.get(d).map(|e| &e.defn) {
            Term::Def(f.clone(), out)
            Term::Var(v, vs) if vs.is_empty() && *v >= cx.m && *v < cx.m + cx.pars => {
            text: format!("{}-{}", g.text, last).into(),
            touched.push(g);
            touched.push(h.clone());
            ty,
            undo.entries
            undo.order = Some(self.lib.order.clone());
            vec![false; n],
            vec![None; n + 1 + width],
            Vec::new(),
            visit_calls(&a.value, g, f);
            visit_calls(&a.value, g, f);
            visit_calls(b, g, f);
            visit_calls_clause(c, g, f);
            visit_calls_depth(&a.value, g, d, f);
            visit_calls_depth(&a.value, g, d, f);
            visit_calls_depth(&e.ty, g, 0, &mut |args, d| {
            visit_calls_depth(b, g, d + 1, f);
            visit_calls_entry(e, &g, &mut |args: &Args| {
            w.roll_back();
            while let Term::Pi(_, _, b) = t {
            while let Term::Pi(_, _, b) = t {
            why.contains("it calls itself, directly or through a function it mentions"),
            why.contains("LeftAlone.bw-b uses it") || why.contains("LeftAlone.bw-a uses it"),
            why.contains("so it may not be private to that clause"),
            with_a_copy.len(),
            x.clone(),
            x.clone(),
            x.clone(),
            x.clone(),
            {
            {
            {
            {
            || r.later
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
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
            } else {
            } else {
            })
            })
            })
            })
            })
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
            });
            });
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
        !clauses
        !play
        && (matches!(&*x.value, Term::Unknown) || matches!(&*y.value, Term::Unknown))
        && *v < m
        && clauses
        && cons.iter().all(|k| {
        && let Some(why) = whole_function_check(lib, g, recs, leading)
        && lone(*x)
        && ps.iter().any(|a| needs_split(&a.value, recs)))
        && vs.is_empty()
        && xs.is_empty()
        && y.info.visibility != Visibility::Visible
        (Pattern::Con(..), Pattern::Lit(_)) | (Pattern::Lit(_), Pattern::Con(..)) => false,
        (Pattern::Con(c, ps), Pattern::Con(d, qs)) => {
        (Pattern::Lit(a), Pattern::Lit(b)) => a == b,
        ))),
        )),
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
        )];
        *fresh += 1;
        .all(|c| matches!(&c.pats[i].value, Pattern::Con(k, _) if Some(k) == con.as_ref()))
        .any(|(a, _)| has_pattern_lambda(&a.value))
        .any(|(a, _)| has_pattern_lambda(&a.value))
        .any(|c| pair_holds_more_than_variables(&c.pats[i].value, recs, false))
        .any_order(g)
        .collect();
        .collect();
        .collect();
        .filter(|q| q != g)
        .filter_map(|q| lib.entries.get(q))
        .fold(Rc::new(new_result), |cod, (a, x)| {
        .in_order(lib, g)
        .into_iter()
        .into_iter()
        .iter()
        .iter()
        .iter()
        .iter()
        .iter()
        .iter()
        .map(|c| {
        .map(|j| {
        .map_or(why, |w| w.trim_end().trim_end_matches('.'))
        .rev()
        .skip(i + 1)
        .skip(i + 1)
        .users
        // 'around' (at an indexed type) and 'mixed' (at a computed one) have a constructor's
        // 'd7 : (k : ℕ) → D7 k (id k)' at 'D7 a a': k takes a, then 'id k' meets a
        // 'diag : (k : ℕ) → Diag k k' at 'Diag a a': the field k would take a twice;
        // 'half' has a variable where another clause matches the constructor that holds the pair:
        // 'just y', unfolds to a variable by a constructor antt has injectivity for)
        // 'late', 'lateA' (an absurd pattern) and 'twiceQ' (a field at two indices) clash with the
        // 'named', 'gapA' and 'gapC' do so once their clauses' own patterns stand at the indices
        // 'nest', a sum in a sum: its new function for 'inl' cannot be taken in its turn (a variable
        // (a copy, and a new function of 'dispatched', is named in its function's line, below)
        // (a dot is printed as a blank: for antt a variable, which the match that determines it
        // (a field at a second index leaves its value against 't', 'a = a' perhaps, which antt
        // (a form made before an argument of an indexed or computed type was split: that match may
        // (each for its indices, not for an earlier reason)
        // (floors, so that a change that empties 'taken', or after which the emitter writes nothing
        // (the callers refuse a type with a pattern-matching λ before it comes here)
        // (the types of what stands after the component, as they are before the record is taken
        // (unjust's with-function is split as well, one record: its matched component's index,
        // a field of the matched constructor: its pattern variable takes the value
        // a name in the with-function's type that does not unfold to the record applied to its
        // a section's definition that two functions use and that calls itself: not private, and no
        // A variable may be instantiated once, and only if it is bound before the record and the
        // an ordinary function that calls itself through its where-helper has no copy
        // and all is restored after the second level refused
        // apart: only their kind is asked, plain data type or not)
        // arguments: no exact case split
        // as Agda has them: {y} w and the pair
        // at the inner sum), so all its new functions are given up and it is as it was
        // both's (one)
        // copy either; the line gives both reasons, names the user, and gives the advice once
        // data constructor's pattern, and is left one clause for each constructor (dispatch_on)
        // every call has five arguments: three projections stand for the pair
        // every clause has that constructor's pattern there
        // every mention: where, and is it a call on the clause's variables
        // fixtures/slips RecordReflWhere's 'halfF' has this from source
        // function's arguments before the record, then the record's earlier fields)
        // g has no record's pattern as an argument of its own: it is here for one directly under a
        // g's clause for this constructor: the new function's binders up to g's width, bound by
        // have solved any of its variables)
        // indices only AFTER an equation that antt cannot solve, so antt would ask for a clause;
        // it is left as Agda has it too
        // never deletes)
        // nothing else moved: every other entry, the users of those five among them, is as it was
        // out in any of these functions, cannot pass by looking at nothing)
        // parameters (here a name applied to too much) is a refusal
        // pattern at the component in one clause and a variable in another that may meet the same
        // plain variables, the constructor's fields inside its pattern
        // solves: instantiable here, unless the clause matches at another indexed or computed type,
        // stands in the equality's parameter, and antt solves y ≔ double x, so both are split;
        // the clause's variables stay the helper's leading arguments; X Y and four components
        // the equality the other way round, 'y ≡ double x': the with-function's own argument y
        // the matches at this argument, each clause read at its own earlier patterns
        // the matches at this component, each clause read at its own earlier patterns (the
        // the record's fields.
        // the two helpers called 'go': pick's (four pairs, two of them under the name `×'`) and
        // this pattern's own instantiations
        // through a parameter: one of g's OWN arguments before the record (binder i - 1 - (x - j)),
        // through a parameter: the function's OWN argument (not one of the clause variables a
        // type's parameters do not mention it. Under field j, Var(x) is the binder x - j before
        // where-helper is lifted over), which every parameter either does not mention or is, bare
        // which every parameter either does not mention or is, bare
        // which may have solved it already: 'dots_forced')
        // y on BOTH sides, 'y ≡ double y', is refused: the term on the other side mentions it,
        // {y} w and the three components; the clause has their patterns in the pair's place
        ] {
        ];
        ];
        _ => false,
        _ => false,
        _ => false,
        _ => None,
        _ => None,
        _ => true,
        _ => {
        _ => {
        assert!(
        assert!(
        assert!(
        assert!(
        assert!(
        assert!(
        assert!(
        assert!(
        assert!(
        assert!(
        assert!(
        assert!(
        assert!(!report.split.iter().any(|(q, _)| *q == g || *q == h));
        assert!(calls >= 2, "half's call, and the one in with-64's type");
        assert!(matches!(&cs[0].pats[4].value, Pattern::Con(c, _) if c.text.ends_with("refl")));
        assert!(matches!(&cs[0].pats[8].value, Pattern::Con(c, _) if c.text.ends_with("refl")));
        assert!(report.declined.is_empty());
        assert!(report.declined.is_empty(), "{:?}", report.declined);
        assert!(report.declined.is_empty(), "{:?}", report.declined);
        assert!(report.declined.iter().any(|(q, _)| *q == redex));
        assert!(report.declined.iter().any(|(q, _)| *q == twice));
        assert!(report.declined[0].1.contains("is not the record"));
        assert!(report.dispatched.is_empty(), "{:?}", report.dispatched);
        assert!(report.split.contains(&(g.clone(), 2)) && report.split.contains(&(h.clone(), 2)));
        assert!(report.split.contains(&(g.clone(), 2)) && report.split.contains(&(h.clone(), 2)));
        assert!(report.split.is_empty());
        assert!(seen >= 30, "{seen}");
        assert!(written_out >= 1, "{written_out}");
        assert_eq!(
        assert_eq!(
        assert_eq!(
        assert_eq!(binder_count(&lib, &entry), 3 + 2 + 4);
        assert_eq!(binder_count(&lib, &g), 3);
        assert_eq!(binder_count(&lib, &g), 5);
        assert_eq!(binder_count(&lib, &g), 5);
        assert_eq!(cs[0].pats.len(), 5);
        assert_eq!(gos, [1, 4]);
        assert_eq!(report.declined.len(), 1);
        assert_eq!(report.declined.len(), 2);
        assert_eq!(report.declined.len(), 2);
        assert_eq!(report.declined.len(), 3, "{:?}", report.declined);
        assert_eq!(report.kept.len(), 20, "{:?}", report.kept);
        assert_eq!(report.split.iter().filter(|(_, n)| *n == 1).count(), 1);
        assert_eq!(report.split.len(), 1);
        assert_eq!(report.split.len(), 3);
        assert_eq!(report.split.len(), 3);
        assert_eq!(report.split.len(), 5);
        assert_eq!(report.split.len(), with_a_copy.len(), "{:?}", report.split);
        assert_eq!(taken(&entry), Some(3));
        assert_eq!(taken(&sect), Some(1));
        assert_eq!(taken(&with), Some(2));
        assert_eq!(why.matches("Fill the hole by hand").count(), 1, "{why}");
        assert_ne!(aliased, RECORD_REFL);
        assert_ne!(flipped, RECORD_REFL);
        assert_ne!(occurs, RECORD_REFL);
        at_i = Rc::new(unfolded);
        at_i = Rc::new(unfolded);
        binders.push((a.clone(), x.clone()));
        binders.push((a.clone(), x.clone()));
        binders.push((a.clone(), x.clone()));
        binders.push(a.value.clone());
        body: c
        body: Some(Rc::new(Term::Def(
        cbinders.push((a.clone(), x.clone()));
        clauses
        clauses_of, is_prefix_call, module_path, placed_in_where_of as placed, prefix_shape,
        cons.iter()
        const DUMPS: [(&str, &str); 8] = [
        const LEFT: &str = include_str!("../fixtures/uncurry-left-alone/dumps/LeftAlone.dump");
        const WHERE: &str = include_str!("../fixtures/slips/dumps/RecordReflWhere.dump");
        copied.sort_by(|a, b| a.0.text.cmp(&b.0.text));
        copy.defn = Defn::Function(new_clauses);
        copy.name = h.clone();
        copy.ty = new_ty;
        ct = b;
        cx: &Decl<'_>,
        dbinders += 1;
        declined.sort_by(|a, b| a.0.text.cmp(&b.0.text));
        dispatched.sort_by(|a, b| a.0.text.cmp(&b.0.text));
        else {
        en.ty = Rc::new(calls_projected(&en.ty, g, i, &fields_q, npars));
        fields: &'a [Arg<Pattern>],
        fn matches_inside(lib: &Library, p: &Pattern) -> bool {
        for (ci, cl) in clauses_of(lib, f).unwrap_or(&[]).iter().enumerate() {
        for (g, h) in copied {
        for (g, parts) in dispatched {
        for (g, why) in declined {
        for (g, why) in kept {
        for (j, (dom, _)) in new_binders[..total].iter().enumerate() {
        for (k, old) in undo.entries {
        for (module, text) in DUMPS {
        for (p, (a, x)) in binders.iter().enumerate().skip(i + 1) {
        for (p, a) in c.pats.iter().zip(args.iter()) {
        for (q, e) in &before {
        for (q, n) in before {
        for (s, t) in rargs[pars.min(rargs.len())..].iter().zip(indices.iter()) {
        for a in xs {
        for a in xs {
        for c in clauses {
        for c in cs {
        for e in lib.entries.values() {
        for k in here {
        for k in keys {
        for last in [
        for last in ["LeftAlone.around", "LeftAlone.mixed"] {
        for last in with_a_copy {
        for q in users.iter().copied().chain(std::iter::once(g)) {
        for r in rows {
        for x in solved {
        forward.push(Clause {
        ge.defn = Defn::Function(forward);
        ge.defn = Defn::Function(vec![forward]);
        gos.sort_unstable();
        idx: (1 << 62) + *fresh,
        if !absurd
        if !cons.contains(c) {
        if !matched {
        if !matches!(kt, Term::Def(d, _) if *d == data) || kbinders.len() < pars {
        if !matches!(lib.entries.get(f).map(|e| &e.defn), Some(Defn::Function(_))) {
        if !pats.iter().all(|q| flat(q, recs)) {
        if !pats.iter().any(|q| matched(q, recs)) {
        if !refuted(lib, d, pars, dargs, k, eligible, taken) {
        if !seen.insert(q.clone()) {
        if !seen.insert(q.clone()) {
        if !wants_split(lib, g, &recs) {
        if !wants_split(w.lib, &g, &recs) {
        if &k == g {
        if &q == g {
        if &q == g {
        if *r == data {
        if *r == rec.record {
        if c < n {
        if c.pats.len() > args.len() {
        if crate::withs::is_with_function(g) {
        if cs.iter().any(|c| c.pats.iter().any(|p| needs_split(&p.value, recs))))
        if cs.iter().any(|c| c.pats.iter().any(|p| needs_split_deep(&p.value, recs))))
        if cs.iter().any(|c| c.pats.iter().any(|p| under_at(&p.value, recs))))
        if d2 != d || n != pars + m || rargs.len() != dargs.len() {
        if dropped_parameter(x, y) {
        if f == g || !placed(g, f) {
        if let Defn::Function(cs) = &en.defn {
        if let Defn::Record { con, fields } = &e.defn
        if let Some(Defn::Function(cs)) = lib.entries.get(&q).map(|e| &e.defn) {
        if let Some(Defn::Function(cs)) = lib.entries.get(&q).map(|e| &e.defn) {
        if let Some(order) = undo.order {
        if let Some(undo) = &mut self.undo
        if let Some(undo) = &mut self.undo
        if let Term::Var(v, vs) = s
        if let Term::Var(x, xs) = t
        if matches!(lib.entries.get(data).map(|e| &e.defn), Some(Defn::Record { .. })))
        if ok {
        if rows.iter().any(|r| r.iter().any(in_record)) {
        if used.contains(&f) {
        in_pair: bool,
        in_pattern(&p.value, g, d + n, f);
        in_pattern(&p.value, g, f);
        indices: &'a [Arg<Rc<Term>>],
        kept.sort_by(|a, b| a.0.text.cmp(&b.0.text));
        keys.push(g.clone());
        ks.iter().all(|k| {
        let (_, why) = report
        let (mut seen, mut written_out) = (0, 0);
        let aliased = RECORD_REFL.replacen(
        let b = b.clone();
        let b = b.clone();
        let before = (binder_count(&lib, &twice), binder_count(&lib, &redex));
        let before = lib.entries.clone();
        let before: Vec<(QName, usize)> = [&g, &h]
        let body = c.body.as_ref()?;
        let both = named(&lib, "._.both-ways");
        let cl = &clauses_of(lib, f).expect("a function, above")[ci];
        let con = clauses.iter().find_map(|c| match &c.pats[i].value {
        let ctx_types: Vec<Rc<Term>> = binders[..i]
        let cx = Decl {
        let cyc = named(&lib, "LeftAlone.cyc");
        let Defn::Function(cs) = &lib.entries[&entry].defn else {
        let Defn::Function(cs) = &lib.entries[&g].defn else {
        let eligible = |x: usize| {
        let eligible = |x: usize| {
        let eligible_param = |x: usize| {
        let eligible_param = |x: usize| {
        let entry = named(&lib, "._.entry");
        let f = m - 1 - *v;
        let fields: Vec<(Arg<Rc<Term>>, String)> = (0..n)
        let flipped = RECORD_REFL.replace(
        let forcing = |p: &Pattern, t: Option<&Rc<Term>>| {
        let g = named(&lib, ".with-44");
        let generic = head_unfolded(lib, &a.value);
        let generic = head_unfolded(lib, ty);
        let h = match copy_of(&mut w, &g, &recs, &mut fresh) {
        let h = named(&lib, ".with-64");
        let h = QName {
        let half = named(&lib, "LeftAlone.half");
        let in_record = |p: &Pattern| {
        let infos: Vec<ArgInfo> = fields.iter().map(|(a, _)| a.info).collect();
        let is_con = |p: &Pattern| matches!(p, Pattern::Con(k, _) if !record_constructor(lib, k));
        let last = k.text.rsplit('.').next().unwrap_or(&k.text).to_string();
        let later_types: Vec<Rc<Term>> = fields[j + 1..]
        let m = ps.len();
        let matched = clauses.iter().any(|c| match &c.pats[i].value {
        let mut bad: Option<String> = None;
        let mut call: Args = Vec::new();
        let mut calls = 0;
        let mut cases = 0;
        let mut copied: Vec<&(QName, QName)> = self.copied.iter().collect();
        let mut copy = e.clone();
        let mut declined: Vec<&(QName, String)> = self.declined.iter().collect();
        let mut dispatched: Vec<&(QName, Vec<QName>)> = self.dispatched.iter().collect();
        let mut en = en.clone();
        let mut gos: Vec<usize> = report
        let mut here: Vec<usize> = Vec::new();
        let mut kbinders: Vec<(Arg<Rc<Term>>, String)> = Vec::new();
        let mut kept: Vec<&(QName, String)> = self.kept.iter().collect();
        let mut ks: Vec<QName> = Vec::new();
        let mut kt: &Term = &ke.ty;
        let mut lib = Library::parse(&aliased).unwrap();
        let mut lib = Library::parse(&flipped).unwrap();
        let mut lib = Library::parse(&occurs).unwrap();
        let mut lib = Library::parse(LEFT).unwrap();
        let mut lib = Library::parse(RECORD_REFL).unwrap();
        let mut lib = Library::parse(WHERE).unwrap();
        let mut lib = Library::parse(WITH_K).unwrap();
        let mut n = 0;
        let mut n = 0;
        let mut new_binders: Vec<(Arg<Rc<Term>>, String)> = binders[..i].to_vec();
        let mut new_clauses = Vec::new();
        let mut out: Vec<String> = split
        let mut pats: Vec<Arg<Pattern>> = Vec::new();
        let mut plain = |x: usize, through_parameter: bool| {
        let mut refuse = |why: String| {
        let mut sigma: Vec<Option<Rc<Term>>> = vec![None; c.tel.len()];
        let mut split: Vec<&(QName, usize)> = self
        let mut t: &Term = &ce.ty;
        let mut t: &Term = &lib.entries[q].ty;
        let mut taken = Vec::new();
        let mut taken = Vec::new();
        let mut todo: Vec<Case> = vec![(
        let mut touched: Vec<QName> = Vec::new();
        let mut used = Vec::new();
        let n = kbinders.len() - pars;
        let nest = named(&lib, "LeftAlone.nest");
        let new_result = taken_apart(&result, binders.len() - i - 1, n, k, pars, &infos);
        let new_ty = new_binders
        let occurs = RECORD_REFL.replace(
        let ok = !solved.contains(&x)
        let out = crate::syntax::db::subst(body, 0, &sigma);
        let params: Args = match &*generic {
        let params: Args = match &*generic {
        let pats: Vec<&Pattern> = clauses
        let Pattern::Con(c, ps) = p else { continue };
        let redex = named(&lib, ".with-70");
        let refused = |w: &mut Work<'_>, report: &mut Report, g: QName, why: String| {
        let report = apply(&mut lib);
        let report = apply(&mut lib);
        let report = apply(&mut lib);
        let report = apply(&mut lib);
        let report = apply(&mut lib);
        let report = apply(&mut lib);
        let report = apply(&mut lib);
        let rows: Vec<Row<'_>> = clauses
        let rows: Vec<Row<'_>> = clauses
        let sect = named(&lib, "._.sect");
        let sigma: Vec<Rc<Term>> = sigma.into_iter().collect::<Option<_>>()?;
        let solvable = matches_solvable(
        let solvable = matches_solvable(
        let Some(ce) = lib.entries.get(c) else {
        let Some(col) = (0..width).find(|c| rows.iter().all(|r| is_con(&r[*c]))) else {
        let Some(Defn::Data { pars, cons }) = lib.entries.get(d).map(|e| &e.defn) else {
        let Some(en) = w.lib.entries.get(&k) else {
        let Some(first) = rows.first() else {
        let Some(ke) = lib.entries.get(k) else {
        let Some(next) =
        let Some(undo) = self.undo.take() else {
        let Some(unfolded) = crate::lifted::unfold_name(lib, r, rargs) else {
        let Some(unfolded) = crate::lifted::unfold_name(lib, r, rargs) else {
        let t = head_unfolded(lib, t);
        let t = if c < n {
        let taken = |q: &QName| report.split.iter().find(|(g, _)| g == q).map(|(_, n)| *n);
        let Term::Def(d, _) = &*t else { return None };
        let Term::Def(d2, rargs) = t else {
        let Term::Def(f, args) = &*t else { break };
        let Term::Def(r, rargs) = &*at_i else { break };
        let Term::Def(r, rargs) = &*at_i else { break };
        let total = width - 1 + n;
        let twice = named(&lib, ".with-42");
        let var = |j: usize| Term::Var(total - 1 - j, Vec::new());
        let width = rows.iter().map(Vec::len).min().unwrap_or(0);
        let with = named(&lib, ".with-188");
        let with_a_copy = [
        lib,
        lib.entries.get(&data).map(|e| (&e.defn, e.ty.clone()))
        lib.order
        lib: &'a Library,
        lib: &Library,
        m: usize,
        made.push((h.clone(), copy));
        match &c.pats[i].value {
        match (p, t) {
        match bad {
        match p {
        match p {
        match p {
        match p {
        match p {
        match p {
        match p {
        match private_helper(lib, &users, g) {
        match refute_step(lib, &s.value, &t.value, n - pars, &mut used, &mut lone) {
        match refute_step(lib, &x.value, &y.value, m, used, lone) {
        match s {
        match solvable {
        match solvable {
        match take_apart_all(&mut w, &g, &recs, leading, false) {
        match take_apart_all(&mut w, &h, &recs, 0, true) {
        module_hash: g.module_hash,
        n
        n += 1;
        n += 1;
        n += 1;
        new_binders.extend(fields);
        new_binders.push((
        No,
        None => Private::NotAHelper,
        None => w.lib.order.extend(parts.iter().cloned()),
        ok
        omega: true,
        out
        p @ Pattern::Con(k, _) if needs_split(p, recs) => Some(k.clone()),
        p: &Pattern,
        p: &Term,
        params: &'a [Arg<Rc<Term>>],
        pars: usize,
        parts.push(h);
        pats.insert(
        pats: binders[..width]
        pats: c
        Pattern::Con(c, ps) if recs.contains_key(c) => ps.iter().any(|a| match &a.value {
        Pattern::Con(c, ps) if recs.get(c).is_some_and(|r| !r.builtin) => {
        Pattern::Con(k, ps) => {
        Pattern::Dot(_) if !dots_forced => {
        Pattern::Dot(_) | Pattern::Absurd(_) => {
        Pattern::Lit(l) => Some(Term::Lit(l.clone())),
        Pattern::Proj(_) => None,
        Pattern::Var(_) => {
        Pattern::Var(_) if vars_forced => {
        plain: &mut dyn FnMut(usize, bool) -> bool,
        plain: &mut dyn FnMut(usize, bool) -> bool,
        r.ctx
        recs: &HashMap<QName, Rec>,
        relevant: true,
        return Err(
        return Err(
        return Err(
        return Err("a call of it leaves the matched argument out".into());
        return Err("a clause has a dot pattern inside that record pattern: a match at another argument determines that field, and antt would have to equate a projection with it".into());
        return Err("a clause has a record pattern at one of the arguments that are its parent clause's variables".into());
        return Err("a record pattern with a constructor inside stands under another constructor's pattern, which agda2antt does not take apart".into());
        return Err("it is no function".into());
        return Err("it is no function".into());
        return Err("its clauses bind different numbers of arguments".into());
        return Err("its clauses bind different numbers of arguments".into());
        return Err("its type has a pattern-matching λ after the matched argument, which this pass does not rewrite".into());
        return Err("its type has a pattern-matching λ after the matched argument, which this pass does not rewrite".into());
        return Err("its type has fewer binders than its clauses have patterns".into());
        return Err("its type has fewer binders than its clauses have patterns".into());
        return Err("its type has fewer binders than its clauses have patterns".into());
        return Err("no argument of its own is matched inside a record's pattern".into());
        return Err("some clause has a variable, or another pattern that is not a constructor's, at the argument where another clause matches the constructor that holds the record's pattern, and agda2antt does this only when every clause names a constructor there; one clause for each constructor in the Agda source, in place of that clause, removes this obstacle".into());
        return Err("some clause has something else than the record's constructor pattern at the matched argument".into());
        return Err("some clause has something else than the record's constructor pattern at the matched argument, so a copy would not hold the whole function".into());
        return Err("the dump does not say which data type that constructor belongs to".into());
        return Err("the dump has no type for the record's constructor".into());
        return Err("the matched argument is irrelevant or erased in Agda".into());
        return Err(format!(
        return Err(format!(
        return Err(format!("{} is no data type in the dump", data.text));
        return Err(Unsolvable::Branches);
        return Err(why);
        return false;
        return false;
        return false;
        return false;
        return false;
        return false;
        return false;
        return false;
        return false;
        return false;
        return if data_of(c1).is_some() && data_of(c1) == data_of(c2) {
        return None;
        return None;
        return Ok(false);
        return Ok(false);
        return Ok(false);
        return Ok(false);
        return Private::NotAHelper;
        return Some(crate::syntax::db::apply(&out, &args[c.pats.len()..]));
        return Some(format!(
        return Step::Pass;
        return Step::Pass;
        return Step::Stuck;
        return Step::Stuck;
        return Step::Stuck;
        return true;
        s: &Term,
        seen.extend(taken);
        seen.extend(taken);
        self.lib.entries.insert(k.clone(), e);
        self.undo = Some(Undo::default());
        self.users.refresh(self.lib, &k);
        Some(at) => {
        Some(Defn::DataCons { data, .. }) => Some(data.clone()),
        Some(why) => Private::No(format!(
        split.sort_by(|a, b| a.0.text.cmp(&b.0.text));
        Stuck,
        t = b;
        t = b;
        t = b;
        t = b;
        t = b;
        t = b;
        t = b;
        t = b;
        t = Rc::new(next);
        t: &Term,
        t: &Term,
        tel: binders[..width]
        tel: c
        Term::Con(_, xs) | Term::Def(_, xs) | Term::Meta(_, xs) => args(xs),
        Term::Con(c, xs) => Term::Con(c.clone(), args(xs)),
        Term::Con(c, xs) => Term::Con(c.clone(), args(xs)),
        Term::Con(c, xs) => Term::Con(c.clone(), args(xs)),
        Term::Def(f, xs) => Term::Def(f.clone(), args(xs)),
        Term::Def(f, xs) => Term::Def(f.clone(), args(xs)),
        Term::Def(f, xs) => Term::Def(f.clone(), args(xs)),
        Term::Def(f, xs) if f == g && xs.len() > i => {
        Term::Def(h, xs) => {
        Term::Def(h, xs) => {
        Term::Def(r, dargs) if *r == data && dargs.len() == pars => dargs.clone(),
        Term::Def(r, rargs) if *r == rec.record && rargs.len() == rec.npars => rargs,
        Term::Lam(_, _, b) => has_pattern_lambda(b),
        Term::Lam(_, _, b) => occurrences(b, k + 1),
        Term::Lam(_, _, b) => visit_calls(b, g, f),
        Term::Lam(_, _, b) => visit_calls_depth(b, g, d + 1, f),
        Term::Lam(v, x, b) => Term::Lam(*v, x.clone(), Rc::new(go(b))),
        Term::Lam(v, x, b) => Term::Lam(*v, x.clone(), Rc::new(under(b))),
        Term::Lam(v, x, b) => Term::Lam(*v, x.clone(), Rc::new(under(b))),
        Term::Meta(m, xs) => Term::Meta(m.clone(), args(xs)),
        Term::Meta(m, xs) => Term::Meta(m.clone(), args(xs)),
        Term::Meta(m, xs) => Term::Meta(m.clone(), args(xs)),
        Term::PatLam(..) => t.clone(),
        Term::PatLam(..) => true,
        Term::PatLam(..) => usize::from(t.mentions(k)),
        Term::PatLam(..) | Term::Sort(_) | Term::Lit(_) | Term::Unknown => t.clone(),
        Term::PatLam(cs, xs) => Term::PatLam(
        Term::PatLam(cs, xs) => {
        Term::PatLam(cs, xs) => {
        Term::Pi(a, _, b) => has_pattern_lambda(&a.value) || has_pattern_lambda(b),
        Term::Pi(a, _, b) => occurrences(&a.value, k) + occurrences(b, k + 1),
        Term::Pi(a, _, b) => {
        Term::Pi(a, _, b) => {
        Term::Pi(a, x, b) => Term::Pi(
        Term::Pi(a, x, b) => Term::Pi(
        Term::Pi(a, x, b) => Term::Pi(
        Term::Sort(_) | Term::Lit(_) | Term::Unknown => 0,
        Term::Sort(_) | Term::Lit(_) | Term::Unknown => false,
        Term::Sort(_) | Term::Lit(_) | Term::Unknown => t.clone(),
        Term::Sort(_) | Term::Lit(_) | Term::Unknown => t.clone(),
        Term::Sort(_) | Term::Lit(_) | Term::Unknown => {}
        Term::Sort(_) | Term::Lit(_) | Term::Unknown => {}
        Term::Sort(Sort::Prop(l)) => Term::Sort(Sort::Prop(Rc::new(go(l)))),
        Term::Sort(Sort::Prop(l)) => Term::Sort(Sort::Prop(Rc::new(go(l)))),
        Term::Sort(Sort::Prop(l)) => Term::Sort(Sort::Prop(Rc::new(go(l)))),
        Term::Sort(Sort::Set(l) | Sort::Prop(l)) => has_pattern_lambda(l),
        Term::Sort(Sort::Set(l) | Sort::Prop(l)) => occurrences(l, k),
        Term::Sort(Sort::Set(l) | Sort::Prop(l)) => visit_calls(l, g, f),
        Term::Sort(Sort::Set(l) | Sort::Prop(l)) => visit_calls_depth(l, g, d, f),
        Term::Sort(Sort::Set(l)) => Term::Sort(Sort::Set(Rc::new(go(l)))),
        Term::Sort(Sort::Set(l)) => Term::Sort(Sort::Set(Rc::new(go(l)))),
        Term::Sort(Sort::Set(l)) => Term::Sort(Sort::Set(Rc::new(go(l)))),
        Term::Var(_, xs) | Term::Con(_, xs) | Term::Def(_, xs) | Term::Meta(_, xs) => any(xs),
        Term::Var(_, xs) | Term::Con(_, xs) | Term::Meta(_, xs) => all(xs, f),
        Term::Var(_, xs) | Term::Con(_, xs) | Term::Meta(_, xs) => all(xs, f),
        Term::Var(x, xs) => Term::Var(*x, args(xs)),
        Term::Var(x, xs) => Term::Var(*x, args(xs)),
        Term::Var(x, xs) => usize::from(*x == k) + args(xs),
        Term::Var(x, xs) => {
        Term::Var(x, xs) if *x == at => {
        Term::Var(x, xs) if *x > at => Term::Var(*x + n - 1, args(xs)),
        Term::Var(x, xs) if xs.is_empty() => match eligible(*x) {
        text: format!("{}-split", g.text).into(),
        times += 1;
        type Case = (Vec<usize>, Vec<Option<Pattern>>, Vec<bool>, Vec<usize>);
        undo: None,
        use crate::emit::Emitter;
        use crate::names::Names;
        used.push(f);
        used: &mut Vec<usize>,
        users,
        visibility: Visibility::Hidden,
        visit_calls(&b.ty, g, f);
        visit_calls(b, g, f);
        visit_calls_depth(&b.ty, g, d + i, f);
        visit_calls_depth(b, g, d + n, f);
        visit_calls_entry(other, g, &mut |args: &Args| {
        w.begin();
        w.begin();
        w.lib.order.insert(at, h.clone());
        w.lib.order.push(h.clone());
        w.write(g.clone(), ge);
        w.write(g.clone(), ge);
        w.write(h, copy);
        w.write(k, en);
        while let Some((play, split, frozen, touched)) = todo.pop() {
        while let Term::Pi(_, _, b) = t {
        while let Term::Pi(_, _, b) = t {
        while let Term::Pi(a, x, b) = kt {
        xs.iter()
        xs.iter()
        xs.iter()
        Yes,
        {
        {
        {
        {
        {
        {
        {
        {
        || has_pattern_lambda(&result)
        || has_pattern_lambda(&result)
        || matches!(p, Pattern::Con(_, ps) if ps.iter().any(|a| needs_split_deep(&a.value, recs)))
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        } else if c == n {
        } else {
        } else {
        } else {
        })
        })
        })
        })
        }),
        });
        });
        });
        });
        })?;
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
     -> Result<(), Unsolvable> {
     -> Result<(QName, usize, Args), Unsolvable> {
    !t.mentions(x) || matches!(t, Term::Var(y, ys) if *y == x && ys.is_empty())
    #[test]
    #[test]
    #[test]
    #[test]
    #[test]
    'clauses: for c in clauses {
    ) -> bool {
    ) -> bool {
    ) -> bool {
    *fresh += 1;
    // 's' in the constructor's own telescope (D's parameters, then its m fields), 't' actual
    // ('plain(x, through_parameter)': may x be instantiated, and has it not been yet)
    // (a copy may have one: taken apart, the component is the copy's own argument, where a dot is
    // (a user's own definition spelled like that is another QName: src/names.rs gives the later
    // (an absurd pattern speaks of every constructor at these indices, so beside one a
    // (each step removes one record pattern from every clause, so this ends)
    // (None: not split), read off the clause that stands first there; 'frozen': an argument of an
    // (private_helper found plain variables there in every clause)
    // (the emitter's own split of a built-in pair would write that match as text, and nothing
    // (the fields would come out as ordinary arguments, with the mark gone)
    // (users reads all that visit_calls_entry reads; g's entry gets its new type and clauses)
    // (Var(x) in binder p's type is binder p - 1 - x)
    // (what the refutation instantiated is taken: an absurd pattern is discharged at the leaf,
    // a field that some clause matches with a data constructor ('refl'): the pass goes on only
    // A function that other files may call keeps its argument list: a COPY of it is taken apart and
    // a NAME for the record applied, 'A × B = Σ' A (λ _ → B)', is read through (at most four
    // a name that its index keeps apart from Agda's: g's own with '-split', in g's module, with an index above
    // a parameter's actual value against the actual index, both in the argument's own context
    // a record's or pair's pattern of variables matches nothing
    // a row's pattern at a column: the earlier arguments, then the place, then the later ones
    // a variable that may be instantiated and occurs nowhere else in the indices takes the
    // after every other match of the clause, and one of those may not take the variable again)
    // an ordinary blank that the match which determines it fills, if antt can: the guard below.
    // antt's own.
    // arguments withs::reorder has arranged) are never taken apart
    // ask indices_solvable about 'pats' at the place in a case ('touched': the earlier binders
    // can emit/cover.rs write a variable beside a constructor out at column c, among 'play'?
    // candidate, it is the first refusal of all
    // constructor that another clause matches here is asked too)
    // declared term, whatever fields it holds (antt's solution step)
    // deep): the two are equal by computation, and antt checks the rewritten calls against
    // does the clause match, at an argument other than the place, a constructor of a type that is
    // every (f, clause, n) that g could be lifted over, the longest telescope first
    // every call of g gives the argument
    // every clause must have that record's pattern there
    // every index of a dump (and below u64::MAX, which emit/decl.rs reads as a mark of its own)
    // g must not call itself, directly or through a function its clauses mention (a where-helper
    // here has looked at its indices)
    // indexed or computed type was split since the form was made, and may have solved its variables
    // injectivity: the arguments' equations come next, in order, before any later index
    // it is left one clause that calls the copy (split_once, as it takes each record apart, makes
    // leading arguments that are the clause's own variables (0 for a with-function, whose
    // lone(x): x may be instantiated, is not yet, and occurs once in all the indices
    // no plain data type (indexed, or computed)? That match may have solved a dot of the clause
    // of two equal spellings in a module a subscript, and the copy's index sorts it last)
    // read through, as for a record)
    // that call pass the projections). copy_of's refusals say where no copy is made.
    // that calls g): g and the copy would then call each other
    // that the type of an indexed or computed argument split on the way mentions: solved, maybe)
    // That would hold for a with-function or a private helper too; they are refused all the same)
    // the argument in question: the first that some clause matches inside a record's pattern;
    // the argument's type: the data type applied to its parameters (a one-clause name for it is
    // the calls, everywhere (g's own clauses included)
    // the candidates: with-functions, and where-helpers that are private to their clause; the
    // the clause that uncurrying yields is one antt refuses, and the hole is kept.
    // the constructors of a column's data type, each as a pattern over variables
    // the data type, read off the first clause's constructor
    // the entries that mention g, g itself aside
    // the field telescope at the record's parameters
    // the first way: bare variables, each its own
    // the functions whose argument list must stay; Some: why a helper-shaped one is not private
    // the matching pattern is a data constructor applied to variables (or a literal, or absurd)
    // the place's type in a case: 'forms' are the patterns the case gave the earlier arguments
    // the refusal reported is the first one from a candidate parent that itself uses g, so that
    // the report names a function with a visible connection to g; when no user of g is a
    // the second way: each pattern's constructor unifies; each one that no pattern has is refuted
    // the type: binder i must be the record applied to its parameters
    // The walk, twice (the doc comment says why): 'dry' only finds out whether the emitter gets
    // through every case; the second pass asks, in the emitter's order if it does, else ('raw') in
    // what stood after binder i: the record variable is the constructor applied to the fields
    // whatever its own copy of the name computes to
    // where matches_solvable can tell that antt's clause compiler will take the match: otherwise
    /// 'u , p , refl' on a value of 'Σ' ℕ (λ x → Σ' ℕ (λ _ → double x ≡ y))'.
    /// ('sect').
    /// a function that matches inside a record's pattern directly UNDER a data constructor's
    /// a function whose argument list must stay (other files may call it), and the new function
    /// a new function; all the new functions (those with a record taken apart are in 'split' too)
    /// and a definition of an anonymous section that the dump does not tell from a helper
    /// and that nothing outside their clause's where block uses are taken apart like
    /// anything else is not followed here (antt solves some of it: a side that computes, a bare
    /// Are these clauses (their patterns, a row each) an exact case tree in antt's own order: in
    /// argument on the equality's parameter side, with a sibling as the only caller ('entry'),
    /// at some clause's own patterns the type is no data type (or cannot be read there)
    /// beside the pair's constructor). Four sections' definitions that are not private and a helper
    /// block: the reason
    /// Call before changing the library's order, so that roll_back can restore it.
    /// clauses antt would refuse ('a = a' is never deleted)
    /// clauses in play together have a constructor's pattern at an argument in one and a variable
    /// constructor's own arguments taking its place as new columns; and where there is none, one
    /// every case the leftmost argument where EVERY row has a data constructor is split, its
    /// EVERY LATER ONE as hypotheses of the case, so a clash after it is never found
    /// fixtures/slips RecordReflWhere: where-helpers that match 'refl' inside a pair pattern
    /// fixtures/uncurry-left-alone: two private where-helpers that cannot be taken apart keep their
    /// fixtures/uncurry-with-k/WithK.agda under --with-K: two with-functions whose uncurried
    /// function_clauses does not). Every function that the pass takes apart in the fixtures must
    /// helper's shape included)
    /// holes, by their reasons; so do two functions that call themselves and 'half' (a variable
    /// in a NAMED where module (another file can name it) keep their argument lists through copies.
    /// in another, where the emitter cannot write them out: antt would get no exact case split
    /// in which order): this calls the emitter's own exact_clauses (unconditionally, which
    /// instantiated and occurs nowhere else in the indices takes 's'; or the same such constructor
    /// is impossible, and antt wants no clause for it
    /// it does not have the shape: an ordinary function, which another file may call
    /// it has a lifted helper's shape, but some use of it comes from outside that clause's where
    /// its patterns at the arguments AFTER the place (in the function as taken apart): the case
    /// matches_solvable follows a MODEL of emit/cover.rs (which clauses the emitter writes out, and
    /// on both sides, its arguments solved in turn
    /// pattern: it keeps its argument list and is left one clause for each constructor, which calls
    /// Puts the library back as it was at 'begin'.
    /// reach antt, after exact_clauses, as an exact case tree; else antt refuses it as no exact
    /// row is left and it has no data constructor and no literal (matches §4.5)? A record's pattern
    /// solved: a field of the constructor that has no value yet takes 't'; a variable that may be
    /// split, which the guard is there to foresee.
    /// such a function that has no helper's shape and whose clauses could not be moved, and why
    /// that has its clauses and takes the record's fields as separate arguments
    /// that holds a constructor or a literal is not followed: no.
    /// the built-in pair: known, but never taken apart here
    /// the candidates that are left as Agda has them, and why (a function that only has a private
    /// the cases could not be listed: more than 64, or an argument's constructors are not known
    /// the data type whose index equations agda2antt cannot tell that antt will solve
    /// The fixture's dump: half and its with-44, again and its with-64, each matching
    /// tree may split one of them before the place, which tells clauses apart
    /// two different constructors of one data type for which antt derives no_confusion: the case
    /// variable on the actual side, a cycle): where antt is stuck it leaves that equation AND
    /// whose record arguments were replaced by their fields, and how many records were taken apart
    /// with-functions, private where-helpers, copies ('copied') and new functions ('dispatched')
    /// with-functions: through a one-clause name for the pair (`×'`), with the helper's own
    /// Writes or adds the entry k. Any other write is not rolled back, and users does not see it.
    /// yes: lifted over that many of the clause's variables, its leading arguments
    Arg, ArgInfo, Binder, Clause, Defn, Entry, Pattern, QName, Sort, Term, Visibility,
    ArgInfo {
    at: usize,
    Branches,
    builtin: bool,
    c: &Clause,
    clash
    Clause {
    con: &QName,
    Conflict,
    const RECORD_REFL: &str = include_str!("../fixtures/slips/dumps/RecordRefl.dump");
    const WITH_K: &str = include_str!("../fixtures/uncurry-with-k/WithK.dump");
    copy.name = h.clone();
    crate::emit::clauses_refs(clauses, &mut todo);
    crate::emit::clauses_refs(clauses, &mut todo);
    ctx: Vec<&'a Pattern>,
    ctx_types: &[Rc<Term>],
    d: &QName,
    d: &QName,
    dargs: &Args,
    dargs: &Args,
    dots_forced: bool,
    dots_inside: bool,
    dots_inside: bool,
    eligible: &dyn Fn(usize) -> Option<usize>,
    eligible: &dyn Fn(usize) -> Option<usize>,
    eligible: &dyn Fn(usize) -> Option<usize>,
    eligible_param: &dyn Fn(usize) -> Option<usize>,
    eligible_param: &dyn Fn(usize) -> Option<usize>,
    else {
    else {
    entries: HashMap<QName, Option<Entry>>,
    enum Match {
    fields: &[Arg<QName>],
    fields: Vec<Arg<QName>>,
    fn a_field_at_two_indices_and_a_redex_over_a_field_keep_their_holes() {
    fn a_function_that_is_not_private_keeps_its_argument_list_and_a_copy_is_taken_apart() {
    fn a_where_helper_private_to_its_clause_is_taken_apart_like_a_with_function() {
    fn a_with_function_takes_the_fields_of_a_record_it_matches_inside_of_or_says_why_not() {
    fn actual(
    fn begin(&mut self) {
    fn binder_count(lib: &Library, q: &QName) -> usize {
    fn declared(
    fn every_function_the_pass_takes_apart_reaches_antt_as_an_exact_case_tree() {
    fn exact_for_antt(lib: &Library, rows: &[Vec<Pattern>]) -> bool {
    fn flat(p: &Pattern, recs: &HashMap<QName, Rec>) -> bool {
    fn in_pattern(p: &Pattern, g: &QName, d: usize, f: &mut dyn FnMut(&Args, usize)) {
    fn in_pattern(p: &Pattern, g: &QName, f: &mut dyn FnMut(&Args)) {
    fn matched(p: &Pattern, recs: &HashMap<QName, Rec>) -> bool {
    fn named(lib: &Library, last: &str) -> QName {
    fn one(p: &Pattern, t: &Rc<Term>, sigma: &mut [Option<Rc<Term>>]) -> Match {
    fn order_changes(&mut self) {
    fn pair_holds_more_than_variables(
    fn pattern(p: &Pattern, g: &QName, i: usize, fields: &[Arg<QName>], npars: usize) -> Pattern {
    fn roll_back(&mut self) {
    fn write(&mut self, k: QName, e: Entry) {
    for (f, ci, n) in owners {
    for (g, leading) in candidates {
    for (g, not_private) in public {
    for (h, copy) in made {
    for (i, b) in c.tel.iter().enumerate() {
    for (j, (a, _)) in fields.iter().enumerate() {
    for (p, (a, x)) in binders.iter().enumerate().skip(i + 1) {
    for (p, ty) in binders.iter().enumerate() {
    for (s, t) in rargs[pars.min(rargs.len())..].iter().zip(indices.iter()) {
    for (x, y) in a1.iter().zip(a2.iter()) {
    for _ in 0..4 {
    for _ in 0..4 {
    for _ in 0..4 {
    for b in &c.tel {
    for c in clauses {
    for dry in [true, false] {
    for e in lib.entries.values() {
    for f in &lib.order {
    for g in &lib.order {
    for k in &cons {
    for k in cons {
    for k in keys {
    for other in w
    for p in &c.pats {
    for p in &c.pats {
    for p in pats {
    fresh: &mut u64,
    fresh: &mut u64,
    g: &QName,
    g: &QName,
    g: &QName,
    g: &QName,
    g: &QName,
    g: &QName,
    i: usize,
    if !clauses
    if !dots_inside
    if !gm.ends_with("._") && !gm.contains("._.") {
    if !injective(lib, c1) || !injective(lib, c2) {
    if !keys.contains(g) {
    if a1.len() != a2.len() {
    if all_plain {
    if binders
    if binders
    if binders.len() < width {
    if binders.len() < width {
    if binders.len() <= i {
    if binders[i].0.info.mark().is_some() {
    if c1 != c2 {
    if cbinders.len() != rec.npars + n {
    if clash {
    if clauses
    if clauses.iter().any(|c| c.pats.len() != width) {
    if clauses.iter().any(|c| c.pats.len() != width) {
    if clauses.iter().any(|c| c.pats.len() > binders.len()) {
    if d2 != d || rargs.len() != dargs.len() || n < pars {
    if dbinders != pars {
    if i < leading {
    if let Defn::Function(cs) = &e.defn {
    if let Some(at) = w.lib.order.iter().position(|q| q == g) {
    if let Some(b) = &c.body {
    if let Some(b) = &c.body {
    if let Some(k) = cons.iter().find(|k| {
    if let Some(mut ge) = w.lib.entries.get(g).cloned() {
    if let Some(mut ge) = w.lib.entries.get(g).cloned() {
    if let Term::Var(v, vs) = s
    if let Term::Var(x, xs) = t
    if matches!(lib.entries.get(g).map(|e| &e.defn), Some(Defn::Function(cs))
    if n == 0 {
    if pats.iter().any(|p| matches!(p, Pattern::Lit(_))) {
    if rows.iter().any(|r| r.ctx.len() != n) {
    if short {
    if times > 0
    if wants_split(lib, g, recs) {
    Indices(QName),
    infos: &[ArgInfo],
    k: &QName,
    later: Vec<&'a Pattern>,
    later_types: &[Rc<Term>],
    leading: usize,
    leading: usize,
    leading: usize,
    let (params, indices) = dargs.split_at(pars.min(dargs.len()));
    let (pars, cons) = (*pars, cons.clone());
    let (Term::Con(c1, a1), Term::Con(c2, a2)) = (s, t) else {
    let absurd = pats.iter().any(|p| matches!(p, Pattern::Absurd(_)));
    let all = |xs: &Args, f: &mut dyn FnMut(&Args)| {
    let all = |xs: &Args, f: &mut dyn FnMut(&Args, usize)| {
    let all_plain = indices.iter().all(|ix| match &*ix.value {
    let any = |xs: &Args| xs.iter().any(|a| has_pattern_lambda(&a.value));
    let args = |xs: &Args| -> Args {
    let args = |xs: &Args| -> Args {
    let args = |xs: &Args| -> Args {
    let args = |xs: &Args| -> usize { xs.iter().map(|a| occurrences(&a.value, k)).sum() };
    let at = (0..width).find(|i| clauses.iter().any(|c| needs_split(&c.pats[*i].value, recs)));
    let at = lib.order.iter().position(|q| q == g);
    let at = |r: &Row<'_>, c: usize| -> Pattern {
    let con = clauses.iter().find_map(|c| match &c.pats[i].value {
    let constructors_at = |c: usize| -> Option<Vec<Pattern>> {
    let dargs = match &*at_i {
    let data = data.clone();
    let data_of = |c: &QName| match lib.entries.get(c).map(|e| &e.defn) {
    let Defn::Data { pars, .. } = &e.defn else {
    let Defn::Data { pars, cons } = &de.defn else {
    let Defn::Function(clauses) = &e.defn else {
    let Defn::Function(clauses) = &e.defn else {
    let Defn::Function(clauses) = &e.defn else {
    let Defn::Function(clauses) = &e.defn else {
    let dots_forced = |r: &Row<'_>| {
    let e = lib.entries.get(g).ok_or("it has no entry")?.clone();
    let e = lib.entries.get(g).ok_or("it has no entry")?.clone();
    let e = lib.entries.get(g)?;
    let fields: Vec<(Arg<Rc<Term>>, String)> = (0..n)
    let fields_q: Vec<Arg<QName>> = rec.fields.clone();
    let forward = Clause {
    let generic_plain = plain_data(lib, &head_unfolded(lib, ty));
    let gm = module_path(g);
    let go = |t: &Term| calls_projected(t, g, i, fields, npars);
    let go = |t: &Term| taken_apart(t, at, n, con, npars, infos);
    let go = |t: &Term| with_closed(t, depth, ctx);
    let h = QName {
    let indices = &dargs[pars.min(dargs.len())..];
    let infos: Vec<ArgInfo> = fields.iter().map(|(a, _)| a.info).collect();
    let is_con = |p: &Pattern| matches!(p, Pattern::Con(k, _) if !record_constructor(lib, k));
    let lib: &Library = w.lib;
    let lib: &Library = w.lib;
    let lib: &Library = w.lib;
    let lib: &Library = w.lib;
    let mut ask = |forms: &[Option<Pattern>],
    let mut at_i: Rc<Term> = binders[i].0.value.clone();
    let mut at_i: Rc<Term> = binders[i].0.value.clone();
    let mut binders: Vec<(Arg<Rc<Term>>, String)> = Vec::new();
    let mut binders: Vec<(Arg<Rc<Term>>, String)> = Vec::new();
    let mut binders: Vec<(Arg<Rc<Term>>, String)> = Vec::new();
    let mut binders: Vec<Rc<Term>> = Vec::new();
    let mut candidates: Vec<(QName, usize)> = Vec::new();
    let mut cbinders: Vec<(Arg<Rc<Term>>, String)> = Vec::new();
    let mut clash = false;
    let mut copy = e.clone();
    let mut ct: &Term = &ce.ty;
    let mut dbinders = 0;
    let mut first_refusal: Option<String> = None;
    let mut forward = Vec::new();
    let mut fresh = 0u64;
    let mut keys: Vec<QName> = w.users.any_order(g);
    let mut keys: Vec<usize> = Vec::new();
    let mut lone = |x: usize| {
    let mut made: Vec<(QName, Entry)> = Vec::new();
    let mut n = 0;
    let mut n = 0;
    let mut n = 0;
    let mut new_binders: Vec<(Arg<Rc<Term>>, String)> = binders[..i].to_vec();
    let mut out = HashMap::new();
    let mut owners: Vec<(&QName, usize, usize)> = Vec::new();
    let mut parts = Vec::new();
    let mut public: Vec<(QName, Option<String>)> = Vec::new();
    let mut raw = false;
    let mut report = Report::default();
    let mut seen: HashSet<QName> = HashSet::new();
    let mut seen: HashSet<QName> = HashSet::new();
    let mut seen: Vec<usize> = Vec::new();
    let mut seen: Vec<usize> = Vec::new();
    let mut short = false;
    let mut solved: Vec<usize> = Vec::new();
    let mut t = t.clone();
    let mut t: &Term = &de.ty;
    let mut t: &Term = &dty;
    let mut t: &Term = &e.ty;
    let mut t: &Term = &e.ty;
    let mut t: &Term = &e.ty;
    let mut t: &Term = &ke.ty;
    let mut t: Rc<Term> = e.ty.clone();
    let mut t: Rc<Term> = e.ty.clone();
    let mut times = 0;
    let mut todo: Vec<QName> = Vec::new();
    let mut todo: Vec<QName> = Vec::new();
    let mut used = Vec::new();
    let mut users_refusal: Option<String> = None;
    let mut w = Work {
    let n = c.tel.len();
    let n = ctx_types.len();
    let n = rec.fields.len();
    let new_clauses: Vec<Clause> = clauses
    let new_result = taken_apart(&result, binders.len() - i - 1, n, &con, rec.npars, &infos);
    let new_ty = new_binders
    let npars = rec.npars;
    let Pattern::Con(c0, _) = &clauses[0].pats[i].value else {
    let rargs = match &*at_i {
    let read = |forms: &[Option<Pattern>],
    let rec = &recs[&con];
    let recs = records(lib);
    let result = t;
    let result = t;
    let sigma: Vec<Rc<Term>> = dargs.iter().rev().map(|a| a.value.clone()).collect();
    let sigma: Vec<Rc<Term>> = rargs.iter().rev().map(|a| a.value.clone()).collect();
    let Some((Defn::Data { pars, cons }, dty)) =
    let Some((i, con)) = (0..width).find_map(|i| {
    let Some(ce) = lib.entries.get(&con) else {
    let Some(de) = lib.entries.get(data) else {
    let Some(Defn::Data { cons, .. }) = lib.entries.get(d).map(|e| &e.defn) else {
    let Some(Defn::DataCons { data, .. }) = lib.entries.get(c).map(|e| &e.defn) else {
    let Some(Defn::DataCons { data, .. }) = lib.entries.get(c0).map(|e| &e.defn) else {
    let Some(Defn::Function(clauses)) = lib.entries.get(f).map(|e| &e.defn) else {
    let Some(e) = lib.entries.get(d) else {
    let Some(e) = lib.entries.get(g) else {
    let Some(i) = (0..width).find(|i| clauses.iter().any(|c| under_at(&c.pats[*i].value, recs)))
    let Some(i) = at else {
    let Some(ke) = lib.entries.get(k) else {
    let Term::Def(d, _) = t else { return false };
    let Term::Def(d2, rargs) = t else {
    let under = |t: &Term| taken_apart(t, at + 1, n, con, npars, infos);
    let under = |t: &Term| with_closed(t, depth + 1, ctx);
    let users = Users::of_library(lib);
    let users: Vec<&QName> = users.iter().collect();
    let users: Vec<QName> = users
    let width = clauses.iter().map(|c| c.pats.len()).min().unwrap_or(0);
    let width = clauses.iter().map(|c| c.pats.len()).min().unwrap_or(0);
    let width = clauses.iter().map(|c| c.pats.len()).min().unwrap_or(0);
    let width = rows.iter().map(|r| r.later.len()).min().unwrap_or(0);
    let written_out = |c: usize, play: &[usize]| {
    lib: &'a mut Library,
    lib: &Library,
    lib: &Library,
    lib: &Library,
    lib: &Library,
    lib: &Library,
    lib: &Library,
    lone: &mut dyn FnMut(usize) -> bool,
    m: usize,
    match (p, q) {
    match at {
    match p {
    match p {
    match p {
    match t {
    match t {
    match t {
    match t {
    match t {
    match t {
    match t {
    match users_refusal.or(first_refusal) {
    matches!(lib.entries.get(g).map(|e| &e.defn), Some(Defn::Function(cs))
    matches!(lib.entries.get(g).map(|e| &e.defn), Some(Defn::Function(cs))
    matches!(lib.entries.get(k).map(|e| &e.defn), Some(Defn::DataCons { data, .. })
    matches!(p, Pattern::Con(c, ps) if !recs.contains_key(c)
    Mixed,
    n == *pars
    n == *pars
    n: usize,
    needs_split(p, recs)
    new_binders.extend(fields);
    next: &mut usize,
    No(String),
    None
    None
    NotAHelper,
    npars: usize,
    npars: usize,
    npars: usize,
    Ok(())
    Ok(h)
    Ok(parts)
    Ok(times)
    Ok(true)
    order: Option<Vec<QName>>,
    out
    owners.sort_by_key(|(_, _, n)| std::cmp::Reverse(*n));
    p: &Pattern,
    pars: usize,
    pars: usize,
    Pass,
    pat: &'a Pattern,
    pats: &[&Pattern],
    pub copied: Vec<(QName, QName)>,
    pub declined: Vec<(QName, String)>,
    pub dispatched: Vec<(QName, Vec<QName>)>,
    pub fn lines(&self) -> Vec<String> {
    pub kept: Vec<(QName, String)>,
    pub split: Vec<(QName, usize)>,
    record: QName,
    recs: &HashMap<QName, Rec>,
    recs: &HashMap<QName, Rec>,
    recs: &HashMap<QName, Rec>,
    recs: &HashMap<QName, Rec>,
    recs: &HashMap<QName, Rec>,
    report
    rows: &[Row<'_>],
    s: &Term,
    Step::Pass
    struct Decl<'a> {
    Stuck,
    t
    t: &Term,
    t: &Term,
    taken: &mut Vec<usize>,
    taken: &mut Vec<usize>,
    taken: &mut Vec<usize>,
    true
    ty: &Rc<Term>,
    Type,
    undo: Option<Undo>,
    use crate::lifted::{
    use super::*;
    used: &mut Vec<usize>,
    users: Users,
    vars_forced: bool,
    visit_calls(&e.ty, g, f);
    w.order_changes();
    w.order_changes();
    w.write(h.clone(), copy);
    w: &mut Work<'_>,
    w: &mut Work<'_>,
    w: &mut Work<'_>,
    w: &mut Work<'_>,
    while let Some(q) = todo.pop() {
    while let Some(q) = todo.pop() {
    while let Term::Pi(_, _, b) = t {
    while let Term::Pi(_, _, b) = t {
    while let Term::Pi(_, _, b) = t {
    while let Term::Pi(_, _, b) = t {
    while let Term::Pi(a, _, b) = t {
    while let Term::Pi(a, x, b) = &*t {
    while let Term::Pi(a, x, b) = &*t {
    while let Term::Pi(a, x, b) = ct {
    while let Term::Pi(a, x, b) = t {
    while split_once(w, g, recs, leading, dots_inside)? {
    why.strip_suffix(ADVICE)
    x.info.visibility != Visibility::Visible
    Yes(usize),
    {
    {
    {
    {
    {
    {
    {
    {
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
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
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
    }) else {
    }) {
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
#[cfg(test)]
#[derive(Default)]
#[derive(Default)]
) -> bool {
) -> bool {
) -> Clause {
) -> Option<String> {
) -> Option<Term> {
) -> Result<(), Unsolvable> {
) -> Result<bool, String> {
) -> Result<QName, String> {
) -> Result<usize, String> {
) -> Result<Vec<QName>, String> {
) -> Step {
) -> Term {
// (emit/decl.rs sigma_split), so this pass takes no built-in pair apart; its pattern inside a
// Agda's built-in pair: the emitter takes a match inside it apart itself, for any function
// Copyright 2026 Anthropic PBC
// record pattern does not make the pass take the record apart, and may hold variables only.
// SPDX-License-Identifier: Apache-2.0
//!
//!
//!
//! (see the guard in split_once).
//! Agda lets a clause match inside a record: '… | u , p , refl' on a value of a declared record
//! Any other function keeps its argument list, since another file may call it (one that only has
//! change: this pass gives it the record's FIELDS as separate arguments and makes its calls pass
//! clause has no constructor pattern there, and where antt would not take the resulting match
//! clause, of a copy of it where other files may call it.
//! constructor patterns in clauses. Where every component is a variable the emitter prints one
//! It leaves such a function as Agda has it (and its clause a hole) where the type shows the
//! left one clause that calls the copy with the projections (copy_of's refusals say where none is
//! made; a copy can still end as a hole for a reason of the emitter's). A record's pattern directly
//! own clause's where block uses is as private (private_helper), so the signature of either may
//! record neither itself nor under a one-clause name for it ('A × B = Σ A (λ _ → B)'), where a
//! record_pattern_vars); 'refl' cannot be read so, because it refines the clause's other
//! such a helper's shape included): a COPY of its entry is taken apart instead, and the function is
//! the projections. The clause is then an ordinary one, 'with-N … u p refl = …'.
//! type, or 'entry ._ ._ (x , y , refl , refl) = …' in a 'where' block. antt's records have no
//! Uncurrying the record argument of a function: of the function itself where it is private to one
//! under a data constructor's pattern: dispatch_on. The built-in Σ: emit/decl.rs sigma_split.
//! variable for the record and reads the components by projections (emit/decl.rs,
//! variables. A with-function is Agda's own auxiliary, and a where-helper that nothing outside its
///
///
///
/// 'eligible' accepts, if the declared one mentions no field or the variable occurs nowhere else
/// 'eligible' and 'eligible_param' map a variable to the caller's key for it, or None if it may
/// 'f args' for a function by clauses: the body of the first clause that matches, at the matched
/// 'module _ (…) where' section that is used so passes too: nothing in a dump tells the two apart.
/// 't' with argument i of every call of 'g' replaced by its projections.
/// 't' with its head unfolded while it is a name that computes at these arguments: a one-clause
/// 't', which stands under 'at' binders after the matched variable's, with that variable replaced
/// 't', which stands under 'depth' local binders inside a context of ctx.len() binders, with each
/// ('later_types': those of the arguments after it, of which only the head is read).
/// (c fields) args = g-c args fields args'. Ok: the new functions. Err: why not; nothing written.
/// A constructor's own parameters stand among its arguments as hidden 'unknown's (Agda drops
/// A dot pattern inside such a record pattern (nested ones included): a match at another argument
/// A pattern as the term it matches, for reading a type at a clause's own patterns: a data
/// A reason without that sentence at its end.
/// alternatives, so each pattern is solved on its own; the keys of all the variables instantiated
/// an argument all along). Every argument that some clause matches (a data constructor, a literal
/// and 'D7 (id k) k' against 'D7 a a' both leave antt 'a = a'; telling the harmless mentions apart
/// and all or nothing: else every clause reaches antt as it is. So a first pass finds out whether
/// and dropped from 'taken', so the caller never sees one. antt binds them where it splits that
/// and the same constructor on both sides, argument by argument, where antt derives injectivity
/// antt derives injectivity and disjointness (no_confusion) for the constructors of a data type
/// antt solves y ≔ double x, matches §7.7); else equal constructors argument by argument;
/// antt takes clauses only as an exact case tree. emit/cover.rs writes Agda's first-match clauses
/// antt's own (the leftmost argument where EVERY clause in play has a constructor; none, while the
/// are added to 'taken'.
/// argument first), or the clause tried has a dot, a literal or an absurd pattern.
/// argument that is no constructor (whatever a later clause would do: antt's case tree may ask that
/// argument, so one may be instantiated once like a variable of the type (matches_solvable).
/// at its own argument i: each constructor c of that data type gets a new function before g (g's
/// bare variable that 'eligible' accepts; where it is no bare variable, the actual PARAMETER a
/// bare variable that 'eligible_param' accepts and the index does not mention ('y ≡ double x':
/// before an argument of an indexed or computed type was split.
/// before it (binder 0 first), its pattern there, and its patterns after it. Rows stand in the
/// by the constructor applied to its n field variables, which take its place.
/// calls are looked for only there. undo holds what roll_back puts back: what the entries written
/// clause it is a where-helper of, which stay as they are.
/// clause standing under d binders has telescope entry i under d + i, patterns and body under
/// clause's where block? Then the dumps at hand hold every use of it, as they do of a
/// clauses for c, c's fields in place of argument i), and g is left one clause for each c, 'g args
/// clauses make at one argument of type 'D params indices' ('pats': the patterns there of the
/// clauses that meet this match together).
/// clauses' order.
/// clauses, placed before g, while g is left one clause, 'g args = copy args'. Err: why not.
/// compared with the actual index ('refl : x ≡ x' against 'just v ≡ just y'): the actual index a
/// constructor applied (its type's parameters first, hidden and unknown), a literal, a fresh RIGID
/// constructor of D. A literal is a refusal. A
/// context binder that has a form in 'ctx' replaced by it (ctx[p] is binder p, the first first;
/// d + n (so that with d = 0 telescope position t is Var(D - 1 - t) at any depth D).
/// data constructor's pattern that is one of g's own arguments?
/// declared index that is a field of the constructor takes the actual one as its value, if the
/// Does 't' mention variable x nowhere, or is it that bare variable?
/// Either every index is a bare variable that 'eligible' accepts, each a different one: then
/// emit/cover.rs writes no first-match clauses out.)
/// every constructor of D unifies by substitution (matches §10.1, rule 2), whatever the patterns are.
/// every constructor; only at a plain data type and where no clause in play has a dot or a literal,
/// field's pattern is a variable or a dot and the field has taken no value yet; otherwise that
/// first clause has constructors left, is Mixed). Where a case comes to the place, the type is read
/// FIRST clause in play has a constructor, and writes each clause with a variable there out for
/// For each entry written since begin, what it held before (None: it did not exist), and the
/// for it: a constructor of a data type that has no indices and no path constructor, not a
/// forces that field, and antt would have to equate a projection with it.
/// g has crate::lifted::prefix_shape against a clause of f that binds n > 0 variables; every
/// g keeps its argument list and has a record's pattern directly under a data constructor's pattern
/// halfway would keep its hole for nothing: on Err the caller restores the library. Ok: how many
/// Has some clause of g a record pattern that needs taking apart (needs_split) DIRECTLY under a
/// Has some clause of g such a record pattern (needs_split) among its patterns?
/// head first as antt works them, its index equations come to a clash before any of them is
/// How often does de Bruijn variable k occur free in t? (Term::mentions says whether; a pattern
/// in the indices (coarser than the danger, which is a field whose value mentions it: 'D7 k (id k)'
/// Is 't' a data type without indices applied to its parameters? (At an indexed or computed type
/// is a refusal. For any other declared index: an actual index that is a bare variable that
/// Is g a where-helper that Agda lifted over one clause of a function f, used only inside that
/// is left alone, with the reason. 'leading': g's first arguments that are the variables of the
/// is left), then checks the function as a whole. All or nothing, since a function taken apart
/// is not one (its type's entry is a record, not a data type).
/// Is such a record pattern (needs_split) anywhere inside this pattern, under data constructors
/// Is the constructor k of 'D params indices' impossible at those indices for antt, which works
/// Is this a record constructor's pattern with a data constructor, a literal or an absurd
/// lambda counts as one occurrence if it mentions it at all.)
/// library's order as it was, if it has changed.
/// Makes the copy of a function whose argument list must stay: a new entry with g's type and
/// may be instantiated once over all such arguments, if it is bound before the argument and the
/// May one argument meet both patterns: a variable, a dot or an absurd pattern on either side, or
/// mention of g is a call that passes those variables first, from that clause, from g itself,
/// name (lifted::unfold_name) or a function by clauses (unfold_by_clauses); four steps at most.
/// named in an anonymous module under f's module (or, a helper of a helper, in the one f is in);
/// no argument has the record's constructor pattern in every clause. Err: there is one and it
/// not be instantiated here (through an index, and through a parameter). The clauses are
/// One clause's match at the component or argument in question: its patterns at the binders
/// one for an absurd pattern. None for a record's constructor or a projection.
/// or an absurd pattern, at the top or inside a record's or pair's pattern) must be matched at
/// Or every pattern's own constructor has declared indices that unify with the actual ones by the
/// or from another function of that shape against the same clause. A definition of an anonymous
/// out as Agda's coverage checker splits them: in a case it splits the leftmost argument where the
/// params do not mention it); and no clause may have more patterns than the type has binders.
/// pattern among its components (those of record patterns nested in it included)?
/// pattern's variables become variables from RIGID on: above every binder of the function's type,
/// pattern, a dot that another match of the clause may have solved, and a variable of a form made
/// per-record guard cannot see two records, a built-in pair beside them, nor a 'refl' that was
/// record's.
/// records were taken apart.
/// since the last begin held before.
/// Some: the reason to leave g alone.
/// steps of matches §7.4 below, and every constructor of D that NO pattern has is 'refuted': worked
/// stuck, so antt wants no clause for it. Where some pattern is absurd, that is every
/// Take apart the first record argument of g that some clause matches inside of. Ok(false):
/// Takes apart every record argument of g that some clause matches inside (split_once until none
/// telescope (D's parameters, then its m fields); 't' is the actual side.
/// the binders stay, so no index moves; a form's own RIGID variables are no binders).
/// the constructor's type) and its fields.
/// the emitter gets through; the second walks the cases in the emitter's order if it does, else in
/// The function as it stands after its records were taken apart, checked as a whole (the
/// The guard for the matches that the clauses make at one component or argument (the PLACE) of
/// the index equations head first: does it come to a Conflict before anything is Stuck? antt then
/// The library while the pass rewrites it. users says which entries mention a function, so its
/// the same constructor (or literal) with arguments that may?
/// the top only, by constructors whose own arguments are variables or dot patterns, and have a
/// them): equal by typing.
/// too? The pass reaches only the ones that are a candidate's own arguments.
/// True if agda2antt can tell that antt's clause compiler will take the matches that the
/// type that matches_solvable accepts, read case by case at the clauses' own patterns (a variable
/// unfolded, and indices_solvable is asked about the constructor patterns of the clauses in play;
/// unification (matches §7). refute_step's 's' is the declared side, in the constructor's own
/// values, applied to the arguments left over. None where a constructor's pattern meets an
/// variable for a variable (FORCED if 'vars_forced') or a dot (FORCED if 'dots_forced'), a FORCED
/// visit_calls with the number of binders between the root and each call: 'd' at the root. A
/// wants no clause for k.
/// What is known of a record's constructor: the record's name, its parameter count (read off
/// What may not be instantiated becomes a variable from FORCED on: an absurd pattern inside such a
/// What most refusals end with; a line that joins two reasons says it once, at its end.
/// What one index equation of a constructor that no clause matches comes to under antt's
/// where a clause takes a case with an absurd pattern at the place, about that pattern alone.
/// Where a clause's own pattern is put in place of the argument it matches (open_form), the
/// Whether a function is a where-helper private to one clause (private_helper).
/// Why matches_solvable said no.
/// with the case's forms in place of the earlier binders (open_form, with_closed), its head
/// with-function, and its argument list is the converter's to change. Yes(n) needs all of: g is
/// without indices and without path constructors (matches §7.7, §7.3); a record's constructor
/// would take an occurs check); a parameter of D on the declared side, whose actual value is then
/// written type 'ty', in the context of the binders before it, whose types are 'ctx_types'
const ADVICE: &str = "Fill the hole by hand or with an override file (README, 'The port tree')";
const FORCED: usize = 1 << 41;
const RIGID: usize = 1 << 40;
enum Private {
enum Step {
enum Unsolvable {
fn calls_projected(t: &Term, g: &QName, i: usize, fields: &[Arg<QName>], npars: usize) -> Term {
fn clause_projected(
fn compatible(p: &Pattern, q: &Pattern) -> bool {
fn copy_of(
fn dispatch_on(
fn dropped_parameter(x: &Arg<Rc<Term>>, y: &Arg<Rc<Term>>) -> bool {
fn has_dot_inside(p: &Pattern, recs: &HashMap<QName, Rec>) -> bool {
fn has_pattern_lambda(t: &Term) -> bool {
fn head_unfolded(lib: &Library, t: &Rc<Term>) -> Rc<Term> {
fn hidden_info() -> ArgInfo {
fn indices_solvable(
fn injective(lib: &Library, c: &QName) -> bool {
fn matches_solvable(
fn needs_split(p: &Pattern, recs: &HashMap<QName, Rec>) -> bool {
fn needs_split_deep(p: &Pattern, recs: &HashMap<QName, Rec>) -> bool {
fn occurrences(t: &Term, k: usize) -> usize {
fn only_as_itself(t: &Term, x: usize) -> bool {
fn open_form(
fn plain_data(lib: &Library, t: &Term) -> bool {
fn private_helper(lib: &Library, users: &Users, g: &QName) -> Private {
fn record_constructor(lib: &Library, k: &QName) -> bool {
fn records(lib: &Library) -> HashMap<QName, Rec> {
fn refute_step(
fn refuted(
fn split_once(
fn take_apart_all(
fn taken_apart(
fn under_at(p: &Pattern, recs: &HashMap<QName, Rec>) -> bool {
fn unfold_by_clauses(lib: &Library, f: &QName, args: &Args) -> Option<Term> {
fn visit_calls(t: &Term, g: &QName, f: &mut dyn FnMut(&Args)) {
fn visit_calls_clause(c: &Clause, g: &QName, f: &mut dyn FnMut(&Args)) {
fn visit_calls_clause_depth(c: &Clause, g: &QName, d: usize, f: &mut dyn FnMut(&Args, usize)) {
fn visit_calls_depth(t: &Term, g: &QName, d: usize, f: &mut dyn FnMut(&Args, usize)) {
fn visit_calls_entry(e: &crate::syntax::Entry, g: &QName, f: &mut dyn FnMut(&Args)) {
fn wants_split(lib: &Library, g: &QName, recs: &HashMap<QName, Rec>) -> bool {
fn wants_split_under(lib: &Library, g: &QName, recs: &HashMap<QName, Rec>) -> bool {
fn whole_function_check(
fn with_closed(t: &Term, depth: usize, ctx: &[Option<Term>]) -> Term {
fn without_advice(why: &str) -> &str {
impl Report {
impl Work<'_> {
mod tests {
pub fn apply(lib: &mut Library) -> Report {
pub struct Report {
struct Rec {
struct Row<'a> {
struct Undo {
struct Work<'a> {
type Args = Vec<Arg<Rc<Term>>>;
use crate::emit::Library;
use crate::emit::SIGMA as BUILTIN_SIGMA;
use crate::syntax::{
use crate::users::Users;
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
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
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
