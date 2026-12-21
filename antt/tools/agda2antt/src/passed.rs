



















































                            info: a.info,
                            info: a.info,
                            name: b.name.clone(),
                            name: b.name.clone(),
                            ty: Rc::new(db::subst(&b.ty, j, &sigma)),
                            ty: Rc::new(f(&b.ty)),
                            value: pattern(&a.value, f),
                            value: pattern(&a.value, moved, dot),
                        "it is an argument of something whose type, as written, shows no argument there but {}",
                        "the λ's type, as written, is no function type but {}",
                        && matches!(&c.pats[args.len()].value, Pattern::Proj(g) if g == f)
                        .any(|f| f != p && !found.contains(f))
                        .any_order(h)
                        .collect(),
                        .collect(),
                        .collect(),
                        .collect(),
                        .iter()
                        .map(|(j, b)| Binder {
                        .map(|a| Arg {
                        .map(|a| Arg {
                        .map(|b| Binder {
                        head_of(&ty)
                        head_of(&ty)
                        info: a.info,
                        return None;
                        return None;
                        value: pattern(&a.value, f),
                        })
                        })
                        })
                        })
                    "a call in {} stands inside a pattern-matching λ",
                    "the helper {} and another helper call each other, so neither can be given its arguments first",
                    "{}",
                    && h == g
                    && users
                    &around[o - n].0
                    &c.tel[o].name
                    (Err(why.clone()), Err(why))
                    (Err(why.clone()), Err(why))
                    (Ok((*dom.value).clone()), Ok(db::inst(&cod, &a.value)))
                    (ps.iter())
                    );
                    );
                    ..c.clone()
                    .collect(),
                    .find(|j| *m == mark(*j))
                    .map(|a| Arg {
                    .map(|j| Term::Var(under + scope + k - 1 - (q + j), own.clone())),
                    // (not mentioned: 'own' is closed under the types' mentions)
                    _ if at < q => Term::Var(bound + q - 1 - at, Vec::new()),
                    assert!(!users.mentions(&h, p), "{module}: {} in {}", p.text, h.text);
                    body: (c.body.as_ref()).map(|b| Rc::new(db::subst(b, c.tel.len() - m, &sigma))),
                    body: c.body.as_ref().map(|b| Rc::new(f(b))),
                    body: c.body.as_ref().map(|b| Rc::new(in_place(b))),
                    c.clone(),
                    c.pats.len() == args.len() + 1
                    db::subst(&r.call, 0, &sigma),
                    db::subst(&r.ty, 0, &sigma),
                    fewest.set(fewest.get().min(args.len()));
                    g.text
                    g.text
                    info: a.info,
                    info: a.info,
                    info: a.info,
                    info: VISIBLE,
                    info: VISIBLE,
                    let mut out = each(&xs[..=k], ty, around)?;
                    let Pattern::Var(x) = pat.value else {
                    let Term::Pi(_, _, cod) = function_type(cx.lib, ty) else {
                    let why = format!(
                    let why = format!(
                    None => Term::Unknown,
                    out.extend(each(&xs[k + 1..], Ok(rest), around)?);
                    pats: (c.pats.iter())
                    pats: vec![c.pats[m].clone()],
                    q.text
                    return None;
                    return None;
                    return None;
                    same_entry(&before.entries[&q], &after.entries[&q]) && after.order.contains(&q),
                    sigma[x] = Some(a.value.clone());
                    Some(j) => Term::Var(bound - 1 - j, Vec::new()),
                    tel: (c.tel.iter())
                    tel: (c.tel[m..].iter().enumerate())
                    Term::Def(f.clone(), out)
                    Term::Pi(dom.clone(), x.clone(), Rc::new(acc))
                    ty = db::inst(&cod, &a.value);
                    value,
                    value,
                    value: Rc::new(db::shift(&a.value, (r - s) as isize, 0)),
                    value: Rc::new(take_out(cx, c, &a.value, nowhere(), around, recs)?),
                    value: Rc::new(take_out(cx, c, &xs[i].value, nowhere(), around, recs)?),
                    })
                    };
                    };
                !crate::withs::is_with_function(h)
                "a call in {} has the variable '{}', which {} binds itself, as argument {} of {}, which matches on that argument: the variable is no part of the pattern of the clause that the call would be made in",
                "a call in {} passes more arguments than {}'s type shows",
                "a call in {}, or the type of a variable in it, mentions the variable '{}', {what}",
                "an interval variable, a face's proof, a partial element or an element of an extension type: antt writes those in ways of their own",
                "where- and with-functions that called the function they belong to: antt has no recursion through a helper, so each such call is now made in that function's own clause and passed to the helper as an extra argument ('rec', or 'rec1', 'rec2', … where there are several; primed where the helper has an argument of that name), a function of the helper's own variables that the call mentions. Their argument lists differ from Agda's. In parentheses, the number of extra arguments: {}",
                "where-definitions that only named a recursive call, and are gone: the call is written wherever the name stood: {}",
                "which a λ around the call binds: the dump holds no type for it, it is not simply an argument of the call, and the λ's own type is not at hand ({why})"
                "with-functions that called the function they belong to, and are gone: the match on the one value is written as 'elim e [ … ]' in the clause that has the 'with', and the calls stand in its cases: {}",
                "{module}: {:?}",
                "{} is called by its own where- or with-functions, and a call could not be moved into its clause, so the group stays holes (fill them by hand in an override, or change the Agda so that the call stands in the function's own clause): {why}",
                "{}: {said}",
                && !(i + 1..pb.len()).any(|j| pb[j].0.value.mentions(j - i - 1))
                && (users.mentions(h, p) || back.iter().any(|k| users.mentions(h, k)))
                && let Some(ty) = field_type(cx, f, &xs[k]) =>
                && pb[i].0.info.relevant
                && special(&pb[i].0.value).is_none()
                &*p.text == parent && said.contains(why),
                &helpers,
                &mut report,
                &mut saved,
                &mut users,
                &p,
                (*c.tel[o].ty).clone()
                (ps.iter())
                (q == p).then(|| db::apply(&body, &xs[k + 1..]))
                )),
                ));
                ));
                ),
                );
                .any(|c| matches!(c.pats.get(i), Some(a) if !matches!(a.value, Pattern::Var(_) | Pattern::Absurd(_))))
                .any(|x| *d.text == *format!("Agda.Primitive.Cubical.{x}"))
                .collect(),
                .collect(),
                .collect(),
                .collect();
                .collect();
                .collect();
                .filter(|(x, _)| x.starts_with("rec"))
                .iter()
                .join(format!("fixtures/{fixture}/dumps/{module}.dump"));
                .map(|(a, s)| Arg {
                .map(|(g, n)| format!("{} ({n})", g.text))
                .map(|c| Clause {
                .map(|c| Clause {
                .map(|c| Clause {
                .ok_or_else(|| format!("it is an argument of {}, which no dump holds", f.text));
                _ => None,
                _ => None,
                Arg {
                Arg {
                around[o - n].1.clone()
                around[o - n].1.clone().ok()?
                assert!(
                body
                break;
                c.clone(),
                call: r.call.clone(),
                continue;
                db::subst(&rest, 0, &sigma)
                differ[i] |= it.is_none() || seen[i].is_some_and(|other| other != it);
                Err(why) => (Err(why.clone()), Err(why)),
                Err(why) => (Err(why.clone()), Err(why)),
                for (pat, a) in own.pats.iter().zip(args) {
                for a in &xs[k + 1..] {
                for h in helpers_of(&lib, &users, p) {
                format!("{name}{}", i + 1)
                g.text,
                g.text,
                g.text,
                g.text, p.text
                given.push(Arg {
                given.push(Arg {
                i + 1,
                if let Term::Def(h, args) = t
                if o < n {
                info: a.info,
                info: a.info,
                info: VISIBLE,
                info: VISIBLE,
                info: VISIBLE,
                let at = over - 1 - i;
                let body = db::subst(own.body.as_ref()?, 0, &sigma);
                let body = unfold_name(lib, h, args);
                let crate::syntax::Principal::At(k) = lib.entries.get(f)?.principal else {
                let it = crate::lift::bare(&a.value, c.tel.len(), call.depth).filter(|at| *at < q);
                let mut sigma: Vec<Option<Rc<Term>>> = vec![None; own.tel.len()];
                let own = (clauses_of(lib, p)?.iter()).find(|c| {
                let rest = (gb[sigma.len()..].iter().rev()).fold(gres.clone(), |acc, (dom, x)| {
                let sigma: Vec<Rc<Term>> = sigma.into_iter().collect::<Option<_>>()?;
                let Term::Def(f, xs) = t else { return None };
                let Term::Def(q, args) = &*xs.get(k)?.value else {
                let Term::Pi(_, _, cod) = function_type(cx.lib, ty) else {
                lib,
                lib.entries.remove(q)
                lib.order.retain(|o| o != q);
                name.clone()
                name_of(o)
                names.join(", ")
                names.join(", ")
                names.join(", ")
                None
                None => lib.entries.remove(&q),
                None => Term::Def(f.clone(), each(xs, ty, around)?),
                Ok((*c.tel[o].ty).clone())
                Ok(Term::Pi(dom, _, cod)) => (Ok((*dom.value).clone()), Ok((*cod).clone())),
                Ok(Term::Pi(dom, _, cod)) => {
                Ok(ty) => {
                Ok(ty) => {
                other => other.clone(),
                p.text
                p.text
                p.text
                panic!("a call: {call:?}")
                panic!("a constructor")
                panic!("a function: {:?}", args[at].value)
                panic!("one call")
                panic!("{module}: {:?}", report.declined)
                Pattern::Absurd(x) => Pattern::Absurd(moved(*x)),
                Pattern::Con(c, ps) => Pattern::Con(
                Pattern::Dot(t) => Pattern::Dot(Rc::new(dot(t))),
                Pattern::Var(x) => Pattern::Var(moved(*x)),
                Pattern::Var(x) => Some(Rc::new(Term::Var(x, Vec::new()))),
                q + j,
                Rc::new(b?),
                Rc::new(match bound_here[..bound].iter().position(|o| *o == at) {
                read_off,
                report.declined
                report.declined.is_empty(),
                return Err(format!(
                return Err(format!(
                return None;
                return None;
                return None;
                return said("whose type mentions a variable bound after it");
                seen[i] = Some(it);
                self.order.get_or_insert_with(|| lib.order.clone());
                short.set(short.get() || body.is_none());
                Some((k, rest)) => {
                Some(e) => lib.entries.insert(q.clone(), e),
                Some(ty)
                Term::Meta(m, own) => (0..k)
                todo.push(h.clone());
                todo.push(o2);
                ty = db::inst(&cod, &a.value);
                ty: r.ty.clone(),
                value: dom,
                value: pattern(&a.value, &moved, &dot),
                value: Rc::new(supplied(
                value: Rc::new(take_out(cx, c, &a.value, dom, around, recs)?),
                value: Rc::new(Term::Var(scope - 1 - o, Vec::new())),
                visit(h, users, helpers, state, out)?;
                x.clone(),
                {
                |c: &Clause| matches!(c.pats.get(i), Some(a) if matches!(a.value, Pattern::Var(_)));
                || &*d.text == "Agda.Builtin.Cubical.Sub.Sub" =>
                || placed_in_where_of(h, &f);
                || placed_in_where_of(h, p)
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
                });
                });
                })?;
                },
                },
                },
                };
                };
                };
            !back.contains(*h)
            "agda2antt's own check failed on {}: with the calls put back, it does not read as it did (a fault in src/passed.rs, please report it)",
            "binds itself",
            "the helper {} calls {} and also calls itself: the converter does not pass a call on through a helper's own recursion",
            "with-named-type",
            "WithNamedType",
            "WithNamedType.deep",
            "{modules} dumps, {groups} helpers rewritten"
            "{text}"
            "{text}"
            "{} still mentions {} afterward: in the type of one of its leading arguments, before which no new argument can stand, in the type of a field that would be passed, or in the type that the converter wrote for a new argument",
            && (user == p || in_place.contains(user))
            && cx.matched.get(i) == Some(&true)
            && matches!(c.body.as_deref(), Some(Term::Def(f, _)) if f == p))
            && plain_with(lib, h)
            &around[o - n].0
            &c.tel[o].name
            &db::shift(t, k as isize, scope - q),
            &general[o - scope].1
            &|t, under| match t {
            (Defn::Function(x), Defn::Function(y)) => x == y,
            (pcs.iter())
            (Some(old), Some(b)) => Some(Rc::new(checked(old, placed(b, n), n)?)),
            (written.iter())
            )
            )
            )
            ))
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
            );
            .cloned();
            .collect()
            .collect()
            .collect();
            .collect();
            .collect();
            .collect();
            .err();
            .find(|h| {
            .join(format!("fixtures/{fixture}/dumps/{module}.dump"));
            .map(|(dom, x)| (x, matches!(&*dom.value, Term::Pi(..))))
            .map(|a| Arg {
            .map(|i| {
            .map(|o| Arg {
            .map(|p| match p.value {
            .map(|r| Rec {
            .map(|sigma| {
            .ok_or_else(|| "a pattern of the clause is no plain variable".to_string());
            // (a variable's type is stated over the variables before it)
            // (an argument at a place made general stays here, and may hold a call itself)
            0,
            ["l", "r", "a", "X", "rec1", "rec2"]
            _ => None,
            _ => None,
            _ => Term::Unknown,
            _ => true,
            all.set(all.get() + 1);
            Arg {
            around.pop();
            around.pop();
            around.push((x.clone(), dom));
            around.push((x.clone(), Ok((*a.value).clone())));
            assert!(
            assert!(
            assert!(group.len() > 1);
            assert!(k.text.ends_with(constructor), "{}", k.text);
            assert_eq!(*f, count);
            assert_eq!(*xs[1].value, Term::Var(0, Vec::new()));
            assert_eq!(c.tel[on].name, tree);
            assert_eq!(c.tel[on].name, tree);
            assert_eq!(recs, [("rec".to_string(), true)], "{helper}");
            binders(&lib, last).into_iter().map(|(x, _)| x).collect()
            body: None,
            c.tel.len() == m + ps.len() && ps.iter().all(|a| matches!(a.value, Pattern::Var(_)))
            continue;
            continue;
            continue;
            crate::lift::apply(&mut before, &reordered.partly);
            crate::lift::calls(b, p, 0, &mut found);
            crate::lift::calls(case.body.as_ref().unwrap(), &spine_fn, 0, &mut found);
            crate::users::heads_of_term(t, &mut heads);
            cs.iter()
            cs.iter().all(plain)
            declined = group(
            dot: &dyn Fn(&Term) -> Term,
            Err(format!(
            f.clone(),
            for (i, a) in call.args.iter().enumerate().take(general.len()) {
            for a in &xs[k + 1..] {
            for a in xs {
            for i in general {
            for p in &lib.order {
            for q in group {
            full.set(full.get() + 1);
            g.text
            g.text, p.text
            general.push((i, x.clone()));
            gone.push(h);
            group.push(p.clone());
            groups += report.matched_in_place.len();
            groups += report.passed.len() + report.written_out.len();
            h.text, p.text
            head = rest;
            if ["I", "IsOne", "Partial", "PartialP"]
            if args.len() <= m {
            if declined.is_none() {
            if f != g {
            if f != h {
            if h != g && users.mentions(g, h) {
            if heads.contains(p) {
            if helper && h != p && clauses_of(lib, h).is_some() && found.insert(h.clone()) {
            if k == 1 {
            if let Some(k) = field_of_a_call(cx, f, xs)
            if o2 < scope && own.insert(o2) {
            if o2 >= o {
            in_place.push(h.clone());
            info: VISIBLE,
            left.push(h.clone());
            let (after, report) = passed(fixture, module);
            let (dom, cod) = match expected.map(|ty| function_type(cx.lib, ty)) {
            let (dom, rest) = match head.map(|ty| function_type(cx.lib, ty)) {
            let (j, own, _) = abstracted(cx, c, &field, Some(ty), around, recs)?;
            let (j, own, _) = abstracted(cx, c, &xs[0].value, ty, around, recs)?;
            let (j, own, general) = abstracted(cx, c, t, None, around, recs)?;
            let (lib, report) = passed("slips", module);
            let (n, scope) = (c.tel.len(), c.tel.len() + around.len());
            let [(p, said)] = report.declined.as_slice() else {
            let [call] = found.as_slice() else {
            let b = take_out(cx, c, b, cod, around, recs);
            let b = take_out(cx, c, b, nowhere(), around, recs);
            let cases = (cs.iter())
            let dump = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
            let field = Term::Def(f.clone(), xs[..=k].to_vec());
            let helper = crate::withs::is_with_function(h)
            let mut before = Library::parse(&std::fs::read_to_string(dump).unwrap()).unwrap();
            let mut found = Vec::new();
            let mut given = variables(&own);
            let mut given = variables(&own);
            let mut group = helpers_of(&before, &users, p);
            let mut heads = HashSet::new();
            let mut out = args[..q].to_vec();
            let mut saved = Saved::default();
            let mut ty = db::shift(&ty, (scope - o) as isize, 0);
            let n = pass_in(lib, users, saved, &g, p, read_off)?;
            let name = file.unwrap().file_name().into_string().unwrap();
            let names: Vec<&str> = self.matched_in_place.iter().map(|g| &*g.text).collect();
            let names: Vec<&str> = self.written_out.iter().map(|g| &*g.text).collect();
            let names: Vec<String> = (self.passed.iter())
            let o = scope - 1 - x;
            let o = scope - 1 - x;
            let on = crate::lift::bare(&call.args[0].value, c.tel.len(), 0).expect("a variable");
            let on = crate::lift::bare(&xs[0].value, c.tel.len(), 1).expect("a variable");
            let Pattern::Con(k, _) = &case.pats[0].value else {
            let plain =
            let recs = binders(lib, last).into_iter();
            let recs: Vec<_> = (binders(&lib, helper).into_iter())
            let reordered = crate::withs::reorder(&mut before);
            let sigma: Vec<Rc<Term>> = (0..m).map(|i| args[m - 1 - i].value.clone()).collect();
            let sigma: Vec<Rc<Term>> = (0..q).map(|i| args[q - 1 - i].value.clone()).collect();
            let Some(module) = name.strip_suffix(".dump") else {
            let Term::Def(f, args) = t else { return None };
            let Term::Def(f, args) = t else { return None };
            let Term::Def(f, xs) = &**call else {
            let Term::Lam(_, _, call) = &*args[at].value else {
            let ty = (cx.lib.entries.get(f).map(|e| (*e.ty).clone()))
            let ty = if o < n {
            let ty = if o < n {
            let ty = Some((*xs[1].value).clone());
            let ty = ty.map(|ty| db::shift(&ty, (scope - o) as isize, 0));
            let users = Users::of_library(&before);
            let users = Users::of_library(&lib);
            let value = Pattern::Var(n + k - 1 - (q + j));
            let value = Rc::new(db::shift(&a.value, s as isize, 0));
            let value = Rc::new(take_out(cx, c, &a.value, nowhere(), around, recs)?);
            let value = Rc::new(Term::Var(0, Vec::new()));
            let why = around[o - n].1.as_ref().err().cloned().unwrap_or_default();
            let why = format!("it is an argument of the constructor {}", k.text);
            lib.order = order;
            map_term(t, 0, &|t, _| {
            map_term(t, 0, &|t, _| {
            match old {
            match p {
            match past_the_record(cx, c, f, xs, around) {
            modules += 1;
            modules > 50 && groups > 60,
            moved: &dyn Fn(usize) -> usize,
            name: c.tel[t].name.clone(),
            name: names[j].clone(),
            name: x.clone(),
            names("._.entries")[..6],
            None => applied_type(cx.lib, f, xs),
            None => break,
            None => None,
            None => {
            None => {}
            Ok(t) if more.len() == k => t,
            other => other.clone(),
            out.extend(args[q..].iter().cloned());
            out.extend(recs.iter().map(|r| Arg {
            out.push(Arg {
            out.push(format!(
            out.push(format!(
            out.push(format!(
            out.push(format!(
            p: &Pattern,
            panic!("a call of 'entries'")
            panic!("a match: {:?}", c.body)
            pats.insert(
            pats: Vec::new(),
            Pattern::Con(c, ps) => Pattern::Con(
            Pattern::Dot(t) => Pattern::Dot(Rc::new(f(t))),
            Rc::new(ty),
            recs.filter(|(x, _)| x.starts_with("rec")).collect()
            report.matched_in_place.truncate(matched);
            report.passed.push((g, n));
            report.passed.truncate(passed);
            report.written_out.push(h.clone());
            report.written_out.truncate(written);
            return Err(format!(
            return Err(format!(
            return None;
            return Ok(body.clone());
            return Ok(new);
            return Ok(t.clone());
            return said("whose type the dump does not hold");
            return said(&format!(
            return said(what);
            return Some(((*c.tel[o].ty).clone(), o));
            return Some((declared[general[o - scope].0].0.clone(), o));
            return Some((ty.clone(), o));
            saved.put_back(lib, &mut users);
            saved.write(lib, users, &f, Some(e));
            saved.write(lib, users, h, Some(e));
            Some(
            Some("a universe level: antt has no function of a level")
            Some((k, mut ty)) => {
            Some(b) => Some(body_taken(c, b, &mut recs)?),
            Some(e) => lib.entries.insert(q.clone(), e),
            Some(false) => {
            Some(h) => found.remove(&h),
            Some(Term::Def(g.clone(), out))
            Some(Term::PatLam(cases, args[m..].to_vec()))
            Some(true) => return Ok(()),
            Some(ty)
            t.clone()
            tel: tel.to_vec(),
            Term::Con(k.clone(), each(xs, Err(why), around)?)
            Term::Def(f, args) if f == h => {
            Term::Lam(*v, x.clone(), Rc::new(b?))
            Term::Meta(mark(j), given)
            Term::Meta(mark(j), given)
            Term::Meta(mark(j), variables(&own))
            Term::Pi(
            Term::Var(*x, each(xs, ty, around)?)
            text.contains(&format!("Var({}, [Arg", rec("rec1"))),
            text.contains(&format!("Var({}, [Arg", rec("rec2"))),
            ty = (*cod).clone();
            ty = db::inst(&cod, &value);
            ty: dom.value.clone(),
            ty: Rc::new(db::shift(&r.ty, j as isize, 0)),
            ty: Rc::new(placed(&unprinted(&c.tel[..t], &c.tel[t].ty), t)),
            ucs.iter()
            users.refresh(lib, &q);
            value: b.ty,
            written.push((Arg { info, value }, s + 1));
            written.push((Arg { info, value }, s));
            x.clone(),
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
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
        && !(m + 1..hb.len()).any(|j| hb[j].0.value.mentions(j - m - 1))
        && !res.mentions(hb.len() - m - 1)
        && hb.len() > m
        && let Some(unfolded) = unfold_name(lib, f, xs)
        && match (&a.defn, &b.defn) {
        && plain_prefix(lib, h) >= m
        &[&given[..k], std::slice::from_ref(&xs[k])].concat(),
        &[parameters.as_slice(), std::slice::from_ref(call)].concat(),
        (binders.into_iter().rev()).fold(result, |acc, (dom, x)| Term::Pi(dom, x, Rc::new(acc)));
        (dom, b.name)
        (lib, report)
        (own.iter())
        (recs.iter().enumerate()).map(|(j, r)| Binder {
        (spine(&lib.entries[&named(lib, last)].ty).0.into_iter())
        (Term::Def(_, args), None) => args,
        )
        ) -> Pattern {
        ))
        )),
        ));
        ),
        );
        );
        );
        );
        );
        );
        );
        )] {
        *may &= differs;
        .all(|c| c.pats.len() == m + 1 && c.body.is_some() && over_variables(c))
        .cloned()
        .cloned()
        .cloned()
        .collect()
        .collect()
        .collect();
        .collect();
        .collect();
        .collect();
        .collect();
        .collect();
        .collect();
        .filter(|f| *f != g)
        .filter(|f| *f != h)
        .filter(|h| !gone.contains(h))
        .filter(|o| t.mentions(all - 1 - o) || ty.mentions(all - 1 - o))
        .filter(|q| back.contains(*q))
        .find(|h| {
        .map(|(dom, x)| Binder {
        .map(|f| (f.clone(), map_entry(&lib.entries[f], &complete)))
        .map(|f| (f.clone(), map_entry(&lib.entries[f], &unfold)))
        .map(|i| {
        .map(|i| {
        .map(|i| {
        // 'dbl k' twice: one call, as it stands
        // 'p ā .f', f a field or a function that Agda treats like one: that is what is passed, not the
        // 'weigh c (suc a)' and 'weigh c a': one function of the accumulator
        // 'λ x. count r x' (the place after the tree is made general: the two calls differ there)
        // (a constructor's type begins with its data type's parameters, which a term leaves out)
        // (A variable of g's own is bound by a λ in the call that is passed, and antt refuses such a
        // (matches §11).)
        // (one of 'dbl', one of 'tri'; Agda gives both the one name)
        // (one that leads to no call of the parent stays as it is)
        // (one that mentions itself, as a definition by copatterns does its earlier fields, is
        // A type that is read off (past_the_record) can be poorer than the one that serves without
        // and 'entry' gives the first 'suc x' and the second 'y'
        // first done without reading off, and only one that would stay holes is done again with it.
        // has a constructor. At others of those antt may take the variable
        // in the parent's clause: the fifth and sixth arguments of 'entries' are 'λ x. count l x' and
        // it: it may mention a variable that has no type, or hold what Agda left out. So a group is
        // one at the place that the recursion goes down on: better a hole with this reason than
        // refused only if it is to get an argument: pass_in)
        // that refusal. Which place that is, is not known here: the test takes any place where p
        // whole 'p ā' (inside a definition by copatterns the emitter can print only its fields).
        _ => "something else".into(),
        _ => &[],
        _ => false,
        _ => None,
        _ => None,
        _ => None,
        _ => None,
        _ => t.clone(),
        assert!(
        assert!(
        assert!(
        assert!(lib.entries.keys().all(|q| !q.text.contains(".ih")));
        assert!(lib.order.iter().all(|q| !q.text.contains(".ih")));
        assert!(lib.order.iter().all(|q| !q.text.contains(".with-74")));
        assert!(matches!(&*on[0].value, Term::Def(f, _) if f.text.ends_with(".isLeaf")));
        assert!(report.declined.is_empty(), "{:?}", report.declined);
        assert!(report.declined.is_empty(), "{:?}", report.declined);
        assert_eq!(
        assert_eq!(gone, ["DeepHelpers._.ih", "DeepHelpers._.ih"]);
        assert_eq!(gone, ["TwoFields.with-74"]);
        assert_eq!(names("._.entry")[..5], ["l", "r", "a", "rec1", "rec2"]);
        assert_eq!(of(&lib, "._.entry"), [("rec".to_string(), false)]);
        assert_eq!(of(&lib, ".with-238"), [("rec".to_string(), true)]);
        back.insert(h);
        binders.push((Arg { info, value }, gb[t].1.clone()));
        bodies.push(match &c.body {
        call = Term::Lam(Visibility::Visible, x, Rc::new(call));
        clauses.push(Clause { tel, pats, body });
        crate::lift::apply(&mut lib, &reordered.partly);
        crate::users::heads_of_term(t, &mut heads);
        cx.lib,
        cx.lib,
        db::subst(t, 0, &sigma)
        declared.push(((*dom.value).clone(), s));
        domains.push(taken(&signature[..t], &gb[t].0.value, &mut recs)?);
        Err(format!(
        f,
        f,
        fn pattern(
        for (at, tree) in [(4, "l"), (5, "r")] {
        for (case, (constructor, tree)) in cases.iter().zip([("true", "r"), ("false", "l")]) {
        for (fixture, module, parent, why) in [(
        for (p, why) in &self.declined {
        for (q, old) in self.entries.into_iter().rev() {
        for a in xs {
        for call in found {
        for file in std::fs::read_dir(dumps).unwrap() {
        for h in helpers {
        for h in users.mentioned_by(&f) {
        for helper in ["._.go1", "._.go2"] {
        for j in 0..k {
        for o2 in (q..over).filter(|o2| ty.mentions(over - 1 - o2)) {
        for read_off in [false, true] {
        found.cloned().unwrap_or_else(|| panic!("no {last}"))
        g,
        g: &QName,
        general,
        heads.contains(p)
        helpers: &[QName],
        if !helpers.iter().any(|h| users.mentions(h, &p)) {
        if !mentions_p(body) {
        if !mentions_p(t) {
        if !same_entry(&e, &lib.entries[&f]) {
        if !same_entry(&e, &lib.entries[h]) {
        if !self.matched_in_place.is_empty() {
        if !self.passed.is_empty() {
        if !self.written_out.is_empty() {
        if c.pats.iter().all(|a| matches!(a.value, Pattern::Var(_)))
        if clauses_of(lib, &p).is_none() {
        if cx.general.get(i) == Some(&true) {
        if in_place.contains(&h) && users.mentions(&h, p) && match_in_place(lib, users, saved, &h) {
        if let [user] = users.in_order(lib, h).as_slice()
        if let Ok(ty) = &around[o - n].1 {
        if let Some(b) = &c.body {
        if let Some(o) = crate::lift::bare(&a.value, scope, 0).filter(|o| *o >= q)
        if let Some(order) = self.order {
        if let Some(what) = special(&ty) {
        if matches!(ty, Term::Unknown) {
        if nameless(&back) == nameless(&settled(old)) {
        if names_a_call(lib, h, p) && write_out(lib, users, saved, h) {
        if o < n {
        if o < n {
        if o >= scope {
        if overridden(&p) || helpers.iter().any(overridden) {
        if users.mentions(&g, p) {
        info: VISIBLE,
        let (dom, over) = type_of(o).expect("asked above");
        let (info, cod) = (a.info, cod.clone());
        let (lib, _) = passed("slips", "DeepHelpers");
        let (lib, _) = passed("slips", "WithDetermines");
        let (lib, report) = passed("passed", "UnderAField");
        let (lib, report) = passed("slips", "DeepHelpers");
        let (lib, report) = passed("slips", "RecordReflWhere");
        let (lib, report) = passed("slips", "TwoFields");
        let (mut groups, mut modules) = (0, 0);
        let (passed, written) = (report.passed.len(), report.written_out.len());
        let (ty, s) = &declared[args.iter().position(|a| *a.value == it)?];
        let back = settled(&db::subst(&new, scope - q, &sigma));
        let body = match (&c.body, body) {
        let c = &clauses_of(&lib, &count).unwrap()[1];
        let c = &clauses_of(&lib, &spine_fn).unwrap()[1];
        let count = named(&lib, "RecordReflWhere.count");
        let dom = Arg {
        let dom = Rc::new(restate(&dom, over, j));
        let dot = |t: &Term| placed(&unprinted(&c.tel, t), n);
        let dump = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
        let dumps = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("fixtures/slips/dumps");
        let e = &clauses_of(&lib, &named(&lib, "._.entry")).unwrap()[0];
        let e = map_entry(&lib.entries[&f], &settled);
        let e = map_entry(&lib.entries[h], &given);
        let expected = (sigma.filter(|s| s.len() <= gb.len()))
        let found = lib.order.iter().find(|q| q.text.ends_with(last));
        let given = |t: &Term| {
        let gone: Vec<&str> = report.matched_in_place.iter().map(|q| &*q.text).collect();
        let gone: Vec<&str> = report.written_out.iter().map(|q| &*q.text).collect();
        let helpers = helpers_of(lib, &users, &p);
        let info = gb[t].0.info;
        let it = Term::Var(scope - 1 - o, Vec::new());
        let matched = report.matched_in_place.len();
        let moved = |x: usize| if x >= n - q { x + k } else { x };
        let mut declined = None;
        let mut found = Vec::new();
        let mut heads = HashSet::new();
        let mut lib = Library::parse(&std::fs::read_to_string(dump).unwrap()).unwrap();
        let mut more: Vec<Rec> = (recs.iter())
        let mut out = Vec::new();
        let mut out = Vec::new();
        let mut pats: Vec<Arg<Pattern>> = (c.pats.iter())
        let mut tel = c.tel[..q].to_vec();
        let n = c.tel.len();
        let n = e.tel.len();
        let names = |last: &str| -> Vec<String> {
        let of = |lib: &Library, last: &str| -> Vec<(String, bool)> {
        let old = match e {
        let over = Clause {
        let public = (found.iter())
        let rec = |name: &str| n - 1 - e.tel.iter().position(|b| b.name == name).unwrap();
        let reordered = crate::withs::reorder(&mut lib);
        let report = apply(&mut lib, &|_| false);
        let s = general.len();
        let said = |what: &str| {
        let sigma: Option<Vec<Rc<Term>>> = (c.pats.iter().rev())
        let sigma: Vec<Rc<Term>> = (0..over)
        let Some((ty, over)) = type_of(o) else {
        let Some(Term::Def(_, args)) = c.body.as_deref() else {
        let Some(Term::PatLam(cases, on)) = c.body.as_deref() else {
        let spine_fn = named(&lib, "TwoFields.spine");
        let Term::Pi(_, _, cod) = function_type(lib, ty) else {
        let Term::Pi(dom, x, cod) = &ty else {
        let text = format!("{:?}", e.body);
        let value = Rc::new(checked(&gb[t].0.value, placed(dom, t), t)?);
        let x = name_of(o).clone();
        lib,
        map_entry(&lib.entries[f], &|t| {
        map_term(
        map_term(t, 0, &|t, _| match t {
        map_term(t, 0, &|t, _| {
        map_term(t, 0, &|t, _| {
        match p {
        match public {
        match state.get(g) {
        match taken(tel, t, &mut more) {
        matched,
        name.push('\'');
        new.defn = Defn::Function(
        None => Ok(()),
        Ok(())
        Ok::<_, String>(out)
        out
        out.defn = Defn::Function(
        out.push(g.clone());
        out: &mut Vec<QName>,
        p,
        Pattern::Con(_, ps) => {
        q,
        read_off,
        recs.len() - 1
        recs.push(Rec { ty, call });
        report.declined.extend(declined.map(|why| (p, why)));
        return Err(format!(
        return Err(format!("{} is no function", g.text));
        return false;
        return false;
        return false;
        return false;
        return false;
        return false;
        return false;
        return false;
        return None;
        return None;
        return None;
        return None;
        return None;
        return None;
        saved.write(lib, users, &f, Some(e));
        saved.write(lib, users, &f, Some(e));
        self.entries.push((q.clone(), old));
        Some((ty.clone(), scope + s))
        Some(h) => Err(format!(
        state.insert(g.clone(), false);
        state.insert(g.clone(), true);
        state: &mut HashMap<QName, bool>,
        take_out(cx, &over, t, nowhere(), &mut Vec::new(), recs)
        take_out(cx, c, body, expected, &mut Vec::new(), recs)
        tel.extend((q..n).map(|t| Binder {
        tel.extend(new_arguments());
        Term::Con(k, xs) => {
        Term::Def(d, _)
        Term::Def(d, _) if d.text.ends_with("Agda.Primitive.Level") => {
        Term::Def(f, _) => format!("an application of {}", f.text),
        Term::Def(f, _) if !args.is_empty() => Term::Def(
        Term::Def(f, xs)
        Term::Def(f, xs) => match past_the_record(cx, c, f, xs, around) {
        Term::Def(f, xs) => {
        Term::Def(f, xs) if f == p => {
        Term::Lam(v, _, b) => Some(Term::Lam(*v, String::new(), b.clone())),
        Term::Lam(v, x, b) => {
        Term::Meta(m, xs) => Term::Meta(m.clone(), each(xs, nowhere(), around)?),
        Term::Meta(m, xs) if m == SUPPLIED => Some((*xs[0].value).clone()),
        Term::Meta(m, xs) if m == SUPPLIED => {
        Term::PatLam(..) => {
        Term::Pi(a, _, b) => Some(Term::Pi(a.clone(), String::new(), b.clone())),
        Term::Pi(a, x, b) => {
        Term::Sort(_) | Term::Lit(_) | Term::Unknown => t.clone(),
        Term::Unknown => "something that the dump leaves out".into(),
        Term::Var(..) => "an application of a variable".into(),
        Term::Var(x, xs) => {
        Term::Var(x, xs) => {
        ty = db::inst(&cod, &a.value);
        ty = function_type(lib, ty);
        ty = Term::Pi(
        ty = unfolded;
        users.refresh(lib, q);
        users: &Users,
        value: Rc::new(t),
        visit(g, users, helpers, &mut state, &mut out)?;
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
        } else if o < scope {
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
        }));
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
    #[test]
    #[test]
    #[test]
    #[test]
    #[test]
    #[test]
    #[test]
    (0..pb.len())
    (lib.order.iter())
    )
    ) -> Result<(), String> {
    )?;
    // (a body's type: what is left of g's type past the clause's patterns, where those are all plain
    // (a mention in a type, a telescope or a dot pattern is not counted above, and is still there)
    // (A slip in the renamings could give text that antt accepts and that means something else.)
    // (as in params.rs: the number of leading unknowns is Agda's own count of what it left out)
    // (what is left of the supplied calls stands in the parent's clauses, or in another entry's type)
    // a helper that only names a call
    // A later field's helper may name an earlier field as 'p ā .f', and its type may check only
    // a name for the new arguments that no argument of g has
    // a place is made general only if g's calls differ there: not all have, as it stands, one and
    // A plain 'with': the match is written where the with-function was called, if that is in the
    // A term over the first 'over' places, stated over g's first q arguments and the first 'bound'
    // A term with its calls taken out, over 'scope' variables, as it reads with the new arguments
    // A variable's type and the number of places that the type is stated over. The dump has no type
    // A where-helper is private to its clause. One that something else mentions is a public
    // after the first q of them.
    // because that field computes. A passed argument does not compute, so where p's own clause
    // call there that is none of those above (a match has refined it) leaves the term unknown.
    // definition of an anonymous module, whose argument list is not the converter's to change.
    // every mention of g: completed with the calls, at the mention's own first q arguments
    // Every term of g that stands after its first q arguments, with its calls taken out: a term over
    // for a λ's variable: where it is an argument of the call as it stands, the parent declares one.
    // g's clauses
    // g's type
    // gives the field, 'p x̄ .f = e', the field is replaced by its definition.
    // it is stated too; and the arguments with a variable at each general place.
    // of the variables bound here.
    // one mention, in a body, with the matched value
    // Only those that lead back to p matter; another may call itself as it likes.
    // parent declares for each argument, with the number of general places before it, over which
    // parent's clause or in a case of such a match (what stays a helper gets no call in a match).
    // the arguments of a head of type 'head'
    // the call's arguments, unless it comes with its type
    // The call's type, which is the parent's at the call's arguments. On the way: the type that the
    // the fewest arguments that a mention of g supplies
    // the own variables in the call, and those that the types mention
    // The rewrite is β-expansion: with each call put for its argument, a term must read as it did.
    // the same of g's first q arguments
    // the variables 'tel'. First those that are printed, the type's and the bodies.
    // variables)
    // What is not printed, a clause's telescope and its dot patterns, gets no argument of its own: a
    /// 'count (node l r) a' calls 'entries', which calls 'entry', which calls 'count l (suc x)' and
    /// 'count r y': l and r have one type, and so have x and y.
    /// 'go1 z = deep z .back .back (λ x → u3 (h x z) …)' and 'go2 r z = r .back (λ x → u3 (h z x) …)':
    /// 'spine (node l r) with isLeaf l': '… | true = suc (spine r)', '… | false = suc (spine l)'.
    /// A fixture's dump after the passes that run before this one, and this one's report.
    /// a helper and how many arguments it was given
    /// a helper that only named a call of its parent, now written out where it was named
    /// a parent whose helpers call it and were left as they are, and why
    /// a with-function whose match is now written in the clause that has the 'with'
    /// clause's body is an `elim` on it with no cases
    /// Every dump of fixtures/slips: afterward no helper mentions the function it belongs to, and
    /// fixtures/with-named-type's 'deep': a with-clause matches on the recursive field and calls the
    /// nothing was declined.
    /// own types do not show.
    /// parent on a part of it.
    /// pattern alone counts as a variable (not so in general_places): it is printed as one, and the
    /// the argument places of p at which some clause of p has more than a variable. An absurd
    /// the argument places of p that g's calls are made general in
    /// The binders of a function's type: each one's name, and whether its type is a function type.
    /// the group's second try (apply): a field's parameters are read off (past_the_record)
    /// the new arguments stand before g's argument q
    /// x is no argument of the call as it stands, so its type comes from the λ's, which the fields'
    a.ty == b.ty
    applied_type(
    Arg, ArgInfo, Binder, Clause, Defn, Entry, Pattern, QName, Term, Visibility, db,
    around: &[Around],
    around: &[Around],
    around: &mut Vec<Around>,
    binders.extend(new_arguments().map(|b| {
    c: &Clause,
    c: &Clause,
    c: &Clause,
    call: Term,
    crate::users::heads_of_entry(&new, &mut still);
    cs.iter()
    cx: &Helper,
    cx: &Helper,
    cx: &Helper,
    else {
    entries: Vec<(QName, Option<Entry>)>,
    Err("the converter does not work out a type where it stands".into())
    expected: Result<Term, String>,
    f: &QName,
    fn a_call_is_passed_through_two_helpers_with_its_own_variables() {
    fn a_group_that_cannot_be_finished_is_left_as_it_was_and_the_report_says_why() {
    fn a_helper_that_only_names_a_call_is_gone() {
    fn a_lambda_handed_to_a_field_gets_its_type_from_what_the_field_is_taken_of() {
    fn a_place_is_made_general_only_where_a_helper_s_calls_differ_there() {
    fn a_plain_with_is_matched_in_the_clause_that_has_it() {
    fn binders(lib: &Library, last: &str) -> Vec<(String, bool)> {
    fn every_call_ends_in_a_clause_of_the_parent() {
    fn named(lib: &Library, last: &str) -> QName {
    fn passed(fixture: &str, module: &str) -> (Library, Report) {
    fn pattern(p: &Pattern, f: &dyn Fn(&Term) -> Term) -> Pattern {
    fn put_back(self, lib: &mut Library, users: &mut Users) {
    fn visit(
    fn write(&mut self, lib: &mut Library, users: &mut Users, q: &QName, e: Option<Entry>) {
    for (c, body) in gcs.iter().zip(&bodies) {
    for (f, e) in changed {
    for (f, e) in changed {
    for (i, a) in args.iter().enumerate() {
    for (j, &o) in bound_here.iter().enumerate().rev() {
    for (may, differs) in general.iter_mut().zip(differ) {
    for (t, dom) in (q..gb.len()).zip(&domains) {
    for a in xs {
    for c in gcs {
    for c in gcs {
    for f in &mentioning {
    for f in users.in_order(lib, p) {
    for g in callee_first(users, &left)? {
    for g in helpers {
    for h in &helpers {
    for h in helpers {
    for h in inner_first {
    for h in inner_first.iter().rev() {
    for p in lib.order.clone() {
    for t in q..gb.len() {
    format!("\u{1}{j}")
    g: &'a QName,
    g: &QName,
    general: Vec<bool>,
    helpers: &[QName],
    if !crate::withs::is_with_function(h) {
    if !cx.read_off || k == 0 || xs.len() <= k {
    if !plain_with(lib, h) {
    if (all.get(), full.get()) != (1, 1) || still.contains(h) {
    if head != *record || given.len() < k {
    if let Defn::Function(cs) = &e.defn {
    if let Defn::Function(ucs) = &old.defn {
    if short.get() {
    if user == h {
    if users.mentions(g, g) {
    let (all, full) = (std::cell::Cell::new(0), std::cell::Cell::new(0));
    let (g, p) = (cx.g, cx.p);
    let (gb, gres) = spine(&ge.ty);
    let (hb, res) = spine(&lib.entries[h].ty);
    let (mut state, mut out) = (HashMap::new(), Vec::new());
    let (mut ty, mut call) = (restate(&ty, all, m), restate(&t, all, m));
    let (pb, _) = spine(&lib.entries[p].ty);
    let [user] = mentioning.as_slice() else {
    let all = scope + r;
    let arg = |t| Arg {
    let args: &Args = match (t, &ty) {
    let body_taken = |c: &Clause, body: &Term, recs: &mut Vec<Rec>| -> Result<Term, String> {
    let bound_here: Vec<usize> = own.iter().copied().chain(scope..all).collect();
    let changed: Vec<(QName, Entry)> = (mentioning.iter())
    let changed: Vec<(QName, Entry)> = (users.in_order(lib, h).iter())
    let checked = |old: &Term, new: Term, scope: usize| -> Result<Term, String> {
    let complete = |t: &Term| {
    let crate::syntax::Principal::At(k) = cx.lib.entries.get(f)?.principal else {
    let cs = clauses_of(lib, h).expect("a function");
    let cs = clauses_of(lib, p).unwrap_or(&[]);
    let cx = &Helper {
    let Defn::Function(gcs) = &ge.defn else {
    let fewest = std::cell::Cell::new(usize::MAX);
    let ge = lib.entries[g].clone();
    let Helper { lib, g, p, q, .. } = *cx;
    let helpers: Vec<QName> = (helpers.iter())
    let in_place = |t: &Term| {
    let inner_first = callee_first(users, helpers)?;
    let j = recs.iter().position(same).unwrap_or_else(|| {
    let k = recs.len();
    let k = xs.iter().take_while(left_out).count();
    let left_out = |a: &&Arg<Rc<Term>>| matches!(*a.value, Term::Unknown);
    let m = bound_here.len();
    let m = cs[0].pats.len() - 1;
    let matched = (0..general.len())
    let mentioning = users.in_order(lib, g);
    let mentioning = users.in_order(lib, h);
    let mentions_p = |t: &Term| {
    let mut back: HashSet<QName> = HashSet::new();
    let mut binders = gb[..q].to_vec();
    let mut bodies: Vec<Option<Term>> = Vec::new();
    let mut clauses: Vec<Clause> = Vec::new();
    let mut declared: Vec<(Term, usize)> = Vec::new();
    let mut differ = vec![false; general.len()];
    let mut domains: Vec<Term> = Vec::new();
    let mut each = |xs: &Args, mut head: Result<Term, String>, around: &mut Vec<Around>| {
    let mut found: HashSet<QName> = HashSet::new();
    let mut general = general_places(lib, p);
    let mut general: Vec<(usize, String)> = Vec::new();
    let mut gone: Vec<QName> = Vec::new();
    let mut in_place: Vec<QName> = Vec::new();
    let mut left: Vec<QName> = Vec::new();
    let mut name = String::from("rec");
    let mut new = ge.clone();
    let mut new = old.clone();
    let mut out = e.clone();
    let mut own: BTreeSet<usize> = (q..scope)
    let mut recs: Vec<Rec> = Vec::new();
    let mut report = Report::default();
    let mut seen: Vec<Option<Option<usize>>> = vec![None; general.len()];
    let mut still = HashSet::new();
    let mut todo = vec![p.clone()];
    let mut todo: Vec<usize> = own.iter().copied().chain(scope..all).collect();
    let mut ty = (*lib.entries.get(f)?.ty).clone();
    let mut ty = ty.unwrap_or_else(|| (*lib.entries[p].ty).clone());
    let mut users = Users::of_library(lib);
    let mut written: Vec<(Arg<Rc<Term>>, usize)> = Vec::new();
    let n = c.tel.len();
    let n = c.tel.len();
    let name_of = |o: usize| {
    let names: Vec<String> = (0..k)
    let new_arguments = || {
    let old = &lib.entries[user];
    let over_variables = |c: &Clause| match &c.pats[m].value {
    let own: Vec<usize> = own.into_iter().collect();
    let pcs = clauses_of(lib, p).unwrap_or(&[]);
    let placed = |t: &Term, scope: usize| -> Term {
    let q = plain_prefix(lib, g).min(fewest.get()).min(gb.len());
    let r = general.len();
    let record = crate::params::principal_former(&cx.lib.entries.get(f)?.ty, k)?;
    let restate = |t: &Term, over: usize, bound: usize| -> Term {
    let result = checked(gres, placed(&result, gb.len()), gb.len())?;
    let result = taken(&signature, gres, &mut recs)?;
    let same = |r: &Rec| nameless(&r.call) == nameless(&call) && nameless(&r.ty) == nameless(&ty);
    let scope = n + around.len();
    let scope = n + around.len();
    let short = std::cell::Cell::new(false);
    let sigma: Vec<Rc<Term>> = recs.iter().rev().map(|r| Rc::new(r.call.clone())).collect();
    let signature: Vec<Binder> = (gb.iter())
    let Some(cs) = clauses_of(lib, h) else {
    let Some(m) = cs.first().and_then(|c| c.pats.len().checked_sub(1)) else {
    let t = match t {
    let taken = |tel: &[Binder], t: &Term, recs: &mut Vec<Rec>| -> Result<Term, String> {
    let Term::Def(_, args) = &*call.value else {
    let Term::Def(_, parameters) = function_type(cx.lib, applied_type(cx.lib, cx.p, args)?) else {
    let Term::Def(head, given) = function_type(cx.lib, written_type(cx, c, &xs[k].value, around)?)
    let ty =
    let ty = applied_type(
    let type_of = |o: usize| -> Option<(Term, usize)> {
    let unfold = |t: &Term| {
    let unprinted = |tel: &[Binder], t: &Term| -> Term {
    let variables = |own: &[usize]| -> Vec<Arg<Rc<Term>>> {
    lib: &'a Library,
    lib: &mut Library,
    lib: &mut Library,
    loop {
    map_term(t, 0, &|t, _| match t {
    map_term(t, 0, &|t, _| match t {
    match left.iter().find(|h| users.mentions(h, p)) {
    match t {
    match ty {
    match ty {
    matched: Vec<bool>,
    matches!(&*xs.get(k)?.value, Term::Def(h, _) if h == cx.p).then_some(k)
    matches!(clauses_of(lib, h), Some([c])
    new.defn = Defn::Function(clauses);
    new.ty = Rc::new(ty);
    Ok((j, own, general.into_iter().map(|(i, _)| i).collect()))
    Ok(k)
    Ok(match t {
    Ok(out)
    omega: true,
    order: Option<Vec<QName>>,
    out
    out.ty = Rc::new(f(&e.ty));
    p: &'a QName,
    p: &QName,
    p: &QName,
    pub declined: Vec<(QName, String)>,
    pub fn lines(&self) -> Vec<String> {
    pub matched_in_place: Vec<QName>,
    pub passed: Vec<(QName, usize)>,
    pub written_out: Vec<QName>,
    q: usize,
    read_off: bool,
    read_off: bool,
    read_off: bool,
    recs: &mut Vec<Rec>,
    recs: &mut Vec<Rec>,
    relevant: true,
    report
    report.matched_in_place.extend(gone);
    report: &mut Report,
    saved.write(lib, users, g, Some(new));
    saved.write(lib, users, h, None);
    saved.write(lib, users, h, None);
    saved.write(lib, users, user, Some(new));
    saved: &mut Saved,
    saved: &mut Saved,
    Some((k, ty))
    Some(ty)
    t: &Term,
    t: &Term,
    Term::Meta(SUPPLIED.into(), vec![arg(call), arg(ty)])
    true
    true
    ty
    ty: Option<Term>,
    ty: Term,
    use super::*;
    users: &mut Users,
    users: &mut Users,
    visibility: Visibility::Visible,
    while gb.iter().any(|(_, x)| x.starts_with(&name)) {
    while let Some(f) = todo.pop() {
    while let Some(h) = (found.iter())
    while let Some(o) = todo.pop() {
    while let Term::Def(f, xs) = &ty
    xs: &Args,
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
    })
    })
    })
    }));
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
#[cfg(test)]
#[derive(Debug, Default)]
#[derive(Default)]
) -> Option<(usize, Term)> {
) -> Result<(), String> {
) -> Result<(usize, Vec<usize>, Vec<usize>), String> {
) -> Result<Term, String> {
) -> Result<usize, String> {
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//!
//!
//!
//!
//!
//!     g y a (d v) = … p y v …       becomes    g y a rec (d v) = … rec v …
//!     p (c y) a = g y a e                      p (c y) a = g y a (λ v. p y v) e
//! (g's OWN variables) are abstracted; g gets one more argument, which stands where the call
//! A call supplied inside ANOTHER helper is a call of the parent there, so the helpers are done
//! A helper's calls of its parent, made in the parent's clause and passed in.
//! Afterward no helper mentions the parent, and each is printed like any other lifted helper: at
//! Agda lifts a clause's 'where' definitions and its 'with' to functions of their own, which may
//! antt has no recursion through a helper: a function's recursive calls stand in its own clauses.
//! As designed the rewrite is β-expansion, which changes no value; pass_in checks that of each
//! at the call's arguments, under a Π for each own variable, with the type that g's clause
//! by the call, and a plain 'with' is matched where its function was called (match_in_place).
//! call the function they came from (their parent p). This pass takes each such call out of the
//! callee first, and every call ends in a clause of the parent. A call in g's TYPE is taken out
//! cannot state a type it leaves the whole group as it was, which the emitter prints as holes with
//! clause it rewrites. Whether a supplied call is structural is antt's to say. Where the pass
//! declares for it.
//! every mention of g supplies (its first q). Those are not abstracted: the supplied call has the
//! helper g. The call's text stays as Agda has it; the variables in it that g binds itself
//! likewise. Two kinds of helper go altogether: one that only names a call ('ih = p y') is replaced
//! mention's own arguments in their places. 'rec' has the call's type, which is the parent's type
//! stood; whoever mentions g supplies the call:
//! The new arguments stand after the arguments that every clause of g binds by plain variables and
//! the reason given here.
//! the top level, before the parent.
/// 'expected' is t's type where that is known. It is there for one thing: the dump has no type for a
/// 'f x̄ with e' whose with-clauses only match e, by constructors over variables, at a type that does
/// 't' with each supplied call as the term alone.
/// 't' with every binder's name forgotten: two calls that differ in those alone are one.
/// 't', which stands in the body of clause c of g under the binders named in 'around', with each
/// 'ty' with the one-clause names at its head unfolded ('Rel A = A → A → Set').
/// (for a term that is no λ's place to get a type from)
/// A binder between a clause and a call in its body: its name, and its type, over the variables
/// A call that was supplied to a helper, as it stands until its group is done: the term and its
/// a projection's arguments: they are read off the call's own type.)
/// a variable or of a field, has a function type that says it.
/// An entry with 'f' applied to its type and, for a function, to every term of its clauses.
/// and the helper says 'rec (suc a)'. A call passed as it stands can be made whichever clause of the
/// and the variables that stand for the arguments made general the places after those.
/// back to p, in the library's order. They are told by their names and by who mentions them.
/// before it, or why that is not known.
/// clause of p matches on it; and the type of no later argument may mention it.
/// e, which the emitter prints as 'elim e [ c ȳ ↦ … ]', and the with-function's entry is removed.
/// Every mention of h replaced by its body there, and h's entry removed. False, with nothing
/// For 'r .f x̄', f a field or a function that Agda treats like one: r's place among 'xs', and the
/// helper is taken: the README's "Evaluation" has the figures. antt takes a place for general only where no
/// it is made general in. 'ty' is its type if it was supplied. A variable is named by its PLACE:
/// not mention e: the one call 'with-N x̄ e' becomes the pattern-matching λ of those cases applied to
/// One clause, every pattern a variable, and the body a call of p.
/// One new argument of a helper, over its first q arguments: its type, and the call it stands for
/// outermost call of p replaced by the mark of the new argument it goes through, applied to the
/// own variables it is abstracted over, outermost first; and then the call's argument places that
/// own variables that the call was abstracted over. 'recs' gets the new arguments that it lacks.
/// shows the types of x̄ only where they mention no parameter: the parameters are read off r's
/// shows them; it may hold what Agda left out. 't' stands in clause c under the binders 'around'.
/// Takes g's calls of p out of it. Returns the number of arguments g was given.
/// The argument places of p that a call passed in may be made general in: 'λ a. p a y' is passed
/// The calls of the parent then stand in the clause itself, each in its case, so only the one of
/// the case taken is made. False, with nothing written, for any other shape.
/// the clause's telescope has the places 0..n, the binders 'around' the call the places after them,
/// The helper in hand.
/// The helpers, each after those it mentions.
/// The mark that stands for new argument j between the two walks over a clause's body.
/// The new argument that the call 't' goes through (added to 'recs' if no equal one is there); the
/// The place among 'xs' of the argument that Agda treats f as a projection of, if that is a call of p.
/// The shape that match_in_place takes.
/// The type of 'f xs', as far as f's type shows its arguments.
/// The type of 't', a variable or a definition applied to arguments, as far as its head's type
/// The type of the field f of 'call', a call of p. (Agda leaves the record type's parameters out of
/// The where- and with-functions that p's clauses reach through such functions alone and that lead
/// type of 'r .f'. Agda leaves the record type's parameters out of f's arguments, so f's own type
/// type, so that a helper in which it was supplied can pass the whole of it on.
/// type. None where f is no such function or has its parameters, and where r's type is not at hand.
/// under a λ for each variable it is abstracted over.
/// What stands at the head of a type, for a reason's text.
/// What the pass did, for emit-summary.txt.
/// What was overwritten, so that a group that cannot be finished is put back whole.
/// Why antt has no function from this type, if it has none.
/// written, if some mention passes fewer arguments than h's clause binds.
/// λ's variable, and a λ that a clause's body begins with, or that is an argument of a definition, of
const SUPPLIED: &str = "\u{2}";
const VISIBLE: ArgInfo = ArgInfo {
fn abstracted(
fn applied_type(lib: &Library, f: &QName, xs: &Args) -> Option<Term> {
fn callee_first(users: &Users, helpers: &[QName]) -> Result<Vec<QName>, String> {
fn field_of_a_call(cx: &Helper, f: &QName, xs: &Args) -> Option<usize> {
fn field_type(cx: &Helper, f: &QName, call: &Arg<Rc<Term>>) -> Option<Term> {
fn function_type(lib: &Library, mut ty: Term) -> Term {
fn general_places(lib: &Library, p: &QName) -> Vec<bool> {
fn group(
fn head_of(ty: &Term) -> String {
fn helpers_of(lib: &Library, users: &Users, p: &QName) -> Vec<QName> {
fn map_entry(e: &Entry, f: &dyn Fn(&Term) -> Term) -> Entry {
fn mark(j: usize) -> String {
fn match_in_place(lib: &mut Library, users: &mut Users, saved: &mut Saved, h: &QName) -> bool {
fn nameless(t: &Term) -> Term {
fn names_a_call(lib: &Library, h: &QName, p: &QName) -> bool {
fn nowhere() -> Result<Term, String> {
fn pass_in(
fn past_the_record(
fn plain_with(lib: &Library, h: &QName) -> bool {
fn same_entry(a: &Entry, b: &Entry) -> bool {
fn settled(t: &Term) -> Term {
fn special(ty: &Term) -> Option<&'static str> {
fn supplied(call: Term, ty: Term) -> Term {
fn take_out(
fn write_out(lib: &mut Library, users: &mut Users, saved: &mut Saved, h: &QName) -> bool {
fn written_type(cx: &Helper, c: &Clause, t: &Term, around: &[Around]) -> Option<Term> {
impl Report {
impl Saved {
mod tests {
pub fn apply(lib: &mut Library, overridden: &dyn Fn(&QName) -> bool) -> Report {
pub struct Report {
struct Helper<'a> {
struct Rec {
struct Saved {
type Args = [Arg<Rc<Term>>];
type Around = (String, Result<Term, String>);
use crate::emit::Library;
use crate::lift::{map_term, spine};
use crate::lifted::{clauses_of, placed_in_where_of, plain_prefix, unfold_name};
use crate::syntax::{
use crate::users::Users;
use std::collections::{BTreeSet, HashMap, HashSet};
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
};
};
