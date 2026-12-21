









































































                            "is applied to fewer arguments than it has parameters, and its type binds fewer still",
                            info: hidden(a.info),
                            q,
                            value: a.value.clone(),
                            within,
                        "is a constructor pattern with another number of arguments than fields",
                        "is a constructor term with another number of arguments than parameters and fields allow",
                        "v",
                        "y",
                        &def(&path, &[&def(&s, &[]), "(var 1)", "(var 0)"]),
                        &def(&s, &[]),
                        &format!("(data-cons {plist} w)"),
                        &pi("h", "A", SET, &at(0)),
                        &pnil,
                        );
                        .args
                        .binders
                        .collect(),
                        .collect(),
                        .head
                        .head
                        .iter()
                        .iter()
                        .map(|(info, x)| (hidden(*info), x.clone()))
                        .map(|a| Arg {
                        by: q.clone(),
                        info: a.info,
                        info: a.info,
                        name: r.clone(),
                        q,
                        q,
                        report.refusals.push(r);
                        return Term::Def(q.clone(), sp);
                        self.problem(
                        value: Rc::new(instantiate(&a.value, ps)),
                        value: self.pattern(within, &a.value),
                        within,
                        within,
                        })
                    "(function (clause (tel (b \"X\" vrw {SET}) (b \"x\" vrw (var 0))) (pats (arg vrw (pvar 1)) (arg vrw (pvar 0))) (con {cons} (arg hrw (unknown)) (arg vrw (var 0)) (arg vrw (con {nil} (arg hrw (unknown)))))))"
                    "(function (clause (tel) (pats) (con {u_cons} (arg vrw {z}) (arg vrw (con {p_nil} (arg hrw (unknown)))))))"
                    "_",
                    "a parameter of the original is given by a term that mentions the constructor's own arguments",
                    "a refusal of a copy already set aside"
                    "A",
                    "h",
                    "they are given by copies whose own parameters lead back to it",
                    "v",
                    "v",
                    "v",
                    "v",
                    "v",
                    "X",
                    "X",
                    "x",
                    "x",
                    &at("(var 1)"),
                    &def(&f, &[&def(&p1, &["(var 0)"])]),
                    &def(&n("B.N", 1, 5), &[]),
                    &def(&s, &[]),
                    &pi(
                    &pi("v", "x", "(var 0)", &def(&list, &["(var 1)"])),
                    &pi("v", "x", "(var 0)", &pi("v", "xs", &at(1), &at(2))),
                    &pi("v", "x", "(var 0)", &pi("v", "y", "(var 1)", SET)),
                    &pi("v", "xs", &ulist, &ulist),
                    )
                    ),
                    );
                    );
                    + &entry(
                    .args
                    .collect();
                    .collect();
                    .find(|f| &*f.text == text),
                    .iter()
                    .iter()
                    .iter()
                    .map(|a| Arg {
                    .map(|a| Arg {
                    .map(|f| f.value.clone())
                    args: c
                    banned.len() > before,
                    binders: c
                    copy,
                    copy_pars: c.head.pars,
                    Defn::Function(cs.iter().map(|c| self.clause(&e.name, c)).collect())
                    fields: k.fields,
                    if banned.insert(r.copy.clone()) {
                    if h.binders.len() < h.pars {
                    info: a.info,
                    info: a.info,
                    info: a.info,
                    name: b.name.clone(),
                    old.value = new.value.clone();
                    orig: k.orig.clone(),
                    orig: of.clone(),
                    orig_pars: c.head.args.len(),
                    out.insert(f.value.clone(), (con.clone(), k, pi_arity(&e.ty)));
                    pars: c.head.pars,
                    return Pattern::Con(q.clone(), ps);
                    return Pattern::Con(q.clone(), ps);
                    return self.eta_expanded(h, &sp);
                    return Term::Con(q.clone(), sp);
                    return Term::Con(q.clone(), sp);
                    return Term::Def(q.clone(), sp);
                    self.problem(
                    self.problem(
                    self.problem(q, within, "is a quoted name");
                    self.problem(q, within, "is a quoted name");
                    SET,
                    SET,
                    SET,
                    ty: Rc::new(self.term(within, &b.ty)),
                    value: Rc::new(instantiate(&a.value, &ps)),
                    value: Rc::new(self.term(within, &a.value)),
                    value: self.pattern(within, &a.value),
                    why: Why::NamedByALeftCopy {
                    }
                    }
                    })
                    })
                    },
                "(function (clause (tel) (pats (arg vrw (pcon {nil}))) (con {nil})) (clause (tel (b \"x\" vrw {nat}) (b \"xs\" vrw {list})) (pats (arg vrw (pcon {cons} (arg vrw (pvar 1)) (arg vrw (pvar 0))))) (var 0)))",
                "(function (clause (tel) (pats (arg vrw (pproj {cfst}))) {z}) (clause (tel) (pats (arg vrw (pproj {csnd}))) {z}))"
                "(function (clause (tel) (pats) (con {cons} (arg vrw {z}) (arg vrw (con {nil})))))"
                "(function (clause (tel) (pats) (def {cfst} (arg vrw (def {})))))",
                "(function (clause (tel) (pats) (def {fst} (arg hrw (unknown)) (arg vrw (def {})))))",
                "(function (clause (tel) (pats) (lam v \"r\" (def {orig} (arg hrw (unknown)) (arg vrw (var 0))))))"
                "(prim)",
                "a constructor's type binds fewer variables than the copy has parameters",
                "a constructor's type does not end in a type",
                "a constructor's type does not end in a type",
                "A",
                "A",
                "A",
                "after resolving module-application copies, {q} lists {c}, which has no entry (an error of agda2antt's copies pass)"
                "after resolving module-application copies, {q} still mentions {r}, which was dropped (an error of agda2antt's copies pass)"
                "Agda's type of {q} is not the original's type at the arguments the module was applied to"
                "at one position it lists {copy} where the original lists {orig}"
                "every constructor it lists is the original's own, so nothing shows what the module was applied to",
                "h",
                "h",
                "h",
                "it has path constructors, and a copy of a higher inductive type is not resolved",
                "its constructors build {q}, itself a module-application copy, resolved or not (a copy of a copy is not followed further)"
                "its constructors build {q}, which is not a type of the same kind (data or record)"
                "its constructors' types do not all end in one type at the same parameters",
                "module-application copies resolved to their originals: {} data types, {} records, {} constructor names, {} fields",
                "p",
                "the definition of {q} does not name the original's field at its position"
                "the original is applied to fewer arguments than it has parameters",
                "the original's parameters cannot be read off its constructor's type: {what}"
                "v",
                "{by}, a copy that is left as Agda shows it, names {name}, which resolving this one would drop"
                "{q} names a constructor of it, but no constructor it lists has that last name"
                "{} are data types without constructors and of the same last name: if any is a module-application copy nothing in the dump shows it, and each is emitted as a type of its own",
                && args[0].info.visibility == Visibility::Hidden
                && c == con
                && let Some(component) = given.get(pars + k)
                && let Some(Term::Con(c, given)) = sp.get(*pars).map(|a| &*a.value)
                &cdd,
                &cmk,
                &cons,
                &cons,
                &cons_ty,
                &def(&list, &[]),
                &def(&n("B.N", 1, 5), &[]),
                &def(&n("B.N", 1, 5), &[]),
                &def(&n("U._.List", 1, 20), &[]),
                &def(&pr, &[]),
                &format!(
                &format!(
                &format!("(data 1 {nil} {cons})"),
                &format!("(data-cons {cd} w)"),
                &format!("(data-cons {cpair} w)"),
                &format!("(data-cons {list} w)"),
                &format!("(data-cons {list} w)"),
                &format!("(data-cons {list} w)"),
                &format!("(data-cons {list} w)"),
                &format!("(data-cons {list} w)"),
                &format!("(data-cons {list} w)"),
                &format!("(data-cons {list} w)"),
                &format!("(data-cons {nat} w)"),
                &format!("(data-cons {pair} w)"),
                &format!("(data-cons {s} w)"),
                &format!("(function (clause (tel) (pats (arg vrw (pproj {alias}))) {z}))"),
                &format!("(function (clause (tel) (pats) (def {list})))"),
                &format!("(function (clause (tel) (pats) {three}))"),
                &list,
                &mk,
                &n("T.F", 4, 30),
                &n("T.one", 4, 30),
                &n("U._.cons", 5, 20),
                &n("U._.nil", 4, 20),
                &n("U._.snoc", 8, 20),
                &n("U.bad", 9, 20),
                &n("U.p", 22, 20),
                &n("U.two", 6, 20),
                &nil,
                &nil,
                &nil_ty,
                &path,
                &pi(
                &pi(
                &pi(
                &pi(
                &pi(
                &pi(
                &pi("h", "X", SET, &at(0)),
                &pi("h", "X", SET, &at(0)),
                &pi("v", "_", &def(&f, &[&z]), &at(&value)),
                &pi("v", "_", &def(&nat, &[]), &def(&nat, &[])),
                &pi("v", "_", SET, SET),
                &pi("v", "fst", "(var 0)", &pi("v", "snd", "(var 1)", &pat(2))),
                &pi("v", "fst", &nat_, &ppair),
                &pi("v", "fst", &nat_, &ppair),
                &pi("v", "x", "(var 0)", &pi("v", "xs", &at(1), &at(2))),
                &pi("v", "x", "(var 0)", &pi("v", "y", "(var 1)", SET)),
                &pi("v", "X", SET, SET),
                &plist,
                &ppair,
                &s,
                &sq,
                ("U._.List.cons", "U._.List.nil"),
                ("U._.List.nil", "U._.List.cons"),
                (None, None) => p.clone(),
                (None, Some(field)) => Pattern::Proj(field.clone()),
                (Some(h), _) => Pattern::Proj(h.orig.clone()),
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
                );
                + &entry(&odd, &gone, &format!("(data-cons {d} w)"));
                + &entry(&own, &def(&d, &[]), &format!("(data-cons {d} w)"))
                ..
                .all(|p| matches!(p.value, Pattern::Var(_)))
                .any(|r| &*r.copy.text == "V._.List" && matches!(r.why, Why::CopyOfACopy(_)))
                .args = new;
                .chain(fields.iter().map(|f| &f.value))
                .clone()
                .collect(),
                .collect(),
                .collect(),
                .collect(),
                .expect("every candidate has its head")
                .find(|r| &*r.copy.text == copy)
                .get_mut(&c.copy)
                .iter()
                .iter()
                .iter()
                .iter()
                .iter()
                .iter()
                .map(|a| Arg {
                .map(|a| Arg {
                .map(|b| Binder {
                .pats
                .pats
                .refusals
                .refusals
                .tel
                .unwrap_or_else(|| panic!("no refusal of {copy}: {:?}", report.refusals))
                .why
                // (a field takes its record's parameters hidden: only the terms change)
                // an original with the one constructor nil, to keep the copy short
                // every round bans a copy it had not banned, so there are at most as many
                // rounds as copies
                _ => None,
                Arg {
                assert!(
                changed.push((c, new));
                Con {
                copy: 1,
                copy: c.clone(),
                copy: c.copy.clone(),
                copy: c.copy.clone(),
                copy: data.clone(),
                copy: q.clone(),
                cs.iter().map(|c| self.clause(within, c)).collect(),
                data.clone(),
                Defn::Function(cs) => {
                Defn::Record { fields, .. } => fields
                entry(&plist, &pi("v", "A", SET, SET), &format!("(data 1 {pnil})"))
                f,
                f,
                f,
                f,
                f,
                f,
                f,
                f,
                f.clone(),
                for (old, new) in head.args.iter_mut().zip(&new) {
                for r in rs {
                Head {
                if declared_here || !out.contains_key(&f.value) {
                if ps.len() != c.fields {
                if self.heads.contains_key(q) || self.cons.contains_key(q) {
                if self.heads.contains_key(q) || self.cons.contains_key(q) {
                if sp.len() < c.copy_pars || sp.len() > c.copy_pars + c.fields {
                if sp.len() < h.pars {
                info: a.info,
                info: a.info,
                info: a.info,
                info: a.info,
                info: a.info,
                k.copy.clone(),
                k.copy.clone(),
                let (plist, pnil) = (n("P.List", 1, 10), n("P.List.nil", 2, 10));
                let (ps, rest) = sp.split_at(h.pars);
                let before = banned.len();
                let copy = maps.owner.get(r).unwrap_or(r).clone();
                let declared_here = f.value.text.starts_with(&format!("{}.", q.text));
                let head = maps.heads.get_mut(f).expect("every field has its head");
                let mut new = hidden_unknowns(c.orig_pars);
                let mut new: Args = h
                let ps: Vec<Arg<Pattern>> = ps
                let Some(c) = self.cons.get(q) else {
                let Some(c) = self.cons.get(q) else {
                let Some(h) = self.heads.get(q) else {
                let sp = self.args(within, sp);
                let sp = self.args(within, sp);
                maps.cons[&k.copy].clone(),
                n("U.p", 15, 20)
                n("U.p", 15, 20)
                n.clone(),
                names.join(", ")
                nat = def(&n("B.N", 1, 5), &[])
                new.extend(rest.iter().cloned());
                new.extend(sp[c.copy_pars..].iter().cloned());
                omega: true,
                orig: 2
                orig: o.clone(),
                other => other.clone(),
                p.clone()
                Pattern::Con(c.orig.clone(), ps)
                q.clone(),
                Rc::new(self.term(within, b)),
                relevant: true,
                return Err(Why::Parameters(
                return go(&db::apply(&component.value, &sp[pars + 1..]));
                return Ok(Attempt::Refused(vec![Refusal {
                self.args(within, sp),
                self.data, self.records, self.constructors, self.fields
                SET,
                SET,
                SET,
                t.clone()
                Term::Con(c.orig.clone(), new)
                Term::Def(h.orig.clone(), new)
                unreadable.get_or_insert(Why::NoEntry(head.clone()));
                value: Rc::new(db::shift(&a.value, -(fields as isize), 0)),
                value: Rc::new(db::shift(&a.value, missing.len() as isize, 0)),
                value: Rc::new(go(&a.value)),
                value: Rc::new(go(&a.value)),
                value: Rc::new(self.term(within, &a.value)),
                visibility: Visibility::Hidden,
                what,
                what: "constructors",
                why,
                why,
                why: Why::FieldDefinition(_),
                why: Why::Parameters(
                why: Why::SecondName(q.clone()),
                within: within.clone(),
                write!(f, "it lists {copy} {what} where the original lists {orig}")
                || matches!(&entries[q].defn, Defn::DataCons { data, .. } if banned.contains(data));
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
                },
                },
                },
                };
                };
                };
                }]));
            "(con {} (arg vrw {z}) (arg vrw {z}) (arg vrw {z}))",
            "(data 0 {} {})",
            "(data 0 {} {})",
            "(data 1 {} {})",
            "(function)",
            "(function)",
            "(prim)",
            "the module-application copy {} is left as Agda shows it, so antt will not take it for the original (tools/agda2antt/README.md, \"Module applications\"): {}",
            && clause
            && last_part(f) == last_part(q)
            && matches!(&*a[0].value, Term::Def(n, _) if *n == nat)));
            && matches!(&*a[0].value, Term::Var(0, v) if v.is_empty())));
            && matches!(&*a[0].value, Term::Var(1, v) if v.is_empty())));
            && matches!(args.last().map(|a| &*a.value), Some(Term::Var(0, sp)) if sp.is_empty())
            &cmk,
            &cmk,
            &cons,
            &cpair,
            &cpair,
            &def(&cpair, &[]),
            &def(&cpair, &[]),
            &def(&n("P.List", 1, 10), &[&def(&n("P.List", 1, 10), &[])]),
            &format!(
            &format!(
            &format!(
            &format!(
            &format!(
            &format!("(data 1 {mdd})"),
            &format!("(data 1 {nil} {cons})"),
            &format!("(data-cons {cpair} w)"),
            &format!("(data-cons {cpair} w)"),
            &format!("(data-cons {list} w)"),
            &format!("(data-cons {list} w)"),
            &format!("(data-cons {md} w)"),
            &format!("(data-cons {pair} w)"),
            &format!("(data-cons {pr} w)"),
            &format!("(data-cons {} w)", n("U._.List", 1, 20)),
            &format!("(data-cons {} w)", n("U._.List", 1, 20)),
            &format!("(function (clause (tel) (pats) (con {cmk} (arg vrw {z}) (arg vrw {z}))))"),
            &format!("(record {cmk} (field vrw {cfst}) (field vrw {csnd}))"),
            &format!("(record {cmk} (field vrw {fst}) (field vrw {snd}))"),
            &format!("(record {mk} (field vrw {fst}) (field vrw {snd}))"),
            &format!("(record {mk} (field vrw {fst}))"),
            &format!("(record {mk} (field vrw {p1}) (field vrw {p2}))"),
            &fst,
            &list,
            &list,
            &md,
            &mdd,
            &mk,
            &mk,
            &n("U._.List.nil", 2, 20),
            &n("U._.nil", 4, 20),
            &n("U.p", 15, 20),
            &n("U.p", 15, 20),
            &n("U.q", 16, 20),
            &n("U.q", 16, 20),
            &n("U.tail", 7, 20),
            &n("U.two", 6, 20),
            &nat_,
            &nat_,
            &nil,
            &pair,
            &pair,
            &path,
            &pi(
            &pi(
            &pi(
            &pi(
            &pi("h", "A", SET, &at(0)),
            &pi("h", "A", SET, &pi("v", "r", &pat(0), "(var 1)")),
            &pi("h", "A", SET, &pi("v", "r", &pat(0), "(var 1)")),
            &pi("v", "_", &list, &list),
            &pi("v", "A", SET, SET),
            &pi("v", "A", SET, SET),
            &pi("v", "A", SET, SET),
            &pi("v", "fst", &nat_, &pi("v", "snd", &nat_, &ppair)),
            &pi("v", "fst", &nat_, &pi("v", "snd", &nat_, &ppair)),
            &pi("v", "p", &def(&pr, &[]), SET),
            &pi("v", "p1", &nat_, &pi("v", "p2", &nat_, &def(&pr, &[]))),
            &plist,
            &plist_n,
            &plist_n,
            &pr,
            &projected(&fields, &maps.term(copy, &instantiate(theirs, &head.args))),
            &projected(&fields, &maps.term(copy, mine)),
            &report.refusals[..],
            &snd,
            (1, 0, 1)
            (1, 0, 4)
            (1, 2, 1)
            (report.data, report.records, report.constructors),
            (report.records, report.fields, report.constructors),
            (report.records, report.fields, report.constructors),
            )
            )
            )
            )
            )
            )
            )
            )
            )
            )
            )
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
            + &copied_list(
            + &copied_list(
            + &copied_list(&bad, ("U._.List.nil", "U._.List.cons"))
            + &entry(
            + &entry(
            + &entry(
            + &entry(
            + &entry(
            + &entry(
            + &entry(
            + &entry(
            + &entry(
            + &entry(
            + &entry(
            + &entry(
            + &entry(
            + &entry(
            + &entry(
            + &entry(
            + &entry(
            + &entry(
            + &entry(
            + &entry(&alias, &pi("v", "r", &ppair, &nat_), &is_fst)
            + &entry(&base, &def(&s, &[]), &format!("(data-cons {s} w)"))
            + &entry(&cbase, &def(&s, &[]), &format!("(data-cons {cs} w)"))
            + &entry(&cfst, &pi("v", "r", &ppair, &nat_), &is_fst);
            + &entry(&clp, &loop_ty, &format!("(data-cons {cs} w)"));
            + &entry(&csnd, &pi("v", "r", &ppair, &nat_), &field(&snd));
            + &entry(&f, &pi("v", "_", &nat_, SET), "(axiom)");
            + &entry(&fst, &pi("v", "r", &ppair, &nat_), "(function)");
            + &entry(&l_cons, &cons_ty, &format!("(data-cons {list} w)"))
            + &entry(&l_nil, &nil_ty, &format!("(data-cons {list} w)"))
            + &entry(&list, &pi("v", "X", SET, SET), &format!("(data 1 {nil})"))
            + &entry(&list, SET, &format!("(data 0 {nil} {cons})"))
            + &entry(&list, SET, &format!("(data 0 {p_nil} {u_cons})"))
            + &entry(&lp, &loop_ty, &format!("(data-cons {s} w)"))
            + &entry(&m_cons, &cons_ty, &format!("(data-cons {m_list} w)"))
            + &entry(&m_list, SET, &format!("(data 0 {p_nil} {m_cons})"))
            + &entry(&nil, &ulist, &format!("(data-cons {list} w)"))
            + &entry(&p2, &pi("v", "r", &def(&pr, &[]), &nat_), "(function)")
            + &entry(&u_cons, &cons_ty, &format!("(data-cons {list} w)"))
            + &entry(&u_list, SET, &format!("(data 0 {u_nil} {m_cons})"))
            + &entry(&u_nil, &plist(&at_n), &format!("(data-cons {u_list} w)"));
            + &entry(&z, &def(&nat, &[]), &format!("(data-cons {nat} w)"))
            + &original_list()
            + &original_list()
            + &original_list()
            + &original_list()
            + &original_list()
            + &original_list()
            + &users()
            + &users();
            + &users();
            + &{
            ..info
            .any(|e| matches!(&e.defn, Defn::Record { fields, .. } if fields.iter().any(|x| x.value == *f)));
            .clone()
            .collect()
            .collect()
            .collect(),
            .collect();
            .entries
            .entries
            .entries
            .entries
            .expect("one arity for each copied constructor");
            .filter(|(f, of)| f != of)
            .find(|g| last_part(&g[0]) == last_part(q))
            .find(|q| &*q.text == text)
            .find_map(|e| match &e.defn {
            .get(copy)
            .get(oc)
            .get(orig)
            .into_iter()
            .iter()
            .iter()
            .iter_mut()
            .map(|a| Arg {
            .map(|a| Arg {
            .map(|a| Arg {
            .next()
            .ok_or_else(|| Why::NoEntry(copy.clone()))?;
            .ok_or_else(|| Why::NoEntry(oc.clone()))?;
            .ok_or_else(|| Why::NoEntry(orig.clone()))?;
            .replace(&field(&fst), "@")
            .replace(&field(&snd), &field(&fst))
            .replace('@', &field(&snd));
            .unwrap_or_else(|| panic!("no record lists {text}"))
            .unwrap_or_else(|| panic!("no {text}"))
            .values()
            .values()
            .zip(theirs)
            // 'nil' (its one parameter first, as reflection shows it)
            // 'open M a using (c)' in a module that is itself applied with a using-list): that
            // A copy that is LEFT as Agda shows it is not rewritten, and it may name something of
            // a copy that would be resolved (a copy of a copy lists the first copy's constructor,
            // one is left too, and the round is tried again without it.
            // the first copy, made for 'cons': it lists the original's 'nil'
            // the second copy, made for 'nil' at ANOTHER argument than the first copy's 'cons',
            // two = z ∷ [] at the copy's type: the copy's 'cons' (no parameter), the original's
            // which it lists: its constructors disagree, so it is left
            [Refusal {
            _ => continue,
            _ => found = Some(args),
            _ => Ok(None),
            _ => Vec::new(),
            agrees(second, &k.orig)?;
            Arg {
            args,
            args,
            args.push(Arg {
            assert!(l.order.iter().any(|q| &*q.text == kept), "{kept}");
            assert!(resolve(&mut l).unwrap().lines().is_empty(), "{listed}");
            assert_eq!((&*con.text, *k, *pars), ("P.mk", 0, 1), "{dump}");
            Attempt::Done(r) => break r,
            Attempt::Refused(rs) => {
            binders: binders(&e.ty, pars),
            binders: binders(&lib.entries[q].ty, pars),
            body: c.body.as_ref().map(|b| Rc::new(self.term(within, b))),
            break;
            break;
            check_types(lib, &maps, c).err()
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
            continue;
            copy,
            copy: c.clone(),
            copy: con.clone(),
            copy: copy.len(),
            defn: match &e.defn {
            Defn::Data { cons, .. } => cons.iter().collect(),
            Defn::Data { pars, cons } => read_data(lib, q, *pars, cons),
            Defn::Record { con, fields } => read_record(lib, q, e, con, fields),
            Defn::Record { con, fields } => std::iter::once(con)
            Err(disagrees())
            Err(why) => refused.push(Refusal {
            f,
            fields,
            fields: own.len(),
            fixity: e.fixity.clone(),
            for (f, _) in &c.fields {
            for (k, f) in fields.iter().enumerate() {
            format!(
            format!(
            format!("(function (clause (tel) (pats) (lam v \"r\" (def {fst} (arg vrw (var 0))))))");
            h.args
            h.orig.clone(),
            if &*copy.text == "U._.List" && &*within.text == "U.bad")
            if &*copy.text == "U._.S")
            if let Some((con, k, pars)) = fields.get(f)
            if mentions_below(&a.value, fields) {
            if new != maps.heads[&c.copy].args {
            if of_a_left_copy {
            info: *info,
            info: ArgInfo {
            let (con, k, pars) = &fields[&name_of(&l, "P.Pair.fst")];
            let dump = entry(&d, SET, &format!("(data 0 {listed})"))
            let field = maps.heads.get(f).map_or(f, |h| &h.orig);
            let fields = projections(&l);
            let l = lib(&dump);
            let mut l = lib(&dump);
            let names: Vec<&str> = group.iter().map(|q| &*q.text).collect();
            let new = maps.args(&c.copy, &maps.heads[&c.copy].args);
            let of_a_left_copy = banned.contains(q)
            let sp = args(sp);
            maps.cons.insert(
            maps.field_aliases.insert(q.clone(), field.clone());
            maps.heads
            maps.heads.insert(
            maps.owner.insert(f.clone(), c.copy.clone());
            maps.owner.insert(k.copy.clone(), c.copy.clone());
            matches!(&*args[0].value, Term::Unknown)
            matches!(&*args[2].value, Term::Con(c, a) if &*c.text == "P.List.nil" && a.len() == 1)
            matches!(&*args[2].value, Term::Con(c, a) if &*c.text == "P.List.nil" && a.len() == 1)
            matches!(&cs[0].pats[0].value, Pattern::Con(c, ps) if &*c.text == "P.List.nil" && ps.is_empty())
            matches!(&cs[1].pats[0].value, Pattern::Con(c, ps) if &*c.text == "P.List.cons" && ps.len() == 2)
            matches!(&report.refusals[..], [Refusal { copy, why: Why::Names { .. } }] if &*copy.text == "U._.List")
            matches!(&report.refusals[..], [Refusal { copy, why: Why::PathConstructors }]
            matches!(&report.refusals[..], [Refusal { copy, why: Why::Use { within, .. } }]
            matches!(&report.refusals[..], [Refusal { why: Why::SecondName(q), .. }] if &*q.text == "U._.snoc")
            matches!(&report.refusals[..], [Refusal { why: Why::TypeDisagrees(q), .. }] if &*q.text == "U._.List.cons")
            matches!(cs[0].body.as_deref(), Some(Term::Con(c, a)) if &*c.text == "P.mk" && a.len() == 3)
            matches!(cs[0].body.as_deref(), Some(Term::Def(f, a)) if &*f.text == "P.Pair.fst" && a.len() == 2)
            matches!(refusal_after(&nil, "").why, Why::NoEntry(q) if &*q.text == "U._.List.nil")
            matches!(refusal_after(&second, &wrong).why, Why::TypeDisagrees(q) if &*q.text == "U._.nil")
            n("H.Only", 1, 50),
            n("H.Only.squash", 2, 50),
            n("H.S", 1, 50),
            n("H.S.base", 2, 50),
            n("H.S.loop", 3, 50),
            n("M._.cons", 5, 20),
            n("M._.List", 1, 20),
            n("P.List", 1, 10),
            n("P.List.cons", 3, 10)
            n("P.List.cons", 3, 10)
            n("P.List.cons", 3, 10),
            n("P.List.nil", 2, 10),
            n("P.List.nil", 2, 10),
            n("P.List.nil", 2, 10),
            n("P.List.nil", 2, 10),
            n("P.mk", 12, 10),
            n("P.mk", 12, 10),
            n("P.mk", 12, 10),
            n("P.Pair", 11, 10),
            n("P.Pair", 11, 10),
            n("P.Pair", 11, 10),
            n("P.Pair.fst", 13, 10),
            n("P.Pair.fst", 13, 10),
            n("P.Pair.fst", 13, 10),
            n("P.Pair.snd", 14, 10),
            n("P.Path", 1, 60),
            n("P.Path", 1, 60),
            n("R.mk", 2, 80),
            n("R.Pr", 1, 80),
            n("R.Pr.p1", 3, 80),
            n("R.Pr.p2", 4, 80),
            n("U._.cons", 5, 20)
            n("U._.List", 1, 30),
            n("U._.List.cons", 3, 20)
            n("U._.List.nil", 2, 20),
            n("U._.mk", 12, 20),
            n("U._.mk", 12, 20),
            n("U._.nil", 4, 30),
            n("U._.Pair", 11, 20),
            n("U._.Pair", 11, 20),
            n("U._.Pair.fst", 13, 20),
            n("U._.Pair.fst", 13, 20),
            n("U._.Pair.snd", 14, 20),
            n("U._.S", 1, 20),
            n("U._.S.base", 2, 20),
            n("U._.S.loop", 3, 20),
            name: e.name.clone(),
            None => by_name.push(vec![q.clone()]),
            None => refused.push(Refusal {
            None => Why::Parameters("it lists no constructor"),
            None => {
            Ok(())
            Ok(None) => {}
            Ok(Some(c)) => out.push(c),
            orig,
            orig,
            orig: oc.clone(),
            orig: ocon.clone(),
            orig: orig.len(),
            out.extend(fields.iter().map(|f| f.value.clone()));
            out.push(con.clone());
            out.push(format!(
            own = true;
            panic!("{:?}", cs[0].body)
            panic!("{:?}", report.indistinguishable)
            panic!("{:?}", report.refusals)
            panic!()
            panic!()
            panic!()
            panic!()
            panic!()
            panic!()
            panic!()
            panic!()
            panic!()
            panic!()
            panic!()
            panic!()
            panic!()
            panic!()
            panic!()
            panic!()
            pars,
            pars,
            pats: c
            Pattern::Con(q, ps) => {
            Pattern::Dot(t) => Pattern::Dot(Rc::new(self.term(within, t))),
            Pattern::Lit(Literal::Name(q)) => {
            Pattern::Proj(f) => match (self.heads.get(f), self.field_aliases.get(f)) {
            Pattern::Var(_) | Pattern::Lit(_) | Pattern::Absurd(_) => p.clone(),
            principal: e.principal,
            Rc::new(go(b)),
            refusal_after(&both, &one).why,
            refusal_after(&listed, &record).why,
            refusal_after(&nil, &at_itself).why,
            refusal_after(&plist_n, &bare).why,
            refused.extend(changed.iter().map(|(c, _)| Refusal {
            refused.push(Refusal {
            report
            report
            return Err(format!(
            return Err(format!(
            return Err(Why::FieldDefinition(f.clone()));
            return Err(Why::FieldDefinition(f.clone()));
            return Err(Why::Names {
            return Err(Why::Parameters(
            return Err(Why::Parameters(
            return Err(Why::Parameters(
            return Err(Why::TypeDisagrees(c.clone()));
            same_type(&x.value, &y.value) && same_type(xb, yb)
            self.copy, self.why
            SET,
            SET,
            SET,
            Some(_) => paths = true,
            Some(_) => Why::OnlyTheOriginals,
            Some(Defn::Data { .. } | Defn::Record { .. }) => types.push(head),
            Some(f) if *f != args => return Err(Why::ConstructorsDisagree),
            Some(group) => group.push(q.clone()),
            Some(k) => second.push((
            Some(why) if !own => Err(why),
            Some(Why::CopyOfACopy(c.head.orig.clone()))
            tel: c
            Term::Con(q, sp) => {
            Term::Def(f.clone(), sp)
            Term::Def(q, sp) => {
            Term::Lam(info.visibility, name.clone(), Rc::new(body))
            Term::Lam(v, n, b) => Term::Lam(*v, n.clone(), Rc::new(self.term(within, b))),
            Term::Lit(Literal::Name(q)) => {
            Term::Meta(m, sp) => Term::Meta(m.clone(), self.args(within, sp)),
            Term::PatLam(cs, sp) => Term::PatLam(
            Term::Pi(a, n, b) => Term::Pi(
            Term::Sort(_) | Term::Lit(_) | Term::Unknown => t.clone(),
            Term::Sort(Sort::Prop(l)) => Term::Sort(Sort::Prop(Rc::new(self.term(within, l)))),
            Term::Sort(Sort::Set(l)) => Term::Sort(Sort::Set(Rc::new(self.term(within, l)))),
            Term::Var(i, sp) => Term::Var(*i, self.args(within, sp)),
            ty: Rc::new(self.term(&e.name, &e.ty)),
            unreadable.get_or_insert(Why::Parameters(
            value: Rc::new(Term::Unknown),
            value: Rc::new(Term::Var(missing.len() - 1 - j, Vec::new())),
            visibility: Visibility::Hidden,
            what,
            why("M._.List"),
            why: Why::Use {
            Why::ConstructorsDisagree
            Why::ConstructorsDisagree => f.write_str(
            Why::CopyOfACopy(q) => write!(
            Why::Count {
            Why::Count { what, copy, orig } => {
            Why::FieldDefinition(q) => write!(
            Why::ListsTheOriginals(q) => write!(f, "it lists {q}, which the original lists too"),
            Why::NamedByALeftCopy { name, by } => write!(
            Why::NamedByALeftCopy { name, by } if &*name.text == "M._.cons" && &*by.text == "U._.List"
            Why::Names { copy, orig } => write!(
            Why::NoEntry(q) => write!(f, "the dump has no entry for {q}, which it lists or builds"),
            Why::NotOfItsKind(q) => write!(
            Why::NotOfItsKind(q) if &*q.text == "P.List"
            Why::OnlyTheOriginals => f.write_str(
            Why::Parameters(_)
            Why::Parameters(what) => write!(
            Why::PathConstructors => f.write_str(
            Why::SecondName(q) => write!(
            Why::TypeDisagrees(q) => write!(
            Why::Use { within, what } => write!(f, "a use of it in {within} {what}"),
            x == y && args(xs, ys)
            x.clone(),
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
            }));
            }),
            }),
            });
            });
            });
            },
            },
            },
            },
            },
            }]
        && let Term::Pi(a, x, b) = cur
        (Term::Con(x, xs), Term::Con(y, ys)) | (Term::Def(x, xs), Term::Def(y, ys)) => {
        (Term::Lam(_, _, x), Term::Lam(_, _, y)) => same_type(x, y),
        (Term::Pi(x, _, xb), Term::Pi(y, _, yb)) => {
        (Term::Sort(_), Term::Sort(_)) => true,
        (Term::Unknown, _) | (_, Term::Unknown) => true,
        (Term::Var(x, xs), Term::Var(y, ys)) => x == y && args(xs, ys),
        )
        )
        )
        ) + &entry(
        ) + &entry(
        ) + &entry(
        ) + &entry(
        ) + &entry(
        ) + &entry(
        ) + &entry(
        ) + &entry(
        ) + &entry(
        ) + &entry(
        ) + &entry(
        ) + &entry(
        ) + &entry(&cfst, &pi("v", "r", &ppair, &nat_), &field(&fst))
        ) + &entry(&p1, &pi("v", "r", &def(&pr, &[]), &nat_), "(function)")
        ) {
        ));
        ));
        ));
        ));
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
        .cloned()
        .collect()
        .collect();
        .collect();
        .collect();
        .filter(|(c, oc)| c != oc)
        .filter(|q| !dropped.contains(q))
        .find(|(c, o)| orig.contains(c) && c != o)
        .iter()
        .iter()
        .iter()
        .iter()
        .map(|(c, _)| c.clone())
        .map(|_| Arg {
        .map(|args| (args, arities))
        .map(|q| (q.clone(), maps.entry(&lib.entries[q])))
        .ok_or(Why::Parameters("it lists no constructor"))
        .order
        .zip(ocons)
        .zip(orig)
        // 'cons' got the original's parameter put first; 'nil' is as it was
        // 'open Pair public' inside the applied module: beside the copied field U._.Pair.fst Agda
        // (as Agda prints it: the copy's list holds the ONE name of the copied constructor, which
        // (ONE of them the original's, at its own position, is a copy made for the others:
        // (the copied fields alone: an original's own name is not rewritten)
        // a constructor of its own first or last, and one whose type ends in a name the dump
        // a copy made for the CONSTRUCTOR alone ('open P N using (mk)'): it lists the original's own
        // a COPY of it is refused as one, with that reason
        // a field applied as a function takes the original's parameter first
        // a field defined as ANOTHER field of the original refuses the record
        // a field takes its record's parameters hidden
        // a listed constructor without an entry
        // a_copy_made_for_some_constructors_is_resolved_and_the_others_stay)
        // all of its constructors are path constructors
        // both copies and their constructors are still there
        // both sides once the maps have rewritten them
        // cons's field is a P.List N where the original's, at N, is an N
        // d : F (p1 p) → D. Applied at (mk z z), Agda shows the copy's d : F z → M.D (mk z z).
        // data S : Set, base : S, loop : Path S base base (Path a primitive): not a copy, and
        // every constructor it lists is the original's own: nothing to read the parameters off
        // fewer constructors than the original
        // fields, which are no copies and stay as they are written
        // has no entry for
        // is what it would have been read from
        // left as Agda shows it
        // module P (A : Set): record Pair : Set, constructor mk, fields fst snd : A; applied at N
        // module T (X : Set): open import P X. The copy has one parameter, the original's is
        // nothing is reported
        // nothing says it is a copy; without a constructor of its own, an unreadable constructor
        // one constructor builds the original, the other the copy itself
        // record Pr : Set, constructor mk, fields p1 p2 : N; module M (p : Pr): data D : Set,
        // shows U._.fst, a function that is the field, and a copattern names that one
        // T._.List used bare, as a function Set → Set: it becomes λ X. P.List X
        // tail's patterns use the original's constructors and keep their sub-patterns
        // terms use too; there is no second name)
        // that parameter: T._.List Y becomes P.List Y.
        // the constructors build the original at different parameters
        // the copied constructor's term gets the original's parameter put first
        // the copy and all four constructor names are gone
        // the copy stays, as Agda shows it
        // the copy's one parameter is replaced by the original's one
        // the function itself stays
        // the original applied to no argument where it has a parameter
        // the original still lists both of its constructors
        // the record constructors and fields a projection is computed by are originals' on
        // two : P.List N
        // two = P.List.cons {_} z (P.List.nil {_}): the original's one parameter comes first
        // U._.cons applied to three arguments where it has no parameter and two fields
        // V._.List's constructors build U._.List, itself a copy
        // what the constructors of a data type build is a record
        _ => a == b,
        a.len() == b.len() && a.iter().zip(b).all(|(x, y)| same_type(&x.value, &y.value))
        agrees(&k.copy, &k.orig)?;
        agrees(f, of)?;
        args.iter()
        arities.push(fields);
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
        assert!(
        assert!(
        assert!(
        assert!(&*c.text == "P.List.cons" && args.len() == 3);
        assert!(&*f.text == "P.Pair.fst" && args.len() == 2);
        assert!(good().contains(from), "{from}");
        assert!(l.order.iter().all(|q| !q.text.starts_with("U._.")));
        assert!(l.order.iter().all(|q| !q.text.starts_with("U._.")));
        assert!(l.order.iter().all(|q| !q.text.starts_with("U._.")));
        assert!(l.order.iter().all(|q| !q.text.starts_with("U._.")));
        assert!(l.order.iter().any(|q| &*q.text == "U._.fst"));
        assert!(l.order.iter().any(|q| &*q.text == "U._.List"));
        assert!(l.order.iter().any(|q| &*q.text == "U._.List"));
        assert!(l.order.iter().any(|q| &*q.text == "U._.List"));
        assert!(matches!(
        assert!(matches!(
        assert!(matches!(
        assert!(matches!(
        assert!(matches!(&**b, Term::Def(q, a) if &*q.text == "P.List"
        assert!(matches!(&**body, Term::Def(q, a) if &*q.text == "P.List"
        assert!(matches!(&*args[0].value, Term::Def(n, _) if &*n.text == "B.N"));
        assert!(matches!(&*cs[1].tel[1].ty, Term::Def(q, _) if *q == plist));
        assert!(matches!(&*p.ty, Term::Def(q, a) if &*q.text == "P.Pair" && a.len() == 1));
        assert!(matches!(&*two.ty, Term::Def(q, a) if &*q.text == "P.List" && a.len() == 1));
        assert!(matches!(&*two.ty, Term::Def(q, a) if *q == plist
        assert!(matches!(&cs[0].pats[0].value, Pattern::Proj(f) if &*f.text == "P.Pair.fst"));
        assert!(matches!(&cs[0].pats[0].value, Pattern::Proj(f) if &*f.text == "P.Pair.fst"));
        assert!(report.lines().is_empty());
        assert!(report.lines().is_empty(), "{:?}", report.lines());
        assert!(report.refusals.is_empty());
        assert!(report.refusals.is_empty());
        assert!(report.refusals.is_empty());
        assert!(report.refusals.is_empty(), "{:?}", report.refusals);
        assert!(report.refusals.is_empty(), "{:?}", report.refusals);
        assert!(report.refusals.is_empty(), "{:?}", report.refusals);
        assert!(resolve(&mut l).unwrap().lines().is_empty());
        assert_eq!(
        assert_eq!(
        assert_eq!(
        assert_eq!(
        assert_eq!(
        assert_eq!(&*c.text, "P.List.cons");
        assert_eq!(&*r.copy.text, "U._.List");
        assert_eq!((&*c.text, args.len()), ("P.List.cons", 3));
        assert_eq!((report.data, report.constructors), (1, 1));
        assert_eq!((report.records, report.refusals.len()), (1, 0));
        assert_eq!(args.len(), 3);
        assert_eq!(cons.len(), 2);
        assert_eq!(l.order, before);
        assert_eq!(l.order.len(), 2);
        assert_eq!(l.order.len(), 4);
        assert_eq!(names, ["P.Empty", "U._.Empty"]);
        assert_eq!(refusal_after(&both, &theirs).why, Why::OnlyTheOriginals);
        assert_eq!(refusal_after(&nil, &own).why, Why::ConstructorsDisagree);
        assert_eq!(report.data, 0);
        assert_eq!(report.data, 0);
        assert_eq!(report.data, 0);
        assert_eq!(report.data, 0);
        assert_eq!(report.data, 0);
        assert_eq!(report.data, 1);
        assert_eq!(report.data, 1);
        assert_eq!(report.data, 1);
        assert_eq!(why("U._.List"), Why::ConstructorsDisagree);
        assert_eq!(x, "X");
        Clause {
        clauses_refs(cs, &mut refs);
        con: ocon,
        cons: HashMap::new(),
        cons: ocons,
        cons: pairs,
        cons: vec![ConPair {
        constructors: maps.cons.len(),
        copy: q.clone(),
        copy: q.clone(),
        copy: usize,
        cur = b;
        cur = b;
        cur = b;
        data: cands.iter().filter(|c| c.kind == Kind::Data).count(),
        Defn::Axiom | Defn::Prim | Defn::Error => {}
        Defn::Data { cons, .. } => out.extend(cons.iter().cloned()),
        Defn::DataCons { data, .. } => out.push(data.clone()),
        Defn::Function(cs) => clauses_refs(cs, &mut out),
        Defn::Record { con, fields } => {
        entries,
        Entry {
        entry(
        entry(
        entry(&list, SET, &format!("(data 0 {l_nil} {l_cons})"))
        entry(&nat, SET, &format!("(data 0 {z} {s})"))
        Err(why)
        Err(Why::ConstructorsDisagree)
        Err(Why::PathConstructors)
        field_aliases: HashMap::new(),
        fields: cands.iter().map(|c| c.fields.len()).sum(),
        fields: ofields,
        fields: own
        fields: Vec::new(),
        for (c, new) in changed {
        for (f, of) in &c.fields {
        for a in &oargs[..opars] {
        for c in cands {
        for dump in [format!("{original}{copy}"), format!("{copy}{original}")] {
        for k in &c.cons {
        for kept in ["M._.List", "M._.cons", "U._.List", "U._.nil"] {
        for listed in [format!("{own} {odd}"), format!("{odd} {own}")] {
        format!("(def {name}{args})")
        format!("(entry {name} (type {ty}) {defn} {FIX})\n")
        format!("(pi {vis}rw \"{x}\" {a} {b})")
        format!("[\"{text}\" {idx} {module}]")
        head: Head {
        head: Head {
        heads: HashMap::new(),
        if !matches!(&lib.entries[q].defn, Defn::Data { cons, .. } if cons.is_empty()) {
        if !refs.contains(of) {
        if banned.contains(q) {
        if c == oc {
        if changed.is_empty() {
        if head == q {
        if is_field
        if last_part(c) != last_part(o) {
        if let Defn::Record { con, fields } = &e.defn {
        if let Some(c) = listed.into_iter().find(|c| !entries.contains_key(*c)) {
        if let Some(k) = c.cons.iter().find(|k| k.copy == *listed) {
        if let Some(r) = refs.iter().find(|r| dropped.contains(r)) {
        if let Some(why) = why {
        if maps.cons.contains_key(q) {
        if maps.heads.contains_key(q) {
        if n < pars {
        if oargs.len() < opars {
        if pi_arity(&oe.ty) != opars + fields {
        if rounds > cands.len() {
        if same_type(
        if self.data + self.records + self.constructors + self.fields > 0 {
        kind: Kind::Data,
        kind: Kind::Record,
        let (_, end) = result(&ce.ty);
        let (cd, cdd) = (n("U._.D", 1, 20), n("U._.D.d", 2, 20));
        let (cpair, cmk) = (n("U._.Pair", 11, 20), n("U._.mk", 12, 20));
        let (cpair, cmk, cfst) = (
        let (cpair, cmk, cfst, csnd) = (
        let (cs, cbase, clp) = (
        let (d, own, odd) = (n("X.D", 1, 70), n("X.D.c", 2, 70), n("X.D.p", 3, 70));
        let (l_nil, l_cons) = (n(listed.0, 2, 20), n(listed.1, 3, 20));
        let (list, nil, cons) = (
        let (md, mdd) = (n("M.D", 1, 90), n("M.D.d", 2, 90));
        let (n, end) = result(&ce.ty);
        let (nat, z, s) = (n("B.N", 1, 5), n("B.N.z", 2, 5), n("B.N.s", 3, 5));
        let (nil, cons) = (n("U._.nil", 4, 20), n("U._.cons", 5, 20));
        let (nil, cons) = (n("V._.List.nil", 2, 40), n("V._.List.cons", 3, 40));
        let (p_nil, m_list, m_cons, u_list, u_nil) = (
        let (p_nil, u_cons) = (n("P.List.nil", 2, 10), n("U._.cons", 5, 20));
        let (pair, mk, fst) = (
        let (pair, mk, fst) = (
        let (pair, mk, fst, snd) = (
        let (pr, mk, p1, p2) = (
        let (s, base, lp, path) = (
        let (s, sq, path) = (
        let [clause] = &cs[..] else { continue };
        let [group] = &report.indistinguishable[..] else {
        let [r] = &report.refusals[..] else {
        let alias = n("U._.fst", 21, 20);
        let args: String = args.iter().map(|a| format!(" (arg vrw {a})")).collect();
        let at = |k: usize| def(&list, &[&format!("(var {k})")]);
        let at = |k: usize| def(&n("P.List", 1, 10), &[&format!("(var {k})")]);
        let at = |k: usize| def(&n("P.List", 1, 10), &[&format!("(var {k})")]);
        let at = |p: &str| def(&md, &[p]);
        let at_itself = nil.replace(
        let at_n = plist(&nat_ty);
        let b = format!("(con {base})");
        let bad = def(&n("P.List", 1, 10), &[&def(&n("B.N", 1, 5), &[])]);
        let bare = def(&n("P.List", 1, 10), &[]);
        let before = l.order.clone();
        let body = Term::Def(
        let both = format!(
        let ce = lib
        let ce = lib.entries.get(c).ok_or_else(|| Why::NoEntry(c.clone()))?;
        let ce = lib.entries.get(c).ok_or_else(|| Why::NoEntry(c.clone()))?;
        let cons = n("T._.List.cons", 3, 30);
        let cons_ty = pi("v", "x", &nat_ty, &pi("v", "xs", &at_n, &at_n));
        let cons_ty = pi("v", "x", &nat_ty, &pi("v", "xs", &plist, &plist));
        let cons_ty = pi("v", "x", elem, &pi("v", "xs", &plist, &plist));
        let copy = entry(
        let copy = entry(&cd, SET, &format!("(data 0 {cdd})"))
        let copy = entry(&cpair, SET, &format!("(record {cmk} (field vrw {cfst}))"))
        let copy = entry(&cpair, SET, &format!("(record {cmk} (field vrw {fst}))"));
        let copy = entry(&cs, SET, &format!("(data 0 {cbase} {clp})"))
        let copy = self.owner.get(name).unwrap_or(name).clone();
        let Defn::Data { cons, .. } = &l.entries[&name(&l, "P.List")].defn else {
        let Defn::DataCons { data, .. } = &lib.entries[q].defn else {
        let Defn::Function(cs) = &fe.defn else {
        let Defn::Function(cs) = &l.entries[&name(&l, "T.F")].defn else {
        let Defn::Function(cs) = &l.entries[&name(&l, "U.p")].defn else {
        let Defn::Function(cs) = &l.entries[&name(&l, "U.p")].defn else {
        let Defn::Function(cs) = &l.entries[&name(&l, "U.q")].defn else {
        let Defn::Function(cs) = &l.entries[&name(&l, "U.q")].defn else {
        let Defn::Function(cs) = &l.entries[&name(&l, "U.tail")].defn else {
        let Defn::Function(cs) = &lib.entries[q].defn else {
        let Defn::Function(cs) = &one.defn else {
        let Defn::Function(cs) = &p.defn else {
        let Defn::Function(cs) = &two.defn else {
        let Defn::Function(cs) = &two.defn else {
        let disagrees = || Why::TypeDisagrees(copy.clone());
        let dump = entry(&s, SET, &format!("(data 0 {base} {lp})"))
        let dump = good()
        let dump = good()
        let dump = good()
        let dump = nat()
        let dump = nat()
        let dump = nat()
        let dump = nat()
        let dump = nat()
        let dump = nat()
        let e = &lib.entries[q];
        let e = &lib.entries[q];
        let e = |m: &str, h: u64| entry(&n(&format!("{m}.Empty"), 1, h), SET, "(data 0)");
        let f = n("R.F", 5, 80);
        let fe = lib.entries.get(f).ok_or_else(|| Why::NoEntry(f.clone()))?;
        let field = |orig: &str| {
        let fields = copied_arities
        let fields = n - pars;
        let for_mk = entry(
        let gone = def(&n("X.Gone", 9, 70), &[]);
        let hidden = |info: ArgInfo| ArgInfo {
        let is_field = lib
        let is_fst =
        let list = def(&n("U._.List", 1, 20), &[]);
        let list = n("T._.List", 1, 30);
        let list = n("T._.List", 1, 30);
        let list = n("U._.List", 1, 20);
        let list = n("U._.List", 1, 20);
        let list = n("U._.List", 1, 20);
        let list = n("V._.List", 1, 40);
        let listed = format!(
        let listed: Vec<&QName> = match &entries[q].defn {
        let loop_ty = def(&path, &[&def(&s, &[]), &b, &b]);
        let mine = past(&ce.ty, head.pars).ok_or_else(disagrees)?;
        let missing = &h.binders[given.len()..];
        let mk_user = entry(
        let mut args = Args::new();
        let mut changed = Vec::new();
        let mut l = lib(&(dump + &copy));
        let mut l = lib(&(e("P", 10) + &e("U._", 20)));
        let mut l = lib(&(nat() + &original + &copy + &user));
        let mut l = lib(&(nat() + &original + &for_mk + &mk_user));
        let mut l = lib(&(nat() + &original + &swapped + &user));
        let mut l = lib(&(nat() + &original + &user));
        let mut l = lib(&(nat() + &original_list()));
        let mut l = lib(&(nat() + &records + &original + &copy));
        let mut l = lib(&(prim.clone() + &only));
        let mut l = lib(&dump);
        let mut l = lib(&dump);
        let mut l = lib(&dump);
        let mut l = lib(&dump);
        let mut l = lib(&dump);
        let mut l = lib(&dump);
        let mut l = lib(&dump);
        let mut l = lib(&dump);
        let mut l = lib(&dump);
        let mut l = lib(&dump);
        let mut l = lib(&good());
        let mut l = lib(&good().replace(from, to));
        let mut out = Vec::new();
        let mut ps: Args = given
        let mut refs = Vec::new();
        let names: Vec<&str> = group.iter().map(|q| &*q.text).collect();
        let nat = name(&l, "B.N");
        let nat_ = def(&n("B.N", 1, 5), &[]);
        let nat_ = def(&n("B.N", 1, 5), &[]);
        let nat_ = def(&n("B.N", 1, 5), &[]);
        let nat_ty = def(&n("B.N", 1, 5), &[]);
        let nat_ty = def(&n("B.N", 1, 5), &[]);
        let nil = entry(
        let nil = n("T._.List.nil", 2, 30);
        let nil = n("T._.List.nil", 2, 30);
        let nil_ty = plist.clone();
        let oe = lib
        let oe = lib
        let one = &l.entries[&name(&l, "T.one")];
        let one = format!("(data 0 {})", n("U._.List.cons", 3, 20));
        let only = entry(&s, SET, &format!("(data 0 {sq})"))
        let original = entry(
        let original = entry(
        let original = entry(
        let original = entry(&pair, SET, &format!("(record {mk} (field vrw {fst}))"))
        let own = nil.replace(&plist_n, &def(&n("U._.List", 1, 20), &[]));
        let p = &l.entries[&name(&l, "U.p")];
        let pat = |k: usize| def(&pair, &[&format!("(var {k})")]);
        let plist = def(&n("P.List", 1, 10), &[&def(&n("B.N", 1, 5), &[])]);
        let plist = def(&n("P.List", 1, 10), &[&def(&n("B.N", 1, 5), &[])]);
        let plist = def(&n("P.List", 1, 10), &[&def(&n("B.N", 1, 5), &[])]);
        let plist = def(&n("P.List", 1, 10), &[&def(&n("B.N", 1, 5), &[])]);
        let plist = name(&l, "P.List");
        let plist = |arg: &str| def(&n("P.List", 1, 10), &[arg]);
        let plist_n = def(&n("P.List", 1, 10), &[&def(&n("B.N", 1, 5), &[])]);
        let ppair = def(&pair, &[&nat_]);
        let ppair = def(&pair, &[]);
        let prim = entry(
        let read = match &e.defn {
        let record = format!("(record {})", n("P.List.nil", 2, 10));
        let records = entry(
        let refs = entry_refs(&entries[q]);
        let report = resolve(&mut l).unwrap();
        let report = resolve(&mut l).unwrap();
        let report = resolve(&mut l).unwrap();
        let report = resolve(&mut l).unwrap();
        let report = resolve(&mut l).unwrap();
        let report = resolve(&mut l).unwrap();
        let report = resolve(&mut l).unwrap();
        let report = resolve(&mut l).unwrap();
        let report = resolve(&mut l).unwrap();
        let report = resolve(&mut l).unwrap();
        let report = resolve(&mut l).unwrap();
        let report = resolve(&mut l).unwrap();
        let report = resolve(&mut l).unwrap();
        let report = resolve(&mut l).unwrap();
        let report = resolve(&mut l).unwrap();
        let report = resolve(&mut l).unwrap();
        let report = resolve(&mut l).unwrap();
        let report = resolve(&mut l).unwrap();
        let report = resolve(&mut l).unwrap();
        let report = resolve(&mut l).unwrap();
        let second = entry(
        let Some(c) = cands.iter().find(|c| c.copy == *data) else {
        let Some(Term::Con(c, args)) = cs[0].body.as_deref() else {
        let Some(Term::Con(c, args)) = cs[0].body.as_deref() else {
        let Some(Term::Con(c, args)) = cs[0].body.as_deref() else {
        let Some(Term::Def(f, args)) = cs[0].body.as_deref() else {
        let Some(Term::Lam(_, _, body)) = clause.body.as_deref() else {
        let Some(Term::Lam(Visibility::Visible, x, body)) = cs[0].body.as_deref() else {
        let swapped = copy
        let Term::Def(_, oargs) = end else {
        let Term::Def(f, args) = &**body else {
        let Term::Def(head, _) = end else {
        let Term::Pi(_, _, b) = &**b else { panic!() };
        let Term::Pi(_, _, b) = &*one.ty else {
        let Term::Pi(_, _, b) = cur else { return None };
        let theirs = format!(
        let theirs = past(&oe.ty, head.args.len()).ok_or_else(disagrees)?;
        let three = format!(
        let two = &l.entries[&name(&l, "U.two")];
        let two = &l.entries[&name(&l, "U.two")];
        let ulist = def(&n("U._.List", 1, 20), &[]);
        let user = copy
        let user = entry(
        let value = format!("(con {mk} (arg vrw {z}) (arg vrw {z}))");
        let why = if banned.contains(&c.head.orig) || maps.heads.contains_key(&c.head.orig) {
        let why = |copy: &str| {
        let wrong = second.replace(&plist, &pi("v", "x", &def(&n("B.N", 1, 5), &[]), &plist));
        let z = format!("(con {})", n("B.N.z", 2, 5));
        let z = format!("(con {})", n("B.N.z", 2, 5));
        let z = format!("(con {})", n("B.N.z", 2, 5));
        let z = format!("(con {})", n("B.N.z", 2, 5));
        let z = format!("(con {})", n("B.N.z", 2, 5));
        let z = format!("(con {})", n("B.N.z", 2, 5));
        lib.entries
        lib.entries = r.entries;
        lib.order
        lib.order = r.order;
        Library::parse(dump).unwrap()
        maps.cons.insert(q, con);
        maps.heads.insert(c.copy.clone(), c.head.clone());
        maps.owner.insert(q.clone(), data);
        maps.seconds.push((q.clone(), listed));
        match &found {
        match attempt(lib, &banned)? {
        match by_name
        match c.cons.iter().find(|k| last_part(&k.copy) == last_part(q)) {
        match lib.entries.get(head).map(|e| &e.defn) {
        match p {
        match read {
        match self {
        match t {
        missing.iter().rev().fold(body, |body, (info, name)| {
        n += 1;
        nat()
        None => Ok(()),
        Ok(Some((*first).clone()))
        order,
        orig: usize,
        out
        out.extend(self.indistinguishable.iter().map(|group| {
        out.extend(self.refusals.iter().map(Refusal::to_string));
        out.push((a.info, x.clone()));
        owner: HashMap::new(),
        pairs.push(ConPair {
        pars: opars,
        problems: RefCell::new(Vec::new()),
        ps.extend(missing.iter().enumerate().map(|(j, (info, _))| Arg {
        r.clone()
        records: cands.iter().filter(|c| c.kind == Kind::Record).count(),
        report.constructors = r.constructors;
        report.data = r.data;
        report.fields = r.fields;
        report.records = r.records;
        return Err(match cons.first() {
        return Err(Why::Count {
        return Err(Why::NoEntry(orig));
        return Err(Why::NotOfItsKind(orig));
        return Err(Why::NotOfItsKind(orig));
        return Err(Why::OnlyTheOriginals);
        return Err(Why::TypeDisagrees(con.clone()));
        return match unreadable {
        return Ok(Attempt::Done(None));
        return Ok(Attempt::Refused(problems));
        return Ok(Attempt::Refused(refused));
        return Ok(Attempt::Refused(refused));
        return Ok(Attempt::Refused(refused));
        return Ok(None);
        return Ok(None);
        rounds += 1;
        seconds: Vec::new(),
        self.problems.borrow_mut().push(Refusal {
        Some((c, _)) => Err(Why::ListsTheOriginals(c.clone())),
        sp.iter()
        Term::Con(c, sp) => Term::Con(c.clone(), args(sp)),
        Term::Def(f, sp) => {
        Term::Lam(v, x, b) => Term::Lam(*v, x.clone(), Rc::new(go(b))),
        Term::Meta(m, sp) => Term::Meta(m.clone(), args(sp)),
        Term::PatLam(..) | Term::Sort(_) | Term::Lit(_) | Term::Unknown => t.clone(),
        Term::Pi(a, x, b) => Term::Pi(
        Term::Var(i, sp) => Term::Var(*i, args(sp)),
        what: &'static str,
        write!(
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
        } else {
        } else {
        })
        })
        }));
        }));
        });
        });
        });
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
    (0..n)
    (0..n).any(|k| t.mentions(k))
    (maps, refused)
    (n, cur)
    (out, refused)
    // 'λ r → f … r' for a field f (copied or not) of its own last name
    // (a type with no constructor is never asked about: nothing shows what it copies)
    // (the parameters as build_maps left them: rewritten until they mention no copy)
    // a constructor whose type ends in neither: a path constructor, unless the dump is unreadable
    // a copied field is a function defined as the original field: its definition must name the
    // a function that is a field: one clause whose patterns are all variables and whose body is
    // A module application whose using-list names SOME constructors of a data type and not the
    // a parameter of the original may itself be given by a copy (a module applied at a type
    // are read off its type.
    // As for a data type's constructors (read_data): a using-list that names the record's
    // by name, not in dump order: the lines read the same whatever the roots
    // CONSTRUCTOR and not its fields ('open P a using (mkR)') copies the constructor and the
    // constructor-less data types of one name: a copy among them cannot be told
    // dump seen has (the module comment). Module hashes: B = 5 (the naturals), P = 10 (the
    // field paired with it
    // Hand-written dump records. The types, constructor terms, second names, copied records and
    // more parameters). The parameters are read off the COPIED constructors alone.
    // nothing kept may mention anything dropped, and every name a kept type lists is kept
    // ORIGINAL's parameters, wherever it is written (fixtures/ownership's UV2.dump has 'w =
    // own list does not hold
    // parameter of its own that applies P at it).
    // parameterized module), U = 20 (a module that applies P at B.N), T = 30 (one with a
    // projection patterns are in the shapes Agda 2.8.0 prints (the dumps under fixtures/copies
    // PV.two zero (suc zero)', written after the open, with the original's one parameter first;
    // record, and the copy lists the fields under the original's own names. Such a name, where
    // show them); a constructor PATTERN and an applied field under a copy's name are shapes no
    // that another application copied): the arguments are rewritten until they mention none
    // the number follows the name in every shape tried, whether the copy has fewer, as many or
    // the original lists it, is no copy. The constructor itself must be a copy: the parameters
    // the second name of a copied constructor: an entry 'data-cons D' for a copied D that D's
    // type ('open PV (suc (suc zero)) using (one)') makes Agda copy those constructors and the
    // type, and the copy lists the other constructors as the original's own names. Such a name,
    // where the original lists it, is no copy. It needs no rewriting: a term of it carries the
    /// 'cons'; 'nil', which was never copied, stays as it is written.
    /// 'open import P N using (cons)' in module U: Agda copies 'cons' and the type, and the
    /// ('open R public' in an applied module makes one beside the copied field), to the field
    /// a copied field is not defined as the original field at this position
    /// a copy of a higher inductive type: a path constructor's type ends in a path, and its
    /// a copy that is left as Agda shows it names this copy or something of it
    /// A copy that is LEFT names a constructor of a copy that could be resolved (a copy of a
    /// a name it lists, or the type its constructors build, has no entry in the dump
    /// a record's fields: (the copy's, the original's)
    /// a second constructor name that none of its listed constructors bears
    /// A use of a copy at fewer arguments than it has parameters (a type former passed as a
    /// a use that the pass cannot rewrite
    /// Agda's type of this name is not the original's at the parameters read off
    /// at one position the two names' last parts differ
    /// constructor names resolved, second names included
    /// copied data types, records and fields (a field is applied like a function)
    /// copy as a copy of the original, so this is not chased)
    /// copy lists the first copy's constructor): the first copy stays too, with that reason, and
    /// copy lists the original's own 'nil' (fixtures/ownership has the shape from source, and a
    /// copy of another of them or of a type that is not in the dump, and nothing in the dump
    /// either order of the entries (a record copied for its constructor lists the original's
    /// every constructor it lists (a record: its one constructor) is the original's own
    /// fields, with another constructor and another number of parameters).
    /// for each copied constructor and field name, the copied type it belongs to
    /// function): λ-abstracted over the parameters it leaves out, then the original at all of
    /// how each of the copy's parameters is bound, for a use that leaves some out
    /// it has another number of constructors (a record: fields) than the original
    /// it lists a name the original lists too, elsewhere than where the original lists it
    /// its constructors' types do not all end in one type at the same parameters
    /// module P (A : Set): data List : Set, nil : List, cons : A → List → List
    /// nothing is dropped that something kept still names.
    /// other names a projection pattern may use for a field: a function that is the field
    /// projections(): a field that two records list belongs to the one it is declared in, in
    /// resolved (or nothing to resolve)
    /// says which
    /// term of the original's constructor written after the open). The copy is resolved for
    /// terms carry dimensions after its fields, which the rewriting does not count
    /// the constructor-less data types of one last name, where there are several: each may be a
    /// The copy 'open import P N' makes in module U: the type, its two listed constructors and
    /// the copy's parameters
    /// The name spelled 'text' as some record of 'lib' lists it among its fields.
    /// The one refusal, of U._.List, that replacing 'from' by 'to' in the good dump brings.
    /// the original's parameters cannot be read off its constructor's type
    /// the original's parameters, as terms over the copy's
    /// the parameters of the copy's type, which a constructor term carries first
    /// the parameters of the original's type
    /// the second names of copied constructors, each with the listed constructor it names
    /// their second names. 'elem' is the type of cons's first field as the copy shows it.
    /// them.
    /// these copies cannot be resolved: ban them and try again without them
    /// two = z ∷ [] and tail, written against the copy under its second names.
    /// what its constructors build is itself a copy, resolved or not (Agda 2.8.0 shows a copy of a
    /// what its constructors build is not a type of its own kind
    agrees(&c.copy, &c.head.orig)?;
    Arg, ArgInfo, Binder, Clause, Defn, Entry, Literal, Pattern, QName, Sort, Term, Visibility, db,
    args: Args,
    binders: Vec<(ArgInfo, String)>,
    by_name.iter_mut().for_each(|g| g.sort());
    by_name.retain(|g| g.len() > 1);
    by_name.sort();
    con: &QName,
    cons: &[QName],
    cons: HashMap<QName, Con>,
    cons: Vec<ConPair>,
    const FIX: &str = "(fixity non unrelated)";
    const SET: &str = "(sort (slit 0))";
    constructors: usize,
    ConstructorsDisagree,
    copy: QName,
    copy: QName,
    copy_pars: usize,
    CopyOfACopy(QName),
    Count {
    Data,
    data: usize,
    db::subst(body, 0, &sigma)
    Done(Option<Resolved>),
    e: &Entry,
    else {
    else {
    entries: HashMap<QName, Entry>,
    field_aliases: HashMap<QName, QName>,
    FieldDefinition(QName),
    fields: &[Arg<QName>],
    fields: usize,
    fields: usize,
    fields: usize,
    fields: Vec<(QName, QName)>,
    fn a_constructor_term_of_another_length_than_parameters_and_fields_allow_refuses_the_copy() {
    fn a_constructor_whose_type_is_not_the_original_s_refuses_the_copy() {
    fn a_copied_data_type_becomes_the_original_at_the_module_s_argument() {
    fn a_copied_record_and_its_fields_become_the_original_s() {
    fn a_copy_inside_a_module_with_a_parameter_of_its_own_passes_it_on() {
    fn a_copy_made_for_some_constructors_is_resolved_and_the_others_stay() {
    fn a_copy_of_a_copy_is_reported_not_chased() {
    fn a_copy_that_a_left_copy_names_is_left_too() {
    fn a_copy_that_cannot_be_read_is_refused_with_its_reason() {
    fn a_copy_used_short_of_its_parameters_is_eta_expanded_over_the_rest() {
    fn a_field_two_records_list_is_the_declaring_record_s() {
    fn a_function_that_is_a_field_stands_for_it_in_a_projection_pattern() {
    fn a_higher_inductive_type_is_no_copy_for_its_path_constructor() {
    fn a_library_without_copies_is_left_alone() {
    fn a_module_applied_at_a_record_value_is_checked_with_its_projections_computed() {
    fn a_second_constructor_name_that_matches_no_listed_one_refuses_the_copy() {
    fn a_second_name_whose_type_is_not_the_original_s_refuses_the_copy() {
    fn an_original_is_not_reported_whatever_its_other_constructors_end_in() {
    fn args(&self, within: &QName, args: &[Arg<Rc<Term>>]) -> Args {
    fn args(a: &[Arg<Rc<Term>>], b: &[Arg<Rc<Term>>]) -> bool {
    fn clause(&self, within: &QName, c: &Clause) -> Clause {
    fn constructors_named_otherwise_than_the_original_s_refuse_the_whole_type() {
    fn copied_list(elem: &str, listed: (&str, &str)) -> String {
    fn def(name: &str, args: &[&str]) -> String {
    fn entry(&self, e: &Entry) -> Entry {
    fn entry(name: &str, ty: &str, defn: &str) -> String {
    fn eta_expanded(&self, h: &Head, given: &[Arg<Rc<Term>>]) -> Term {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
    fn good() -> String {
    fn lib(dump: &str) -> Library {
    fn n(text: &str, idx: u64, module: u64) -> String {
    fn name(lib: &Library, text: &str) -> QName {
    fn name_of(lib: &Library, text: &str) -> QName {
    fn nat() -> String {
    fn original_list() -> String {
    fn pattern(&self, within: &QName, p: &Pattern) -> Pattern {
    fn pi(vis: &str, x: &str, a: &str, b: &str) -> String {
    fn problem(&self, name: &QName, within: &QName, what: &'static str) {
    fn refusal_after(from: &str, to: &str) -> Refusal {
    fn term(&self, within: &QName, t: &Term) -> Term {
    fn two_empty_data_types_of_one_name_are_named_in_the_report() {
    fn users() -> String {
    for (c, o) in copy.iter().zip(orig) {
    for (c, oc) in cons.iter().zip(ocons) {
    for (f, of) in &c.fields {
    for (f, of) in own.iter().zip(&theirs).filter(|(f, of)| f != of) {
    for (q, listed, con, data) in second {
    for (second, listed) in &maps.seconds {
    for _ in 0..n {
    for c in &cands {
    for c in cands {
    for c in names {
    for c in names {
    for k in &c.cons {
    for q in &lib.order {
    for q in &lib.order {
    for q in &lib.order {
    for q in &lib.order {
    for q in &lib.order {
    for q in &order {
    found
    head: Head,
    heads: HashMap<QName, Head>,
    if !problems.is_empty() {
    if !refused.is_empty() {
    if !refused.is_empty() {
    if !refused.is_empty() {
    if arities[0] != own.len() {
    if cands.is_empty() {
    if con == ocon {
    if copied.is_empty() {
    if copy.len() != orig.len() {
    if let Some(r) = resolved {
    if own || rest.iter().any(|t| t != first) {
    kind: Kind,
    let (args, arities) = parameters(lib, pars, pi_arity(&oe.ty), std::slice::from_ref(con))?;
    let (args, copied_arities) = parameters(lib, pars, *opars, &copied)?;
    let (cands, refused) = candidates(lib, banned);
    let (maps, refused) = build_maps(lib, &cands);
    let agrees = |copy: &QName, orig: &QName| -> Result<(), Why> {
    let args = |sp: &[Arg<Rc<Term>>]| -> Args {
    let copied: Vec<QName> = cons
    let Defn::Record {
    let dropped: HashSet<&QName> = maps.heads.keys().chain(maps.cons.keys()).collect();
    let entries: HashMap<QName, Entry> = order
    let fields = projections(lib);
    let go = |t: &Term| projected(fields, t);
    let head = &maps.heads[&c.copy];
    let mut arities = Vec::new();
    let mut banned: HashSet<QName> = HashSet::new();
    let mut by_name: Vec<Vec<QName>> = Vec::new();
    let mut copied_arities = copied_arities.into_iter();
    let mut cur = t;
    let mut cur = t;
    let mut cur = t;
    let mut found: Option<Args> = None;
    let mut maps = Maps {
    let mut n = 0;
    let mut out = Vec::new();
    let mut out = Vec::new();
    let mut out = Vec::new();
    let mut out: HashMap<QName, (QName, usize, usize)> = HashMap::new();
    let mut own = false;
    let mut pairs = Vec::new();
    let mut paths = false;
    let mut refused = Vec::new();
    let mut refused = Vec::new();
    let mut refused = Vec::new();
    let mut report = Report::default();
    let mut rounds = 0;
    let mut second = Vec::new();
    let mut types: Vec<&QName> = Vec::new();
    let mut unreadable: Option<Why> = None;
    let order: Vec<QName> = lib
    let own: Vec<QName> = fields.iter().map(|f| f.value.clone()).collect();
    let pars = pi_arity(&e.ty);
    let problems = maps.problems.take();
    let resolved = loop {
    let sigma: Vec<Rc<Term>> = args.iter().rev().map(|a| a.value.clone()).collect();
    let Some((first, rest)) = types.split_first() else {
    let Some(Defn::Data {
    let Some(oe) = lib.entries.get(&orig) else {
    let Some(orig) = built(lib, q, cons)? else {
    let Some(orig) = built(lib, q, std::slice::from_ref(con))? else {
    let theirs: Vec<QName> = ofields.iter().map(|f| f.value.clone()).collect();
    lib: &Library,
    lib: &Library,
    lib: &Library,
    ListsTheOriginals(QName),
    loop {
    match &e.defn {
    match (a, b) {
    match copy
    match t {
    NamedByALeftCopy { name: QName, by: QName },
    Names { copy: QName, orig: QName },
    names: &[QName],
    NoEntry(QName),
    NotOfItsKind(QName),
    Ok(())
    Ok(Attempt::Done(Some(Resolved {
    Ok(report)
    Ok(Some(Candidate {
    Ok(Some(Candidate {
    OnlyTheOriginals,
    opars: usize,
    order: Vec<QName>,
    orig: QName,
    orig: QName,
    orig: QName,
    orig_pars: usize,
    out
    out
    out
    owner: HashMap<QName, QName>,
    paired("constructors", cons, ocons)?;
    paired("fields", &own, &theirs)?;
    Parameters(&'static str),
    pars: usize,
    pars: usize,
    pars: usize,
    PathConstructors,
    problems: RefCell<Vec<Refusal>>,
    pub constructors: usize,
    pub copy: QName,
    pub data: usize,
    pub fields: usize,
    pub fn lines(&self) -> Vec<String> {
    pub indistinguishable: Vec<Vec<QName>>,
    pub records: usize,
    pub refusals: Vec<Refusal>,
    pub why: Why,
    q.text.rsplit('.').next().unwrap_or(&q.text)
    q: &QName,
    q: &QName,
    Record,
    records: usize,
    Refused(Vec<Refusal>),
    refused.extend(maps.problems.take());
    report.indistinguishable = by_name;
    SecondName(QName),
    seconds: Vec<(QName, QName)>,
    Some(cur)
    term_refs(&e.ty, &mut out);
    TypeDisagrees(QName),
    use super::*;
    Use { within: QName, what: &'static str },
    while let Term::Pi(_, _, b) = cur {
    while out.len() < n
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
    } = &oe.defn
    } else if let Some(why) = unreadable {
    } else if paths {
    } else {
    }) = lib.entries.get(&orig).map(|o| &o.defn)
    }))
    }))
    })))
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
#[cfg(test)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[derive(Clone, Debug)]
#[derive(Clone, Debug)]
#[derive(Clone, Debug)]
#[derive(Clone, Debug)]
#[derive(Clone, Debug, PartialEq, Eq)]
#[derive(Clone, Debug, PartialEq, Eq)]
#[derive(Debug, Default)]
) -> Result<(Args, Vec<usize>), Why> {
) -> Result<Option<Candidate>, Why> {
) -> Result<Option<Candidate>, Why> {
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//!
//!
//!
//!
//!     constructor lists its fields under the original's own names (read_record);
//!     copy and which the copy's own list does not hold; terms then use it;
//!     it was copied for its constructor (item 2);
//!     its fields, possibly fewer than it has;
//!     lists the others as the original's own names (read_data), and a record copied for its
//!     parameters, which are terms over the copy's own parameters (a copy of a copy shows the
//!     second name, a function that is the field; projection patterns use it.
//!     ultimate original);
//!     under the original's last name parts; a data type copied for SOME of its constructors
//!  1. the type of a copied type's constructor ends in the original type applied to its
//!  2. a copied type lists its constructors (a record: its fields) in the original's order and
//!  3. a copied record lists its own copied constructor, and its own copied field names unless
//!  4. a constructor TERM carries its type's parameters first (hidden, printed 'unknown'), then
//!  5. a constructor of a copy may also go by a second name, whose 'data-cons' entry names the
//!  6. where the applied module opens a record ('open R public'), a copied field also goes by a
//! 'open import M a', 'module X = M a' and 'let open M a in …' make Agda create, in the applying
//! (emitted as a declaration, antt refuses it: NotASignature); a copied record as a record
//! Agda's own type of the copy's constructors, never from names alone, and is then CHECKED: the
//! arguments the copy stands for, and drops the copies. What the copy stands for is read from
//! arguments. A copy the pass recognizes and cannot resolve is left as Agda shows it (emitted as
//! copied field applied as a function is reached by no dump seen; both are kept for a dump that
//! hand-written records; the fixture development under fixtures/copies pins all six on Agda's
//! In every dump seen a constructor PATTERN names the original's constructor and an applied
//! module, a copy of every data type, record, constructor and field that M declares. Reflection
//! own dumps.
//! projection the original's field, so that the rewriting of a constructor pattern and of a
//! reason. After the rewrite nothing that is kept may mention anything that was dropped: a
//! shows a copied data type as a data type whose constructors' types end in the ORIGINAL type
//! since nothing of theirs builds the original: that of a data type with no constructors, and
//! spells them by the copy, and a pattern that then carries anything but fields refuses the copy.
//! terms use; and a copied field as a one-clause function that is the original field.
//! that of a higher inductive type with none but path constructors.
//! the declaration Agda reflects, which antt will not take for the original) and reported with the
//! the first); a copied constructor under two names, one listed by its copied type and one that
//! This pass rewrites the decoded dump so that every use of a copy is a use of the original at the
//! type Agda gives each copied type, constructor and field must be the original's at those
//! violation is an error of the tool, not a refusal. Two copies cannot be recognized at all,
//! What a module application copies.
//! What Agda 2.8.0 shows of a copy, as relied on here. The unit tests below pin each rewrite on
//! whose constructor builds the original (a second nominal record to antt, which does not match
/// 'body', a term under the binders that 'args' instantiate (the last argument instantiates
/// 't' past its first 'n' Π binders (None if it has fewer).
/// 't' with every projection from a record-constructor value computed ('fst (mk a b)' is 'a'),
/// A constructor the copy lists, the original's at its position, and their number of fields.
/// A copied constructor (under either of its names).
/// A copied type former or field: 'copy x̄ ē' means 'orig ā ē', the ā terms over the copy's
/// A data type or record recognized as a copy, before it is checked.
/// A field that two records list (a record copied for its constructor lists the ORIGINAL's
/// as Agda's own substitution leaves a type; 'instantiate' alone only β-reduces.
/// constructor of its own and the type of one of its constructors cannot be read at all.
/// constructor's number of fields.
/// declaration emitted for a data type, and admits a record as a type of its own that does not
/// Does 't' mention a variable among the innermost 'n'?
/// drops the copies. A copy that cannot be resolved stays as Agda shows it (antt refuses the
/// Equality of two types up to what cannot tell a right pairing from a wrong one: binder names,
/// Every name an entry mentions, in its type and in its definition.
/// fields) belongs to the record it is declared in, the one whose name its own name begins with:
/// For each record field of 'lib': its record's constructor, the field's position and the
/// How the first 'n' Π binders of 't' are bound (fewer if it has fewer).
/// inductive type is no copy for having one). Such a type is refused only if it has no
/// Is Agda's type of each name of the copy the original's at the parameters read off?
/// levels), and anything Agda printed 'unknown'.
/// match the original) and is named in the report with the reason. Err: the rewritten library is
/// name refuses.
/// not closed, an error of this pass; 'lib' is then unchanged.
/// of whose constructors builds another data type or record is no copy as far as its entry
/// One try at resolving every copy that is not banned.
/// parameters x̄ (de Bruijn: the last parameter is 0).
/// record's number of parameters.
/// Rewrites 'lib' so that every use of a module-application copy is a use of the original, and
/// shows, whatever else their types end in (a path constructor's ends in a path type: a higher
/// stand where the original lists it (read_data and read_record say when); anywhere else such a
/// that one input gives one answer: the entries' own map has no order.)
/// the constructor and the parameter count are that record's. (Read in the dump's order, so
/// The copy's names against the original's, position by position. A name of the original may
/// The data types and records of 'lib' that are copies, as far as their own entries show, and
/// the decorations of arguments and λs, sorts (any two are taken for equal: antt checks the
/// the ones that look like copies and cannot be read.
/// The original's 'opars' parameters as terms over the copy's 'pars' parameters, read off the
/// The rewriting of uses. Uses it cannot rewrite are left as they are and recorded.
/// The type a Π-type ends in, and the number of binders before it.
/// The type that the listed constructors of 'q' build, when it is not 'q' itself. A type none
/// types of the copy's constructors 'names' (which must all say the same), and each
/// variable 0), with all of them instantiated; β-redexes this creates are reduced.
/// What the pass did, for the log and emit-summary.txt.
/// Why a copy is left as Agda shows it.
enum Attempt {
enum Kind {
fn attempt(lib: &Library, banned: &HashSet<QName>) -> Result<Attempt, String> {
fn binders(t: &Term, n: usize) -> Vec<(ArgInfo, String)> {
fn build_maps(lib: &Library, cands: &[Candidate]) -> (Maps, Vec<Refusal>) {
fn built(lib: &Library, q: &QName, names: &[QName]) -> Result<Option<QName>, Why> {
fn candidates(lib: &Library, banned: &HashSet<QName>) -> (Vec<Candidate>, Vec<Refusal>) {
fn check_types(lib: &Library, maps: &Maps, c: &Candidate) -> Result<(), Why> {
fn entry_refs(e: &Entry) -> Vec<QName> {
fn hidden_unknowns(n: usize) -> Args {
fn instantiate(body: &Term, args: &[Arg<Rc<Term>>]) -> Term {
fn last_part(q: &QName) -> &str {
fn mentions_below(t: &Term, n: usize) -> bool {
fn paired(what: &'static str, copy: &[QName], orig: &[QName]) -> Result<(), Why> {
fn parameters(
fn past(t: &Term, n: usize) -> Option<&Term> {
fn projected(fields: &HashMap<QName, (QName, usize, usize)>, t: &Term) -> Term {
fn projections(lib: &Library) -> HashMap<QName, (QName, usize, usize)> {
fn read_data(
fn read_record(
fn result(t: &Term) -> (usize, &Term) {
fn same_type(a: &Term, b: &Term) -> bool {
impl fmt::Display for Refusal {
impl fmt::Display for Why {
impl Maps {
impl Report {
mod tests {
pub enum Why {
pub fn resolve(lib: &mut Library) -> Result<Report, String> {
pub struct Refusal {
pub struct Report {
struct Candidate {
struct Con {
struct ConPair {
struct Head {
struct Maps {
struct Resolved {
type Args = Vec<Arg<Rc<Term>>>;
use crate::emit::{Library, clauses_refs, pi_arity, term_refs};
use crate::syntax::{
use std::cell::RefCell;
use std::collections::{HashMap, HashSet};
use std::fmt;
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
};
