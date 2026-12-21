


























































                                            "{} = {}",
                                            go(em, &a.value, cx, m, named)?
                                            iargs[..i].iter().rev().map(|a| a.value.clone()),
                                            imp_name(&sig.binders[npars + k].name),
                                        "a definition applied at an interval expression on which its type depends, {why}"
                                        )))
                                        );
                                        .any(|r| plain(r) && crate::antt::show(r) == y)
                                        .iter()
                                        break y;
                                        let mut sigma: Vec<Rc<Term>> = vec![Rc::new(Term::Unknown)];
                                        parts.push(crate::antt::braced(&format!(
                                        Rc::new(db::subst(&sig.result, 0, &sigma))
                                        sigma.extend(
                                        xs.is_empty() && cx.lookup(*x).is_some_and(|l| l.name == *n)
                                    &args[i + 1..],
                                    &iargs[..i],
                                    &it,
                                    (None, _) => true,
                                    (Some(n), Term::Var(x, xs)) => {
                                    )),
                                    .and_then(|t| self.annotation_of(&t, cx, m));
                                    .any(|tok| tok == "?");
                                    .collect();
                                    .iter()
                                    .map(|f| format!(".{}", em.field_local(f)))
                                    .split(|c: char| c.is_whitespace() || "(){}[],".contains(c))
                                    .then(|| {
                                    _ => false,
                                    _ => return None,
                                    cx,
                                    e.clone()
                                    Err(why) => self.hole(format!(
                                    from,
                                    if !rendered
                                    info: a.info,
                                    k,
                                    let _restore = ExpectGuard::clear(&self.expected);
                                    let e = self.at_interval_ann(head, Some(&ann), &it, cx);
                                    let y = cx.reserve("e");
                                    m,
                                    Ok(filled) => return finish(head_unused(), filled),
                                    partial,
                                    Pattern::Dot(_) => {}
                                    Pattern::Var(_) | Pattern::Con(..) => {
                                    return self.apply_plain(e, None, rest, cx, m);
                                    self.restore(&snap);
                                    self.term(&a.value, cx, m)
                                    sig,
                                    value: lower(&a.value, by)?,
                                    {
                                    }
                                    }
                                    }
                                    })
                                "(let {y} = {} in {})",
                                &head,
                                &mut levels,
                                ) {
                                .any(|(j, bj)| bj.ty.mentions(j - 1 - k))
                                .any(|tok| tok == "_" || tok == "?");
                                .binders
                                .enumerate()
                                .iter()
                                .iter()
                                .skip(k + 1)
                                .split(|c: char| c.is_whitespace() || "(){}[],".contains(c))
                                .try_fold(e.ty.clone(), |t, a| result_body(&Some(t), &a.value))
                                // (as decl.rs 'pattern' does at a hidden field)
                                // (rendered on trial like annotation_of's: a later endpoint the
                                // (the plain arguments were rendered before any reservation: an
                                // a name reserved, not bound: the clauses' indices continue
                                // also in a later subject, which stands under this let: hence
                                // imported name among them that is spelled like the let's
                                // name would be captured by it, so the let is primed past them)
                                // placeholder and pretype rules as for variable heads
                                // rendered again now that the earlier names are reserved
                                // rolled back, leaving no trace, and the term to the old path;
                                // shape: a definition into a path applied at '~ i'); the same
                                // so far, when this dimension is the last binder (the common
                                // spelled alike is written qualified under it (cx.reserved) —
                                // straight into the enclosing context; an imported definition
                                // the filler's type: the signature's result under the arguments
                                // the parameters' '_' are wanted here, unlike there)
                                // translator cannot spell would put a hole inside '{A = …}' —
                                _ => parts.push(go(em, &a.value, cx, m, named)?),
                                crate::antt::show(&body)
                                crate::antt::show(&subject),
                                cx.locals[pos].name = format!("({r}){}", fields.concat());
                                iargs[i].value = r;
                                iargs[i].value = r;
                                if f.is(PATHP) || f.is(CORE_PATHP) || f.is(PATH_EQ) || f.is(CORE_PATH)
                                if holed {
                                let ann = (k + 1 == n && from == 0)
                                let ann = self.term(&point, cx, m);
                                let e = self.at_interval_dep(head, fam, &it, cx);
                                let fields: Vec<String> = path
                                let holed = crate::antt::show(&ann)
                                let snap = self.snapshot();
                                let subject = if lets.is_empty() {
                                let y = loop {
                                lets.push((y, subject));
                                level_fail,
                                match self.dep_filler_of_def(
                                names.push(crate::antt::show(e));
                                names.push(y.clone());
                                nlev,
                                None
                                ps.iter().map(|a| go(em, &a.value, cx, m, named)).collect();
                                return body;
                                return None;
                                return None;
                                return self.apply_plain(e, None, rest, cx, m);
                                self.at_interval_ann(partial, ann.as_ref(), &it, cx)
                                self.restore(&snap);
                                self.term(&Term::Def(owner.clone(), args[..npars].to_vec()), cx, m)
                                Some(Arg {
                                Some(e)
                                Some(Slot::Dropped) | Some(Slot::Level) => {}
                                Some(Slot::Implicit) => match &a.value {
                                std::mem::take(&mut rest),
                                || (rh.later && j > rh.k)
                                || match (&rh.expect[j], &*a.value) {
                                || sig.result.mentions(n - 1 - k);
                                }
                                }
                                }
                                } else {
                                } else {
                                })
                                },
                                };
                                };
                            "{} stands inside its own declaration at other universe levels than its own level parameters in their order: antt's data types take no level argument there",
                            && it.atomic().is_none()
                            ))
                            );
                            .collect()
                            .collect::<Option<Vec<_>>>()?,
                            .iter()
                            .map(|a| self.term(&a.value, cx, m))
                            .map(|a| {
                            // dependent iff a later binder or the result mentions this one
                            args[..npars + k]
                            continue;
                            e = Ex::apply(Ex::name(self.refer_in(&s, m, cx)), [e]);
                            e = Some(if dep {
                            Ex::name(format!(
                            f.text
                            format!("({})", parts.join(" "))
                            iargs[..i].iter().rev().map(|a| a.value.clone()).collect();
                            if !body.mentions(&y) {
                            if !em.is_sigma(&owner) {
                            if bad {
                            if let Some(fam) = self.line_family(&line_ty, cx, m) {
                            if let Some(point) = self.line_const(&line_ty) {
                            if let Some(pos) = cx.locals.len().checked_sub(1 + x) {
                            if let Some(r) = rep {
                            if let Some(r) = rep {
                            if plain(e) {
                            j == rh.k
                            let (ex, rep) = self.eta_arg_f(&bty, &a.value, cx, m, from == 0);
                            let (ex, rep) = self.eta_arg_f(&bty, &a.value, cx, m, from == 0);
                            let bad = crate::antt::show(&e)
                            let bty = inst_binder(&b.ty, from, &iargs[..i]);
                            let bty = inst_binder(&b.ty, from, &iargs[..i]);
                            let dep = sig
                            let e = self.term(&t, cx, m);
                            let n = sig.binders.len();
                            let partial = assemble(
                            let parts: Option<Vec<String>> =
                            let snap = self.snapshot();
                            let Term::Pi(_, _, b) = shape else {
                            match sig.binders.get(npars + k).map(|b| &b.slot) {
                            None => (args.len() >= npars && !indexed).then(|| {
                            out.push(EArg::Ex(Ex::Dim(d)));
                            parts.pop().unwrap()
                            rest.push(EArg::Ex(ex));
                            rest.push(EArg::Imp(imp_name(&b.name), ex));
                            result_body(&line_ty, &a.value).as_deref(),
                            return None;
                            return Some(format!("({})", parts?.join(" , ")));
                            self.apply_plain(e, None, &args[arity..], cx, m)
                            self.apply_plain(e, None, args, cx, m)
                            shape = b;
                            Some(e) => Some(e),
                            Some(Term::Def(f, _))
                            super::decl::record_binder_of(&cx.lookup(*x)?.name).map(str::to_string)
                            }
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
                            }),
                            });
                            };
                        "an inline pattern-matching λ with a pattern that has no antt spelling",
                        "an inline pattern-matching λ with a pattern that has no antt spelling",
                        && !irrefutable(self, &c.pats[*k].value)
                        && !matches!(&p.value, Pattern::Con(c, ps) if c.is(TT) && ps.is_empty())
                        && !matches!(&p.value, Pattern::Var(_))
                        && args.iter().enumerate().all(|(j, a)| {
                        && args.len() == rh.expect.len()
                        && let Some(h) = rh.hyps.get(&l.name)
                        && let Some(l) = cx.lookup(*y)
                        && let Some(pos) = cx.locals.len().checked_sub(1 + x)
                        && let Term::Var(y, us) = &*args[rh.k].value
                        && matches!(cx.lookup(*x).map(|l| &l.kind), Some(LocalKind::Proof))
                        && self.interval(&a.value, cx).is_none() =>
                        &head,
                        &mut levels,
                        (name, e)
                        (name, e)
                        ));
                        );
                        .all(|(e, a)| plain(e) || inferable(&a.value))
                        .all(|(j, p)| matches!(p.value, Pattern::Var(v) if v == n - 1 - j))
                        .any(|(k, a)| reducible(a, c0.pats.get(k)))
                        .collect(),
                        .collect(),
                        .collect::<Vec<_>>()
                        .enumerate()
                        .enumerate()
                        .iter()
                        .iter()
                        .iter()
                        .iter()
                        .join("-"),
                        .map(crate::names::sanitize)
                        .map(|(f, e)| (self.field_local(f), e))
                        .map(|j| cx.reserve(if j == k { "x" } else { "y" }))
                        .record
                        .split('.')
                        .text
                        .zip(&visible[..arity])
                        .zip(xs)
                        // 'H'. The dimensions are the declared type's literal PathP/≡ nesting,
                        // 'λ i → δ a b p (~ i)' on rec→Gpd's two-dimensional δ): the line's
                        // (a let whose name the result never mentions — the λ fallback, which
                        // (four δ-steps above: an alias and a module-application copy or two
                        // (fresh keeps off every enclosing record binder: the locals are
                        // a path dimension short of the constructor's LAST ('sym (δ a b p)' is
                        // acts at THEIR type — the constructor's declared type past this
                        // annotation_of's)
                        // arguments written (the parameters, which the term does not store,
                        // as decl.rs path_target reads them for the declaration; the type is
                        // clause_cx_ps, open_sig) or cx.reserved (an enclosing λ's))
                        // constructor's own, unknown ones (a stated type that would print a
                        // dimension, a path type whose endpoints are the constructor's own
                        // does, and antt types 'δ a b p k' as a function of its last dimension,
                        // endpoints ('rev {A = Susp _} (λ k. merid a k) i' checks; the bare
                        // faces in the later dimensions ('η a ≡ η b'), instantiated at the
                        // filler does not); an indexed family's indices are not recoverable
                        // here, those keep the bare filler
                        // is the realistic distance to the data type)
                        // later endpoints mention this dimension — rev_p, whose formal composite
                        // not store, so they print as '_' for antt to solve from the line's
                        // of lines in 'H' does not hold their endpoints fixed, one in 'η a ≡ η b'
                        // placeholder or a hole is not used: rendered on trial, rolled back like
                        // points are themselves lines in the later dimensions, so the filler
                        // print as '_' as below) — and never at the data type: a composition
                        // projections of the record value under construction are handled at
                        // re-renders the arguments itself — is dropped)
                        // spelled '(r).f', so it sees 'r' only in cx.taboo (a clause's:
                        // the data type at its parameters, which Agda's constructor terms do
                        // the Def; a bare use is not expressible
                        // the fillers cannot infer their type from a constructor line: give it —
                        // the stated type carries the real parameters; otherwise the
                        // the λ's arguments are not at the stated type
                        // then used as a variable's line type is (apply_one): a family when the
                        // type antt cannot yet apply further —, else rev's '{A = …}'
                        // which it checks against that path type by η-expansion but not against
                        _ => Ex::name(proj),
                        arg(0).and_then(|l| self.level(&l, cx)),
                        arg(1).and_then(|l| self.level(&l, cx)),
                        Box::new(base.clone()),
                        Box::new(ty.clone()),
                        c.clone(),
                        cx,
                        cx.locals[pos].name = names[j].clone();
                        cx.pop(1);
                        cx.pop(1);
                        Dim::Zero,
                        e
                        em.pattern_vars.borrow_mut().insert(name.clone());
                        Ex::lam(names.into_iter().map(LamB::Plain).collect(), elim),
                        Ex::name(format!("{}{proj}", selfrec.prefix)),
                        false,
                        for (e, a) in rendered.iter().zip(&visible[..arity]) {
                        for (k, a) in ps.iter().enumerate() {
                        for (path, x) in vars {
                        for _ in 0..*n {
                        for _ in 0..=npars {
                        i,
                        if !matches!(&*a.value, Term::Unknown) {
                        if (0..by).any(|i| t.mentions(i)) {
                        if em.records.contains_key(&owner) {
                        if later_dims {
                        if let Some(d) = it.atomic() {
                        if let Some(it) = self.interval(&a.value, cx)
                        info: a.info,
                        inst = r;
                        j.clone(),
                        l.kind,
                        let (e, consumed) = self.pat_lam(clauses, Some(names), cx, m);
                        let (owner, npars) = em.ctors.get(c)?.clone();
                        let _ = npars;
                        let _ = r;
                        let _restore = ExpectGuard::clear(&self.expected);
                        let ann = match stated {
                        let applied = db::apply(&lifted, &[vis(Rc::new(Term::Var(0, vec![])))]);
                        let b = con_sig.as_ref()?.binders.get(npars + k)?;
                        let e = if consumed {
                        let e = self.at_interval_ann(head, ann.as_ref(), &it, cx);
                        let e = self.term(&applied, cx, m);
                        let e = self.term(body, cx, m);
                        let head = Ex::app(Ex::name(name.clone()), std::mem::take(&mut out));
                        let indexed = self.sig(&owner).is_none_or(|s| s.binders.len() > npars);
                        let later_dims = matches!(
                        let lifted = db::shift(other, 1, 0);
                        let line_ty = self.entry(c).and_then(|e| {
                        let mut e = Ex::name(self.refer_in(&z, m, cx));
                        let mut lets: Vec<(String, Ex)> = Vec::new();
                        let mut names: Vec<String> = Vec::new();
                        let mut parts = vec![em.refer_in(c, m, cx)];
                        let mut pre = ps.clone();
                        let mut shape = &*e.ty;
                        let name = cx.bind("x", LocalKind::Term(Some(arg(2).unwrap())));
                        let name = cx.bind(x, LocalKind::Term(Some(arg(2).unwrap())));
                        let name = cx.lookup(*x)?.name.clone();
                        let r = cx.reserve("r");
                        let rest = &fields[k + 1..];
                        let sig = em.sig(c)?;
                        let sigma: Vec<Rc<Term>> =
                        let stated = stated_def.clone().and_then(|t| {
                        level_fail,
                        LocalKind::RecordSelf(_) | LocalKind::RecordSelfAs(..)
                        LocalKind::RecordSelfAs(_, pre) => Ex::name(format!("{pre}{proj}")),
                        m,
                        matches!(e, Ex::Name(n) if !n.contains(' ')) || matches!(e, Ex::Dim(_))
                        nlev,
                        None
                        None => format!("{} of a record that has no emitted name", f.text),
                        None => level_fail = true,
                        None => Some("_".into()),
                        norm(&crate::antt::show(&self.term(&a.value, cx, m))) == norm(text)
                        out.push(EArg::Imp(imp_name(&b.name), self.term(&a.value, cx, m)));
                        Pattern::Dot(Rc::new(db::shift(t, -(by as isize), 0)))
                        pre.extend(fields[..k].iter().cloned());
                        ps.iter()
                        rest,
                        rest_ty,
                        return lets.into_iter().rev().fold(e, |body, (y, subject)| {
                        return None;
                        return self.apply_plain(e, None, rest, cx, m);
                        return self.hole("the record value itself inside its declaration");
                        return self.hole(format!(
                        return self.hole(format!("the level {} used as a term", local.name));
                        self.hole("a copattern λ whose field clause matches on, or projects from, its arguments"),
                        self.hole("a copattern λ with a field missing, absurd, or given by several clauses"),
                        Some((_, x)) => {
                        Some(if parts.len() == 1 {
                        Some(inst_binder(&b.ty, 0, &pre))
                        Some(l) => levels.push(l),
                        Some(n) => format!("{} declared in the file of module {}", f.text, n.file),
                        Some(name)
                        Some(Rc::new(db::inst(body, &Rc::new(Term::Unknown))))
                        Some(Rc::new(db::subst(&sig.result, 0, &sigma)))
                        Some(shape.clone())
                        Some(Term::Var(x, on)) if on.is_empty() && x + k + 1 == cx.locals.len());
                        std::mem::take(&mut rest),
                        true,
                        true,
                        tubes.clone(),
                        us.extend(args[rh.k + 1..].iter().cloned());
                        v.push(EArg::Lvls(vec![la, lb]));
                        value: lower(&a.value, extra)?,
                        visible[..arity]
                        {
                        || matches!(p, Some(p) if self.is_record_pattern(&p.value))
                        }
                        }
                        }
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
                        }) =>
                        });
                        });
                        });
                        };
                        };
                    "--qualified-labels: warning: {} different fields are written '{spelling}', so this label alone does not say which record is meant: {}. Every module is still emitted. Either rename one of these Agda modules or records, or have each tool that reads labels without types treat this label as ambiguous.",
                    "an inline pattern-matching λ whose clauses take different numbers of arguments (the extra ones not plain trailing variables)",
                    "{} inside its own single form did not unfold (its clause shape changed?)",
                    && !body.mentions(0) =>
                    && !is_def(&dom.value, INTERVAL)
                    && !is_def(&dom.value, ISONE) =>
                    && !is_def(&dom.value, LEVEL)
                    && !lv.is_empty()
                    && *g == selfrec.g
                    && *owner == fi.record
                    && args
                    && c.is_top()
                    && let Pattern::Var(x) = p.value
                    && let Some((owner, cnpars)) = self.ctors.get(c)
                    && let Some(field) = cargs.get(cnpars + fi.index)
                    && let Some(l) = cx.lookup(*x)
                    && let Some(pos) = cx.locals.len().checked_sub(1 + x)
                    && let Some(selfrec) = selfrec
                    && let Some(t) = self.match_clauses(clauses, args)
                    && let Term::Lam(_, _, body) = &*fam
                    && matches!(
                    && matches!(arg, Term::Def(..) | Term::Var(..))
                    && ps.iter().all(|a| self.irrefutable_pat(&a.value)))
                    && self.is_self_application(&selfrec, gargs, cx, m)
                    && vargs.is_empty()
                    &arg(2).unwrap(),
                    &arg(3).unwrap(),
                    &arg(3).unwrap(),
                    &arg(5).unwrap(),
                    &arg(6).unwrap(),
                    &arg(7).unwrap(),
                    &args[args.len().min(1)..],
                    (Some(z), Some(s)) => {
                    )
                    )
                    ) {
                    ),
                    ),
                    ),
                    ),
                    );
                    );
                    );
                    );
                    .all(|p| matches!(p.value, Pattern::Absurd(_) | Pattern::Var(_)))
                    .and_then(|t| eta_hidden(self, t, value));
                    .and_then(|t| self.annotation_of(&t, cx, m))
                    .as_deref()
                    .collect();
                    .collect();
                    .collect();
                    .collect();
                    .filter(|a| a.info.visibility == Visibility::Visible)
                    .filter(|c| c.body.is_some())
                    .filter(|c| matches!(&c.pats[0].value, Pattern::Proj(g) if g == f))
                    .iter()
                    .iter()
                    .iter()
                    .iter()
                    .iter()
                    .iter()
                    .iter()
                    .map(|a| self.level(&a.value, cx))
                    .map(|c| c.pats.len())
                    .map(|f| match self.names.get(&self.fields[*f].record) {
                    .min()
                    .or(shape)
                    .or_else(|| clauses.first().map(|c| c.pats.len()))
                    .or_else(|| self.unfold_match(f, args))?;
                    .pats
                    .position(|p| matches!(p.value, Pattern::Absurd(_)))
                    .unfold_once(f, args)
                    .unwrap_or(0);
                    // 'elim x [ ]' on one of them, not an applied λ
                    // (a record pattern that binds nothing, 'lift tt', needs no name)
                    // (the projection's own type, past its parameter binders and its record
                    // an all-absurd pattern λ applied to names is
                    // an argument that is not a plain name is bound by an untyped 'let' first
                    // applied-λ shape, which antt will refuse with a located message)
                    // beyond the syntactic Π-spine: explicit, fillers for interval shapes; the
                    // binder, for its binders' shape only)
                    // defined everywhere ('[φ] → A' at φ = 1): antt wants the bare element
                    // partially applied: the support module's Σ under Agda's argument order
                    // spelling ('1' for a Σ component)
                    // the field's own last name segment ('snd', 'lower'), not its antt
                    // type there is the result instantiated at the arguments so far
                    // variables are inferable (constructors and λs are not: those keep the
                    // — antt infers a let's subject, and applications of definitions and
                    [(_, ty)] => Ex::Partial(c, Box::new(ty.clone())),
                    _ => (
                    _ => (0..arity)
                    _ => None,
                    _ => None,
                    _ => None,
                    _ => return None,
                    _ => return None,
                    _ => self.hole("PartialP over a system of several types"),
                    _ => self.hole(format!("the literal {n} (ℕ is not in the dump)")),
                    a[1].value.clone()
                    b.slot = Slot::Dropped;
                    body = Rc::new(Term::Lam(p.info.visibility, b.name.clone(), body));
                    cx,
                    cx,
                    cx,
                    cx.locals[pos].name = outer[j].clone();
                    cx.pop(1);
                    cx.reserve(&crate::names::sanitize(seg))
                    e,
                    Ex::app(e, vec![EArg::Ex(arg)])
                    Ex::Com(
                    Ex::Hcom(Dim::Zero, i, Box::new(base.clone()), tubes.clone())
                    Ex::lam(bs.into_iter().map(LamB::Plain).collect(), body),
                    f.text
                    false,
                    fam => Some(self.term(fam, cx, m)),
                    find("Agda.Builtin.Nat.Nat.suc"),
                    find("Agda.Builtin.Nat.Nat.zero"),
                    format!("the Agda primitive {} (no antt counterpart yet)", f.text)
                    format!("the system {} used other than at a composition", f.text)
                    fs.len(),
                    head.push(EArg::Lvls(lv));
                    if !matches!(&*a.value, Term::Unknown) {
                    if !named {
                    if *f == rh.f
                    if k < pars && !own {
                    if let (Some(la), Some(lb)) = (
                    if let Pattern::Var(x) = p.value
                    if let Some(it) = self.interval(&a.value, cx) {
                    if let Some(r) = rep {
                    if let Term::Pi(dom, _, _) = &**t
                    if rendered
                    if rh.later {
                    implicit: false,
                    info: a.info,
                    j != split[0]
                    l => Some(Lvl::Plus(Box::new(l), 1)),
                    let (arg, rep) = self.eta_arg_f(&dom.value, &a.value, cx, m, true);
                    let body = build(Dim::Var(name.clone()));
                    let e = build(it.atomic().unwrap());
                    let e = Ex::app(self.support_ex("Σ", cx), v);
                    let e = self.at_interval(line, &it, cx);
                    let ex = self.field_value(field_ty(k), shape.as_ref(), &a.value, cx, m);
                    let fty = self.entry(f).map(|e| e.ty.clone());
                    let head = match &l.kind {
                    let inferable = |t: &Term| matches!(t, Term::Var(..) | Term::Def(..));
                    let line = Ex::lam(vec![LamB::Plain(name)], body);
                    let mut us = us.clone();
                    let mut v = Vec::new();
                    let name = cx.bind("i", LocalKind::Dim);
                    let own = matches!(args.get(k).map(|a| &*a.value),
                    let partial = assemble(
                    let plain = |e: &Ex| {
                    let reduced = db::apply(&field.value, rest);
                    let rendered: Vec<Ex> = {
                    let rest_ty = nth_pi_body(fty, npars + 1);
                    let seg = f.text.rsplit('.').next().unwrap_or("x");
                    let shape = self.entry(f).and_then(|e| {
                    let shape = sig.binders.get(npars + k).map(|b| (*b.ty).clone());
                    let tail = self.apply_plain(partial, ty, &args[i..], cx, m);
                    let ty = if k == sig.binders.len() && from == 0 {
                    let ty: Option<Rc<Term>> = params.as_ref().and_then(|ps| {
                    LocalKind::Dim
                    LocalKind::Dim
                    LocalKind::Dim => Ex::Dim(Dim::Var(local.name.clone())),
                    LocalKind::Level => {
                    LocalKind::Proof => return Ex::Under,
                    LocalKind::RecordSelf(r) | LocalKind::RecordSelfAs(r, _) => {
                    LocalKind::Term(_) => Ex::name(local.name.clone()),
                    LocalKind::Term(None)
                    LocalKind::Term(Some(b.ty.clone()))
                    LocalKind::Term(Some(ty)) => Some(Rc::new(db::shift(ty, (*x + 1) as isize, 0))),
                    Lvl::Lit(n) => Some(Lvl::Lit(n + 1)),
                    Lvl::Plus(l, n) => Some(Lvl::Plus(l, n + 1)),
                    m,
                    m,
                    m,
                    matches!(&*a.value, Term::Con(..) | Term::Lit(Literal::Nat(_)))
                    matches!(c.pats[*k].value, Pattern::Con(..))
                    names.join(", ")
                    names: vec![name],
                    None => fi
                    None => ps.iter().for_each(|a| visit(em, &a.value, cx)),
                    None => self.hole("transp whose φ and type line fit no Cartesian coe idiom"),
                    None => true,
                    nth_pi_body(self.entry(f).map(|e| e.ty.clone()), 1),
                    Ok(&arg(4).unwrap()),
                    on.is_empty()
                    other => other.clone(),
                    other => {
                    out.push(EArg::Ex(ex));
                    Pattern::Absurd(v) => Pattern::Absurd(v.checked_sub(by)?),
                    Pattern::Con(c, ps) => Pattern::Con(
                    Pattern::Con(c, ps) => {
                    Pattern::Dot(_) => Some("_".into()),
                    Pattern::Dot(t) => {
                    Pattern::Var(v) => Pattern::Var(v.checked_sub(by)?),
                    Pattern::Var(x) => {
                    Rc::new(db::inst(b, &Rc::new(Term::Unknown)))
                    rec.fields
                    return (
                    return (
                    return match vars.first() {
                    return None;
                    return plain(Ex::Sys(fs));
                    return plain(fs.into_iter().next().unwrap().1);
                    return self.apply_plain(
                    return self.apply_plain(head, None, args, cx, m);
                    return self.apply_plain(head, None, rest, cx, m);
                    return self.hole(format!("unbound de Bruijn index {x}"));
                    return self.term(&reduced, cx, m);
                    return self.term(&t, cx, m);
                    return Some("_".into());
                    return Some(self.apply_plain(e, None, &args[args.len().min(2)..], cx, m));
                    return Some(self.hole("a cubical subtype former not fully applied"));
                    return Some(self.hole("comp not fully applied"));
                    return Some(self.hole("comp with a system of unrecognized shape"));
                    return Some(self.hole("fill not applied to its system and base"));
                    return Some(self.hole("fill with a system of unrecognized shape"));
                    return Some(self.hole("Glue not fully applied"));
                    return Some(self.hole("hcomp not fully applied"));
                    return Some(self.hole("hcomp with a system of unrecognized shape"));
                    return Some(self.hole("hfill not applied to its system and base"));
                    return Some(self.hole("hfill with a system of unrecognized shape"));
                    return Some(self.hole("inS unapplied"));
                    return Some(self.hole("outS unapplied"));
                    return Some(self.hole("Partial not fully applied"));
                    return Some(self.hole("PartialP not fully applied"));
                    return Some(self.hole("prim^glue not fully applied"));
                    return Some(self.hole("prim^unglue not fully applied"));
                    return Some(self.hole("primGlue not fully applied"));
                    return Some(self.hole("transp not fully applied"));
                    return Some(self.hole("unglue not fully applied (needs its glued argument)"));
                    return tail;
                    self.apply_plain(e, None, more, cx, m)
                    self.apply_plain(e, None, more, cx, m)
                    self.field_value(ty, shape.as_ref(), &a.value, cx, m)
                    self.hole(
                    self.hole(
                    self.hole("an inline pattern-matching λ whose longer clause's forced pattern mentions its extra arguments"),
                    Slot::Dropped => {}
                    Slot::Explicit => {
                    Slot::Implicit => {
                    Slot::Level => match self.level(&a.value, cx) {
                    Some((h.clone(), us))
                    Some(Arg {
                    Some(e) => self.apply_plain(e, None, &args[4..], cx, m),
                    Some(n) => format!("{}-{}", n.found_in.replace('.', "-"), n.local),
                    Some(ns) if ns.len() >= arity => (elim, true),
                    Some(ns) if ns.len() >= arity => ns[..arity].to_vec(),
                    Some(text) => {
                    Some(vars) => {
                    Some(vars) if vars.is_empty() => {}
                    Term::Def(d, dargs) if *d == owner && dargs.len() >= npars => return Some(t),
                    Term::Def(d, dargs) if unfolded < 4 => t = self.unfold_once(d, dargs)?,
                    Term::Lam(_, _, body) => Rc::new(db::inst(body, &Rc::new(Term::Unknown))),
                    Term::Lam(_, _, body) if !body.mentions(0) => None,
                    Term::Lam(_, _, body) if !body.mentions(0) => {
                    Term::Lam(_, x, body) => {
                    true,
                    true,
                    true,
                    ty = next;
                    ty: Ex::I,
                    unfolded += 1;
                    v.push(EArg::Lvls(vec![l]));
                    v.push(EArg::Lvls(vec![l]));
                    v.push(EArg::Lvls(vec![l]));
                    value: Rc::new(db::shift(&a.value, short as isize, 0)),
                    {
                    {
                    || !rest
                    || super::decl::record_pattern_vars(self, p).is_some()
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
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
                    },
                    };
                    };
                    };
                    };
                    };
                && c.pats
                && c0.pats.iter().all(|p| matches!(p.value, Pattern::Var(_)))
                && let Pattern::Absurd(x) = c.pats[k].value
                && let Some(b) = c.tel.len().checked_sub(1 + x).and_then(|i| c.tel.get(i))
                && let Some(fam) = self.line_family(head_ty, cx, m)
                && let Some(k) = c
                (j, ty)
                (j, ty)
                (self.ctors.get(c).is_some_and(|(o, _)| self.is_sigma(o))
                )
                )
                )
                )
                ) {
                ),
                ),
                ), true);
                );
                );
                );
                );
                *self.expected.borrow_mut() = saved;
                *self.expected.borrow_mut() = saved;
                .all(|(a, want)| match want {
                .all(|(j, p)| matches!(p.value, Pattern::Var(v) if v == extra - 1 - j));
                .and_then(|it| it.atomic())
                .and_then(|r| r.strip_suffix(')'))
                .and_then(|s| s.strip_suffix(')'))
                .collect(),
                .collect();
                .collect();
                .collect();
                .collect();
                .collect::<Option<Vec<_>>>()
                .enumerate()
                .enumerate()
                .interval(&a.value, cx)
                .interval(&Term::Def(f.clone(), args.to_vec()), cx)
                .is_some_and(|it| it.atomic().is_none())
                .iter()
                .iter()
                .iter()
                .iter()
                .iter()
                .iter()
                .iter()
                .map(str::to_string)
                .map(str::trim)
                .map(|(k, (a, f))| {
                .map(|a| Arg {
                .map(|a| {
                .map(|f| {
                .map(|j| cx.reserve(if j == k { "x" } else { "y" }))
                .map(|p| render(self, &p.value, cx, true))
                .pats
                .strip_prefix('(')
                .unwrap_or(pat);
                .unwrap_or(s)
                .zip(&rec.fields)
                .zip(&selfrec.args)
                // '_≡_' itself, at most its level given
                // 'interval' and so stays on the plain path: no η-expansion here.)
                // 'Path' itself, unapplied past its level (its type argument is explicit)
                // ('inS (merid (inr b) (~ i ∧ j))', an hfill's base) takes its type from it
                // (noted for the import lists only: a record literal prints no record name)
                // (the live clauses' least arity: pat_lam evens longer ones down to it)
                // (the two Agda names may read alike too: the file's module tells them apart)
                // a projection of a constructor term is its field (ι): Agda keeps such redexes
                // a projection of the very definition being built as a record literal
                // a single face that is just a variable of partial type stays as it is
                // Agda's unit pattern binds and splits nothing (Prim's 'Unit' has η): '_' on
                // applied to constructor-headed arguments on which a clause matches
                // applied to plain names/dimensions (the common case: Agda applies the lifted
                // argument, through the projections (Agda's record-pattern
                // as printed text); any other application of g is a genuine recursive reference
                // constructor application
                // definition heads. (A bare variable is read as an interval atom by
                // either path. (⊤ is a declared record with no fields, so record_pattern_vars
                // fill {ℓ} A {φ} u u0 i
                // Glue {ℓ ℓ'} A {φ} Te
                // hfill {ℓ}{A}{φ} u u0 i
                // in stored types ('fst (a , b)'), and antt cannot project a bare tuple literal
                // inS {ℓ}{A}{φ} x — inserted by antt's elaborator; writing it is not supported.
                // inside a record declaration, a projection of the record itself is the field
                // instantiate the (unused) binder away
                // not infer a λ in head position.
                // one already folded behind a private definition of this declaration (fold.rs):
                // PartialP's family is a λ over the proof, which the type cannot use
                // past a filler: no signature information any more
                // PathP {ℓ} A a b, A a line of types that varies
                // prim^glue {ℓ ℓ' A φ T e} t a
                // prim^unglue {ℓ ℓ' A φ T e} g
                // primComp {ℓ} A {φ} u a
                // primGlue {ℓ ℓ'} A {φ} T e
                // primHComp {ℓ}{A}{φ} u a
                // primTransp {ℓ} A φ a
                // Sub {ℓ} A φ u
                // syntactically, the pattern λ ι-reduces; at a RECORD pattern it reduces on any
                // that definition, applied
                // the domain is known: a partial-element argument ('[φ] → A', Agda's λ over
                // the endpoints are typed as before: PathP's 'A i0 → A i1 → …' at THIS family
                // the IsOne proof) becomes a system or, on ⊤, its bare body — as for
                // the record's module is a reference of this declaration, as for a
                // the stored type lives in the context where the variable was bound
                // translation: the normal forms Agda stores elsewhere in the same declaration
                // tuple patterns against plain names: fall back to the λ (applied by the caller)
                // unannotated λ would not be inferable
                // unglue {ℓ ℓ'} {A} φ {T} {e} g
                // would not even agree with them). antt refuses the applied-λ shape: it does
                // would take it; it is asked after, as in decl.rs 'pattern'.)
                // x is at the type A inS states: a constructor or a constructor line there
                // λ to variables), the cases can mention those directly — an applied
                // — 'g' applied to exactly the left-hand side's own visible arguments (compared
                // — a 'refl' at 'g (f x)' — have already taken that step, so the unreduced λ
                _ => break,
                _ => false,
                _ => false,
                _ => None,
                _ => None,
                _ => None,
                _ => self.apply_one(e, &ty, &a.value, cx, m),
                _ => usize::MAX,
                _ => {
                binders.push((dom.info, x.clone()));
                body = Rc::new(Term::Lam(p.info.visibility, b.name.clone(), body));
                body,
                body: Some(body),
                Box::new(self.level(&args[0].value, cx)?),
                Box::new(self.level(&args[1].value, cx)?),
                by_spelling.entry(self.field_local(f)).or_default().push(f);
                c.pats.iter().enumerate().any(|(j, p)| {
                continue;
                continue;
                cx.bind(&b.name, kind);
                cx.bind(n, kind)
                cx.pop(1 + miss);
                cx.pop(1);
                cx.pop(1);
                cx.pop(1);
                cx.pop(1);
                cx.pop(1);
                cx.pop(cx.locals.len() - depth);
                cx.pop(cx.locals.len() - depth);
                db::subst(&ty, 0, &sigma)
                e = Ex::app(e, v);
                evened.push((*c).clone());
                Ex::app(self.support_ex("◌≡◌", cx), v)
                Ex::lam(vec![LamB::Plain(name)], b)
                Ex::lam(vec![LamB::Plain(name)], body)
                Ex::Partial(c, Box::new(self.term(&arg(2).unwrap(), cx, m)))
                Ex::Record(
                Ex::Record(items)
                Ex::Sub(..) => Ex::Tuple(vec![body]),
                Ex::Sub(Box::new(a), fs)
                Ex::Sys(fs)
                Ex::Tuple(items.into_iter().map(|(_, e)| e).collect())
                Ex::Tuple(xs)
                for (b, p) in c.tel.iter().zip(rest).rev() {
                for (j, p) in c0.pats.iter().enumerate() {
                format!(
                format!(
                format!("{record}-{}", label())
                fs.sort_by(|a, b| (&a.text, a.module_hash).cmp(&(&b.text, b.module_hash)));
                full.push(vis(Rc::new(Term::Var(k, vec![]))));
                if !body.mentions(0) {
                if !need(3) {
                if !need(3) {
                if !need(4) {
                if !need(4) {
                if !need(4) {
                if !need(4) {
                if !need(5) {
                if !need(5) {
                if !need(5) {
                if !need(5) {
                if !need(5) {
                if !need(5) {
                if !need(6) {
                if !need(7) {
                if !need(7) {
                if !need(8) {
                if arity > 0 && visible.len() >= arity && visible.len() == args.len() {
                if b.slot == Slot::Level {
                if dom.info.visibility != Visibility::Visible
                if j != k
                if let [(_, Ex::Name(_))] = fs.as_slice()
                if let Some((head, _)) = self.fold_pat_lam(None, clauses, cx, m) {
                if let Some(c0) = clauses.iter().find(|c| c.body.is_some())
                if let Some(fam) = arg(1)
                if let Some(l) = arg(0).and_then(|l| self.level(&l, cx)) {
                if let Some(l) = arg(0).and_then(|l| self.level(&l, cx)) {
                if let Some(l) = arg(0).and_then(|l| self.level(&l, cx)) {
                if let Some(lv) = levels
                if let Some(vars) = super::decl::record_pattern_vars(em, p) {
                if let Term::Con(c, cargs) = &**recv
                if let Term::Def(g, gargs) = &**recv
                if let Term::Var(x, vargs) = &**recv
                if matches!(p, Pattern::Con(c, ps) if c.is(TT) && ps.is_empty()) {
                if rest.len() != n
                implicit: false,
                items.push((self.field_local(f), self.term(&body, cx, m)));
                l if matches!(l.kind, LocalKind::Level) => Some(Lvl::Var(l.name.clone())),
                let (e, _) = self.pat_lam(clauses, None, cx, m);
                let (j, ty) = self.type_line(&arg(1).unwrap(), cx, m);
                let (j, ty) = self.type_line(&arg(1).unwrap(), cx, m);
                let (t, e) = (arg(4).unwrap(), arg(5).unwrap());
                let (x, body) = match &*b {
                let [c] = cls.as_slice() else {
                let a = Rc::new(db::inst(body, &Rc::new(Term::Unknown)));
                let a = self.term(&arg(1).unwrap(), cx, m);
                let a = self.term(&arg(2).unwrap(), cx, m);
                let applied = db::apply(&lifted, &[vis(Rc::new(Term::Var(0, vec![])))]);
                let arity = c.pats.len();
                let arity = clauses
                let b = arg(3).unwrap();
                let b = self.term(body, cx, m);
                let b = self.term(body, cx, m);
                let base = self.term(&arg(4).unwrap(), cx, m);
                let base = self.term(&arg(4).unwrap(), cx, m);
                let body = build(Dim::Var(name.clone()));
                let body = self.term(c0.body.as_ref().unwrap(), cx, m);
                let c = self.cof(&arg(1).unwrap(), cx)?;
                let c = self.cof(&arg(1).unwrap(), cx)?;
                let cap = self.term(&arg(4).unwrap(), cx, m);
                let cap = self.term(&arg(4).unwrap(), cx, m);
                let cls: Vec<&&crate::syntax::Clause> = live
                let e = Ex::app(self.support_ex("Path", cx), v);
                let e = Ex::Com(Dim::Zero, Dim::One, j, Box::new(ty), Box::new(cap), tubes);
                let e = Ex::Hcom(Dim::Zero, Dim::One, Box::new(cap), tubes);
                let e = self.glue(
                let e = self.glue_type(
                let e = self.term(&arg(4).unwrap(), cx, m);
                let e = self.unglue(&arg(3).unwrap(), &arg(5).unwrap(), &arg(6).unwrap(), cx, m);
                let e = self.unglue(&arg(3).unwrap(), &arg(5).unwrap(), &arg(6).unwrap(), cx, m);
                let e = self.with_expected(arg(1), cx, |em, cx| em.term(&x, cx, m));
                let elim = Ex::name(format!("(elim {scrut} [ ])"));
                let ex = self.glue_type(&arg(2).unwrap(), &arg(3).unwrap(), Err((&t, &e)), cx, m);
                let expanded = ty
                let find = |t: &str| self.lib.order.iter().find(|q| q.is(t)).cloned();
                let fs = self.faces(&arg(2).unwrap(), Some(c.clone()), cx, m)?;
                let fs = self.faces(&arg(3).unwrap(), phi, cx, m)?;
                let fs = self.faces(&Term::Def(f.clone(), args.to_vec()), None, cx, m)?;
                let fty = self.entry(f).map(|e| e.ty.clone());
                let head = Ex::app(Ex::name(name.to_string()), head);
                let head = Ex::app(r, vec![EArg::Proj(proj)]);
                let head = match &local.kind {
                let i = cx.bind(if x == "_" { "i" } else { x }, LocalKind::Dim);
                let j = cx.bind("j", LocalKind::Dim);
                let j = cx.bind(if x == "_" { "j" } else { x }, LocalKind::Dim);
                let kind = if is_def(&b.ty, INTERVAL) {
                let kind = if is_def(&b.ty, INTERVAL) {
                let levels: Option<Vec<Lvl>> = args[..nlev]
                let lifted = db::shift(other, 1, 0);
                let lowered = db::subst(body, 0, &[Rc::new(Term::Unknown)]);
                let mut body = c.body.clone().unwrap();
                let mut e = self.support_ex("PathP", cx);
                let mut head = vec![];
                let mut v = Vec::new();
                let mut v = Vec::new();
                let mut v = Vec::new();
                let n = c.tel.len();
                let n = if b.name == "_" { "y" } else { b.name.as_str() };
                let name = cx.bind("i", LocalKind::Dim);
                let name = cx.bind(x, LocalKind::Term(None));
                let name = if k == 0 { "i" } else { "j" };
                let names: Vec<String> = fs
                let names: Vec<String> = match &preset {
                let nlev = nlev.min(args.len());
                let Pattern::Con(_, ps) = p else { return };
                let phi = self.cof(&arg(2).unwrap(), cx);
                let phi = self.interval(&arg(2).unwrap(), cx);
                let phi = self.interval(&arg(2).unwrap(), cx);
                let phi = self.interval(&arg(2).unwrap(), cx);
                let phi = self.interval(&arg(2).unwrap(), cx);
                let proj = self.field_local(f);
                let r = self.term(recv, cx, m);
                let record = match self.names.get(&fi.record) {
                let recv = &args[npars].value;
                let reducible = |a: &Arg<Rc<Term>>, p: Option<&Arg<crate::syntax::Pattern>>| {
                let rest = &args[npars + 1..];
                let rest = &c.pats[1..];
                let rest_ty = nth_pi_body(fty, npars + 1);
                let rest_ty = pi_body(&nth_pi_body(self.entry(f).map(|e| e.ty.clone()), 1), &fam);
                let saved = self.expect(arg(1), cx);
                let saved = self.expect(arg(1), cx);
                let scrut = super::decl::absurd_scrutinee(self, &names[k], &b.ty);
                let selfrec = self.self_record.borrow().clone();
                let sg = Ex::Sg(vec![(x, a)], Box::new(body));
                let Some(local) = cx.lookup(*x).cloned() else {
                let Some(tubes) = self.tubes(&arg(3).unwrap(), phi, cx, m) else {
                let Some(tubes) = self.tubes(&arg(3).unwrap(), phi, cx, m) else {
                let Some(tubes) = tubes else {
                let Some(tubes) = tubes else {
                let t = self
                let t = t.clone();
                let tail = self.apply_plain(cur, None, &args[i..], cx, m);
                let tubes = self.tubes(&arg(3).unwrap(), phi, cx, m);
                let tubes = self.tubes(&arg(3).unwrap(), phi, cx, m);
                let ty = match &local.kind {
                let ty = self.term(&applied, cx, m);
                let ty = self.term(body, cx, m);
                let value = expanded.as_ref().unwrap_or(value);
                let visible: Vec<&Arg<Rc<Term>>> = args
                let x = arg(3).unwrap();
                live.iter().any(|c| {
                match &*args[1].value {
                match &*args[1].value {
                match &t {
                match (
                match fs.as_slice() {
                match p {
                match self.level(&args[0].value, cx)? {
                match self.transp(&arg(1).unwrap(), &arg(2).unwrap(), &arg(3).unwrap(), cx, m) {
                match super::decl::record_pattern_vars(em, p) {
                names,
                None
                None
                None => (
                None => break,
                None => format!("{} (not in the dump)", f.text),
                None => self.hole("a universe whose level is not a level expression"),
                None => self.hole("an interval expression (~ ∧ ∨) used as a value"),
                None => self.hole("hfill/fill at a non-interval argument"),
                None => {
                other => other,
                pats,
                r#"(con ["T.D.dsq" 5 9] {PARS} (arg vrw (var 2)) {NEG_I})"#
                r#"(con ["T.D.ln" 3 9] {PARS} (arg vrw (var 2)) (arg vrw (var 1)) {NEG_I})"#
                r#"(con ["T.D.sq" 4 9] {PARS} (arg vrw (var 2)) (arg vrw (var 1)) (arg vrw (var 0)) {NEG_I})"#
                r#"(con ["T.D.sq" 4 9] {PARS} (arg vrw (var 2)) (arg vrw (var 1)) {NEG_I})"#
                r#"(def ["Agda.Builtin.Cubical.Sub.inS" 30 5263312265425160269] (arg hrw (def ["Agda.Primitive.lzero" 19 10880583612240331187])) (arg hrw {stated}) (arg hrw (var 0)) (arg vrw (con ["T.D.ln" 3 9] {PARS} (arg vrw (var 2)) (arg vrw (var 1)) {NEG_I})))"#
                r#"(def ["Agda.Builtin.Cubical.Sub.inS" 30 5263312265425160269] (arg hrw (def ["Agda.Primitive.lzero" 19 10880583612240331187])) (arg hrw {stated}) (arg hrw (var 0)) (arg vrw (con ["T.D.wrap" 8 9] {PARS} (arg vrw (con ["T.D.ln" 3 9] {PARS} (arg vrw (var 2)) (arg vrw (var 1)) {NEG_I})))))"#
                r#"(def ["Cubical.Core.Primitives.Path" 16 13768523453856539829] (arg hrw (unknown)))"#
                r#"(def ["Cubical.Foundations.Prelude._∙∙_∙∙_" 40 15283807859016429579] (arg hrw (unknown)) (arg hrw (unknown)) (arg hrw (var 4)) (arg hrw (var 4)) (arg hrw (var 3)) (arg hrw (var 2)) (arg vrw (def ["Cubical.Foundations.Prelude.refl" 42 15283807859016429579] (arg hrw (unknown)) (arg hrw (unknown)) (arg hrw (var 4)))) (arg vrw (var 1)) (arg vrw (var 0)))"#,
                r#"(def ["Cubical.Foundations.Prelude._∙∙_∙∙_" 40 15283807859016429579] (arg hrw (unknown)) (arg hrw (unknown)) (arg hrw (var 4)) (arg hrw (var 4)) (arg hrw (var 3)) (arg hrw (var 2)) (arg vrw (lam v "_" (var 5))) (arg vrw (var 1)) (arg vrw (var 0)))"#,
                r#"(def ["Cubical.Foundations.Prelude._∙∙_∙∙_" 40 15283807859016429579] (arg hrw (unknown)) (arg hrw (unknown)) (arg hrw (var 4)) (arg hrw (var 4)) (arg hrw (var 3)) (arg hrw (var 2)) (arg vrw (var 1)) (arg vrw (var 1)) (arg vrw (var 0)))"#,
                r#"(def ["T.D" 1 9] (arg hrw (def ["Agda.Primitive.lzero" 19 10880583612240331187])) (arg vrw (var 2)))"#
                r#"(def ["T.D" 1 9] (arg hrw (def ["Agda.Primitive.lzero" 19 10880583612240331187])) (arg vrw (var 2)))"#
                r#"(def ["T.g" 6 9] (arg hrw (def ["Agda.Primitive.lzero" 19 10880583612240331187])) (arg hrw (unknown)) (arg vrw (var 2)) {NEG_I} (arg vrw (var 1)))"#
                r#"(def ["T.g" 6 9] (arg hrw (def ["Agda.Primitive.lzero" 19 10880583612240331187])) (arg hrw (unknown)) (arg vrw (var 2)) {NEG_I})"#
                result_body(&ty, &inst)
                return (
                return (
                return (body, true);
                return (self.hole(
                return (self.hole("a copattern λ applied to arguments"), true);
                return (self.hole("a copattern λ over an undumped record"), true);
                return (self.hole("a copattern λ over an undumped record"), true);
                return Err("whose signature is not a Π there");
                return Err(stuck());
                return finish(head_unused(), tail);
                return lit;
                return match &preset {
                return out;
                return self.apply_plain(head, rest_ty, rest, cx, m);
                return self.at_interval_dep(head, fam, &it, cx);
                return self.hole("IsOne of a non-cofibration");
                return self.hole(format!("record constructor {} over-applied", c.text));
                return self.unfold_once(f, args).map(Some).ok_or_else(stuck);
                rh.used.insert(h.clone());
                self.apply_plain(
                self.apply_plain(e, None, &args[4..], cx, m)
                self.apply_plain(e, None, &args[5..], cx, m)
                self.apply_plain(e, None, &args[5..], cx, m)
                self.apply_plain(e, None, &args[5..], cx, m)
                self.apply_plain(e, None, &args[5..], cx, m)
                self.apply_plain(e, None, &args[7..], cx, m)
                self.apply_plain(e, None, &args[7..], cx, m)
                self.apply_plain(e, None, &args[8..], cx, m)
                self.apply_plain(e, None, &args[args.len().min(1)..], cx, m)
                self.apply_plain(e, None, args, cx, m)
                self.apply_plain(ex, None, &args[6..], cx, m)
                self.apply_plain(head, None, &args[nlev..], cx, m)
                self.apply_plain(head, None, pargs, cx, m),
                self.apply_plain(head, ty, args, cx, m)
                self.apply_plain(sg, None, &args[4..], cx, m)
                self.fill_at(args.get(5), &args[args.len().min(6)..], cx, m, |i| {
                self.fill_at(args.get(5), &args[args.len().min(6)..], cx, m, |i| {
                self.fold_pat_lam(pargs.is_empty().then_some(expected), clauses, cx, m)
                self.hole("an inline pattern-matching λ with only absurd clauses"),
                self.homogeneous_path(arg(0), &a, None, &args[2..], cx, m)
                self.homogeneous_path(arg(0), &a, rest_ty, &args[2..], cx, m)
                self.level(&lowered, cx)
                self.level(&t, cx)
                self.line_const(head_ty)
                self.prim_ex("Unit", cx),
                self.refer(&owner, m);
                self.refer(&rec, m);
                self.with_expected(ty, cx, |em, cx| em.eta_arg(&t, value, cx, m))
                self.with_expected(ty, cx, |em, cx| em.term(value, cx, m))
                Some(_) => format!("{} (not translated)", f.text),
                Some(_) if self.is_face_function(f) => {
                Some(a[1].value.clone())
                Some(args[1].value.clone())
                Some(b) => match b.slot {
                Some(b) if b.slot == Slot::Dropped => {}
                Some(b) if b.slot == Slot::Implicit => {
                Some(bs) => (
                Some(d) => Ex::Dim(d),
                Some(Defn::Data { pars, .. }) => *pars,
                Some(Defn::Prim) => {
                Some(Ex::lam(vec![LamB::Plain(i)], b))
                Some(it) => {
                Some(it) if it.atomic().is_some() => {
                Some(l) => Ex::Type(l),
                Some(match p {
                Some(next) => {
                Some(Rc::new(db::apply(&marker, pargs))),
                Some(Rc::new(db::inst(body, &Rc::new(Term::Unknown))))
                Some(rh)
                Some(t)
                Some(Term::Def(f, _)) => f.is(PARTIAL) || f.is(PARTIALP),
                Some(Term::Pi(dom, _, _)) => is_def(&dom.value, ISONE),
                t = Term::Lam(Visibility::Visible, name.into(), Rc::new(t));
                tel: c.tel[..keep].to_vec(),
                Term::Def(f, _) => f.is(ITISONE) || f.is(ISONE1) || f.is(ISONE2),
                Term::Def(f, a) if (f.is(SUB) || f.is(CORE_SUB)) && a.len() >= 2 => {
                Term::Def(f, a) if f.is(ISONE) && a.len() == 1 => Some(a[0].value.clone()),
                Term::Def(f, a) if f.is(PARTIAL) && a.len() == 3 => a[2].value.clone(),
                Term::Def(f, a) if f.is(PARTIALP) && a.len() == 3 => match &*a[2].value {
                Term::Pi(d, _, b) if matches!(&*d.value, Term::Def(f, _) if f.is(ISONE)) => {
                Term::Var(x, on) => {
                true,
                ty = (**cod).clone();
                ty = pi_body(&ty, &a.value);
                ty = Term::Pi(vis(b.ty.clone()), b.name.clone(), Rc::new(ty));
                ty: dom,
                unreachable!()
                vec![EArg::Lvls(vec![Lvl::Lit(0)])],
                vec![PiB {
                visit(em, &p.value, cx);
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
                } else if let [(c, _)] = fs.as_slice()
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
                }],
            "Agda.Builtin.Sigma._,_" => return None,
            "Agda.Builtin.Sigma.Σ.fst" | "Agda.Builtin.Sigma.Σ.snd" => return None,
            "Agda.Primitive.SSet"
            "Path"
            "rev {A = ‹T.D› _} (λ k. ‹T.D.ln› a b k) i"
            "rev {A = ‹T.D› _} (λ k. ‹T.D.ln› a b k) i"
            "rev {A = ‹T.D› _} (λ k. ‹T.D.sq› a b i k) i"
            "rev {A = ‹T.D› {0} a} (λ k. ‹T.D.ln› a b k) i"
            "rev {A = ◌≡◌ {A = ‹T.D› _} (‹T.D.inc› a) (‹T.D.inc› b)} (λ k. ‹T.D.sq› a b k) i"
            "rev_p (λ i'. ◌≡◌ {0} {A = ‹T.D› {0} _} (‹T.D.ln› a a i') (‹T.D.ln› a a i')) (λ i'. ‹T.g› {0} a i' b) i"
            "rev_p (λ i'. ◌≡◌ {A = ‹T.D› _} (‹T.D.ln› a a i') (‹T.D.ln› a a i')) (λ k. ‹T.D.dsq› a k) i"
            "λ y. rev_p (λ i'. ◌≡◌ {0} {A = ‹T.D› {0} _} (‹T.D.ln› a a i') (‹T.D.ln› a a i')) (λ i'. ‹T.g› {0} a i' y) i"
            "‹Cubical.Foundations.Prelude._∙_› {x = a} {y = b} {z = c} p q"
            "‹Cubical.Foundations.Prelude._∙_› {x = a} {y = b} {z = c} p q"
            "‹T.D.wrap› (rev {A = ‹T.D› _} (λ k. ‹T.D.ln› a b k) i)"
            "‹T.D.wrap› (rev {A = ‹T.D› {0} a} (λ k. ‹T.D.ln› a b k) i)"
            && !is_def(&dom.value, INTERVAL)
            && !is_def(&dom.value, ISONE)
            && !is_def(&dom.value, LEVEL)
            && !partial
            && ((pathlike(expected) && linelike(&t)) || (linelike(expected) && pathlike(&t)))
            && *v == dom.info.visibility
            && f.is(ISONE)
            && fargs.len() == 1
            && is_def(&a.value, INTERVAL)
            && is_def(&sig.binders[k].ty, INTERVAL)
            && let LocalKind::Term(Some(t)) = &l.kind
            && let Some((head, marker)) =
            && let Some(l) = cx.lookup(*x)
            && let t = db::shift(t, (*x + 1) as isize, 0)
            && let Term::Lam(v, x, body) = arg
            && let Term::PatLam(clauses, pargs) = arg
            && let Term::Pi(a, x, b) = &*t
            && let Term::Pi(dom, _, cod) = &**expected
            && matches!(arg, Term::Lam(..) | Term::Def(..) | Term::PatLam(..))
            && self.fold.borrow().has_frame()
            && sig.binders[k].slot == Slot::Explicit
            && vargs.is_empty()
            && visible
            &[][..]
            &args[npars..]
            &crate::sexp::parse(
            &crate::sexp::parse(
            &crate::sexp::parse(
            (COMP, 10) // ℓ A x y z w p q r i
            (COMP_FILLER, 11) // ℓ A x y z w p q r j i
            (Some(t), Term::Lam(..)) => {
            )
            )
            )
            )
            )
            )),
            )),
            )),
            )),
            )),
            )),
            )),
            )),
            )),
            ),
            ),
            );
            );
            );
            .all(|c| matches!(c.pats.first().map(|p| &p.value), Some(Pattern::Proj(_))))
            .any(|tok| tok == "_" || tok == "?");
            .as_ref()
            .binders
            .borrow()
            .collect()
            .collect();
            .collect();
            .collect();
            .count();
            .current_def
            .filter(|(_, fs)| fs.len() > 1)
            .filter(|a| a.info.visibility == Visibility::Visible)
            .filter(|b| b.slot == Slot::Level)
            .filter(|k| {
            .into_iter()
            .is_some_and(|c| c.is(COMP) || c.is(COMP_FILLER));
            .iter()
            .iter()
            .iter()
            .iter()
            .map(|(spelling, mut fs)| {
            .map(|b| {
            .skip(from)
            .split(|c: char| c.is_whitespace() || "(){}[],".contains(c))
            .unwrap(),
            .unwrap(),
            .unwrap(),
            // 'λ ()' / 'λ { (()) }' — only absurd clauses: bind the
            // (a body that is no λ may still be a lemma given short of hidden binders)
            // (A level that is an index is a hole in the declaration's head: decl.rs data_decl.)
            // (below), or 'PathP (λ _ → T) x y', which is how Agda stores '≡' once elaborated
            // (field_value)
            // (fold.rs) the emitter's own mark for a folded λ applied: levels, then arguments
            // (i : 𝕀) → B; if B is a cubical subtype it must be parenthesized, which the
            // (Left out, 'd : D lzero → D ℓ' would be 'd : D → D'.)
            // (measured: Cubical.HITs.S1.Base.intLoop-hom 5.8 M steps unannotated, 53 k annotated)
            // (o : IsOne φ) → B  is the partial type  [φ] → B
            // (preset names that are plain locals are already in scope; reserving them too is
            // (the binders may stand behind a definition: 'AllRefl = {n : ℕ} → n ≡ n')
            // (the constructor's own signature: parameters, then fields), so that a literal
            // (the hidden type argument of an outer '≡'; a solved family). A family that
            // (… → Path H x y)' against 'isSet (… → x ≡ y)' in rec→Gpd's Q→≡, the first being how
            // a kept pattern reindexed past the dropped entries; a dot pattern that mentions
            // a level the library NAMES by a definition — 'ℓ' : Level ; ℓ' = _' in a where
            // a line whose type is known and constant: the fillers get their '{A = …}' — left
            // A proof of IsOne is never written. The head's type says where one stands: a Π over IsOne,
            // a record constructor: tuple for Σ, literal otherwise; short of its fields,
            // a Π over 𝕀 directly into 'A [sys]' would read as an extension type: antt wants
            // Agda stores '~ i0' and the like unreduced under substituted corners (a Cube type's
            // Agda's 'x ≡ y' and the library's 'Path T x y' (and the constant PathP above) are
            // Agda's three proofs. Any other irrelevant argument is printed, as it is at a definition
            // Agda's unit pattern: Prim's `Unit` is the record with no fields (η), written `_`
            // all-variable clause, or ℓ-maxList's two constructor clauses by matching) and read
            // APP; as a Π codomain it is printed bare. Mark it so decl printing parenthesizes.
            // applied to names and every pattern a variable: just rename and return the body
            // arguments and eliminate the absurd one with no cases, as decl.rs does for a
            // be dropped and the level left for antt to infer, which a where-helper's own
            // block (Homotopy.Connected), solved by Agda to 'ℓX ⊔ ℓY' over the block's telescope,
            // declaration's own level parameter (the parameters are the first locals there).
            // definition with only absurd clauses (antt discharges the empty coverage)
            // each field at its declared type under the stated parameters and the fields before it
            // given arguments are rendered, so that a reference in them spelled alike is
            // harmless and keeps clause binders off them)
            // has no constructor function for a record. The binders are reserved before the
            // implicit it is a metavariable antt solves, but a solved-and-glued meta against its
            // implicit points): such an expression is the endpoint it simplifies to; a genuinely
            // inlined solution sends the clause compiler's confirmation into full normalization
            // innermost binder first: i, then j outside it
            // inside it has its type in turn and a field given η-contracted is expanded
            // inside its own declaration the sort takes no level arguments: each must be the
            // instantiate the consumed binders
            // level, so wrap a Sub codomain in a trivial let-free paren via Tuple of one? No —
            // mentions its dimension, or is not a literal λ, keeps PathP.
            // name could become; left unread, the whole level group of the application would
            // normalized in full, past the step limit when a stuck eliminator sits inside.
            // one of them cannot move (None)
            // one type and get ONE spelling, '◌≡◌ {ℓ} {A = T} x y': the support module defines
            // open interval expression standing as a value has no antt spelling
            // or a constructor. (The mark is a hole where the head's type is stated.)
            // or a partial element's type.
            // or Pushout.Properties' 'ℓ* = ℓ-maxList (ℓ₁ ∷ ℓ₂ ∷ … ∷ [])': unfold it (one
            // PathP, Path and _≡_ as three definitions with one body, so to antt's conversion two
            // printer does for a Sub under a Π (Sub prints at application level… no: force it)
            // push the clause telescope, then rename position-j variables to the outer names
            // qualified (refer_in) rather than captured
            // signature typically does not determine.
            // spellings are different heads, and where they meet beneath a shared head — 'isSet
            // the argument as the rest of the type sees it: a folded λ by its name (fold.rs)
            // the fields are not at the λ's stated type
            // The homogeneous path type has ONE spelling in generated code, '◌≡◌ {ℓ} {A = T} x y',
            // the library states isGroupoid — its same-head comparison fails and both sides are
            // the result. antt has no Level-valued definitions, so there is nothing else such a
            // the subtype parenthesized, and our Pi printer prints the codomain at binder
            // transp/comp take ℓ : I → Level; the library only ever passes a constant
            // unapplied projection: λ r. r .f
            // under-applied ('lift' passed as a function, 'isOfHLevelRetract n lower lift …'):
            // use the printer's rule: Ex::Sub prints with its head at ATOM and the whole at
            // Where the type does not say, a proof is known by what it is: a proof variable, or one of
            // whichever of Agda's three the term uses — 'x ≡ y', the library's 'Path T x y'
            // δ: one step of the double form's own clause, over its full arity
            // η-expanded over the missing fields, 'λ lower. record { lower = lower }' — antt
            // η-expanded over the missing ones (below)
            _ => break,
            _ => false,
            _ => false,
            _ => label(),
            _ => None,
            _ => None,
            _ => None,
            _ => None,
            _ => None,
            _ => return None,
            _ => {
            all_later.push(Rc::new(Term::Var(miss - 1 - j, vec![])));
            binders.pop();
            body,
            cases.push(format!("{pat} ↦ {}", crate::antt::show(&body)));
            clauses.iter().filter(|c| c.body.is_some()).collect();
            cod = Rc::new(db::inst(bbody, &inst));
            COMP => {
            CORE_PATH => {
            cur = Some(b.clone());
            cx.pop(1);
            cx.pop(1);
            cx.pop(1);
            cx.pop(1);
            cx.pop(1);
            cx.pop(cx.locals.len() - depth);
            cx.pop(miss);
            cx.pop(miss);
            cx.pop(n);
            cx.push("o".into(), LocalKind::Proof);
            cx.push(n.into(), LocalKind::Term(None));
            cx.reserved.insert(o.clone());
            e = match &ty {
            else {
            Err(why) => return self.hole(why),
            evened.push(crate::syntax::Clause {
            Ex::lam(binders.into_iter().map(LamB::Plain).collect(), elim),
            Ex::lam(fresh.into_iter().map(LamB::Plain).collect(), filled)
            Ex::name(format!("(elim [ {} ])", cases.join(" | ")))
            Ex::name(format!("(elim {} [ {} ])", binders[k], cases.join(" | ")))
            false,
            FILL | FILL2 => {
            filled
            fn go(em: &Emitter<'_>, p: &Pattern, cx: &Cx, m: &str, named: bool) -> Option<String> {
            fn lower(p: &Pattern, by: usize) -> Option<Pattern> {
            fn visit(em: &Emitter<'_>, p: &Pattern, cx: &mut Cx) {
            for (b, p) in c.tel[keep..].iter().zip(&c.pats[arity..]).rev() {
            for (j, p) in cl.pats.iter().enumerate() {
            for (k, b) in s.binders.iter_mut().enumerate() {
            for b in &cl.tel {
            for b in sig.binders[k..].iter().rev() {
            for f in &ri.fields {
            for k in (0..short).rev() {
            for k in 0..short {
            for p in &cl.pats {
            for unfolded in 0..=4 {
            format!(
            format!(
            GLUE => {
            go(em, p, cx, m, named)
            HCOMP => {
            HFILL | HFILL2 => {
            i += 1;
            if !innermost || c.tel.len() < extra {
            if !self.is_sigma(&fi.record) {
            if args.len() > npars {
            if args.len() >= arity {
            if explicit.len() > rec.fields.len() {
            if extra == 0 {
            if it.atomic().is_none()
            if let Some(c) = clauses.first()
            if let Some(cur) = e.take() {
            if let Some(fs) = self.faces(arg, c, cx, m) {
            if let Some(names) = &preset
            if let Some(rh) = self.rec_hyps.borrow_mut().as_mut() {
            if missing.is_empty() {
            if preset.is_some() {
            if preset.is_some() {
            if wants_proof || (!a.info.relevant && is_proof) {
            IMIN | IMAX | INEG => match self
            info: *info,
            INS => {
            INTERVAL => Ex::I,
            ISONE => self.hole("IsOne as a type outside a Π domain"),
            ITISONE | ISONE1 | ISONE2 => Ex::Under,
            k += 1;
            let (ex, rep) = self.eta_arg_f(&bdom.value, &a1, cx, m, true);
            let _restore = ExpectGuard::clear(&self.expected);
            let a = &args[i];
            let a1 = sh(a, 1);
            let ann = if it.atomic().is_none() {
            let b = self.eta_arg(cod, body, cx, m);
            let b = sig.binders.get(npars + k)?;
            let binders: Option<Vec<String>> = c0
            let body = Ex::app(Ex::name(r.clone()), vec![EArg::Proj(self.field_local(f))]);
            let body = Ex::apply(Ex::name(name), [Ex::Dim(Dim::Var(i.clone()))]);
            let body = match body {
            let body = self.term(b, cx, m);
            let body = self.term(b, cx, m);
            let body = self.term(c0.body.as_ref().unwrap(), cx, m);
            let body = self.term(cl.body.as_ref().unwrap(), cx, m);
            let c = self.cof(&phi, cx);
            let con_sig = self.sig(c);
            let depth = cx.locals.len();
            let depth = cx.locals.len();
            let e = if self.is_sigma(&rec) {
            let elim = Ex::name(format!("(elim {} [ {} ])", outer[k], cases.join(" | ")));
            let explicit: Vec<&Arg<Rc<Term>>> = fields.iter().collect();
            let extra = c.pats.len() - arity;
            let guard = self.rec_hyps.borrow();
            let i = cx.bind("i", LocalKind::Dim);
            let innermost = c.pats[arity..]
            let inst = rep.unwrap_or(a1);
            let is_proof = match &*a.value {
            let keep = c.tel.len() - extra;
            let lit = if self.is_sigma(&owner) {
            let missing: Vec<String> = rec.fields[explicit.len()..]
            let mut body = c.body.clone().unwrap();
            let mut full: Vec<Arg<Rc<Term>>> = args
            let mut inst = a.value.clone();
            let mut items: Vec<(String, Ex)> = Vec::new();
            let mut pre = params.clone()?;
            let mut s = (*sig).clone();
            let mut t = (**t).clone();
            let mut ty: Term = (*sig.result).clone();
            let mut xs: Vec<Ex> = explicit
            let n = cx.locals.len() - depth;
            let name = cx.bind(if x == "_" { "i" } else { x }, LocalKind::Dim);
            let name = cx.bind(x, LocalKind::Term(Some(dom.value.clone())));
            let name = l.name.clone();
            let next = match &*t {
            let npars = self.records.get(&fi.record).map(|r| r.npars).unwrap_or(0);
            let pars = match self.entry(f).map(|e| &e.defn) {
            let pat = pat
            let r = cx.bind("r", LocalKind::Term(None));
            let s = s.trim();
            let short = arity - args.len();
            let sigma: Vec<Rc<Term>> = args.iter().rev().map(|a| a.value.clone()).collect();
            let Some(c) = self.cof(&fargs[0].value, cx) else {
            let Some(mut t) = self.unfold_once(f, &full) else {
            let Some(pat) = render(self, &cl.pats[k].value, cx, false) else {
            let Some(pats) = c.pats[..arity]
            let Some(Pattern::Proj(f0)) = live[0].pats.first().map(|p| &p.value) else {
            let Some(rec) = self.fields.get(f0).map(|fi| fi.record.clone()) else {
            let Some(ri) = self.records.get(&rec) else {
            let stated = Some(expected.clone());
            let stuck = || {
            let Term::Pi(bdom, _, bbody) = &*cod else {
            let ty = if sigma.len() == k - from && from == 0 {
            let wants_proof = match ty.as_deref() {
            let why = match self.entry(f).map(|e| &e.defn) {
            let x = self.term(&args[2].value, cx, m);
            LEVEL => self.hole("the type Level"),
            line_args.push(EArg::Ex(ex));
            Literal::Nat(n) if *n <= 64 => {
            LZERO | LSUC | LMAX => self.hole("a level expression used as a value"),
            match guard.as_ref() {
            match sig.binders.get(k) {
            match sig.binders.get(npars + k) {
            name_record_patterns(self, c0, cx);
            names.push(cx.bind(if x == "_" { "i" } else { x }, LocalKind::Dim));
            None
            None => (0..arity)
            None => {
            Ok(None) => {}
            Ok(Some(t)) => return self.term(&t, cx, m),
            other => self.hole(format!("the literal {other:?}")),
            other => {
            OUTS => {
            PARTIAL => {
            PARTIALP => {
            PATH_EQ => {
            PATH_EQ | CORE_PATH if let Some(a) = arg(1) => {
            PATHP | CORE_PATHP
            PATHP | CORE_PATHP => {
            Pattern::Con(c, ps) => {
            Pattern::Con(c, ps) if c.is(TT) && ps.is_empty() => true,
            Pattern::Var(_) | Pattern::Dot(_) => true,
            pre.extend(fields[..k].iter().cloned());
            PRIM_GLUE => {
            PRIM_GLUE_IN => {
            PRIM_UNGLUE => {
            push_tel(cx, c0);
            push_tel(cx, cl);
            r#"(def ["Agda.Builtin.Cubical.Path._≡_" 12 15786302266282204606] (arg hrw (unknown)) (arg hrw (def ["T.D" 1 9] (arg hrw (unknown)) (arg vrw (unknown)))) (arg vrw (var 2)) (arg vrw (var 1)))"#,
            r#"(def ["Agda.Primitive.Cubical.PathP" 110 17266683046914518736] (arg hrw (unknown)) (arg vrw (lam v "i" (con ["T.D.ln" 3 9] (arg hrw (unknown)) (arg hrw (unknown)) (arg vrw (var 3)) (arg vrw (var 2)) (arg vrw (var 0))))) (arg vrw (unknown)) (arg vrw (unknown)))"#,
            r#"(def ["Agda.Primitive.Cubical.PathP" 110 17266683046914518736] (arg hrw (unknown)) (arg vrw (lam v "i" (def ["T.D" 1 9] (arg hrw (unknown)) (arg vrw (unknown))))) (arg vrw (var 2)) (arg vrw (var 1)))"#,
            r#"(def ["Cubical.Core.Primitives.Path" 16 13768523453856539829] (arg hrw (unknown)) (arg vrw (def ["T.D" 1 9] (arg hrw (unknown)) (arg vrw (unknown)))) (arg vrw (var 2)) (arg vrw (var 1)))"#,
            render(
            render(&format!(
            render(&format!(
            render(&format!(
            render(&format!(
            render(&format!(
            render(&format!(
            render(&ins(
            render(&ins("(unknown)")),
            render(&nested(
            render(&nested("(unknown)")),
            return (
            return (
            return (e, true);
            return (elim, true);
            return (self.hole("an inline pattern-matching λ splitting more than one argument (or with nested patterns)"), true);
            return cur;
            return e;
            return e;
            return Err("on a constructor");
            return Err("then applied past its signature (a path's dimension)");
            return Err("whose signature is not a Π there");
            return Err("whose type is constant there once the later arguments are in");
            return Err("with a later binder implicit");
            return Err("with a later binder whose own type depends on it");
            return Ex::Dim(Dim::One);
            return Ex::Dim(Dim::Zero);
            return Ex::lam(missing.into_iter().map(LamB::Plain).collect(), lit);
            return Ex::lam(vec![LamB::Plain(r)], body);
            return Ex::Partial(c, Box::new(body));
            return Ex::pi(
            return match binders {
            return None;
            return None;
            return Ok(None);
            return Ok(None);
            return Ok(None);
            return Ok(None); // a dump without Prelude's single forms: leave the double one
            return Ok(Some(t));
            return plain(Ex::lam(vec![LamB::Plain(i)], body));
            return plain(Ex::lam(vec![LamB::Plain(name)], b));
            return plain(self.with_expected(stated, cx, |em, cx| em.term(arg, cx, m)));
            return self.apply_con(f, args, cx, m);
            return self.apply_plain(Ex::name(h), None, &us, cx, m);
            return self.apply_plain(Ex::name(name), None, args, cx, m);
            return self.apply_plain(x, None, &args[4..], cx, m);
            return self.apply_sig(Ex::name(name), &s, 0, args, cx, m);
            return self.at_interval_ann(head, ann.as_ref(), &it, cx);
            return self.eta_arg_f(expected, &expanded, cx, m, framed);
            return self.eta_lines(out, Some(Rc::new(ty)), cx);
            return self.hole("a Level quantifier inside a type (levels are prenex in antt)");
            return self.hole(format!("constructor {} of an undumped type", c.text));
            return self.hole(format!("no type for {}", c.text));
            return self.hole(why);
            return self.marked(mark);
            return self.prim_ex("tt", cx);
            return Vec::new();
            s.strip_prefix('(')
            self.restore(&snap);
            show(&em.term(&t, &mut cx, "T")),
            show(&em.term(&t, &mut cx, "T")),
            show(&em.term(&t, &mut cx, "T")).starts_with("‹Cubical.Foundations.Prelude._∙∙_∙∙_›")
            Some(a) => match self.interval(&a.value, cx) {
            Some(args[1].value.clone())
            Some(args[1].value.clone())
            Some(fi) if self.is_sigma(&fi.record) => fi.index.to_string(),
            Some(fi) if self.qualified_labels => {
            Some(inst_binder(&b.ty, 0, &pre))
            Some(names) => names,
            Some(Rc::new(db::apply(&args[1].value, &[vis(arg.clone())])))
            Sort::Inf(_) => self.hole("Setω (antt has no Typeω)"),
            Sort::Lit(n) => Ex::Type(Lvl::Lit(*n)),
            Sort::Prop(_) | Sort::PropLit(_) => self.hole("Prop (antt has no Prop)"),
            Sort::Set(t) => match self.level(t, cx) {
            Sort::Unknown => Ex::Under,
            SUB | CORE_SUB => {
            super::cubical::EMPTY => Ex::Sys(vec![]),
            super::cubical::POR => {
            super::SIGMA | SIGMA_SYNTAX => {
            t = next;
            Term::Con(c, args) => self.apply_con(c, args, cx, m),
            Term::Def(_, dargs) => Some(dargs[..npars].to_vec()),
            Term::Def(d, dargs) if unfolded < 4 => match em.unfold_once(d, dargs) {
            Term::Def(f, a) if (f.is(PARTIAL) || f.is(PARTIALP)) && a.len() == 3 => {
            Term::Def(f, args) => self.apply_def(f, args, cx, m),
            Term::Def(f, args) if (f.is(PATH_EQ) || f.is(CORE_PATH)) && args.len() >= 2 => {
            Term::Def(f, args) if (f.is(PATHP) || f.is(CORE_PATHP)) && args.len() >= 2 => {
            Term::Def(f, args) if (f.is(PATHP) || f.is(CORE_PATHP)) && args.len() >= 2 => {
            Term::Def(f, args) if f.is(LMAX) && args.len() == 2 => Some(Lvl::Max(
            Term::Def(f, args) if f.is(LSUC) && args.len() == 1 => {
            Term::Def(f, args) if f.is(LZERO) && args.is_empty() => Some(Lvl::Lit(0)),
            Term::Def(f, args) if self.is_level_function(f) => {
            Term::Def(g, gargs) => g.is("Cubical.Foundations.Prelude.refl") && gargs.len() <= 3,
            Term::Lam(_, _, body) => !body.mentions(0),
            Term::Lam(_, _, body) if !body.mentions(0) => {
            Term::Lam(_, x, body) => {
            Term::Lam(_, x, body) => {
            Term::Lit(l) => self.literal(l, cx, m),
            Term::Meta(..) | Term::Unknown => Ex::Under,
            Term::Meta(s, args) if let Some((nlev, name)) = super::fold::marked(s) => {
            Term::PatLam(clauses, args) => {
            Term::Pi(a, _, body) if is_def(&a.value, INTERVAL) && !body.mentions(0) => {
            Term::Pi(a, x, b) => self.pi(a, x, b, cx, m),
            Term::Pi(a, x, body) if is_def(&a.value, INTERVAL) => {
            Term::Pi(d, _, _) => match &*d.value {
            Term::Pi(dom, x, cod)
            Term::Sort(s) => self.sort(s, cx),
            Term::Var(x, args) => {
            Term::Var(x, args) if args.is_empty() => match cx.lookup(*x)? {
            TRANSP => {
            ty = if self
            ty = Term::Pi(vis(b.ty.clone()), b.name.clone(), Rc::new(ty));
            UNGLUE => {
            UNIT => Ex::app(
            v.push(EArg::Imp("A".into(), self.term(a, cx, m)));
            v.push(EArg::Lvls(vec![l]));
            value: Rc::new(Term::Var(k - 1 - j, Vec::new())),
            vec![]
            vec![name]
            vec![PiB {
            xs.extend(missing.iter().map(|x| Ex::name(x.clone())));
            {
            {
            {
            {
            {
            {
            {
            | "Agda.Primitive.Cubical.IUniv"
            | "Agda.Primitive.LevelUniv" => self.hole(format!("{t} (no such universe in antt)")),
            | "Agda.Primitive.Setω"
            || live.iter().any(|c| {
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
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
            } else {
            })
            })
            })
            })
            });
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
            }],
        &self,
        &self,
        &self,
        &self,
        &self,
        &self,
        &self,
        &self,
        &self,
        &self,
        &self,
        &self,
        &self,
        &self,
        (
        (e, had_preset && consumed)
        )
        )
        )
        )
        )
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
        *self.cell.borrow_mut() = self.saved.take();
        *self.expected.borrow_mut() = saved;
        *self.expected.borrow_mut() = t.map(|t| (t, cx.locals.len()));
        .collect();
        .count();
        .enumerate()
        .iter()
        .iter()
        .map(|(j, (info, _))| Arg {
        .take_while(|b| b.slot == Slot::Implicit)
        .unwrap();
        .unwrap();
        .unwrap();
        // 'merid (push a b (~ k)) j') has its type in turn, and a constructor LINE takes its
        // 'Path' short of its type argument keeps its own head (its type argument is explicit)
        // 'λ x̄. elim [ … ]', which is checked against the function type
        // ('mentions' counts a reflected 'unknown' as mentioning nothing; Agda dumps 'unknown' only
        // ('named': name_record_patterns has run on this clause, which the single-clause path
        // (a name that only reads like a built-in's is none: QName::genuine)
        // (apply_con reads it for its fields' types)
        // (no term-level Π over Level); only inside function declarations, so that data and
        // (possibly behind a definition that unfolds to it, four δ-steps at most: an alias and a
        // (Prelude's definitions): a double composite or its filler at a syntactically constant
        // (x_k : 𝕀) → T[x_k] and, on the way, each later argument's expected type
        // (x_k : 𝕀) → … → result under the arguments before k; its codomain is then
        // a constructor term or a record literal takes the binder's type as its stated type
        // a copattern λ ('λ where .fst → a ; .snd x y → e'): the record (or pair) it builds,
        // a data constructor: its own fields, hidden ones by name from its signature
        // a declared record's pattern that record_pattern_vars accepts binds one name, and its
        // a partial element expected (Partial φ A, or (o : IsOne φ) → A): a λ over the proof
        // a pattern λ whose type is known here: folded behind a private definition while a
        // a record projection applied: e .f
        // a λ against a Π: the binder takes the domain's type, so that a pattern λ folded
        // an application's arguments are not at the stated type
        // are built by decl.rs from the Sig, not through this path
        // arguments ('rec₊ hB g (f x)' ↦ 'fᴰ x'); any other self-call stays as written (and
        // arguments are not at the stated type (only when there are any: with none, the head
        // at its LAST dimension the points are points of D, as before: sq a b i (~ i), ln a b (~ i)
        // beneath it can abstract over the binder, and the body meets the codomain — not for
        // bind the innermost telescope entries in order, so that the body's indices stand (the
        // binder k is Var(j) in later[j]'s type: a later DOMAIN varying with the dimension
        // c0's telescope is pushed; 'render' reads the binder back off the first variable's
        // call through a recursive field of the case's constructor, every other argument the
        // carry an endpoint of the line)
        // clause's own variable, is that field's induction hypothesis applied to the field's own
        // clause's right-hand side under λs
        // clauses may take different numbers of arguments ('λ { (inl x) → … ; (push a i) j →
        // constructor terms do not store: each field is then rendered at its declared type
        // Cubical.Core.Primitives.Path (explicit type) and Agda.Builtin.Cubical.Path._≡_ (hidden
        // cx: a : A, p : a ≡ b-ish, q (de Bruijn 2, 1, 0); _∙∙_∙∙_ {…} (λ _ → a) p q ↦ _∙_ {…} p q,
        // dimension binders (Dim locals, eta_lines), IsOne proofs (systems, above) or levels
        // does. The several-clause path names no record pattern, so there a declared record's
        // dsq a (~ i): the points' type 'ln a a k ≡ ln a a k' varies with k — rev_p over that family
        // each field given by exactly one clause whose arguments are plain variables — that
        // every argument as a term under the fresh binders
        // filler's annotation from it (below)
        // first line is printed folded (fold_refl_composite), or, inside _∙_ / compPath-filler
        // for irrelevant arguments and dropped projection-like parameters, neither of which can
        // fully applied: no fresh binder
        // function declaration is being rendered (fold.rs), else inline
        // g : (a : A) (i : I) (y : A) → ln a a i ≡ ln a a i, applied as 'g a (~ i)' with y
        // hidden A is left 'unknown' here, hence the '_' in the family)
        // inc a ≡ inc b, read off sq's declared type (parameters unknown: '_'), not D
        // inS {ℓ} {A = D a} {φ} (ln a b (~ i)): the filler's annotation names D's parameter,
        // inside a case of a function rewritten to one 'elim' (decl.rs trunc_elim): a recursive
        // instantiated at the later arguments (shifted under x_k), giving the family
        // into the enclosing context
        // IS the term at hand)
        // is then antt's to refuse: inside an 'elim' expression it is not structural)
        // it for everything rendered below (restored on return)
        // mentions its dimension keeps PathP
        // module-application copy or two), carries the type's parameters, which Agda's
        // name a clause's telescope in cx and render a pattern
        // name, as decl.rs 'pattern' does.
        // names and, per clause, name the clause's variable at position j with the outer name
        // nested implicit Πs are not allowed in antt: explicit here; declaration signatures
        // one constructor deeper: wrap's field is rendered at its declared type D A under the
        // or an opaque term becomes a system on φ's faces
        // outer binders x̄ (fresh), then per clause: its tel pushed, its other variables renamed
        // p ∙ q IS refl ∙∙ p ∙∙ q, and compPath-filler p q IS doubleCompPath-filler refl p q
        // parameters the stated type gave wrap, so the line inside is annotated too
        // PathP (λ _ → D) a b — Agda's stored form of an elaborated ≡ — likewise; a family that
        // pattern is given no spelling: a limit of that path, not of antt's 'elim' cases)
        // Prelude's refl short of its dimension counts as constant too …
        // rather than keep them in scope, since the clause bodies' indices continue straight
        // record signatures are untouched by it
        // refl {ℓ} {A} {x} applied to a dimension is x (Agda reduces it; a translated 'refl … r'
        // rev_p acts at the whole application's type (de Bruijn 2 = a, 0 = i in the context; g's
        // several clauses: exactly one split position, variables elsewhere
        // sq a b (~ i): a line of LINES — the filler's type is the later dimension's path type,
        // telescope's end, drop by that many
        // the arguments as later binders' types see them: a folded λ by its name (fold.rs)
        // the enclosing construct's stated type, when it is this data or record type applied
        // the outer names must not be reused by any clause variable: reserve them (cx.reserved)
        // the stated type is this constructor term's, not its arguments': read it, then clear
        // themselves, unfolded
        // to the outer binders by textual substitution is not possible — instead bind the outer
        // trailing variable patterns move into λs on its right-hand side — exactly when they
        // type): one type, one spelling — never the support module's 'Path' head
        // under them, so that a constructor or a constructor line inside it ('inl (merid x i)',
        // under x_k from here on
        // under-applied: the remaining type, for η-expansion of leading interval binders
        // variables are renamed '(r).f', '(r).f.g' as clause_cx_ps does for a clause, once
        // Where the split argument is the λ's last, 'λ x̄ x. elim x [ … ]' is written in antt's λ form,
        // which the constructor term itself does not store (without a stated type it is '_')
        // with the hidden points shifted along (x dropped, y z w become x y z)
        // would be right too, but under rev/meet/join the constant must be visible)
        // would take the later argument at the wrong instance inside the line
        // η-contracted away: the missing binder is bound afresh, taken inside the line, and
        // λs take the dropped entries' places) and the kept patterns' indices, counted from the
        // … and a genuine line does not fold
        // … }', the path case binding the dimension its type opens): a longer clause's extra
        // ℓ A x y z w p …: p must be there and be a constant line
        _ => None,
        _ => None,
        a: &Rc<Term>,
        arg: &Term,
        arg: &Term,
        args.push(EArg::Lvls(std::mem::take(levels)));
        args: &[Arg<Rc<Term>>],
        args: &[Arg<Rc<Term>>],
        args: &[Arg<Rc<Term>>],
        assert!(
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
        assert_eq!(by_eq, "◌≡◌ {A = ‹T.D› _} a b");
        assert_eq!(by_path, by_eq);
        assert_eq!(by_pathp, by_eq);
        assert_eq!(cx.locals.len(), before, "a binder was not popped");
        assert_eq!(dependent, "PathP (λ i'. ‹T.D.ln› a b i') _ _");
        before: &[Arg<Rc<Term>>],
        build: impl Fn(Dim) -> Ex,
        by_spelling
        clauses: &[crate::syntax::Clause],
        clauses: &[crate::syntax::Clause],
        clauses: &[crate::syntax::Clause],
        const COMP: &str = "Cubical.Foundations.Prelude._∙_";
        const COMP_FILLER: &str = "Cubical.Foundations.Prelude.compPath-filler";
        const DCOMP: &str = "Cubical.Foundations.Prelude._∙∙_∙∙_";
        const DCOMP_FILLER: &str = "Cubical.Foundations.Prelude.doubleCompPath-filler";
        cx.pop(1);
        cx.pop(1);
        cx.pop(miss);
        cx.pop(names.len());
        cx.push("a".into(), LocalKind::Term(None));
        cx.push("b".into(), LocalKind::Term(None));
        cx.push("i".into(), LocalKind::Dim);
        cx: &mut Cx,
        cx: &mut Cx,
        cx: &mut Cx,
        cx: &mut Cx,
        cx: &mut Cx,
        cx: &mut Cx,
        cx: &mut Cx,
        cx: &mut Cx,
        cx: &mut Cx,
        cx: &mut Cx,
        cx: &mut Cx,
        cx: &mut Cx,
        cx: &mut Cx,
        Ex::app(Ex::name(name), out)
        Ex::app(head, vec![EArg::Ex(a)])
        Ex::lam(names.into_iter().map(LamB::Plain).collect(), body)
        Ex::pi(
        expected: &Rc<Term>,
        ExpectGuard { cell, saved }
        f: &QName,
        f: impl FnOnce(&Self, &mut Cx) -> R,
        fn norm(s: &str) -> &str {
        for (f, fi) in &self.fields {
        for (k, a) in fields.iter().enumerate() {
        for a in &all_later {
        for a in args {
        for b in sig.binders[k..].iter().rev() {
        for c in &live {
        for cl in &live {
        for j in 0..miss {
        for n in ["a", "b", "c", "p", "q"] {
        for o in &outer {
        framed: bool,
        from: usize,
        from: usize,
        gargs: &[Arg<Rc<Term>>],
        head: Ex,
        head: Ex,
        head: Ex,
        head: Ex,
        head_ty: &Option<Rc<Term>>,
        i: Option<&Arg<Rc<Term>>>,
        if !constant {
        if !f.genuine() {
        if !matches!(&**a, Term::Unknown) {
        if !partial && let Some(expanded) = eta_hidden(self, expected, arg) {
        if !self.emitted.contains(f) {
        if !self.qualified_labels {
        if applied {
        if bad {
        if c.is(I0) {
        if c.is(I1) {
        if c.is(TT) {
        if f.is("Cubical.Foundations.Prelude.refl") && args.len() >= 4 {
        if framed
        if framed
        if framed && matches!(arg, Term::Con(..)) {
        if from != 0 {
        if home {
        if is_def(&a.value, INTERVAL) {
        if is_def(&a.value, LEVEL) {
        if k < sig.binders.len()
        if later.iter().any(|b| b.slot != Slot::Explicit) {
        if later.iter().enumerate().any(|(j, b)| b.ty.mentions(j)) {
        if later_args.len() > later.len() {
        if let Some((h, us)) = hyp {
        if let Some(cur) = e {
        if let Some(e) = self.builtin(f, args, cx, m) {
        if let Some(fi) = self.fields.get(f).cloned() {
        if let Some(it) = self.interval(arg, cx) {
        if let Some(l) = level.and_then(|l| self.level(&l, cx)) {
        if let Some(mark) = a.info.mark() {
        if let Some(phi) = phi
        if let Some(rec) = self.records.get(&owner) {
        if let Term::Def(f, fargs) = &*a.value
        if let Term::Var(x, vargs) = arg
        if live
        if live.is_empty() {
        if live.len() == 1 && c0.pats.iter().all(|p| irrefutable(self, &p.value)) {
        if matches!(self.entry(f).map(|e| &e.defn), Some(Defn::DataCons { .. })) {
        if names.is_empty() {
        if self.current_data.borrow().as_ref() == Some(f) {
        if split.len() != 1
        it: &super::cubical::ITm,
        k: usize,
        later_args: &[Arg<Rc<Term>>],
        let (e, consumed) = self.pat_lam_inner(clauses, preset, cx, m);
        let (t, depth) = self.expected.borrow().clone()?;
        let (target, arity) = if f.is(DCOMP) {
        let _restore = (!args.is_empty()).then(|| ExpectGuard::clear(&self.expected));
        let _restore = ExpectGuard::clear(&self.expected);
        let _restore = ExpectGuard::clear(&self.expected);
        let a = self.term(arg, cx, m);
        let applied = preset.is_some();
        let arg = |i: usize| args.get(i).map(|a| a.value.clone());
        let arity = live.iter().map(|c| c.pats.len()).min().unwrap_or(0);
        let bad = crate::antt::show(&e)
        let before = cx.locals.len();
        let before: Vec<Rc<Term>> = before.iter().map(|a| sh(&a.value, miss)).collect();
        let body = Ex::apply(e, names.iter().map(|n| Ex::Dim(Dim::Var(n.clone()))));
        let body = self.term(b, cx, m);
        let by_eq = render(
        let by_path = render(
        let by_pathp = render(
        let c0 = live[0];
        let constant = match &*p.value {
        let delta = cx.locals.len().checked_sub(depth)?;
        let dependent = render(
        let dom = self.term(&a.value, cx, m);
        let e = Ex::app(self.support_ex("◌≡◌", cx), v);
        let e = self.term(&t, cx, m);
        let elim = if k + 1 == binders.len() {
        let em = Emitter::new(&lib, &names, false);
        let em = Emitter::new(&lib, &names, false);
        let family_ty = Rc::new(Term::Pi(dom, x, cod));
        let field_ty = |k: usize| -> Option<Rc<Term>> {
        let fields = if args.len() >= npars {
        let filled = self.at_interval_dep(line, fam, it, cx);
        let fresh: Vec<String> = later[later_args.len()..]
        let had_preset = preset.is_some();
        let home = self
        let hyp = {
        let ins = |stated: &str| {
        let irrefutable = |em: &Emitter<'_>, p: &Pattern| em.irrefutable_pat(p);
        let k = split[0];
        let label = || self.names.spellings.name(crate::names::sanitize(last));
        let last = f.text.rsplit('.').next().unwrap_or(&f.text);
        let later = &sig.binders[k + 1..];
        let lib = Library::parse(DUMP).unwrap();
        let lib = Library::parse(PRELUDE).unwrap();
        let line = Ex::lam(vec![LamB::Plain(xk)], line_body);
        let line_body = Ex::app(head, line_args);
        let linelike = |t: &Term| matches!(t, Term::Pi(d, _, _) if is_def(&d.value, INTERVAL));
        let live: Vec<&crate::syntax::Clause> =
        let live: Vec<&crate::syntax::Clause> = evened.iter().collect();
        let mentioned = b.mentions(0);
        let miss = later.len() - later_args.len();
        let mut all_later: Vec<Rc<Term>> = later_args.iter().map(|a| sh(&a.value, miss)).collect();
        let mut binders = outer;
        let mut by_spelling: BTreeMap<String, Vec<&QName>> = BTreeMap::new();
        let mut cases = Vec::new();
        let mut cod: Rc<Term> = body;
        let mut cur = ty;
        let mut cx = Cx::new(HashSet::new());
        let mut cx = Cx::new(HashSet::new());
        let mut e = head;
        let mut e: Option<Ex> = None; // set once an interval filler has been applied
        let mut evened: Vec<crate::syntax::Clause> = Vec::new();
        let mut i = 0;
        let mut iargs: Vec<Arg<Rc<Term>>> = args.to_vec();
        let mut k = from;
        let mut level_fail = false;
        let mut levels: Vec<Lvl> = Vec::new();
        let mut line_args = vec![EArg::Ex(Ex::Dim(Dim::Var(xk.clone())))];
        let mut names = Vec::new();
        let mut out = Vec::new();
        let mut out: Vec<Arg<Rc<Term>>> = Vec::with_capacity(args.len() - 2);
        let mut rest: Vec<EArg> = Vec::new();
        let mut t = ty.clone();
        let mut ty = ty;
        let mut ty: Term = (*sig.result).clone();
        let mut v = Vec::new();
        let name = cx.bind(x, LocalKind::Term(Some(a.value.clone())));
        let name = self.refer_in(c, m, cx);
        let name = self.refer_in(f, m, cx);
        let name_record_patterns = |em: &Self, cl: &crate::syntax::Clause, cx: &mut Cx| {
        let names = if mentioned || a.info.visibility != Visibility::Visible {
        let names = Names::new(vec![]);
        let names = Names::new(vec![]);
        let need = |n: usize| args.len() >= n;
        let nested = |stated: &str| {
        let nlev = sig
        let out = assemble(&head, nlev, &mut levels, level_fail, rest);
        let out = em.term(&t, &mut cx, "T");
        let out = f(self, cx);
        let outer: Vec<String> = match preset {
        let params: Option<Vec<Arg<Rc<Term>>>> = stated_def.as_ref().and_then(|t| match t {
        let partial = phi.is_some();
        let pathlike = |t: &Term| matches!(t, Term::Def(f, a) if (f.is(PATHP) || f.is(CORE_PATHP) || f.is(PATH_EQ) || f.is(CORE_PATH)) && a.len() == 4);
        let phi: Option<Rc<Term>> = match &**expected {
        let plain = |e: Ex| (e, None);
        let prev = self.expected.borrow().clone();
        let push_tel = |cx: &mut Cx, cl: &crate::syntax::Clause| {
        let render = |em: &Self, p: &Pattern, cx: &Cx, named: bool| -> Option<String> {
        let saved = cell.borrow_mut().take();
        let saved = self.expect(t, cx);
        let sh = |t: &Rc<Term>, by: usize| Rc::new(db::shift(t, by as isize, 0));
        let sigma: Vec<Rc<Term>> = before.iter().rev().cloned().collect();
        let snap = self.snapshot();
        let Some((owner, npars)) = self.ctors.get(c).cloned() else {
        let Some(fam) = self.line_family(&Some(family_ty), cx, m) else {
        let Some(g) = self.lib.order.iter().find(|x| x.is(target)).cloned() else {
        let Some(p) = args.get(6) else {
        let Some(sig) = self.sig(c) else {
        let Some(sig) = self.sig(f) else {
        let split: Vec<usize> = (0..arity)
        let stated_def: Option<Term> = stated_ty.as_ref().and_then(|t| {
        let stated_ty = self.expected_at(cx);
        let t = &*f.text;
        let t = crate::syntax::term(
        let t = crate::syntax::term(
        let t = crate::syntax::term(
        let t = crate::syntax::term(&crate::sexp::parse(con).unwrap()).unwrap();
        let Term::Pi(dom, x, body) = db::subst(&ty, 0, &sigma) else {
        let ty = ty.as_ref()?;
        let ty = ty.as_ref()?;
        let visible: Vec<&Arg<Rc<Term>>> = gargs
        let xk = cx.bind(if x == "_" { "k" } else { &x }, LocalKind::Dim);
        level: Option<Rc<Term>>,
        levels.clear();
        loop {
        m: &str,
        m: &str,
        m: &str,
        m: &str,
        m: &str,
        m: &str,
        m: &str,
        m: &str,
        m: &str,
        m: &str,
        m: &str,
        m: &str,
        match &**ty {
        match &**ty {
        match &ty {
        match (&ty, value) {
        match fam {
        match i {
        match l {
        match p {
        match s {
        match self.fields.get(f) {
        match self.fold_refl_composite(f, args) {
        match t {
        match t {
        more: &[Arg<Rc<Term>>],
        Ok(if fresh.is_empty() {
        Ok(Some(Term::Def(g, out)))
        out
        out
        out.extend_from_slice(&args[..2]); // ℓ, A
        out.extend_from_slice(&args[3..6]); // y, z, w become _∙_'s x, y, z
        out.extend_from_slice(&args[7..]); // q, r and whatever the composite is applied to
        plain(self.term(arg, cx, m))
        preset: Option<Vec<String>>,
        preset: Option<Vec<String>>,
        prev
        rest: &[Arg<Rc<Term>>],
        rest_ty: Option<Rc<Term>>,
        return None;
        return None;
        return None;
        return ty.clone();
        self.apply_plain(e, rest_ty, rest, cx, m)
        self.apply_sig(Ex::name(name), &sig, 0, args, cx, m)
        self.eta_arg_f(expected, arg, cx, m, true).0
        self.eta_lines(e, ty, cx)
        self.pat_lam_inner(clauses, None, cx, m)
        selfrec: &super::SelfRecord,
        shape: Option<&Term>,
        show(&out)
        sig: &super::sig::Sig,
        sig: &super::sig::Sig,
        Some(e)
        Some(match t {
        Some(Rc::new(crate::syntax::db::shift(&t, delta as isize, 0)))
        Some(Term::Def(f, args)) if (f.is(CORE_PATH)) && args.len() >= 2 => {
        Some(Term::Def(f, args)) if (f.is(PATH_EQ)) && args.len() >= 2 => {
        Some(Term::Def(f, args)) if (f.is(PATHP) || f.is(CORE_PATHP)) && args.len() >= 2 => {
        Some(Term::Pi(..)) => pi_body(ty, arg),
        Some(Term::Pi(_, _, b)) => Some(Rc::new(db::inst(b, arg))),
        t = pi_body(&t, &Rc::new(Term::Unknown));
        t: Option<Rc<Term>>,
        Term::Lam(info.visibility, x, Rc::new(body))
        ty: Option<Rc<Term>>,
        ty: Option<Rc<Term>>,
        use crate::syntax::Pattern;
        use crate::syntax::Pattern;
        value: &Term,
        visible.len() == selfrec.args.len()
        while i < args.len() {
        while let Some(t) = cur.clone()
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
        } else if f.is(DCOMP_FILLER) {
        } else {
        } else {
        } else {
        } else {
        } else {
        })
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
        };
        };
        };
        };
        };
     {
    "Agda.Builtin.Sigma._,_",
    "Agda.Builtin.Sigma.Σ.fst",
    "Agda.Builtin.Sigma.Σ.snd",
    "Agda.Primitive.Cubical.IUniv",
    "Agda.Primitive.LevelUniv",
    "Agda.Primitive.Set",
    "Agda.Primitive.Setω",
    "Agda.Primitive.SSet",
    #[test]
    #[test]
    #[test]
    #[test]
    #[test]
    #[test]
    ) -> (Ex, bool) {
    ) -> (Ex, bool) {
    ) -> (Ex, bool) {
    ) -> (Ex, Option<Rc<Term>>) {
    ) -> bool {
    ) -> Ex {
    ) -> Ex {
    ) -> Ex {
    ) -> Ex {
    ) -> Ex {
    ) -> Ex {
    ) -> R {
    ) -> Result<Ex, &'static str> {
    ) -> Result<Option<Term>, String> {
    // 'ln : (a b : A) → inc a ≡ inc b', the square 'sq : (a b : A) → ln a b ≡ ln a b' (its later
    // a a i'. Constructor terms carry their parameters as 'unknown', as Agda's do.
    // constructor 'wrap : D A → D A', and a postulate 'g : (a : A) (i : I) (y : A) → ln a a i ≡ ln
    // data D {ℓ} (A : Type ℓ) : Type ℓ with a point constructor 'inc : A → D', the line
    // dimension's endpoints, inc a and inc b, do not mention the earlier one) and the dependent
    // Prelude's _∙_ and _∙∙_∙∙_ as bare signatures (enough for printing applications).
    // square 'dsq : (a : A) → PathP (λ i → ln a a i ≡ ln a a i) _ _' (they do), a recursive point
    /// '_∙∙_∙∙_ {ℓ} {A} {x} {y} {z} {w} refl q r …' ↦ '_∙_ {ℓ} {A} {y} {z} {w} q r …', and
    /// 'A/B.agda' beside a module B of 'A.agda'; a '-' inside an Agda name). None without the flag.
    /// 'head' is a definition applied up to (not including) its explicit 𝕀 binder k, at a
    /// 'line_family'.)
    /// 'rest' are the endpoints written (two, one or none), at 'rest_ty' when the head's Agda
    /// 'λ j. T' (a type line) as a binder name and body.
    /// '◌≡◌ {ℓ} {A = a} x y' — the one spelling of the homogeneous path type (see 'builtin');
    /// ('λ i. x i') — Agda identifies the two, antt keeps extension types and Π apart; a lemma
    /// ('λ x̄. elim [ c ȳ ↦ e | … ]', antt's λ form, where that position is the last);
    /// (an argument Agda erased from the stored type) or a translator hole '?' is no annotation
    /// (fold.rs) pat_lam with no preset names.
    /// (the expression, and whether the preset names — if any — were consumed, i.e. the
    /// A constructor's or a record literal's field. With its type 'ty' (the stated type gave the
    /// A filler's '{A = T}' from the line's point type: a partial or subtype codomain is read
    /// A head whose remaining type starts with Π binders over 𝕀 stands, in Agda, equally for
    /// A Level-typed term as a level expression.
    /// a path; antt keeps the two apart but checks a λ against either, so η-expand those
    /// A pattern that binds without splitting: a variable, a dot, Agda's unit pattern, a Σ
    /// accepts (one binder; its fields are read by projections).
    /// An argument against an expected type: a variable of line type (𝕀 → A) passed where a
    /// An inline pattern-matching λ (Agda's λ { p̄ → e }) over data: with one clause of
    /// anything else is a hole. The clause telescopes bind only the patterns' variables; indices
    /// Apply a head whose Agda type may be known (variables): hidden arguments become
    /// Apply according to a signature, starting at binder 'from' (data constructors skip
    /// are bound afresh around the filler. Err names what is not handled: the residue reads it.
    /// As eta_arg; and, when the argument was folded behind a private definition (fold.rs), the
    /// at a constant line is a stuck composite (no regularity) — so wherever Agda's elaborated
    /// binder, its variables read by projection); with several clauses splitting exactly
    /// binders: 'f' becomes 'λ i j. f i j'. (No-op when the type is unknown or not a line.)
    /// Bruijn frame (it is not on apply_sig's partial path, where only its head shape may be
    /// cannot mention the filler's fresh dimension) taken inside the line — 'rev_p (λ k. ua e
    /// constructor over such, or a declared record's constructor pattern that record_pattern_vars
    /// constructor term or record literal takes the type as its stated type.
    /// dependent ones when the head's type says its codomain varies with the dimension).
    /// depends ('ua-gluePt e (~ j) y', ua-gluePt : … (i : I) → A → ua e i). The dependent
    /// dimension i) in a context binding a, b and i.
    /// doubleCompPath-filler refl p q, and Agda uses those equations silently: with refl as its
    /// explicit, interval expressions go through the fillers.
    /// family as an antt expression of type 𝕀 → Type. None = constant or unknown.
    /// field's declared type, uninstantiated).
    /// filler acts at the type of the WHOLE application, with the later arguments (which
    /// first line the double composite's i = 0 tube, refl (~ k), reduces to x. antt cannot follow
    /// folded application as an Agda term, to instantiate the types of later arguments with —
    /// formal composite of Π types antt does not apply through (an hcom at a Π type computes
    /// given short of hidden binders the type leads with gets its λs back (eta_hidden); and a
    /// hfill/fill at their dimension argument: given → the filler at it; absent → λ i. filler.
    /// home definition's clause no longer unfolds).
    /// If a head of this type, applied to a dimension, has a codomain that depends on it: the
    /// If a head of this type, applied to a dimension, has a codomain that does NOT depend on
    /// Install 't' (rendered later, under whatever binders intervene) as the expected type;
    /// irrefutable patterns it is a λ with tuple binders (a declared record's pattern is one plain
    /// Is 'g gargs' — g the copattern definition currently emitted as a record literal over
    /// it: that codomain as an antt type. None = dependent or unknown. (The complement of
    /// k) (λ k. ua-gluePt e k y) j' — not over a line of function types then applied to y, a
    /// layer of parentheses (a tuple pattern prints '(a , b)', the argument may print either
    /// leaves no trace in the declaration's holes or references.
    /// level parameters, and a level has no term rendering).
    /// likewise doubleCompPath-filler ↦ compPath-filler. Inside _∙_ and compPath-filler
    /// makes their generated bodies Agda's normal forms at refl — the constant line then meets
    /// non-atomic interval expression 'it' on which a later binder's type or the result
    /// One explicit application, routing interval expressions through the fillers (the
    /// one position by constructors with variable arguments it is 'λ x̄. elim xₖ [ c ȳ ↦ e | … ]'
    /// One warning line for each label that --qualified-labels gives to two or more fields (a file
    /// parameters) it is rendered at that type, so that a literal inside it has its type in
    /// past them continue into the enclosing context.
    /// path type is expected, or a path variable where a line is expected, is η-expanded
    /// pointwise to exactly this). Binders Agda η-contracted away ('λ j → ua-gluePt e (~ j)')
    /// Prelude's p ∙ q is DEFINED as refl ∙∙ p ∙∙ q and compPath-filler p q as
    /// read).
    /// record's module and name come first, parts joined by '-' ('Data-Pair-Pair-fst'): a label
    /// refl short of a dimension) it is printed FOLDED, by those equations read right to left:
    /// Render the constructor term CON (an s-expression; de Bruijn 2 = a, 1 = b, 0 = the
    /// Render under 't' as the expected type (restored afterward, whatever 'f' does).
    /// result is NOT a λ over the patterns still expecting those arguments)
    /// returns the previous one for the caller to restore.
    /// so that they mention the definition, not the λ. 'framed': 'expected' is in cx's de
    /// step instead (η-expanded over its dimension when Agda's clause left it short), which
    /// term has the double form at a syntactically constant first line ('λ _ → x', or Prelude's
    /// term)) in either case, Ok(None) for anything else, Err(why) for a translator hole (the
    /// text (both sides render in the clause's context, so a variable prints alike), up to one
    /// that a projection of it is a field being defined rather than a recursive reference? The
    /// The antt spelling of a record field (Σ's are positional). With --qualified-labels the
    /// The builtin heads. None = not a builtin (fall through to the generic rule).
    /// The expected type, shifted into the current context.
    /// the fillers' own "a constant line at a filler is its point" rule. Ok(Some(the rewritten
    /// their parameters).
    /// themselves the fold would be a self-reference; there the double form is δ-UNFOLDED one
    /// then says which record it belongs to, except those that 'labels_written_alike' reports.
    /// through to its underlying type (under its cofibration antt checks the element at that
    /// too. Without 'ty' only a value that is no λ is expanded, by the binders' 'shape' (the
    /// Translate a term in context.
    /// turn, and a lemma given η-contracted is expanded (eta_hidden), under the λs of a λ value
    /// type past ℓ and A is known.
    /// type; the pretype itself is not a 'Type ℓ'); a type that would print a placeholder '_'
    /// visible arguments are compared with the left-hand side's printed patterns as printed
    /// way); level arguments are not compared (the left-hand side binds them as the prenex
    /// where-bound fields (Emitter::self_record) — applied to exactly its own left-hand side, so
    /// — antt cannot type a bare '_' there, and a hole would only block — and rendering it then
    /// — the generated _∙∙_∙∙_ renders that tube for a VARIABLE p, as rev (λ k'. p k') k, which
    args.extend(rest);
    BUILTINS.contains(&&*q.text) && q.genuine()
    cell: &'e std::cell::RefCell<Option<(Rc<Term>, usize)>>,
    COMP,
    const DUMP: &str = r#"
    const NEG_I: &str = r#"(arg vrw (def ["Agda.Primitive.Cubical.primINeg" 20 17266683046914518736] (arg vrw (var 0))))"#;
    const PARS: &str = "(arg hrw (unknown)) (arg hrw (unknown))";
    const PRELUDE: &str = r#"
    CORE_PATH,
    CORE_PATHP,
    CORE_SUB,
    e
    Ex::app(head.clone(), args)
    Ex::Under
    FILL,
    FILL2,
    fn a_constructor_line_under_ins_takes_its_data_types_parameters_from_ins_type_argument() {
    fn a_constructor_reversed_short_of_its_last_dimension_is_filled_at_the_later_path_type() {
    fn a_definition_at_a_reversed_dimension_its_result_depends_on_takes_the_later_arguments_inside_the_line()
    fn a_double_composite_at_a_constant_first_line_is_printed_as_the_single_one() {
    fn annotation_of(&self, ty: &Rc<Term>, cx: &mut Cx, m: &str) -> Option<Ex> {
    fn apply_con(&self, c: &QName, args: &[Arg<Rc<Term>>], cx: &mut Cx, m: &str) -> Ex {
    fn apply_def(&self, f: &QName, args: &[Arg<Rc<Term>>], cx: &mut Cx, m: &str) -> Ex {
    fn apply_one(
    fn builtin(&self, f: &QName, args: &[Arg<Rc<Term>>], cx: &mut Cx, m: &str) -> Option<Ex> {
    fn clear(cell: &'e std::cell::RefCell<Option<(Rc<Term>, usize)>>) -> ExpectGuard<'e> {
    fn dep_filler_of_def(
    fn drop(&mut self) {
    fn eta_arg(&self, expected: &Rc<Term>, arg: &Term, cx: &mut Cx, m: &str) -> Ex {
    fn eta_arg_f(
    fn expect(&self, t: Option<Rc<Term>>, cx: &Cx) -> Option<(Rc<Term>, usize)> {
    fn expected_at(&self, cx: &Cx) -> Option<Rc<Term>> {
    fn field_value(
    fn fill_at(
    fn fold_refl_composite(
    fn homogeneous_path(
    fn is_self_application(
    fn line_const(&self, ty: &Option<Rc<Term>>) -> Option<Rc<Term>> {
    fn line_family(&self, ty: &Option<Rc<Term>>, cx: &mut Cx, m: &str) -> Option<Ex> {
    fn literal(&self, l: &Literal, cx: &Cx, m: &str) -> Ex {
    fn pat_lam(
    fn pat_lam_inner(
    fn pi(&self, a: &Arg<Rc<Term>>, x: &str, b: &Rc<Term>, cx: &mut Cx, m: &str) -> Ex {
    fn render(con: &str) -> String {
    fn sort(&self, s: &Sort, cx: &Cx) -> Ex {
    fn the_library_path_type_and_the_builtin_one_are_spelled_alike() {
    fn type_line(&self, fam: &Term, cx: &mut Cx, m: &str) -> (String, Ex) {
    fn when_the_later_endpoints_mention_the_reversed_dimension_the_line_is_dependent() {
    for _ in 0..n {
    HCOMP,
    head: &Ex,
    HFILL,
    HFILL2,
    I0,
    I1,
    if binders.is_empty() {
    if em.fields.contains_key(f) && !em.ctors.contains_key(f) {
    if from != 0 || args.is_empty() {
    if nlev > 0 && !level_fail && levels.len() == nlev {
    IMAX,
    IMIN,
    INEG,
    INS,
    INTERVAL,
    ISONE,
    ISONE1,
    ISONE2,
    ITISONE,
    let (Term::Def(f, given) | Term::Con(f, given)) = t else {
    let body = db::apply(&db::shift(t, k as isize, 0), &vars);
    let k = binders.len();
    let kept_hidden = sig.binders[given.len().min(sig.binders.len())..]
    let mut args = Vec::new();
    let mut binders: Vec<(crate::syntax::ArgInfo, String)> = Vec::new();
    let mut t = ty;
    let mut ty: Term = expected.clone();
    let mut unfolded = 0;
    let sig = em.sig(f)?;
    let sigma: Vec<Rc<Term>> = args.iter().rev().map(|a| a.value.clone()).collect();
    let vars: Vec<Arg<Rc<Term>>> = binders
    LEVEL,
    level_fail: bool,
    levels: &mut Vec<Lvl>,
    LMAX,
    LSUC,
    LZERO,
    match ty.as_deref() {
    match ty.as_deref() {
    nlev: usize,
    OUTS,
    PARTIAL,
    PARTIALP,
    PATH_EQ,
    PATHP,
    pub fn apply_plain(
    pub fn apply_sig(
    pub fn eta_lines(&self, e: Ex, ty: Option<Rc<Term>>, cx: &mut Cx) -> Ex {
    pub fn field_local(&self, f: &QName) -> String {
    pub fn labels_written_alike(&self) -> Vec<String> {
    pub fn level(&self, t: &Term, cx: &Cx) -> Option<Lvl> {
    pub fn term(&self, t: &Term, cx: &mut Cx, m: &str) -> Ex {
    pub(super) fn irrefutable_pat(&self, p: &crate::syntax::Pattern) -> bool {
    pub(super) fn pat_lam_open(
    pub(super) fn with_expected<R>(
    Rc::new(db::subst(ty, 0, &sigma))
    rest: Vec<EArg>,
    saved: Option<(Rc<Term>, usize)>,
    SIGMA_SYNTAX,
    Some(binders.into_iter().rev().fold(body, |body, (info, x)| {
    SUB,
    super::cubical::EMPTY,
    super::cubical::POR,
    super::SIGMA,
    t
    TRANSP,
    TT,
    UNIT,
    use crate::antt::show;
    use crate::emit::cx::{Cx, LocalKind};
    use crate::emit::Library;
    use crate::names::Names;
    use std::collections::HashSet;
    use super::Emitter;
    while binders.len() < kept_hidden {
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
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
    }))
    };
"#;
"#;
#[cfg(test)]
(entry ["Cubical.Foundations.Prelude._∙_" 41 15283807859016429579] (type (pi hrw "ℓ" (def ["Agda.Primitive.Level" 18 10880583612240331187]) (pi hrw "A" (sort (set (var 0))) (pi hrw "x" (var 0) (pi hrw "y" (var 1) (pi hrw "z" (var 2) (pi vrw "p" (def ["Agda.Builtin.Cubical.Path._≡_" 12 15786302266282204606] (arg hrw (var 4)) (arg hrw (var 3)) (arg vrw (var 2)) (arg vrw (var 1))) (pi vrw "q" (def ["Agda.Builtin.Cubical.Path._≡_" 12 15786302266282204606] (arg hrw (var 5)) (arg hrw (var 4)) (arg vrw (var 2)) (arg vrw (var 1))) (def ["Agda.Builtin.Cubical.Path._≡_" 12 15786302266282204606] (arg hrw (var 6)) (arg hrw (var 5)) (arg vrw (var 4)) (arg vrw (var 2))))))))))) (axiom) (fixity non unrelated))
(entry ["Cubical.Foundations.Prelude._∙∙_∙∙_" 40 15283807859016429579] (type (pi hrw "ℓ" (def ["Agda.Primitive.Level" 18 10880583612240331187]) (pi hrw "A" (sort (set (var 0))) (pi hrw "x" (var 0) (pi hrw "y" (var 1) (pi hrw "z" (var 2) (pi hrw "w" (var 3) (pi vrw "p" (def ["Agda.Builtin.Cubical.Path._≡_" 12 15786302266282204606] (arg hrw (var 5)) (arg hrw (var 4)) (arg vrw (var 3)) (arg vrw (var 2))) (pi vrw "q" (def ["Agda.Builtin.Cubical.Path._≡_" 12 15786302266282204606] (arg hrw (var 6)) (arg hrw (var 5)) (arg vrw (var 3)) (arg vrw (var 2))) (pi vrw "r" (def ["Agda.Builtin.Cubical.Path._≡_" 12 15786302266282204606] (arg hrw (var 7)) (arg hrw (var 6)) (arg vrw (var 3)) (arg vrw (var 2))) (def ["Agda.Builtin.Cubical.Path._≡_" 12 15786302266282204606] (arg hrw (var 8)) (arg hrw (var 7)) (arg vrw (var 6)) (arg vrw (var 3))))))))))))) (axiom) (fixity non unrelated))
(entry ["T.D" 1 9] (type (pi hrw "ℓ" (def ["Agda.Primitive.Level" 18 10880583612240331187]) (pi vrw "A" (sort (set (var 0))) (sort (set (var 1)))))) (data 2 ["T.D.inc" 2 9] ["T.D.ln" 3 9] ["T.D.sq" 4 9] ["T.D.dsq" 5 9] ["T.D.wrap" 8 9]) (fixity non unrelated))
(entry ["T.D.dsq" 5 9] (type (pi hrw "ℓ" (def ["Agda.Primitive.Level" 18 10880583612240331187]) (pi hrw "A" (sort (set (var 0))) (pi vrw "a" (var 0) (def ["Agda.Primitive.Cubical.PathP" 110 17266683046914518736] (arg hrw (var 2)) (arg vrw (lam v "i" (def ["Agda.Builtin.Cubical.Path._≡_" 12 15786302266282204606] (arg hrw (var 3)) (arg hrw (def ["T.D" 1 9] (arg hrw (var 3)) (arg vrw (var 2)))) (arg vrw (con ["T.D.ln" 3 9] (arg hrw (unknown)) (arg hrw (unknown)) (arg vrw (var 1)) (arg vrw (var 1)) (arg vrw (var 0)))) (arg vrw (con ["T.D.ln" 3 9] (arg hrw (unknown)) (arg hrw (unknown)) (arg vrw (var 1)) (arg vrw (var 1)) (arg vrw (var 0))))))) (arg vrw (unknown)) (arg vrw (unknown))))))) (data-cons ["T.D" 1 9] ω) (fixity non unrelated))
(entry ["T.D.inc" 2 9] (type (pi hrw "ℓ" (def ["Agda.Primitive.Level" 18 10880583612240331187]) (pi hrw "A" (sort (set (var 0))) (pi vrw "a" (var 0) (def ["T.D" 1 9] (arg hrw (var 2)) (arg vrw (var 1))))))) (data-cons ["T.D" 1 9] ω) (fixity non unrelated))
(entry ["T.D.ln" 3 9] (type (pi hrw "ℓ" (def ["Agda.Primitive.Level" 18 10880583612240331187]) (pi hrw "A" (sort (set (var 0))) (pi vrw "a" (var 0) (pi vrw "b" (var 1) (def ["Agda.Builtin.Cubical.Path._≡_" 12 15786302266282204606] (arg hrw (var 3)) (arg hrw (def ["T.D" 1 9] (arg hrw (var 3)) (arg vrw (var 2)))) (arg vrw (con ["T.D.inc" 2 9] (arg hrw (unknown)) (arg hrw (unknown)) (arg vrw (var 1)))) (arg vrw (con ["T.D.inc" 2 9] (arg hrw (unknown)) (arg hrw (unknown)) (arg vrw (var 0)))))))))) (data-cons ["T.D" 1 9] ω) (fixity non unrelated))
(entry ["T.D.sq" 4 9] (type (pi hrw "ℓ" (def ["Agda.Primitive.Level" 18 10880583612240331187]) (pi hrw "A" (sort (set (var 0))) (pi vrw "a" (var 0) (pi vrw "b" (var 1) (def ["Agda.Builtin.Cubical.Path._≡_" 12 15786302266282204606] (arg hrw (var 3)) (arg hrw (def ["Agda.Builtin.Cubical.Path._≡_" 12 15786302266282204606] (arg hrw (var 3)) (arg hrw (def ["T.D" 1 9] (arg hrw (var 3)) (arg vrw (var 2)))) (arg vrw (con ["T.D.inc" 2 9] (arg hrw (unknown)) (arg hrw (unknown)) (arg vrw (var 1)))) (arg vrw (con ["T.D.inc" 2 9] (arg hrw (unknown)) (arg hrw (unknown)) (arg vrw (var 0)))))) (arg vrw (con ["T.D.ln" 3 9] (arg hrw (unknown)) (arg hrw (unknown)) (arg vrw (var 1)) (arg vrw (var 0)))) (arg vrw (con ["T.D.ln" 3 9] (arg hrw (unknown)) (arg hrw (unknown)) (arg vrw (var 1)) (arg vrw (var 0)))))))))) (data-cons ["T.D" 1 9] ω) (fixity non unrelated))
(entry ["T.D.wrap" 8 9] (type (pi hrw "ℓ" (def ["Agda.Primitive.Level" 18 10880583612240331187]) (pi hrw "A" (sort (set (var 0))) (pi vrw "d" (def ["T.D" 1 9] (arg hrw (var 1)) (arg vrw (var 0))) (def ["T.D" 1 9] (arg hrw (var 2)) (arg vrw (var 1))))))) (data-cons ["T.D" 1 9] ω) (fixity non unrelated))
(entry ["T.g" 6 9] (type (pi hrw "ℓ" (def ["Agda.Primitive.Level" 18 10880583612240331187]) (pi hrw "A" (sort (set (var 0))) (pi vrw "a" (var 0) (pi vrw "i" (def ["Agda.Primitive.Cubical.I" 7 17266683046914518736]) (pi vrw "y" (var 2) (def ["Agda.Builtin.Cubical.Path._≡_" 12 15786302266282204606] (arg hrw (var 4)) (arg hrw (def ["T.D" 1 9] (arg hrw (var 4)) (arg vrw (var 3)))) (arg vrw (con ["T.D.ln" 3 9] (arg hrw (unknown)) (arg hrw (unknown)) (arg vrw (var 2)) (arg vrw (var 2)) (arg vrw (var 1)))) (arg vrw (con ["T.D.ln" 3 9] (arg hrw (unknown)) (arg hrw (unknown)) (arg vrw (var 2)) (arg vrw (var 2)) (arg vrw (var 1))))))))))) (axiom) (fixity non unrelated))
) -> Ex {
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! Terms: Agda reflected syntax to antt expressions.
/// A signature binder's type under the arguments given so far — only from the first binder:
/// Agda stores 'λ {x} → f {x}' as 'f'. Where 't' is a definition or constructor applied short of
/// are given back, one for each binder both have: the converter prints a nested Π's binder
/// binders that its signature keeps implicit (Slot::Implicit: a hidden or instance binder that
/// Build 'head {levels} args' — the level group only when every level was read and the count
/// Clears Emitter::expected for the duration of a scope and restores it on drop (the stated
/// dimension (its family instantiated).
/// explicit (Emitter::pi) while antt inserts a bare name's leading implicits. 'expected' is
/// from another 'from' (apply_sig's partial path, which no caller takes today) the RAW type is
/// is complete.
/// Names handled by the emitter itself: never emitted as declarations, never imported.
/// not be the term's. None: nothing to expand (a variable's and a field projection's own types
/// returned, its indices in the signature's frame and not the caller's, good for reading its head
/// shape and nothing else.
/// sig::compute found determined) and 'expected' leads with hidden or instance binders, the λs
/// The codomain of a Π type instantiated at an argument.
/// The type of 'h a' from the type of h: through a Π, or through a path type applied at a
/// type belongs to the term at hand, never to its subterms).
/// unfolded up to four δ-steps to find the binders; only its shape is read, so its frame need
/// were printed with explicit binders), and the value is printed as Agda has it.
];
fn assemble(
fn eta_hidden(em: &Emitter<'_>, expected: &Term, t: &Term) -> Option<Term> {
fn finish(_marker: Ex, e: Ex) -> Ex {
fn head_unused() -> Ex {
fn inst_binder(ty: &Rc<Term>, from: usize, args: &[Arg<Rc<Term>>]) -> Rc<Term> {
fn nth_pi_body(ty: Option<Rc<Term>>, n: usize) -> Option<Rc<Term>> {
impl Drop for ExpectGuard<'_> {
impl Emitter<'_> {
impl Emitter<'_> {
impl<'e> ExpectGuard<'e> {
mod tests {
pub const BUILTINS: &[&str] = &[
pub const COMP: &str = "Agda.Primitive.Cubical.primComp";
pub const CORE_PATH: &str = "Cubical.Core.Primitives.Path";
pub const CORE_PATHP: &str = "Cubical.Core.Primitives._[_≡_]";
pub const CORE_SUB: &str = "Cubical.Core.Primitives._[_↦_]";
pub const FILL2: &str = "Agda.Builtin.Cubical.HCompU.Helpers.fill";
pub const FILL: &str = "Cubical.Core.Primitives.fill";
pub const GLUE: &str = "Cubical.Core.Glue.Glue";
pub const HCOMP: &str = "Agda.Primitive.Cubical.primHComp";
pub const HFILL2: &str = "Agda.Builtin.Cubical.HCompU.Helpers.hfill";
pub const HFILL: &str = "Cubical.Core.Primitives.hfill";
pub const INS: &str = "Agda.Builtin.Cubical.Sub.inS";
pub const ISONE1: &str = "Agda.Primitive.Cubical.IsOne1";
pub const ISONE2: &str = "Agda.Primitive.Cubical.IsOne2";
pub const ITISONE: &str = "Agda.Primitive.Cubical.itIsOne";
pub const LMAX: &str = "Agda.Primitive._⊔_";
pub const LSUC: &str = "Agda.Primitive.lsuc";
pub const LZERO: &str = "Agda.Primitive.lzero";
pub const OUTS: &str = "Agda.Builtin.Cubical.Sub.primSubOut";
pub const PARTIAL: &str = "Agda.Primitive.Cubical.Partial";
pub const PARTIALP: &str = "Agda.Primitive.Cubical.PartialP";
pub const PATH_EQ: &str = "Agda.Builtin.Cubical.Path._≡_";
pub const PATHP: &str = "Agda.Primitive.Cubical.PathP";
pub const PRIM_GLUE: &str = "Agda.Builtin.Cubical.Glue.primGlue";
pub const PRIM_GLUE_IN: &str = "Agda.Builtin.Cubical.Glue.prim^glue";
pub const PRIM_UNGLUE: &str = "Agda.Builtin.Cubical.Glue.prim^unglue";
pub const SIGMA_SYNTAX: &str = "Cubical.Core.Primitives.Σ-syntax";
pub const SUB: &str = "Agda.Builtin.Cubical.Sub.Sub";
pub const TRANSP: &str = "Agda.Primitive.Cubical.primTransp";
pub const TT: &str = "Agda.Builtin.Unit.tt";
pub const UNGLUE: &str = "Cubical.Core.Glue.unglue";
pub const UNIT: &str = "Agda.Builtin.Unit.⊤";
pub fn is_builtin(q: &QName) -> bool {
pub fn pi_body(ty: &Option<Rc<Term>>, arg: &Rc<Term>) -> Option<Rc<Term>> {
pub fn result_body(ty: &Option<Rc<Term>>, arg: &Rc<Term>) -> Option<Rc<Term>> {
struct ExpectGuard<'e> {
use crate::antt::{Dim, EArg, Ex, LamB, Lvl, PiB};
use crate::syntax::{Arg, Defn, Literal, QName, Sort, Term, Visibility, db};
use std::collections::BTreeMap;
use std::rc::Rc;
use super::cubical::{I0, I1, IMAX, IMIN, INEG, vis};
use super::cx::{Cx, LocalKind};
use super::Emitter;
use super::sig::{INTERVAL, ISONE, LEVEL, Slot, imp_name, is_def};
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
