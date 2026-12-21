





































































                                    info: a.info,
                                    info: a.info,
                                    l.kind,
                                    LocalKind::Term(_) | LocalKind::Dim | LocalKind::Level
                                    value: map_dots(&a.value, f),
                                    value: renumber(&a.value, x),
                                && matches!(
                                &l.name,
                                )
                                .collect(),
                                .collect(),
                                .map(|a| Arg {
                                .map(|a| Arg {
                                again.as_ref().map(|a| a.1.clone()).unwrap_or_default(),
                                false,
                                later.push(label);
                                name: b.name.clone(),
                                omega: true,
                                path.iter().map(|(_, f)| em.field_local(f)),
                                relevant: true,
                                ty: go(&b.ty),
                                visibility: crate::syntax::Visibility::Hidden,
                                })
                                })
                            "({} : {})",
                            "i"
                            "o",
                            "the hidden argument '{n}' of a signature here has the spelling of a name already bound around it; a hidden argument's name is its label and cannot be changed, so later uses of '{n}' in that signature would mean the hidden argument. Rename the hidden argument in the Agda source."
                            "the hidden argument '{n}' of a signature here has the spelling of one of the signature's level parameters (which may be a name the converter gave a level that the source left unnamed); antt lets no term variable be spelled like a level parameter in scope, and a hidden argument's name is its label and cannot be changed. Rename the hidden argument, or name the level, in the Agda source."
                            "{} = {}",
                            "{} = {}",
                            &b.name
                            &cl.tel[n - 1 - x].ty,
                            &cx.locals[n - 1 - x].name,
                            (
                            (keep != block.keys() || !block.complete()).then_some((keep, true))
                            )
                            ));
                            *found = Some(projected(
                            .all(|(a, b)| compatible(&a.value, &b.value))
                            .collect(),
                            .iter()
                            .iter()
                            .map(|b| crate::syntax::Binder {
                            .map(|l| l.name.clone())
                            .tel
                            .unwrap_or_else(|| "x".into()),
                            .zip(qs)
                            antt::show(&self.hole("IsOne of a non-cofibration"))
                            avoid: avoid.clone(),
                            base: base.clone(),
                            c.clone(),
                            c.clone(),
                            em,
                            if cx.taboo.insert(label.clone()) {
                            imp_name(&b.name),
                            imp_name(&b.unwrap().name),
                            info: crate::syntax::ArgInfo {
                            info: p.info,
                            info: p.info,
                            info: p.info,
                            l.name == n
                            let keep = block.worth_keeping(&text);
                            let label = imp_name(&b.name);
                            locals.insert(name.clone());
                            pattern(em, &a.value, cx, m)?
                            pattern(em, &p.value, cx, m)?
                            ps.iter()
                            ps.iter()
                            return;
                            return;
                            rty = em.unfold_once(f, fargs).map(Rc::new);
                            taboo: taboo.clone(),
                            value: Pattern::Var(x + 1),
                            value: Pattern::Var(x),
                            value: Rc::new(Term::Unknown),
                            value: renumber(&p.value, x),
                            }
                            })
                            },
                        !old.contains(n) && em.name_taken(n, taboo)
                        "these functions call each other, and the converter writes no mutual block of functions".into()
                        "𝕀".to_string()
                        && !ctor_locals.contains(head.rsplit('.').next().unwrap_or(head))
                        && ps
                        && ps.len() == qs.len()
                        &cl.tel[n - 1 - x].ty,
                        &cx.locals[n - 1 - x].name,
                        ))
                        ))
                        ))),
                        )));
                        )),
                        ));
                        ),
                        ),
                        .any(|(_, y)| record_variable(*y).as_deref() != Some(&*r))
                        .collect();
                        .collect();
                        .fields
                        .find(|(_, fi)| em.is_sigma(&fi.record) && fi.index == i)
                        .iter()
                        .iter()
                        .iter()
                        .map(|(f, _)| f.clone())?;
                        .map(|_| Arg {
                        .map(|f| format!(".{}", em.field_local(f)))
                        // arity is not this record's constructor
                        // constructor patterns carry no parameters); a pattern with another
                        // the constructor pattern's arguments are the fields in order (record
                        // this rendering's inventions start from the helper names taken over
                        0 => (!block.helpers.is_empty()).then(|| (block.keys(), true)),
                        1 => {
                        2 => (!block.complete()).then(|| {
                        _ => break,
                        _ => None,
                        _ => None,
                        _ => None,
                        _ => return None,
                        again = Some((block, keep, seed));
                        antt::show(&ty)
                        args[args.len() - 1].value.clone(),
                        args[args.len() - 2].value.clone(),
                        body: c.body.as_ref().map(go),
                        continue;
                        copattern_body(em, q, local, sig, g, taboo, m)
                        cx.lookup(*x)
                        cx.taboo.insert(cand.to_string());
                        cx.taboo.remove(&l);
                        db::eta_expand_calls(&t, f, *from, infos)
                        em,
                        em.restore(&snap);
                        format!("({r}){}", fields.concat()),
                        function_clauses(em, q, local, sig, g, taboo, None, m)
                        if *top_level && !old.contains(name) {
                        if b.slot == Slot::Implicit {
                        if is_def(&b.ty, INTERVAL) && b.name == "_" {
                        if let Some(l) = cx_live.lookup(*v) {
                        if ps.len() != rec.fields.len() {
                        info,
                        info: a.info,
                        invented.clear();
                        invented.extend(st.names().iter().map(|n| (n.clone(), true)));
                        kind,
                        kind_of(&cl.tel[n - 1 - *x].ty),
                        let (r, f) = &path[0];
                        let mut invented = em.invented.borrow_mut();
                        let mut st = em.fold.borrow_mut();
                        let mut st = em.fold.borrow_mut();
                        let Some(idx) = rec.fields.iter().position(|g| g == f) else {
                        let Some(rec) = em.records.get(r) else { return };
                        let Some(sub) = ps.get(idx) else { return };
                        let Term::Pi(_, _, b) = &*t else { return None };
                        live = &sub.value;
                        LocalKind::Dim
                        LocalKind::Dim
                        LocalKind::Term(Some(b.ty.clone()))
                        LocalKind::Term(Some(b.ty.clone()))
                        locals.insert(name);
                        name: bs.name.clone(),
                        None
                        None => pieces.push(format!(
                        None => self.term(&b.ty, cx, m),
                        omega: true,
                        other => other.clone(),
                        other => other.clone(),
                        out.push_str(&h);
                        p.insert(0, (d.clone(), f.clone()));
                        parts.push(antt::braced(&format!(
                        path.remove(0);
                        pats.push(Arg {
                        pats.push(Arg {
                        pats.push(Arg {
                        pats: c.pats.clone(),
                        Pattern::Absurd(y) if *y > x => Pattern::Absurd(y + 1),
                        Pattern::Con(c, ps) => Pattern::Con(
                        Pattern::Con(c, ps) => Pattern::Con(
                        Pattern::Dot(_) => {}
                        Pattern::Dot(t) => Pattern::Dot(Rc::new(f(t))),
                        Pattern::Var(_) | Pattern::Con(..) => parts.push(antt::braced(&format!(
                        Pattern::Var(x) => cx.lookup(x).map(|l| LamB::Plain(l.name.clone())),
                        Pattern::Var(y) if *y > x => Pattern::Var(y + 1),
                        pieces.push(format!("(_ : {})", antt::show(&self.marked(mark))));
                        record_binder_of(&cx.lookup(x)?.name).map(str::to_string)
                        relevant: true,
                        return None;
                        return None;
                        return Some("_".into());
                        return Some(p);
                        return;
                        self.hole(format!(
                        self.hole(format!(
                        self.marked(mark)
                        self.term(&b.ty, cx, m)
                        Some(c) => pieces.push(format!("[ {} ]", antt::cof(&c))),
                        Some(mark) => self.marked(mark),
                        Some(Term::Def(f, fargs)) if result_body(&rty, &arg).is_none() => {
                        Some(x)
                        st.close_block()
                        st.open_block(again.as_ref().map(|(b, k, s)| (b, k, *s)));
                        st.pop_frame();
                        st.push_frame(super::fold::Frame {
                        stage += 1;
                        t = Rc::new(db::inst(b, &a.value));
                        target = Some(absurd_scrutinee(
                        tel: c
                        Term::Def(_, a) if a.len() == 1 => self.cof(&a[0].value, cx),
                        ty: Rc::new(split_var(&bs.ty, s - 1 - pos)),
                        value: deabsurd(&a.value),
                        value: Pattern::Dot(Rc::new(Term::Def(f, pargs))),
                        visibility: Visibility::Hidden,
                        || cx.locals.iter().any(|l| {
                        || is_level
                        }
                        }
                        }
                        }
                        }
                        }
                        } else {
                        })
                        }),
                        });
                        });
                        });
                        });
                        });
                        },
                        };
                    !head.starts_with('‹')
                    "\n  pub {fname} : {}",
                    "a clause that does not match the binders of the function's type: {why}"
                    "field {} has an unexpected type shape",
                    "i"
                    "i".into(),
                    "i".into(),
                    && !c.pats[..p0].iter().any(|p| has_absurd(&p.value))
                    && args.len() == 4 =>
                    && c.pats.len() > p0
                    && let Some(l) = cx.lookup(*x)
                    && matches!(&c.pats[p0].value, Pattern::Proj(g) if g == f)
                    && matches!(&c.pats[p0].value, Pattern::Proj(g) if g == f))
                    && names[n - 1 - x].is_none()
                    && x < n
                    &b.name
                    (*args[1].value).clone(),
                    (*args[2].value).clone(),
                    (*args[2].value).clone(),
                    (*args[3].value).clone(),
                    (*args[3].value).clone(),
                    ));
                    ));
                    ));
                    ),
                    );
                    .all(|(a, b)| same_shape(&a.value, &b.value))
                    .all(|(p, q)| compatible(&p.value, &q.value))
                    .as_ref()
                    .as_ref()
                    .body
                    .body
                    .chain(args[..p].iter().zip(keep).filter(|(_, k)| **k == Keep::Arg))
                    .collect(),
                    .collect(),
                    .collect(),
                    .collect();
                    .filter(|(_, k)| **k == Keep::Level)
                    .filter_map(|p| match p.value {
                    .iter()
                    .iter()
                    .iter()
                    .iter()
                    .lookup(x)
                    .map(|(a, _)| a.clone())
                    .map(|a| crate::syntax::Arg {
                    .map(|b| Rc::new(em.reduce_own_redexes(q, &own, c, p0, b, 0))),
                    .map(|b| Rc::new(redirect(b, q, p, k, &mark, &keep))),
                    .map(|c| Clause {
                    .map(|l| l.name.clone())
                    .or_else(|| em.unfold_match(d, args))?;
                    .unfold_once(d, args)
                    .unwrap_or_else(|| "x".into()),
                    .unwrap_or_else(|| "·forced".into()),
                    .unwrap_or_else(|| "·forced".into()),
                    .zip(&c.pats[..limit])
                    .zip(keep)
                    .zip(qs)
                    // (a level has no binder to print the hole in)
                    // (a new name may be one that this rendering gave a folded λ: the helpers
                    // (an absurd clause whose '()' sits in the PREFIX eliminates a case the
                    // (an imported name spelled like the hypothesis is printed qualified)
                    // (off every word of the right-hand side's text: a copy under 'λ (r , p).'
                    // (record_pattern_vars: a pattern that binds nothing prints as '_'; every
                    // (the labels that join the taboo for this bind, to be taken out again after it)
                    // a constructor pattern past the spine stays (antt unfolds a type that
                    // a hidden field: antt determines a dotted one; with Agda's forcing analysis
                    // a label spelled like a name already bound around this signature (a data type's
                    // a LATER hidden argument's name is a label (call sites write '{x' = …}') and
                    // as a constructor pattern (the same arm stands in 'lhs' and, for the cases
                    // cannot be primed, so this binder keeps off it: 'f : ℕ → (x : ℕ) {x' : ℕ} →
                    // does not where lhs_absurd has since turned an absurd pattern inside it
                    // emptiness does not depend on r, and fails to resolve (no path) when it does
                    // field's type is ⊥ whatever the first is) still resolves when its
                    // final names
                    // has no definition)
                    // into a variable)
                    // is a Π without a split); nothing before it can move either
                    // it here would mean the hidden argument. Its type is printed as the hole, so
                    // live clauses' variable prefix already covers: not this field's business)
                    // named r would read the pattern's r)
                    // of an inline pattern-matching λ, in term.rs)
                    // off, a match on a hidden field that an index determines stays at the field
                    // over an earlier one ('Fin zero' is Σ ℕ (λ m → m <ᵗ zero), whose second
                    // parameter before its constructor's hidden argument): the label cannot be
                    // parameters, and the record value r by an unknown: a later field's type
                    // primed and that name is not this signature's to rename, so later uses of
                    // proof or a record's 'self', is no such name.)
                    // that antt does not admit the signature. (A never-written local, an IsOne
                    // that are kept are all renamed in one step, and a λ that is not kept
                    // the definitions made for this declaration are locals of this module too:
                    // the projection's type: {p̄ : P̄} → (r : R p̄) → F — instantiate the
                    // the split's and the pointwise helper, and the folded λs under their
                    // variable must carry the name clause_cx gave it for THIS pattern, which it
                    // while this one binder is named: binders inside the types are not touched.)
                    // x ≡ x' → ℕ': the unnamed binder prints x, and this x would print x'. (Only
                    _ => "i".into(),
                    _ => break,
                    _ => None,
                    _ => parts.push(pattern(em, &a.value, cx, m)?),
                    _ => return None,
                    _ => return,
                    _ => tok.to_string(),
                    absurd_against_live(em, &pa.value, &pl.value, c, n, cx0, &mut found);
                    absurd_field_at_path(em, q, &name, &fsig, c0, c, p0, pnames, &fty, &taboo2, m)
                    an.to_string(),
                    antt::show(&em.marked(mark))
                    b => b,
                    b if b.is_empty() || b == "-" => "f".to_string(),
                    b.name.clone()
                    bn.to_string(),
                    break out;
                    break;
                    break;
                    c == d
                    ccx.push(pn.clone(), kind);
                    crate::syntax::Visibility::Visible,
                    cx.push("o".into(), LocalKind::Proof);
                    cx.push(b.name.clone(), LocalKind::Term(None));
                    cx.push(n.clone(), kind);
                    cx.push(n.clone(), LocalKind::Level);
                    cx.reserved.insert(h.clone());
                    cx.reserved.insert(name.clone());
                    cx.taboo.insert(h.clone());
                    dim = Some(k);
                    em.cycle_reason.borrow().get(q).cloned().unwrap_or_else(|| {
                    em.fired("record-pattern");
                    em.hole("a definition with only absurd clauses, of a shape not handled (an absurd pattern no variable of the clause reaches)");
                    f.value.text
                    fam,
                    fcx.push(pn.clone(), cx.locals[k].kind.clone());
                    for (_, name, h) in helpers {
                    for (name, top_level) in em.invented.borrow().iter() {
                    for a in args {
                    for b in sig.binders.iter().take(upto).skip(k + 1) {
                    for l in later {
                    hyps.insert(y, h);
                    if dim.is_some() {
                    if g.iter().any(|c| first_proj(c).is_some()) {
                    if j == k {
                    if let Pattern::Var(x) = a.value {
                    if let Some((keep, seed)) = redo {
                    if let Some(mark) = b.mark {
                    if let Some(mut p) = path(em, &fty, fuel - 1) {
                    if piece.mentions(cand) {
                    if vars
                    if x < n && target.is_none() {
                    info,
                    info: a.info,
                    info: a.info,
                    info: a.info,
                    info: ArgInfo {
                    info: x.info,
                    l = Term::Def(find(super::term::LSUC)?, vec![vis(Rc::new(l))]);
                    let (pre, body) = function_body(em, q, &local, &sig, clauses, taboo, m);
                    let block = {
                    let bound_around = cx.reserved.contains(&n)
                    let f = em
                    let fields: Vec<String> = path
                    let fty = db::inst(b, &Rc::new(Term::Unknown));
                    let h = cx.fresh(&format!("{y}ᴰ"));
                    let head = em.public_signature_text(&local, &sig, &mut cx, m);
                    let is_level = all_levels.contains(&n);
                    let kind = cx.locals[k].kind.clone();
                    let kind = if is_def(&b.ty, INTERVAL) {
                    let kind = if is_def(&b.ty, INTERVAL) {
                    let mut cx = mk_cx();
                    let mut helpers = block.helpers;
                    let mut later: Vec<String> = Vec::new();
                    let mut locals = em.current_locals.borrow_mut();
                    let mut out = String::new();
                    let mut pargs: Vec<_> = (0..npars)
                    let mut t: Rc<Term> = em.entry(f)?.ty.clone();
                    let mut text = format!("{pre}{head}\n{body}");
                    let n = cx.bind(
                    let n = imp_name(&b.name);
                    let n = level_name(&b.name, &levels);
                    let n = level_name(&b.name, &so_far);
                    let name = cx.fresh_but("r", in_the_text);
                    let old: HashSet<String> = block.names().iter().cloned().collect();
                    let phi = match &*b.ty {
                    let r = record_variable(*x)?;
                    let record_variable = |x: usize| -> Option<String> {
                    let redo = match stage {
                    let shown = if b.mark.is_none() && is_def(&b.ty, INTERVAL) {
                    let Some((_, x)) = vars.first() else {
                    let Term::Pi(_, _, b) = &*t else { return None };
                    let Term::Pi(_, _, b) = &*ty else { return None };
                    let ty = if is_level {
                    let ty = match b.mark {
                    let vars = record_pattern_vars(em, p)?;
                    let y = l.name.clone();
                    levels.push(n.clone());
                    mark: None,
                    match p {
                    match p {
                    match phi {
                    match rty.as_deref() {
                    name
                    name: "_".into(),
                    name: format!("{}₁", bx.name),
                    name: format!("{}₂", bx.name),
                    named,
                    names.push("o".into());
                    names.push(n);
                    names.push(n);
                    names.push(n);
                    names[n - 1 - *x] = Some((
                    names[n - 1 - x] = Some((nm.clone(), kind_of(&cl.tel[n - 1 - x].ty)));
                    None => (Rc::new(Term::Unknown), Rc::new(Term::Unknown)),
                    ok = false;
                    omega: true,
                    opened = Some(Rc::new(db::inst(b, &var(x + 1))));
                    out.push((path, x));
                    out.push_str(&text);
                    p.value = map_dots(&p.value, &|t| split_var(t, x));
                    pargs.push(vis(e.clone()));
                    pat_terms[j].clone()
                    path.insert(0, f.clone());
                    Pattern::Con(_, ps) if !path.is_empty() => {
                    Pattern::Con(c, _) if em.squash_shape(c, em.ctors[c].1).is_some())
                    Pattern::Dot(_) => dims.push(cx.fresh("x")),
                    Pattern::Dot(_) => {}
                    Pattern::Var(_) | Pattern::Con(..) => {
                    Pattern::Var(v) => {
                    Pattern::Var(x) => dims.push(
                    Pattern::Var(x) if x < n => cx.lookup(x).map(|l| l.name.clone()),
                    pieces.push(antt::braced(&format!("{n} : {}", antt::show(&ty))));
                    pieces.push(format!("({n} : {shown})"));
                    ps.iter().map(|a| pattern(em, &a.value, cx, m)).collect();
                    r.push('\'');
                    Rc::new(callees.iter().fold((*b).clone(), |t, (f, from, infos)| {
                    Rc::new(db::shift(&args[1].value, 1, 0)),
                    Rc::new(inner),
                    Rc::new(split_var(body, 0)),
                    rec_r.push((*x, r.clone()));
                    relevant: true,
                    return format!("{local} = ?");
                    return None;
                    return None;
                    return None;
                    return None;
                    return None;
                    return None;
                    return Some((
                    return Some(r);
                    slot: Slot::Explicit,
                    so_far.push(n);
                    Some((a_ty, fam)) => (a_ty, Rc::new(fam_at(&fam))),
                    Some(Arg {
                    Some(h) if used.contains(h) => format!("({tok} → {h})"),
                    Some(Slot::Dropped) | Some(Slot::Level) => {}
                    Some(Slot::Implicit) => match &a.value {
                    super::fold::renumber(&mut helpers, &mut [&mut text], |n| {
                    target = Some(absurd_scrutinee(
                    tel.push(Binder {
                    Term::Lam(_, x, _) if x != "_" => x.clone(),
                    ty = b.clone();
                    ty = b.clone();
                    ty = em.unfold_once(f, fargs).map(Rc::new);
                    ty = Rc::new(db::inst(b, &a.value));
                    ty: Rc::new(Term::Unknown),
                    ty: t1,
                    ty: t2,
                    value: go(&a.value),
                    value: go(&x.value),
                    value: Rc::new(pattern_as_term(em, &a.value)?),
                    value: Rc::new(Term::Unknown),
                    value: Rc::new(Term::Var(0, Vec::new())),
                    value: shift_pat(&a.value, threshold),
                    vis(a_ty.clone()),
                    vis(Rc::new(b_ty.clone())),
                    visibility: crate::syntax::Visibility::Hidden,
                    visit_calls(b, d + c.tel.len(), f);
                    with_k.clone().unwrap_or_else(|| pat_terms[j].clone())
                    {
                    {
                    || c.is(super::cubical::I1)
                    || cl.tel.iter().any(|b| b.name == r)
                    || cx.taboo.contains(&r)
                    || ps.iter().any(|a| go(&a.value))
                    || rec_r.iter().any(|(_, s)| s == &r)
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    } else if bound_around {
                    } else if let Some(mark) = b.mark {
                    } else {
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
                    }))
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
                "\n  self-snd g i x = let p : ◌≡◌ {0} {A = A x} (self-fst x) (g x) = elim x [ ] in p i"
                "\n  self-snd g i x = let p : ◌≡◌ {0} {A = A} (self-fst x) (g x) = elim x [ ] in p i"
                "a record that is erased ('record @0') in Agda: antt has no such mark, and without it a value can be made and taken apart where Agda forbids it. Take the mark out of the Agda source if it is no part of what is stated".to_string(),
                "constructor {} does not quantify the parameters",
                "copattern clauses whose left-hand sides before the projection differ in shape",
                "i".into(),
                "{lhs_text} = let {r} : {ty} = {elim} in {r} {}",
                "{} = {}",
                "{} {s} ({f} → {fd}) {i} ↦ {}",
                && !matches!(&cl.pats[k].value,
                && (upto > common || (upto > sig.binders.len() && !keeps_past_spine))
                && *x < n
                && matches!(c.pats[upto - 1].value, Pattern::Var(_) | Pattern::Dot(_))
                && matches!(p.value, Pattern::Var(_)) == matches!(p0.value, Pattern::Var(_)))
                && ps
                && ps.len() == qs.len()
                && same_shape(&p.value, &p0.value)
                &[crate::syntax::Arg {
                &[super::cubical::vis(Rc::new(Term::Var(0, vec![])))],
                &[vis(Rc::new(Term::Var(0, Vec::new())))],
                &db::shift(&other, 1, 0),
                &db::shift(b, 1, 0),
                &db::shift(other, 1, 0),
                &mut |in_the_text| {
                &rhs,
                &|head| {
                (
                (
                (Pattern::Absurd(_), _) | (_, Pattern::Absurd(_)) => true,
                (Pattern::Con(c, ps), Pattern::Con(d, qs)) => {
                (Some(e), Some(l)) => lines.push(format!("{l} = elim {e} [ ]")),
                )
                )
                )));
                ));
                ));
                ));
                );
                );
                .all(|(p, q)| same_shape(&p.value, &q.value))
                .all(|p| irrefutable(em, &p.value));
                .all(|p| matches!(p.value, Pattern::Var(_)))
                .and_then(|s| s.strip_suffix(')'))
                .any(|c| first_proj(c).map_or(c.pats.len(), |p| p + from) != limit)
                .any(|p| is_dimension(c, &p.value))
                .any(|p| matches!(&p.value, Pattern::Con(k, _) if em.in_squashed_type(k)))
                .any(|p| matches!(p.value, Pattern::Proj(_)))
                .any(|p| matches!(p.value, Pattern::Proj(_)))
                .borrow_mut()
                .chain(["refl"])
                .chain(super::PRIM_CONSTRUCTORS)
                .chain(super::trunc::GENERATED_CONSTRUCTORS)
                .collect()
                .collect(),
                .collect();
                .collect();
                .collect();
                .collect();
                .collect();
                .collect();
                .collect();
                .collect::<Option<_>>()?;
                .collect::<Vec<_>>()
                .collect::<Vec<_>>()
                .copied()
                .ctors
                .filter(|c| c.body.is_some())
                .filter(|c| matches!(&c.pats[d].value, Pattern::Proj(g) if g == f))
                .filter_map(|a| {
                .filter_map(|k| em.names.get(k))
                .is_some_and(|e| super::pi_arity(&e.ty) > em.uniform_pars(owner))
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
                .join(" ");
                .join("\n")
                .keys()
                .map(str::to_string)
                .map(|_| Arg {
                .map(|a| a.info)
                .map(|a| crate::syntax::Arg {
                .map(|g| {
                .map(|l| format!("  {l}"))
                .map(|n| n.local.as_str())
                .map(|p| match p.value {
                .map(|p| pattern_as_term(em, &p.value))
                .map(|r| r.used)
                .map(|tok| match hyps.get(tok) {
                .map(|x| Arg {
                .min_by_key(|c| c.pats.len())?;
                .pats
                .pats
                .pats
                .position(|p| matches!(p.value, Pattern::Proj(_)))
                .rec_hyps
                .skip(sig.binders.len())
                .split(' ')
                .strip_prefix('(')
                .take()
                .take(binders)
                .take_while(|a| !matches!(a.value, Pattern::Proj(_)))
                .unwrap_or(c.pats.len());
                .unwrap_or(pat);
                .unwrap_or_default();
                .zip(&clauses[0].pats[..p0])
                // '_' when it binds no variable at all ('lift tt')
                // 'if-then-else-λ₀' (and '◌-◌' 'f-λ₀', since "--" would begin a comment)
                // (a variable in one clause against a dot pattern in another would misalign the
                // (fold.rs) pattern λs of known type in the signature and body fold into private
                // .e at a pair is .(fst e) .(snd e)
                // a few δ-steps in
                // a record constructor pattern: tuple pattern for Σ; for a nominal record one
                // a result named through a definition ('Square …', 'Cube …') is a path type
                // an operator's name parts joined: '◌∙◌' gives '∙-λ₀', 'if◌then◌else◌'
                // arguments print positionally and antt infers those
                // candidates; (1) takes all their names over from the start, so that uses
                // definitions printed ahead of this one. Renderings: (0) discovers the
                // dot patterns' terms live in the clause context too (nested ones included)
                // helper's implicit (and IsOne) ones are left unwritten, since a marked Meta's
                // keeping; (2) keeps those, names taken over; (3) — only if (2) used a name it
                // levels first (Agda interleaves them with the binders they generalize; a
                // marked Meta wants them leading), then the explicit prefix arguments — the
                // never got to define, or names in a cycle — creates the kept ones afresh at
                // patterns: x ↦ (x+1, x); variables bound earlier than x (larger index) shift
                // preceding the defining occurrence count, and measures which are worth
                // shared names, which are assigned to variables only)
                // the components' types, as for the signature (unknown when the telescope's
                // their defining occurrences, so every use follows a definition.
                // two binders in place of one; later entries' types and the body see the pair
                // type does not unfold to a Σ the emitter can read)
                // variable r whose fields the body reads as '(r).f' (named so by clause_cx), or
                // Σ {ℓ} {ℓ'} A B — the last two arguments
                [c] if c.body.is_none() => {
                _ => break,
                _ => cx.bind(&b.name, LocalKind::Term(None)),
                _ => None,
                _ => ok = false,
                _ => return None,
                _ => same_shape(p, q),
                _ => {
                _ => {
                absurd.get_or_insert(*x);
                absurd_against_live(em, &a.value, &l.value, ca, n, cx_live, found);
                antt::show(&spoke)
                Arg {
                args.push(Arg {
                binder(Slot::Explicit, "item"),
                binder(Slot::Implicit, "free"),
                binder(Slot::Implicit, "item"),
                binder(Slot::Implicit, "item'"),
                binders,
                binders.push(sig::SigBinder {
                body,
                body: c
                body: c
                break;
                break;
                c
                c.body = c.body.as_ref().map(|body| Rc::new(split_var(body, x)));
                c.body = c.body.map(|b| {
                c.clone(),
                c.is(super::cubical::I0)
                c.pats = pats;
                c.pats.len() > p0
                c.pats.splice(k..k + 1, [proj(0)?, proj(1)?]);
                c.pats.splice(k..k + 1, ps);
                c.tel = tel;
                c.text
                cl.pats[under..]
                continue;
                continue;
                copattern_tree(em, sig, &group, d + 1, shared, prefix, taboo, m),
                cs.iter()
                cx.bind(sugg, kind);
                Dim::Var(dims[d].clone()),
                em.entry(g).map(|e| &e.defn),
                em.field_local(f),
                em.hole("an absurd clause behind nested projection patterns");
                em.hole("clauses over a truncation type in a shape the hub/spoke 'elim' rewrite does not handle (one split position, variable patterns elsewhere, evidence readable off the squash clause)");
                em.hole("copattern clauses whose projections sit at different argument positions (or an ordinary clause among them that binds a different number of arguments)");
                em.hole(format!(
                em.hole(format!("part of a mutually recursive group: {why}"));
                em.pattern_vars.borrow_mut().insert(l.name.clone());
                em.pattern_vars.borrow_mut().insert(names[j].clone());
                em.pattern_vars.borrow_mut().insert(names[j].clone());
                em.pattern_vars.borrow_mut().insert(names[j].clone());
                em.pattern_vars.borrow_mut().insert(names[j].clone());
                ev_ex,
                Ex::Dim(Dim::Var(i.clone())),
                Ex::name(f.clone()),
                Ex::name(f.clone()),
                Ex::name(fd.clone()),
                Ex::name(fd.clone()),
                Ex::name(s.clone()),
                expect,
                f: q.clone(),
                fcx.push("self".into(), LocalKind::RecordSelf(q.clone()));
                find(super::term::LMAX)?,
                fn map_dots(p: &Pattern, f: &dyn Fn(&Term) -> Term) -> Pattern {
                fn renumber(p: &Pattern, x: usize) -> Pattern {
                for (j, p) in c.pats.iter().enumerate() {
                for (mut path, x) in record_pattern_vars(em, q)? {
                for (pa, pl) in c.pats[..p0].iter().zip(&c0.pats[..p0]) {
                for (s, bs) in c.tel.iter().enumerate().skip(pos + 1) {
                for _ in 0..*n {
                for _ in 0..4 {
                for a in rargs {
                for cand in ["f", "fᴰ", "s", "i", "f'", "s'", "i'"] {
                for f in &rec.fields {
                for p in pats.iter_mut() {
                format!("  {name} = ?")
                format!("  {name} = {}", antt::show(&e))
                format!("({})", parts.join(" "))
                format!("{head}\n{local} = ?")
                format!("{head}\n{local} = ?")
                format!("{local} = ?")
                found
                function_clauses(em, q, &name, &fsig, &group, &taboo2, Some((p0, pnames)), m)
                g[0].pats[..limit]
                go(b),
                go_args(a),
                h.name.push('\'');
                hyps: hyps.clone(),
                if !(c.body.is_none()
                if !elim_con(c) || !subs.iter().all(|a| matches!(a.value, Pattern::Var(_))) {
                if !em.is_sigma(&em.ctors[c].0) {
                if (f.is(PATHP) || f.is(CORE_PATHP) || f.is(PATH_EQ) || f.is(CORE_PATH))
                if *x < n {
                if args.len() != rec.npars {
                if args.len() >= 2 {
                if b.slot == Slot::Level {
                if hi { Dim::One } else { Dim::Zero },
                if let (Some(nm), Some(x)) = (nm, leaf)
                if let Some(b) = &c.body {
                if let Some(Pattern::Var(x)) = subs.get(j).map(|a| &a.value)
                if matches!(kind_of(&c.tel[n - 1 - x].ty), LocalKind::Dim) {
                if ps.len() != rec.fields.len() {
                if x < n && target.is_none() {
                imp_name(&bj.name),
                info: *info,
                info: a.info,
                info: crate::syntax::ArgInfo {
                info: hidden,
                info: pargs[1].info,
                info: visible,
                k,
                l.name.clone()
                later,
                later_names.join(" ")
                leaf.and_then(|x| base.cx.lookup(x).map(|l| l.name.clone()))
                leaf.and_then(|x| bcx.lookup(x).map(|l| l.name.clone()))
                let (t1, t2) = match sigma_components(em, &bx.ty) {
                let arg = Rc::new(pattern_as_term(em, &p.value)?);
                let args = go_args(args);
                let avoid = vec![q.clone()];
                let b = sig.binders.get(npars + k);
                let base = match local.trim_matches(HOLE).replace(HOLE, "-") {
                let bx = c.tel[pos].clone();
                let c0 = live0?;
                let e = copattern_tree(em, sig, &live, p0 + 1, &[], (p0, pnames), &taboo2, m);
                let fam = Term::Lam(
                let fe = em.entry(f)?;
                let h = em.hole(format!(
                let head = em.public_signature_text(&local, &sig, &mut cx, m);
                let head = em.public_signature_text(&local, &sig, &mut cx, m);
                let info = c.pats[k].info;
                let inner = Term::Pi(
                let kind = kind_of(&b.ty);
                let mut again: Option<(super::fold::Block, HashSet<String>, bool)> = None;
                let mut c = c.clone();
                let mut cx = mk_cx();
                let mut cx = mk_cx();
                let mut cxt = cx_self.clone();
                let mut found: Option<String> = None;
                let mut l = Term::Def(find(super::term::LZERO)?, vec![]);
                let mut pats: Vec<Arg<Pattern>> = Vec::new();
                let mut r = "r".to_string();
                let mut re: Vec<Arg<Rc<Term>>> = args[..p]
                let mut stage = 0;
                let mut tel: Vec<Binder> = c.tel[..pos].to_vec();
                let mut ty: Rc<Term> = fe.ty.clone();
                let n = c.tel.len();
                let named = match &*args[1].value {
                let nm = it.next();
                let parts: Option<Vec<String>> =
                let Pattern::Con(c, subs) = &p.value else {
                let pos = tn.checked_sub(1 + x)?; // telescope position of x
                let proj = |i: usize| -> Option<Arg<Pattern>> {
                let rec = &em.records[&em.ctors[c].0];
                let rec = em.records.get(d)?;
                let snap = em.snapshot();
                let sugg = if matches!(kind, LocalKind::Dim) && b.name == "_" {
                let t = em
                let t = line_as_a_type(em.term(b, &mut fcx, m));
                let t_text = antt::show(&em.term(fty, &mut cxt, m));
                let Term::Pi(_, _, fty) = &*ty else {
                let tn = c.tel.len();
                let why =
                lhs.push(antt::braced(&format!("{} = {}", labels[j], names[j])))
                lhs.push(antt::braced(&format!("{} = {}", labels[j], names[j])))
                lhs.push(names[j].clone())
                lhs.push(names[j].clone())
                lit.push((fl, Ex::name(name)));
                loop {
                lv,
                lv,
                lv.spoke(),
                match &cl.pats[upto - 1].value {
                match b.map(|b| &b.slot) {
                match live {
                motive.clone(),
                motive.clone(),
                name: "x".into(),
                names[j]
                names[n - 1 - *x] = Some((level_names[lvl_i].clone(), LocalKind::Level));
                None
                None => break,
                None => groups.push(vec![c.clone()]),
                omega: true,
                omega: true,
                out.push_str(&format!(
                out.push_str(&format!("\n  pub {fname} : {}", antt::show(&h)));
                out.push_str(&format!("\n  pub {fname} : {}", antt::show(&t)));
                parts.into_iter().map(|t| vis(Rc::new(t))).collect(),
                parts.pop().unwrap()
                parts.push(pattern(em, &a.value, cx, m)?);
                path(em, &t, fuel - 1)
                pats,
                pats: c.pats.clone(),
                probe
                ps.iter()
                ps.iter().any(|a| compound(&a.value, is_sigma_con))
                ps.iter().any(|a| compound(&a.value, is_sigma_con))
                r
                Rc::new(db::shift(&t, 1, 0))
                Rc::new(e2),
                Rc::new(if j == k {
                re.extend(args[p + 1 + k..].iter().cloned());
                re.extend(args[p + 1..p + 1 + k].iter().cloned());
                re.push(args[p].clone());
                relevant: true,
                relevant: true,
                result: fsig0.result.clone(),
                return em.hole(format!("copatterns missing the field {}", f.text));
                return format!("{local} = ?");
                return format!("{local} = ?");
                return None;
                return None;
                return None;
                return None;
                return None;
                return None;
                return None;
                return None;
                return None;
                return Some("0".into()); // interval endpoints are not patterns in antt; caller refuses
                return Some("_".into());
                return Some(format!("({})", parts?.join(" , ")));
                return Some(Rc::new(Term::Pi(
                rty = result_body(&rty, &arg);
                s = format!("(suc {s})");
                sg.clone(),
                Slot::Dropped => {
                Slot::Explicit => parts.push(pattern(em, &p.value, cx, m)?),
                Slot::Explicit => {
                Slot::Implicit => match &p.value {
                Slot::Implicit => {
                Slot::Implicit => {
                Slot::Level => {
                Slot::Level | Slot::Dropped => {}
                Some(Defn::Function(cls)) if matches!(cls.as_slice(), [cl] if cl.pats.iter().all(|p| matches!(p.value, Pattern::Var(_))))
                Some(i) => groups[i].push(c.clone()),
                Some(l)
                Some(t) => applied = t,
                Some(Term::Def(f, fargs)) if result_body(&ty, &arg).is_none() => {
                t
                t_ex.clone(),
                t_ex.clone(),
                tel.push(Binder {
                tel.push(Binder {
                tel: c.tel.clone(),
                tel: c.tel.clone(),
                Term::Def(f, args) => fam = Rc::new(em.unfold_once(f, args)?),
                Term::Meta(mark.to_string(), re)
                Term::Pi(_, _, b) => {
                Term::Pi(_, _, b) => {
                Term::Pi(_, _, b) => {
                Term::Sort(crate::syntax::Sort::Prop(go(l)))
                ty: Rc::new(Term::Unknown),
                upto -= 1;
                upto -= 1;
                used: HashSet::new(),
                value: b.ty.clone(),
                value: d.clone(),
                value: deabsurd(&a.value),
                value: fam_arg,
                value: Rc::new(lv),
                value: Rc::new(Term::Unknown),
                vec![vis(Rc::new(la)), vis(Rc::new(lb))],
                visibility: crate::syntax::Visibility::Visible,
                visibility: crate::syntax::Visibility::Visible,
                Visibility::Visible,
                visit_absurd(&p.value, &mut |x| {
                wh.push(format!("  {name} : {t_text}"));
                wh.push(format!("  {name} = elim {e} [ ]"));
                while taboo.contains(&r)
                x.clone(),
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
                };
                };
                };
                };
                };
                }],
            "\n\n{}{sq_local}\n{}",
            "i".into(),
            "{f}"
            "{g}"
            "{hpre}{hhead}
            "{} = λ {}. {}",
            && !c.pats[..p0]
            && (0..k).all(|j| own(j, &args[j].value, d))
            && (k + 1..args.len()).any(|j| !own(j, &args[j].value, d));
            && *x < n
            && *x < n
            && args.len() == cl.pats.len()
            && c.body.as_ref().is_some_and(|b| super::term_mentions(b, q))
            && c.pats[..p0]
            && group[0].body.is_some()
            && group[0].pats[p0 + 1..]
            && let Pattern::Var(x) = &p.value
            && matches!(&*args[k].value, Term::Var(y, _) if *y >= d && fields.contains(&(*y - d)))
            && matches!(c.pats[p0].value, Pattern::Proj(_))
            && names[n - 1 - *x].is_none()
            &[],
            &base.cx,
            &db::subst(&motive_ty, 0, &sigma_upto(under, None)),
            &mut bcx,
            &pnames,
            &written_out
            (d + 1, &new_names),
            (Pattern::Var(x), Term::Var(y, ys)) if ys.is_empty() && *y == *x + d)
            (Term::Pi(..), Some(mark)) if ok => {
            (Term::Pi(_, _, b), None) if ok => {
            (Vec::new(), rhs)
            )
            )
            )
            )
            ))
            ))
            ))),
            ))),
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
            );
            );
            );
            );
            );
            );
            );
            *em.rec_hyps.borrow_mut() = Some(super::RecHyps {
            .all(|(j, a)| matches!(a.value, Pattern::Var(v) if n > v && n - 1 - v == j));
            .all(|(n, l)| *n == l.name)
            .all(|b| matches!(b.slot, Slot::Implicit | Slot::Explicit) && !is_def(&b.ty, INTERVAL))
            .all(|c| same_shape(&c.pats[d].value, &c0.pats[d].value))
            .and_then(|at| c.tel.get(at))
            .and_then(|p| p.for_clause(em, cl).map(|(_, cp)| cp));
            .any(|a| matches!(a.value, Pattern::Con(..) | Pattern::Lit(_)))
            .any(|c| !c.pats.iter().any(|p| matches!(p.value, Pattern::Proj(_))))
            .any(|p| matches!(&p.value, Pattern::Con(k, _) if em.in_infinitary_type(k)))
            .any(|p| matches!(&p.value, Pattern::Con(k, _) if em.in_squashed_type(k)))
            .any(|p| matches!(p.value, Pattern::Con(..) | Pattern::Lit(_)))
            .as_ref()
            .binders
            .chain(clauses.iter().filter(|c| c.body.is_none()));
            .checked_sub(1 + x)
            .cloned()
            .collect()
            .collect(),
            .collect();
            .collect();
            .collect();
            .collect();
            .collect();
            .enumerate()
            .filter(|c| c.body.is_none())
            .filter(|c| c.body.is_some())
            .filter(|c| {
            .fold(reachable, usize::max);
            .get(sq)
            .is_some_and(|b| is_def(&b.ty, INTERVAL)),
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
            .iter_mut()
            .len()
            .map(absurd_need)
            .map(|_| crate::syntax::Arg {
            .map(|a| crate::syntax::Arg {
            .map(|c| first_proj(c).map_or(c.pats.len(), |p| p + from))
            .map(|c| live_clause_at_arity(c, reachable, &infos))
            .map(|c| {
            .map(|j| Rc::new(Term::Var(n - 1 - j, vec![])))
            .map(|j| {
            .map(|n| n.local.clone())
            .map_or(0, |at| at + 1)
            .min()
            .names
            .pats
            .position(|p| matches!(p.value, Pattern::Proj(_)))
            .position(|p| matches!(p.value, Pattern::Proj(_)))
            .rev()
            .rposition(|p| !matches!(p.value, Pattern::Var(_) | Pattern::Dot(_)))
            .skip(from)
            .tel
            .unwrap_or(0);
            .unwrap_or_else(|| sq.text.to_string());
            .zip(&cx.locals[base..])
            .zip(sig.binders.get(pars..agda_pars).unwrap_or(&[]))
            // 'yᴰ ū' in the case; the hypotheses a body reaches are bound as '(y → yᴰ)'
            // (a constructor's application cannot be bound without a type, so a head whose local
            // (a field given by one absurd clause beside a dimension of its path type takes
            // (all explicit: the declared type above is printed with every Π explicit, and uses of
            // (an absurd clause the left-hand-side printer cannot spell — say so rather than
            // (an absurd clause's trailing dimension is cut where the live clauses' moves
            // (copattern_body routes a field with projections after its own to the record
            // (left out, the record would be another record, silently)
            // (left out, the type would be another type, silently)
            // (only a clause binding variables: unfold_once would also open an η-record
            // (the record with no fields; `tt` is a definition naming its
            // a case that came out as a hole makes the whole definition one (its reason is
            // a cubical subtype as a codomain must be parenthesized
            // a projection are grouped into their copattern case above and do not come here)
            // a recursive call of q through a recursive field y of this constructor — 'q v̄ (y ū)'
            // absurd clause of the field ('snd (injectSuc {zero} ())', its '()' where the live
            // Agda's unit is a record matched by η, and so is Prim's `Unit` it is translated to
            // beyond the Π-spine the type is a definition that unfolds to Πs; antt has no
            // built-in module's, a rewritten truncation's (trunc.rs); so is a name the dumps do
            // clauses bind the pair (x , p) of type Fin zero = Σ ℕ (λ m → m <ᵗ zero)), the
            // descend through record patterns of the live clause along the path
            // element, term.rs writes the TERM tt): the pattern binds nothing and splits nothing
            // every case must bind the same arguments on the left: the projection at the
            // field is an empty elimination of what the live left-hand side binds there: the
            // hub / spoke of a rewritten truncation (trunc.rs): name and variable arguments
            // hub and spoke cases from the evidence in this clause's body
            // implicit binders there, so every position is explicit
            // leave the case out silently for antt to report as missing; absurd clauses behind
            // name the absurd pattern's variable
            // name, the part after its module's dot, is a constructor's is refused: Agda's, the
            // No clause gives this field. When Agda's coverage left this prefix case to an
            // not know, ‹ ›)
            // pattern through projections, a step Agda did not take in this stored boundary)
            // projection, then the field type's own binders
            // projections again after this one ('.fst .snd'): the literal tree for this field
            // recorded): clause lines of unlike shapes would only draw antt's arity complaint
            // right: function_clauses pads and cuts absurd clauses to the printed arity)
            // same position in every copattern clause, an ordinary clause exactly that long
            // self-f are printed with hidden arguments given)
            // the case binders wrap pieces rendered already: no name they mention may be reused
            // the case takes the later arguments, under the names this clause has for them
            // the empty elimination at the path type: absurd_field_at_path)
            // the field as a function: the enclosing binders up to the projection (unprinted,
            // the sub-pattern at the empty component (here p : x <ᵗ zero, which is ⊥).
            // the variable's type, as seen from here
            // their variables named as on the left-hand side), a placeholder for the
            // trailing variable and dot patterns past 'reachable' become λ binders on the right
            // tree, never here)
            // variable itself, or — the '()' standing where a live clause has a record pattern —
            // with every other argument the clause's own variable — is y's induction hypothesis
            0,
            ],
            _ => break,
            _ => false,
            _ => false,
            _ => Keep::No,
            _ => None,
            _ => None,
            _ => None,
            _ => None,
            _ => None,
            _ => return None,
            _ => return None,
            _ => return None,
            _ => return None,
            _ => true,
            _ => true,
            _ => {
            a.iter()
            a_ty: &Rc<Term>,
            absurd_path(&em, &ty(vec![def0(&unit), konst(def0(&bot))])),
            absurd_path(&em, &ty(vec![def0(&unit), konst(f_at("T.Bool.false"))])),
            absurd_path(&em, &ty(vec![def0(&unit), konst(f_at("T.Bool.true"))])),
            an: &str,
            applied = apply_endpoint(&applied, v);
            Arg {
            Arg {
            Arg {
            b.mark = declared.mark;
            b_ty: &Term,
            binders.extend(fsig0.binders.iter().cloned());
            binders.join(" "),
            binders: vec![
            bn: &str,
            break;
            c == d
            c.clone(),
            c.pats
            c.pats
            c.pats[p0 + 1..]
            call.join(" ")
            cases.push(format!(
            cases.push(format!("{pat} ↦ {}", antt::show(&body)));
            cases.push(format!("{} ({f} → {fd}) ↦ {}", lv.hub(), antt::show(&hub)));
            cl,
            cl.pats.last().map(|a| &a.value),
            cl.pats[k + 1..]
            Clause {
            Clause {
            clauses
            clauses,
            clauses_all,
            Cof::Eq(
            continue;
            continue;
            continue;
            continue;
            continue;
            continue;
            continue;
            continue;
            crate::syntax::Binder {
            crate::syntax::Sort::Lit(n) => {
            crate::syntax::Sort::Set(l) => Some((**l).clone()),
            crate::syntax::Visibility::Visible,
            cur = b.clone();
            cur = b;
            cx.pop(4);
            cx.reserved.insert(h.name.clone());
            cx.taboo.insert(level.clone());
            cx.taboo.insert(p.clone());
            d + 1,
            Defn::Data { cons, .. } => cons.is_empty().then(Vec::new),
            Defn::Function(_) => {
            Defn::Record { .. } => {
            dim_innermost(&e, 2),
            dim_innermost(&e1, 1),
            dims.reverse();
            e,
            e.2 = db::shift(&e.2, 1, 0);
            each(args, f);
            each(args, f);
            em,
            em,
            em,
            em.entry(owner)
            em.fired("short-clause");
            em.fired("written-out");
            em.hole(
            em.hole("a clause whose patterns have no antt spelling");
            em.hole("a copattern field whose clauses project again after a split");
            em.hole("a definition with no clauses");
            em.hole("an absurd clause whose left-hand side has no antt spelling");
            em.hole("an Agda postulate or builtin axiom (antt has no postulates)");
            em.hole("an ordinary clause and copattern clauses for the same left-hand side (Agda takes the first match; not translated)");
            em.hole(format!("copatterns missing the field {}", f.text));
            em.names.spellings.name(crate::names::sanitize(last))
            em.squash_definition(q, &sq_local, &sq_sig, pars, *lv, &mut scx, m)
            em.term(cl.body.as_ref().unwrap(), cx, m)
            env2.push(a.value.clone());
            Ex::Ext(bs.into_iter().flat_map(|b| b.names).collect(), a, vec![])
            Ex::Sub(..) => format!("({})", antt::show(&result)),
            extra.clear();
            f(g, args, d);
            f.contains(
            fam,
            find("T.Bool"),
            find("T.F"),
            find("T.Unit"),
            find("T.Σ"),
            find("T.Σ.snd"),
            find("T.⊥"),
            find(super::term::LSUC)?,
            for (a, l) in pas.iter().zip(pls) {
            for (j, _) in em.recursive_fields(c) {
            for (k, a) in ps.iter().enumerate() {
            for (path, x) in vars {
            for _ in 0..*k {
            for a in ps {
            for a in ps {
            for b in sig.binders.iter().take(upto) {
            for c in cs {
            for p in &cl.pats {
            for p in &cl.pats[n..] {
            for piece in [&ev_ex, &t_ex, &motive] {
            format!(
            format!(" {}", antt::braced(&levels.join(" ")))
            format!("({})", parts.join(" "))
            format!("({}).0", names[k])
            format!("({}).1", names[k])
            format!("y{}", crate::names::subscript(j + 1))
            format!("{head}\n{local} = ?")
            g.contains(
            hty = Rc::new(Term::Pi(a, x, hty));
            hty,
            hyps.push(h);
            if !by_variables {
            if !super::unlift::may_match_by_equations(em, f) {
            if (bs.iter()).all(|b| matches!(b.ty, Ex::I) && !b.implicit && !b.names.is_empty()) =>
            if c.is(super::cubical::I0) {
            if cl.pats.len() < n {
            if clauses
            if em.holes.borrow().len() > holes_before {
            if em.records.contains_key(&em.ctors[c].0) {
            if group.is_empty() {
            if is_tt(p) {
            if j == k {
            if k == 0 {
            if lb.mentions(0) {
            if let Pattern::Var(x) = &p.value
            if let Some(e) = scrutinee {
            if let Some(why) = em.clause_refused.get(q) {
            if live.is_empty() {
            if parts.len() == 1 {
            if rargs.len() != rec.npars {
            if skip == Some(j) {
            if under - 1 - idx == k {
            info,
            info: c.pats[k].info,
            info: crate::syntax::ArgInfo {
            info: crate::syntax::ArgInfo {
            info: p.info,
            info: pargs[0].info,
            info: ydoms[j].0,
            k: usize,
            let (_, npars) = em.ctors.get(c).cloned()?;
            let at_path = match group.as_slice() {
            let body = em.term(cl.body.as_ref().unwrap(), &mut cx, m);
            let body = Ex::lam(
            let body2 = rebuild(body, k - 1, a_ty, b_ty, an, bn, split_var)?;
            let by_variables = matches!(
            let c = cs
            let cl = &absurd_clause_at_arity(cl, arity);
            let ctor_locals: HashSet<&str> = em
            let cx = clause_cx_p(em, sig, cl, taboo, &[], pre).cx;
            let dim = pats.remove(p);
            let dom = crate::syntax::Arg {
            let dropped: HashSet<usize> = subs
            let ev = em.set_evidence(cl.body.as_ref().unwrap(), &dropped)?;
            let ev_ex = em.term(&ev, &mut cx, m);
            let expect: Vec<Option<String>> = cl
            let f = cx.bind("f", LocalKind::Term(None));
            let fd = cx.bind("fᴰ", LocalKind::Term(None));
            let fsig = Sig {
            let fsig0 = sig::compute(&fty, &em.lib.entries, true);
            let group: Vec<&Clause> = clauses
            let h = em.hole("an argument of this constructor is a universe level: antt has only level parameters, which a declaration binds in front. Change the Agda declaration, or write an override by hand (tools/agda2antt/README.md, \"The port tree\")");
            let h = em.hole(format!(
            let h = em.hole(format!("field {} has no entry in the dump", f.value.text));
            let h = em.hole(no_entry(c));
            let head = em.public_signature_text(&local, &sig, &mut cx, m);
            let holes_before = em.holes.borrow().len();
            let hub = em.dep_hub(
            let i = cx.bind("i", LocalKind::Dim);
            let infos: Vec<crate::syntax::ArgInfo> = c
            let k = super::unlift::root_split(em, cs)?;
            let la = level_of(em, &a.value, env)?;
            let last = c.text.rsplit('.').next().unwrap_or(&c.text);
            let lb = db::subst(&lb, 0, &[Rc::new(Term::Unknown)]);
            let lb = level_of(em, b, &env2)?;
            let lines: Vec<String> = groups
            let live0 = clauses_all.iter().find(|c| c.body.is_some());
            let live: Vec<&Clause> = group.iter().filter(|c| c.body.is_some()).collect();
            let mut args: Vec<Arg<Rc<Term>>> = (0..npars)
            let mut binders: Vec<sig::SigBinder> = sig.binders.iter().take(p0).cloned().collect();
            let mut cx = mk_cx();
            let mut env2 = env.to_vec();
            let mut hyps = HashMap::new();
            let mut live = pl;
            let mut parts = vec![c.text.to_string()];
            let mut parts = vec![name];
            let mut path = absurd_path(em, ty);
            let mut pats = c.pats.clone();
            let mut rty = Some(Rc::new(db::subst(&sig.result, 0, &sigma)));
            let mut s = "zero".to_string();
            let mut so_far = Vec::new();
            let mut target: Option<String> = None;
            let n = cl.tel.len();
            let n = cl.tel.len();
            let n = match b.slot {
            let n = sig.binders.len();
            let name = em.refer(c, m);
            let nm = level_name(&b.name, &level_names);
            let npars = em.ctors.get(c).map(|(_, n)| *n).unwrap_or(0);
            let p0 = c
            let pat = pat
            let pat = pat
            let pat = pattern(em, &cl.pats[k].value, &cx, m)?;
            let pts: Vec<Term> = cl.pats[..n]
            let r = bcx.fresh("r");
            let r = {
            let rec = em.records.get(r)?;
            let s = cx.bind("s", LocalKind::Term(None));
            let same = groups.iter().position(|g| {
            let scrutinee = clauses_all.iter().find_map(|c| {
            let sig = em.sig(c)?;
            let sig = em.sig(q).unwrap();
            let sig = em.sig(q).unwrap();
            let sigma: Vec<Rc<Term>> = pts.iter().rev().cloned().map(Rc::new).collect();
            let spoke = em.dep_spoke(
            let Term::Def(g, gargs) = &applied else { break };
            let Term::Pi(_, _, b) = &*cur else {
            let Term::Pi(_, _, b) = &*ty else { return None };
            let Term::Pi(a, x, b) = &**cur else {
            let Term::Pi(a, x, body) = &**t else {
            let text = at_path.unwrap_or_else(|| {
            let ty = &ca.tel[n - 1 - *x].ty;
            let ty = env.get(env.len().checked_sub(1 + v)?)?;
            let used = em
            let vis = super::super::cubical::vis;
            level,
            level_names.push(nm);
            lhs.join(" "),
            line.push_str(" → ");
            line.push_str(&format!("(_ : {}) → ", antt::show(&em.hole("a constructor that is erased ('@0') in Agda: antt has no such mark, and without it the constructor can be used where Agda forbids it. Take the mark out of the Agda source if it is no part of what is stated"))));
            line.push_str(&format!("({l} : {}) → ", antt::show(&h)));
            line.push_str(&p);
            lines.push(format!("{local} = ?"));
            lines.push(format!("{l} = elim {e} [ ]"));
            loop {
            lvl_i += 1;
            m,
            m,
            m,
            mark: None,
            match &*fam {
            match &*ty {
            match &*ty {
            match (p, q) {
            match (target, lhs_absurd(em, local, sig, cl, from, &cx, m)) {
            match b.slot {
            match em.unfold_once(g, gargs) {
            match same {
            match ty.as_deref() {
            matches!(&p.value, Pattern::Con(c, ps) if is_sigma_con(c) && ps.iter().any(|a| compound(&a.value, &is_sigma_con)))
            matches!(&p.value, Pattern::Con(k, ps) if is_sigma_con(k) && ps.iter().any(|a| compound(&a.value, &is_sigma_con)))
            name.clone(),
            name: "x".into(),
            name: "x".into(),
            name: name.to_string(),
            names.push(n);
            names[if h < k { h } else { h - 1 }].clone()
            names[n - 1 - *x] = Some(("o".into(), LocalKind::Proof));
            names[n - 1 - *x] = Some((nm.clone(), kind_of(&cl.tel[n - 1 - *x].ty)));
            new_names.push(
            None => "_".into(),
            None => parts.push(pattern(em, &p.value, cx, m)?),
            None => ps.iter().for_each(|a| visit_record_pats(em, &a.value, f)),
            None => Some(no_entry(con)),
            None => {
            None => {
            other => antt::show(&other),
            other => db::apply(
            other => db::apply(
            other => other.clone(),
            out.push_str(&format!("\n  pub {fname} : {}", antt::show(&h)));
            out.push_str(&format!("\n  {cname} : {}", antt::show(&h)));
            out.push_str(&format!("\n  {cname} : {}", antt::show(&h)));
            p.value = shift_pat(&p.value, 0);
            p0,
            panic!("not a function")
            pargs[2].value.clone(),
            pargs[3].value.clone(),
            parts.push((
            pats.push(dim);
            Pattern::Absurd(x) => Pattern::Var(*x),
            Pattern::Absurd(x) if *x < n => {
            Pattern::Con(_, ps) => {
            Pattern::Con(c, ps) => Pattern::Con(
            Pattern::Con(c, ps) => {
            Pattern::Con(c, ps) if is_sigma_con(c) => {
            Pattern::Con(c, ps) if is_sigma_con(c) => {
            Pattern::Dot(_) => {}
            Pattern::Dot(e) => {
            Pattern::Var(_) => false,
            Pattern::Var(_) | Pattern::Dot(_) => false,
            Pattern::Var(x) => bcx.lookup(x).map(|l| l.name.clone()),
            Pattern::Var(x) => out.push((vec![f.clone()], *x)),
            Pattern::Var(x) => {
            Pattern::Var(x) if *x < n => {
            pieces.push(format!("(_ : {})", antt::show(&em.hole(why))));
            pnames.push(
            pnames.push(
            ps.iter()
            ps.iter().all(|a| irrefutable(em, &a.value))
            q => {
            q if is_tt(q) => {}
            q,
            Rc::new(db::apply(
            Rc::new(db::shift(&pargs[1].value, 1, 0)),
            Rc::new(Term::Pi(dom, b.name.clone(), cod))
            result: nat.clone(),
            return em.hole("a copattern λ pattern with no antt spelling");
            return em.hole("projection of an unknown record");
            return Ex::Tuple(parts.into_iter().map(|(_, e)| e).collect());
            return format!("{local} = ?");
            return format!("{local} = ?");
            return format!("{local} = ?");
            return lines.join("\n");
            return lines.last().unwrap().clone();
            return None;
            return None;
            return None;
            return None;
            return None;
            return None;
            return None;
            return None;
            return None;
            return None;
            return None;
            return None;
            return None;
            return None;
            return None;
            return None;
            return None;
            return None;
            return None;
            return Some("?".into());
            return Some((r.clone(), rargs.clone()));
            rty
            rty = db::apply(&rty, &extra);
            s
            s.push('\'');
            self_args.push(None);
            selfrec,
            shared,
            sig,
            sig,
            sig,
            slot,
            Slot::Explicit => call.push(names[j].clone()),
            Slot::Explicit => Keep::Arg,
            Slot::Explicit => rhs.push(value),
            Slot::Explicit => {
            Slot::Explicit => {
            Slot::Implicit => call.push(antt::braced(&format!(
            Slot::Implicit => rhs.push(antt::braced(&format!("{} = {value}", imp_name(&bh.name)))),
            Slot::Implicit => {
            Slot::Implicit => {
            Slot::Level => Keep::Level,
            Slot::Level | Slot::Dropped => {}
            Slot::Level | Slot::Dropped => {}
            Slot::Level | Slot::Dropped => {}
            Slot::Level | Slot::Dropped => {}
            so_far
            Some((cl.pats.len(), &pnames)),
            Some((f.clone(), k + 1, infos))
            Some((nm, kind)) => cx.push(nm, kind),
            Some(b) => match b.slot {
            Some(Defn::DataCons { erased: true, .. }) => Some(
            Some(k),
            Some(l) => {
            Some(Pattern::Con(c, ps)) => is_sigma_con(c) && ps.len() == 2,
            Some(Pattern::Var(_) | Pattern::Dot(_))
            Some(Pattern::Var(_) | Pattern::Dot(_)) => true,
            Some(Pattern::Var(x)) => Some(*x),
            Some(Rc::new(Term::Pi(a.clone(), x.clone(), body2)))
            Some(Term::Def(
            Some(text) => text,
            Some(vars) => f(&vars),
            spine.push((a.clone(), x.clone()));
            split_var: &dyn Fn(&Term, usize) -> Term,
            String::new()
            super::MARKER,
            super::share::share(
            t: &Rc<Term>,
            taboo,
            taboo,
            taboo,
            taboo2.insert(l.name.clone());
            taboo_c.insert(h.name.clone());
            taken.push(a.value.clone());
            target(&Rc::new(db::shift(ty, (v + 1) as isize, 0)), args)
            Term::Con(c, a) => Term::Con(c.clone(), go_args(a)),
            Term::Con(c.clone(), args)
            Term::Def(
            Term::Def(f, a) => Term::Def(f.clone(), go_args(a)),
            Term::Def(f, args)
            Term::Def(f, args) => pty = Rc::new(em.unfold_once(f, args)?),
            Term::Def(f, args) => t = Rc::new(em.unfold_once(f, args)?),
            Term::Def(f, args) if (f.is(PATH_EQ) || f.is(CORE_PATH)) && args.len() == 4 => {
            Term::Def(f, args) if (f.is(PATHP) || f.is(CORE_PATHP)) && args.len() == 4 => {
            Term::Def(f, args) if em.is_sigma(f) => {
            Term::Def(f, args) if f == q && args.len() >= p + 1 + k => {
            Term::Lam(_, _, body) => (**body).clone(),
            Term::Lam(_, _, body) => (*body).clone(),
            Term::Lam(v, x, b) => Term::Lam(*v, x.clone(), go(b)),
            Term::Lit(l) => Term::Lit(l.clone()),
            Term::Meta(s, a) => Term::Meta(s.clone(), go_args(a)),
            Term::PatLam(cs, a) => Term::PatLam(
            Term::Pi(a, x, b) => Term::Pi(
            Term::Sort(crate::syntax::Sort::Prop(l)) => {
            Term::Sort(crate::syntax::Sort::Set(l)) => Term::Sort(crate::syntax::Sort::Set(go(l))),
            Term::Sort(s) => Term::Sort(s.clone()),
            Term::Unknown => Term::Unknown,
            Term::Var(2, vec![arg(v(0)), arg(v(1))])
            Term::Var(3, vec![arg(v(0)), arg(v(2)), arg(v(1))]) // g i y₁ y₂ with new indices
            Term::Var(i, a) => Term::Var(*i, go_args(a)),
            text.lines()
            text.push_str(&format!("let {name} = {} in ", antt::show(value)));
            ty = Rc::new(db::inst(b, &a.value));
            ty.push_str(" → ");
            ty.push_str(&p);
            ty: nat.clone(),
            ty: Rc::new(Term::Unknown),
            ty: Rc::new(Term::Unknown),
            unreachable!()
            unreachable!()
            value: Pattern::Var(0),
            value: Pattern::Var(threshold),
            value: Rc::new(db::shift(&l, -1, 1)),
            value: Rc::new(pattern_as_term(em, &p.value)?),
            value: Rc::new(Term::Var(*x, vec![])),
            value: Rc::new(Term::Var(k - 1 - j, vec![])),
            value: t,
            vec![(sg.clone(), snd.clone())]
            vec![(sg.clone(), snd.clone())]
            vec![]
            vec![vis(Rc::new(sort_level(s)?))],
            vis(at_y(&u)),
            vis(at_y(&v)),
            vis(lhs_end),
            vis(Rc::new(Term::Lam(
            vis(rhs_end),
            visit_absurd(&p.value, &mut |x| {
            visit_calls(&a.value, d, f);
            visit_calls(&a.value, d, f);
            visit_calls(b, d + 1, f);
            visit_leaves(&p.value, &mut |leaf| {
            while binders.len() <= p0 {
            while taboo_c.contains(&h.name) {
            while upto > reachable {
            while upto > sig.binders.len().min(common)
            written_out = out;
            x.clone()
            {
            {
            {
            {
            {
            |p| matches!(&p.value, Pattern::Con(k, _) if em.in_infinitary_type(k) && indexed(k)),
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            } else if !(irrefutable(&p.value)
            } else if cyclic {
            } else {
            } else {
            } else {
            } else {
            })
            })
            })
            })
            })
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
        "constructor {} has no entry in the dump: make the dumps again",
        "elim {xname} as ({}) [ {} ]",
        "self".into(),
        "x".to_string()
        "{lhs_text} = let {p} : {ty_text} = elim {scrutinee} [ ] in {p} {dim_name}"
        && !em.plans.borrow().contains_key(q)
        && !live.iter().any(|c| {
        && args.len() == 3
        && clauses
        && clauses.iter().any(|c| {
        && em.in_squashed_type(c)
        && f.is("Cubical.Foundations.Prelude.refl")
        && let Pattern::Var(x) = &clauses[0].pats[upto - 1].value
        && let Some((d, _)) = em.ctors.get(c)
        && let Some(cs) = em.exact_clauses(clauses)
        && let Some(longest) = clauses.iter().find(|c| c.pats.len() >= reachable)
        && let Some(text) = copattern_fields(
        && let Some(text) = trunc_elim(em, q, local, sig, clauses, taboo, m)
        && live.iter().all(|cl| {
        && live.iter().any(|c| c.pats.len() < reachable)
        && matches!(
        && matches!(base.cx.lookup(*x).map(|l| &l.kind), Some(LocalKind::Dim))
        && one_elim_over_infinitary(em, q, clauses)
        && sig.binders.len() == c0.pats.len()
        && sig.binders[k + 1..]
        &c.tel[n - 1 - absurd].ty,
        &cx.locals[n - 1 - absurd].name,
        &exact
        &prefix,
        &r,
        &rargs,
        &rec,
        &self,
        &self,
        (
        (0..upto)
        (body.clone(), pargs[2].value.clone(), pargs[3].value.clone())
        (levels, pieces, names)
        (Pattern::Absurd(_), Pattern::Absurd(_)) => true,
        (Pattern::Absurd(x), _) if *x < n => {
        (Pattern::Con(c, pas), Pattern::Con(d, pls)) if c == d => {
        (Pattern::Con(c, ps), Pattern::Con(d, qs)) => {
        (Pattern::Lit(a), Pattern::Lit(b)) => a == b,
        (Pattern::Proj(f), Pattern::Proj(g)) => f == g,
        (Pattern::Var(_) | Pattern::Dot(_), Pattern::Var(_) | Pattern::Dot(_)) => true,
        )
        )
        )
        )
        ) -> Option<Rc<Term>> {
        ))
        ))
        )),
        ));
        ));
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
        *em.current_data.borrow_mut() = None;
        *name = variable;
        ..selfrec
        .all(|c| match c.pats.get(k).map(|p| &p.value) {
        .all(|c| matches!(c.pats[d].value, Pattern::Proj(_)))
        .any(|c| em.calls_self_elsewhere(q, c, p0))
        .any(|w| w == "_")
        .binders
        .chain(std::iter::once(Rc::new(Term::Var(0, vec![]))))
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
        .collect::<Option<_>>()?;
        .count();
        .enumerate()
        .filter(|b| b.slot == Slot::Level)
        .filter_map(|(j, _)| match subs.get(j).map(|a| &a.value) {
        .filter_map(|p| match p.value {
        .find(|c| c.body.is_some())
        .flat_map(|b| [b.name.clone(), imp_name(&b.name)])
        .fold(sig.result.clone(), |cod, b| {
        .get(q)
        .into_iter()
        .into_iter()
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
        .lookup(n0)
        .map(|(_, n, _)| wcx.bind(n, LocalKind::Term(None)))
        .map(|(idx, t)| {
        .map(|b| match b.slot {
        .map(|c| {
        .map(|c| {
        .map(|j| Arg {
        .map(|j| Rc::new(Term::Var(j + 1, vec![])))
        .map(|l| l.name.clone())
        .map(|n| n.local.clone())
        .map(|p| pattern_as_term(em, &p.value))
        .names
        .or_else(|| clauses_all.first())?;
        .pats
        .position(|p| matches!(&p.value, Pattern::Con(c, _) if elim_con(c)))?;
        .recursive_fields(c)
        .rev()
        .split(|c: char| c.is_whitespace() || "(){}[],".contains(c))
        .unwrap_or_else(|| "x".into());
        .unwrap_or_else(|| q.text.to_string());
        // "Faces"): recursive fields, earlier constructors, compositions at the sort — never an
        // 'D p̄' as the constructors see it (no level arguments inside the declaration:
        // ('()' where the live clauses of its case have a record pattern — 'snd (injectSuc
        // ('(j : ℕ) {j : Level}').
        // ('f', how many arguments reach its matched one, and whether each argument its clauses
        // (a constructor that the dumps do not hold has no name there: its last part, as for a field)
        // (a dot leaf gets a placeholder no left-hand side binds: a later clause with a
        // (a pattern with no spelling — none is expected here, 'lhs' above printed the same
        // (Agda's parameters that are printed as indices come first. Under --erasure Agda itself
        // (an absurd pattern in a prefix binds like a variable: the clause carrying it joins
        // (and an imported name spelled 'r' is printed qualified: refer_in reads 'reserved')
        // (cover.rs) one record per prefix case: clauses whose left-hand sides before the
        // (exact_clauses answers Some only with a list that differs from Agda's own)
        // (in the taboo from here on, so that a binder INSIDE an earlier binder's type keeps off
        // (left out, 'e2 : (ℓ : Level) → E2' would be one value where Agda has one for each level)
        // (past the Π-spine the result, a path type, is taken at the dimension patterns): a
        // (share.rs) a call that stands several times in the right-hand side is bound once
        // (the local is still in scope under the old spelling, so this primes at least once)
        // (why other names are kept off a hypothesis's name is said at unlift::Hyp::name. The planner
        // a clause comes out no shorter than Agda has it.
        // a face is a term of the kernel's closed boundary grammar (docs/kernel/hits.md
        // a face like 'cong η p j' reaches the grammar as 'η (p j)'. (A face that unfolds to an
        // a placeholder in a stated signature is nothing antt would solve (and what rendering
        // a system-valued function (faces by i0/i1 patterns): inlined at its uses; as a
        // A under Γ: as a line, under Γ,i
        // also off one that Agda binds after it, which Agda lets shadow the term variable
        // and the level re-read off 'A x' (still 0 here)
        // and under Σ: Σ Unit (λ _ → F true) finds snd, Σ Unit (λ _ → F false) finds nothing
        // antt wants every clause to take the same arguments, and no clause with a body sets the
        // applied DEFINITION. Agda's libraries write faces through path combinators, which are
        // apply the endpoint to every later dimension (as Agda terms, β-reducing; refl x j ↦ x)
        // are in scope for the rest of the declaration)
        // as open_sig leaves them: implicit binders under their own names, the explicit one fresh
        // bind is visible or hidden, up to the declared type's binders and any projection pattern)
        // confirm a tuple pattern it would merely take apart (RPn.Base's isContrBoolPointedEquiv
        // constructor or a constructor line there — 'rev (λ k. merid (inl a) k) i' — takes
        // current_data is still set)
        // declaration's own.)
        // definitions whose clauses bind only variables: δ-unfold the head (boundedly) so that
        // endpoints live outside this dim: shift them under it
        // Every level parameter is written in front of the binders ('f {j} : (i : ℕ) → …'),
        // F at a constructor resolves through F's clauses: 'F true' is ⊥ itself (the empty
        // field type: {params} (r : R params) → T
        // field's empty elimination, rather than making a case of its own)
        // fields are each such an elimination.)
        // filler 'rev', itself a definition — or to Agda's hcomp with definitions left in its
        // for a case the source gives whole ('f zero hA = e ; Iso.fun (f (suc n) hA) = …')
        // i sits at index j here
        // in the telescope, entry n-1-x sees the dimension (entry n-1-xd, earlier) at x - xd - 1
        // interval expression under a line — 'sym q j' is 'q (~ j)', rendered through the
        // is known: own and imported constructors, support names)
        // it recorded is taken back)
        // item''; a label that is free, and one that is not the taken spelling, keep theirs
        // its data type's parameters from it, which the constructor term does not store
        // k = 1: (g, i, y) → (g, y, i): a swap
        // later dims will shift earlier endpoints further: done below by re-shifting
        // marks every parameter erased in a constructor's type: the mark that counts is the
        // names from the first clause's telescope, DFS; the binder is the pattern's text
        // no cases (antt discharges the empty coverage itself). (Absurd clauses behind a
        // not a one-clause function: the same term, and antt's clause compiler is not asked to
        // number here: it is the longest clause's, and the shorter ones are padded with
        // one clause binding only variables (or pairs of them) after the projection is a λ,
        // One line per clause: 'f (inl ()) ; f (inr ())' are two cases of antt's exact tree.
        // only absurd clauses: bind the absurd position as a variable and eliminate it with
        // opened under the new dimension binder, the later binder instantiated one index out,
        // over a family, stated as PathP over a (constant) line of Π types: the family is
        // parameter in scope. So a term binder keeps off ALL of the signature's level names,
        // path: eliminate the variable), 'F false' is Unit (no path either — nothing empty)
        // prefix — compares unequal to every argument: the empty text)
        // primed that name against the module's definitions and the telescope; here the whole taboo
        // printed under the snd clause (A, g, i, x); the empty domain is peeled off '⊥ → A'
        // projection have the same shape form a group — a copattern group, or ordinary clauses
        // projection — 'fst isContr⊥→A ()' — go the copattern way below: one record whose
        // reached the elaboration step limit in clause form and is admitted as a λ)
        // rebuild the Π-spine: walk k binders of f's type, replace the next, split the rest
        // so that an absurd clause finds its case rather than founding one)
        // stand-alone antt definition it would need a partial codomain by a single clause
        // the case it matches, where copattern_fields sets it aside or turns it into the
        // the constructor's type quantifies the parameters first: bind them to the data's names
        // the field's type under self: {params} (r : R params) → T, parameters instantiated
        // the frames differ: the field type is read under the fst clause (telescope A, x) and
        // the fst field, with no dimension beside its '()', keeps the plain elimination
        // the original constructor, as a definition over hub_spoke→IsSet / hub_spoke→IsGroupoid
        // the pad binder goes outermost, where no entry's type and no pattern reaches it
        // the record value, unknown here, does not decide: no path (antt is left to judge the
        // the right-hand side stands at the signature's result under this clause's patterns
        // the taken spelling is primed past the binder already called item' and the explicit
        // them as well, '(A : (j : ℕ) → Fin j → Set) {j : Level}'; they stay there: the levels
        // too: an absurd position is compatible with any shape; live clauses are grouped first
        // tubes ('p ∙ q') is still outside the grammar; those keep their hand overrides.)
        // type: the first clause is padded to the second's three patterns). Nothing is cut:
        // under (g, i, y₁, y₂): g = 3, i = 2, y₁ = 1, y₂ = 0; after: (g, y₁, y₂, i): g = 3,
        // variable itself, and will refuse it, rather than be handed a field that may be Unit)
        // variable there would print an unbound name — loud, never a wrong term)
        // variables ('T-not true () ; T-not false _ ()' over a result type that is a function
        // whichever place Agda gave it, and antt lets no term variable be spelled like a level
        // y₁ = 2, y₂ = 1, i = 0
        // {item} {item'} {free} (item'' written as a visible binder named item)
        // {zero} ())' against 'fst (injectSuc {n} (x , p))' specialized to zero — is that case's
        // Σ Bool F: the second field's type is F (fst r), empty for r = (true , _) only — which
        // Σ Unit (λ _ → ⊥): the second field is ⊥ whatever the first is — '(x).snd'
        0,
        ],
        ],
        _ => clauses_all.to_vec(),
        _ => false,
        _ => false,
        _ => false,
        _ => None,
        _ => pars,
        _ => {}
        _ => {}
        _ => {}
        _ => {}
        _ if is_tt(p) => true,
        absurd_path(em, ty).iter().map(|(_, f)| em.field_local(f)),
        antt::show(&em.term(
        antt::show(&motive),
        Arg {
        Arg,
        args: self_args,
        assert!(
        assert!(
        assert!(f.contains("\n  self-fst x = elim x [ ]\n"), "{f}");
        assert_eq!(
        assert_eq!(
        assert_eq!(
        assert_eq!(
        assert_eq!(
        assert_eq!(absurd_path(&em, &f_at("T.Bool.false")), vec![]);
        assert_eq!(absurd_path(&em, &f_at("T.Bool.true")), vec![]);
        assert_eq!(absurd_path(&em, &ty(vec![def0(&boolt), def0(&f)])), vec![]);
        assert_eq!(in_scope, ["item'''", "item'", "free", "item''"]);
        assert_eq!(labels, ["item", "item'", "free", "item''"]);
        assert_eq!(names, ["item'''", "item'", "free", "item''"]);
        b.name.clone()
        binders: sig.binders[pars..].to_vec(),
        body: None,
        c.pats
        c.pats
        c.pats
        c.pats
        c.pats
        c.pats
        c.pats.iter().any(
        c.pats.iter().any(|p| {
        c.pats.iter().position(|p| {
        c.pats.len() > p0
        c.pats[p + 1..]
        c0,
        call.push(antt::braced(&levels.join(", ")));
        cargs.extend([v(1), v(0)]);
        cases.join(" | ")
        cl.body = cl.body.as_ref().map(|b| {
        cl.pats.pop();
        cl.pats.push(crate::syntax::Arg {
        cl.pats.push(crate::syntax::Arg {
        cl.tel.insert(
        cl.tel.push(crate::syntax::Binder {
        clauses
        clauses_all,
        constructor.text
        copattern_body(&em, &q, "f", &sig, clauses, &HashSet::new(), "T")
        crate::syntax::Binder {
        cur = b.clone();
        cur = match family {
        cx.locals[base + j].name = variable.clone();
        cx.pop(sig.binders.len());
        cx.reserved.insert(r.clone());
        cx.taboo.insert(level.clone());
        cx.taboo.insert(r.clone());
        cx.taboo.insert(s.clone());
        cx0,
        cx: &mut Cx,
        cx: &mut Cx,
        db::subst(&db::shift(t, 2, d + 1), d, &[pair])
        Defn::Axiom => {
        Defn::Data { cons, .. } => data_decl(em, q, &local, em.uniform_pars(q), cons, taboo, m),
        Defn::DataCons { .. } | Defn::Prim | Defn::Error => String::new(),
        Defn::Function(clauses) => {
        Defn::Record { fields, .. } => record_decl(em, q, &local, fields, taboo, m),
        dims.push(base.cx.lookup(*x).unwrap().name.clone());
        dims.push(name);
        doms.push(a.value.clone());
        e = b.clone();
        em,
        em,
        em.ctors.get(k).is_some_and(|(owner, _)| {
        em.elim_on.borrow_mut().insert(d.clone());
        em.fired("case-tree");
        em.fired("copattern-where");
        em.fired("hole");
        em.fired("short-clause");
        em.hole("a copattern prefix with no antt spelling");
        em.hole("a left-hand-side case all of whose copattern clauses are absurd, at a result type whose record the emitter cannot read");
        em.hole("a partial element defined by face clauses (inlined where used)");
        em.hole("copattern clauses without a projection pattern");
        em.restore(&snap);
        ends.push((d, false, db::shift(&a, 1, 0)));
        ends.push((d, true, db::shift(&b, 1, 0)));
        env.push(Rc::new(Term::Unknown));
        Ex::Pi(bs, a)
        Ex::Record(lit)
        Ex::Tuple(lit.into_iter().map(|(_, e)| e).collect())
        exact = cs;
        extra.push(crate::syntax::Arg {
        faces.push((
        fam = opened?;
        fcx.reserved.extend(field_names.iter().cloned());
        fn compatible(p: &Pattern, q: &Pattern) -> bool {
        fn rebuild(
        for (a, x) in spine.into_iter().rev() {
        for (b, declared) in csig
        for (j, (p, p0)) in cl.pats.iter().zip(&c0.pats).enumerate() {
        for (j, p) in cl.pats.iter().take(p0).enumerate() {
        for (k, b) in sig.binders.iter().take(upto).enumerate() {
        for (k, pn) in par_names.iter().enumerate() {
        for (k, pn) in par_names.iter().enumerate().take(pars) {
        for (name, value) in &lets {
        for _ in 0..4 {
        for _ in 0..4 {
        for _ in 0..8 {
        for _ in 0..p {
        for a in args {
        for a in args {
        for a in rargs {
        for b in &sig.binders {
        for c in ordered {
        for cl in clauses {
        for e in ends.iter_mut().take(k - 2) {
        for f in &rec.fields {
        for h in &hyps {
        for l in &flevels {
        for level in &all_levels {
        for mut h in cplan.iter().flat_map(|cp| cp.hyps.iter().cloned()) {
        for p in &cl.pats {
        for p in cl.pats.iter_mut() {
        for p in fpieces {
        for p in pieces {
        for p in pnames {
        for v in later {
        format!(
        format!(
        format!(" {}", antt::braced(&levels.join(" ")))
        format!(" {}", antt::braced(&levels.join(" ")))
        format!(" {}", pieces.join(" "))
        format!(" {}", pieces.join(" "))
        format!("abbrev pub {}", self.signature_text(local, sig, cx, m))
        format!("abbrev {}", self.signature_text(local, sig, cx, m))
        format!("{hpre}{hhead}\n{hbody}\n\n"),
        format!("{local}{lv} : {ty}")
        format!("{} = {}", lhs.join(" "), rhs.join(" ")),
        found |= f == q
        function_clauses(em, q, local, sig, clauses, taboo, None, m),
        g: q.clone(),
        hclauses.push(c);
        holes,
        hty = Rc::new(Term::Pi(
        if !extra.is_empty() {
        if !ok {
        if !prefix_ok || !dim_ok {
        if *x < *xd && c.tel[n - 1 - x].ty.mentions(xd - x - 1) {
        if *x0 >= n0 || *x >= n {
        if a.value.mentions(j) {
        if b.slot == Slot::Level {
        if b.slot == Slot::Level {
        if cl.pats.len() != c0.pats.len() {
        if clauses
        if em.is_sigma(&fi.record) {
        if em.records.contains_key(r) {
        if fam.mentions(0) {
        if fuel == 0 {
        if group.is_empty() {
        if groups.len() > 1 {
        if j == k {
        if l.mentions(0) {
        if let (Some(e), Some(l)) = (target, lhs_absurd(em, local, sig, &cl, from, &cx, m)) {
        if let Some(lv) = em.squash_shape(c, em.ctors[c].1) {
        if let Some(Pattern::Var(x)) = cl.pats.get(*pos).map(|p| &p.value)
        if let Some(why) = why {
        if lines.is_empty() {
        if matches!(ce.defn, Defn::DataCons { erased: true, .. }) {
        if matches!(l.kind, LocalKind::Level) {
        if matches!(sig.binders.get(k).map(|b| &b.slot), Some(Slot::Level)) {
        if out.as_slice() == clauses {
        if p.info.visibility != crate::syntax::Visibility::Visible {
        if pre.is_some() {
        if raised > reachable {
        if sig.binders[j].slot != Slot::Implicit || !cx.taboo.contains(name.as_str()) {
        if splits {
        if splits {
        if squash.as_ref().is_some_and(|(s, _)| s == c) {
        info: c0.pats[k].info,
        ix.push_str(" → ");
        ix.push_str(&format!("({l} : {}) → ", antt::show(&h)));
        ix.push_str(p);
        let (bot, boolt, unit, sg, snd, f) = (
        let (family, a, b, named): (Term, Term, Term, String) = match &cur {
        let (flevels, fpieces, _) = em.open_sig(&csig, csig.binders.len(), &mut ccx, m);
        let (lets, rhs) = if has_dims {
        let (levels, pieces, _) = self.open_sig(sig, sig.binders.len(), cx, m);
        let (Pattern::Var(x) | Pattern::Absurd(x)) = &p.value else {
        let (Pattern::Var(x) | Pattern::Absurd(x)) = &p.value else {
        let (Pattern::Var(x) | Pattern::Absurd(x)) = &p.value else {
        let (Pattern::Var(x0), Pattern::Var(x)) = (&c0.pats.get(k)?.value, &c.pats[k].value) else {
        let all_levels: Vec<String> = {
        let arg = var(*x);
        let arg = |t: Rc<Term>| crate::syntax::Arg {
        let arity = clauses.iter().map(|c| c.pats.len()).max().unwrap_or(0);
        let binder = |slot, name: &str| SigBinder {
        let body = copattern_tree(
        let body_text = if nested || plain {
        let callee = |f: &QName, cs: &[Clause], binders: usize| {
        let callees: Vec<_> = callee(q, clauses, sig.binders.len()).into_iter().collect();
        let ccx = clause_cx_p(em, sig, cl, taboo, &[], pre);
        let ccx = clause_cx_ps(
        let cl = absurd_clause_at_arity(cl, arity);
        let cname = (em.names.get(c).map(|n| n.local.clone())).unwrap_or_else(|| {
        let cplan = plan
        let cx = clause_cx_p(em, sig, &cl, taboo, &[], pre).cx;
        let d = dims.len();
        let d = Rc::new(db::subst(&a.value, j, &[Rc::new(Term::Unknown)]));
        let def0 = |q: &QName| Term::Def(q.clone(), vec![]);
        let Defn::Function(clauses) = &em.entry(&q).unwrap().defn else {
        let dim_ok = matches!(c.pats[p].value, Pattern::Var(v) if n > v && is_def(&c.tel[n - 1 - v].ty, INTERVAL));
        let e = em.term(&applied, cx, m);
        let e = Term::Var(3, vec![arg(v(2)), arg(v(1)), arg(v(0))]); // g i y₁ y₂
        let e1 = Term::Var(2, vec![arg(v(1)), arg(v(0))]);
        let em = Emitter::new(&lib, &names, false);
        let em = Emitter::new(&lib, &names, false);
        let f = absurd_fields("T.F");
        let f_at = |c: &str| Term::Def(f.clone(), vec![vis(Rc::new(Term::Con(find(c), vec![])))]);
        let fe = em.entry(f)?;
        let find = |n: &str| lib.order.iter().find(|q| q.is(n)).cloned().unwrap();
        let fl = em.field_local(f);
        let fname = em.field_local(&f.value);
        let fty = em.entry(q)?.ty.clone();
        let fty: Rc<Term> = fty.clone();
        let g = absurd_fields("T.G");
        let go = |x: &Rc<Term>| Rc::new(redirect(x, q, p, k, mark, keep));
        let go_args = |a: &[Arg<Rc<Term>>]| -> Vec<Arg<Rc<Term>>> {
        let group: Vec<Clause> = clauses_all
        let h = em.hole("an index of this data type is a universe level: antt has only level parameters, which are the same for every constructor. Change the Agda declaration, or write an override by hand (tools/agda2antt/README.md, \"The port tree\")");
        let has_dims = !dims.is_empty();
        let in_scope: Vec<&str> = cx.locals.iter().map(|l| l.name.as_str()).collect();
        let infos: Vec<crate::syntax::ArgInfo> = longest.pats.iter().map(|a| a.info).collect();
        let k = ends.len();
        let konst = |t: Term| Term::Lam(crate::syntax::Visibility::Visible, "_".into(), Rc::new(t));
        let l = level_of(em, &fam, &env)?;
        let l = sort_level(s)?;
        let labels = variables_beside_labels(&sig, &mut names, &mut cx);
        let later: Vec<Rc<Term>> = ((d + 1)..n)
        let lib = Library::parse(ABSURD_FIELDS).unwrap();
        let lib = Library::parse(EMPTINESS).unwrap();
        let limit = clauses
        let lv = if levels.is_empty() {
        let mut applied = t;
        let mut c = cl.clone();
        let mut cargs: Vec<_> = (0..npars)
        let mut ccx = Cx::new(taboo.clone());
        let mut csig = super::sig::compute(&ty, &em.lib.entries, em.force_explicit);
        let mut cur = &fty;
        let mut cur = ty.clone();
        let mut cx = ccx.cx;
        let mut cx = ccx.cx;
        let mut cx = clause_cx_p(em, sig, clauses[0], taboo, shared, Some(prefix)).cx;
        let mut cx = Cx::new(taboo);
        let mut cxt = cx_self.clone();
        let mut dims: Vec<String> = Vec::new();
        let mut env: Vec<Rc<Term>> = c.tel.iter().map(|b| b.ty.clone()).collect();
        let mut fcx = Cx::new(taboo.clone());
        let mut groups: Vec<Vec<Clause>> = Vec::new();
        let mut hyps: Vec<super::unlift::Hyp> = Vec::new();
        let mut it = pnames.iter();
        let mut levels = Vec::new();
        let mut line = format!("\n  {cname} : ");
        let mut lines: Vec<String> = Vec::new();
        let mut names = Vec::new();
        let mut names: Vec<String> = Vec::new();
        let mut new_names: Vec<String> = prefix.1.to_vec();
        let mut ok = true;
        let mut ok = true;
        let mut opened: Option<Rc<Term>> = None;
        let mut parts: Vec<(String, Ex)> = Vec::new();
        let mut pieces = Vec::new();
        let mut s = base.to_string();
        let mut scx = Cx::new(taboo.clone());
        let mut spine: Vec<(Arg<Rc<Term>>, String)> = Vec::new();
        let mut taboo_c = taboo.clone();
        let mut taken: Vec<Rc<Term>> = Vec::new();
        let mut target: Option<String> = None;
        let mut text = String::new();
        let mut ty = ce.ty.clone();
        let mut ty = fe.ty.clone();
        let mut ty = String::new();
        let mut ty: Rc<Term> = fe.ty.clone();
        let mut upto = c.pats.len();
        let mut upto = cl.pats.len();
        let n = c.tel.len();
        let n = cl.tel.len();
        let name = cx.bind(&named, LocalKind::Dim);
        let name = format!("{prefix}{fl}");
        let name = if x == "_" || x.is_empty() {
        let names = Names::new(vec![]);
        let names = Names::new(vec![]);
        let nat = Rc::new(Term::Unknown);
        let nested = group.iter().any(|c| {
        let ordered = clauses
        let out: Vec<Clause> = clauses
        let pair = Rc::new(Term::Con(sigma_con.clone(), cargs));
        let Pattern::Con(c, subs) = &cl.pats[k].value else {
        let Pattern::Proj(f0) = &clauses[0].pats[d].value else {
        let plain = group.len() == 1
        let prefix_ok = c.pats[..p]
        let probe = clause_cx_p(em, sig, c0, taboo, shared, Some(prefix)).cx;
        let q = lib.order.iter().find(|x| x.is(name)).cloned().unwrap();
        let raised = clauses
        let rec = em.records[&fi.record].clone();
        let result = match result {
        let result = self.term(&sig.result, cx, m);
        let rhs = em.with_expected(rhs_ty, &mut cx, |em, cx| {
        let rhs = Ex::lam(dims.into_iter().map(LamB::Plain).collect(), rhs);
        let rhs_ty: Option<Rc<Term>> = (|| {
        let sig = em.sig(&q).unwrap();
        let sig = Sig {
        let sigma: Vec<Rc<Term>> = taken.into_iter().rev().collect();
        let Some(b) = sig.binders.get(k) else { break };
        let Some(binder) = pattern(em, &c0.pats[d].value, &probe, m) else {
        let Some(ce) = em.entry(c) else {
        let Some(fe) = em.entry(&f.value) else {
        let Some(fi) = em.fields.get(f0) else {
        let Some(info) = infos.get(cl.pats.len()).copied() else {
        let Some(l) = lhs(em, local, sig, cl, from, upto, &cx, m) else {
        let sq_local = em
        let sq_sig = em.sig(sq).unwrap();
        let t = em.term(result, cx, m);
        let t_text = antt::show(&em.term(&fty, &mut cxt, m));
        let taboo = &taboo_c;
        let taboo: HashSet<String> = ["item".to_string()].into_iter().collect();
        let target = antt::show(&em.term(&em.applied_to_params(q, &sig, pars), &mut cx, m));
        let target = path_target(em, &csig.result, &mut ccx, m);
        let Term::Def(d, args) = ty else {
        let Term::Def(r, rargs) = &rty else {
        let Term::Lam(_, _, body) = &*pargs[1].value else {
        let Term::Pi(_, _, fty) = &*ty else {
        let Term::Pi(a, _, b) = &*cur else {
        let Term::Pi(a, x, b) = &*e else {
        let Term::Sort(s) = &*cur else {
        let threshold = cl.tel.len();
        let ty = |parts: Vec<Term>| {
        let v = |i: usize| Rc::new(Term::Var(i, vec![]));
        let v = |i| vis(Rc::new(Term::Var(i, Vec::new())));
        let value = if h == k {
        let variable = cx.fresh(name);
        let vis = super::super::cubical::vis;
        let why = match em.entry(con).map(|e| &e.defn) {
        Level,
        lhs_end = Rc::new(db::apply(&lhs_end, &[vis(var(*x))]));
        line.push_str(&target);
        lines.push(format!("{l} = {text}"));
        lit.push((fl, Ex::name(name)));
        live
        LocalKind::Dim
        LocalKind::Level
        LocalKind::Proof
        LocalKind::RecordSelfAs(r.clone(), prefix.to_string()),
        LocalKind::Term(Some(ty.clone()))
        m,
        m: &str,
        m: &str,
        mapped[x0 + 1] = true;
        match &**fam {
        match &*pty {
        match &*t {
        match &a.value {
        match &em.entry(d)?.defn {
        match &p.value {
        match (&*ty, f.info.mark()) {
        match bh.slot {
        match bj.slot {
        match bj.slot {
        match bj.slot {
        match c.pats[k].value.clone() {
        match names[i].take() {
        match p {
        match p {
        match p {
        match p {
        match record_pattern_vars(em, p) {
        match s {
        match sig.binders.get(k) {
        match t {
        matches!((&cl.pats[j].value, t),
        name: q.clone(),
        names
        No,
        None => format!("{lhs_text} = {elim}"),
        omega: true,
        omega: true,
        other => other.clone(),
        out.push_str(&em.hub_spoke_ctor_lines(&target, &par_names, &cx.taboo, *lv));
        out.push_str(&line);
        overridden: false,
        p0,
        padded = live
        padded.iter().collect()
        pargs[0].clone()
        pat_terms.push(pattern_as_term(em, &p.value)?);
        pathp,
        paths: std::mem::take(&mut *em.paths.borrow_mut()),
        pats: cl
        Pattern::Absurd(_) => return None,
        Pattern::Absurd(x) => f(*x),
        Pattern::Absurd(x) => Pattern::Absurd(bump(*x)),
        Pattern::Con(_, ps) => ps.iter().for_each(|a| visit_absurd(&a.value, f)),
        Pattern::Con(_, ps) => ps.iter().for_each(|a| visit_leaves(&a.value, f)),
        Pattern::Con(_, ps) => ps.iter().for_each(|a| visit_vars(&a.value, f)),
        Pattern::Con(c, ps) => Pattern::Con(
        Pattern::Con(c, ps) => {
        Pattern::Con(c, ps) => {
        Pattern::Con(c, ps) if c.idx == u64::MAX => {
        Pattern::Con(c, ps) if em.ctors.get(c).is_some_and(|(o, _)| em.is_sigma(o)) => {
        Pattern::Dot(_) => "_".into(),
        Pattern::Dot(_) => f(None),
        Pattern::Dot(t) => (**t).clone(),
        Pattern::Dot(t) => Pattern::Dot(Rc::new(db::shift(t, 1, threshold))),
        Pattern::Lit(_) => return None,
        Pattern::Lit(crate::syntax::Literal::Nat(k)) if *k <= 64 => {
        Pattern::Lit(l) => Term::Lit(l.clone()),
        Pattern::Proj(_) => return None,
        Pattern::Proj(_) | Pattern::Absurd(_) => return None,
        Pattern::Var(_) => true,
        Pattern::Var(x) => c
        Pattern::Var(x) => f(*x),
        Pattern::Var(x) => f(Some(*x)),
        Pattern::Var(x) => match cx.lookup(*x) {
        Pattern::Var(x) => Pattern::Var(bump(*x)),
        Pattern::Var(x) => Term::Var(*x, vec![]),
        pattern_vars: std::mem::take(&mut *em.pattern_vars.borrow_mut()),
        ph.clone(),
        pnames,
        prefix: prefix.clone(),
        prefix: String::new(),
        q,
        raised
        Rc::new(db::apply(&db::shift(&pargs[1].value, 1, 0), &[vis(var(0))]))
        Rc::new(db::shift(&fam, -1, 1))
        Rc::new(db::shift(&pargs[1].value, 1, 0))
        Rc::new(Term::Lam(
        reachable
        rebuild(&fty, k, &fst_ty, &snd_ty, &an, &bn, &split_var)?
        relevant: true,
        relevant: true,
        result: sig.result.clone(),
        return (*args[2].value).clone();
        return antt::show(&t);
        return copattern_body(em, q, local, sig, clauses, taboo, m);
        return em.hole("overlapping copattern clauses");
        return em.term(clauses[0].body.as_ref().unwrap(), &mut cx, m);
        return Ex::lam(vec![LamB::Plain(binder)], body);
        return Ex::Record(parts);
        return false;
        return format!("{head} = {text}");
        return format!("{local} = ?");
        return format!("{local} = ?");
        return format!("{local} = ?");
        return format!("{local} = ?");
        return format!("{local} = ?");
        return lines.join("\n");
        return match trunc_elim(em, q, local, sig, clauses, taboo, m) {
        return None;
        return None;
        return None;
        return None;
        return None;
        return None;
        return None;
        return None;
        return None;
        return None;
        return None;
        return None;
        return None;
        return None;
        return None;
        return None;
        return None;
        return None;
        return None;
        return None;
        return None; // η-short prefix: result still a Π
        return pw;
        return split;
        return text;
        return var.to_string();
        return;
        rhs.push(antt::braced(&levels.join(", ")));
        rhs_end = Rc::new(db::apply(&rhs_end, &[vis(var(*x))]));
        rty = em.unfold_once(r, rargs)?;
        s
        self.hole(format!("a binder or field that is {mark}"))
        self.open_sig(sig, upto, cx, m)
        self.public_signature_text(local, sig, cx, m)
        self_args.push(Arg {
        self_args.push(Some(pattern(em, &p.value, &base.cx, m).unwrap_or_default()));
        sig,
        sig: &Sig,
        sig: &Sig,
        sigma[x0 + 1] = Rc::new(Term::Var(*x, vec![]));
        skipped: None,
        Some(db::subst(&l, 0, &sigma))
        Some(Defn::Data { pars, .. }) => *pars,
        Some(Defn::Function(cs)) => cs.clone(),
        Some(ty) => {
        squash_def = format!(
        String::new()
        String::new()
        String::new()
        String::new()
        String::new(),
        t => t,
        taboo,
        taboo2.insert(format!("{prefix}{}", em.field_local(f)));
        taboo2.insert(n.clone());
        tel: cl.tel.clone(),
        Term::Def(d, args) => target(&em.entry(d)?.ty, args),
        Term::Def(g, args) => {
        Term::Lam(_, _, b) => visit_calls(b, d + 1, f),
        Term::PatLam(cs, args) => {
        Term::Pi(a, _, b) => {
        Term::Pi(a, _, b) => {
        Term::Sort(_) | Term::Lit(_) | Term::Unknown => {}
        Term::Sort(s) => Some(Term::Def(
        Term::Var(_, args) | Term::Con(_, args) | Term::Meta(_, args) => each(args, f),
        Term::Var(v, args) => {
        text,
        text.push_str(&antt::show(&rhs));
        ty = result_body(&ty, &arg);
        ty.push_str(&result);
        upto
        upto -= 1;
        upto: usize,
        upto: usize,
        use crate::emit::Library;
        use crate::emit::Library;
        use crate::emit::sig::SigBinder;
        use crate::names::Names;
        use crate::names::Names;
        value: Pattern::Var(n0),
        var,
        vec![
        vec![
        visibility: crate::syntax::Visibility::Visible,
        visibility: Visibility::Hidden,
        visit_leaves(&p.value, &mut |leaf| {
        visit_leaves(&p.value, &mut |leaf| {
        visit_record_pats(em, &p.value, &mut |vars| {
        visit_vars(&c0.pats[d].value, &mut |x| {
        wh.push(body_text);
        wh.push(format!("  {name} : {t_text}"));
        while taken.contains(&s) {
        ydoms.push((a.info, name, d));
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
        } else if b.slot == Slot::Dropped
        } else if h == k + 1 {
        } else {
        } else {
        } else {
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
        })
        })
        })
        })
        })
        })();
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
        };
        };
        };
    !clauses.iter().any(|c| {
    #[derive(PartialEq, Clone, Copy)]
    #[test]
    #[test]
    #[test]
    #[test]
    (
    (!r.contains([' ', '('])).then_some(r)
    )
    )
    )
    ) -> (Vec<String>, Vec<String>, Vec<String>) {
    ) -> (Vec<String>, Vec<String>, Vec<String>) {
    ))
    ))
    ))
    ));
    );
    );
    );
    );
    );
    );
    );
    *em.current_data.borrow_mut() = None;
    *em.current_data.borrow_mut() = Some(q.clone());
    *em.current_def.borrow_mut() = None;
    *em.current_def.borrow_mut() = Some(q.clone());
    *em.self_record.borrow_mut() = None;
    *em.self_record.borrow_mut() = Some(super::SelfRecord {
    // 'snd (F A) g i ()' (Empty.Properties' isContr⊥→A); G the same over a family A : ⊥ → Set,
    // 'x' at de Bruijn index d becomes the pair (d+1 , d) of two new variables: a term under
    // ('fam' stands under Γ, i here in either case; a level never mentions i)
    // ('record @0 R': the dump shows it on the constructor alone, for which antt's record has no line)
    // ('rec₊ hB g (hub f) = … rec₊ hB g (f x) …' over ∥ A ∥ₙ, hub : (S₊ n → ∥ A ∥ₙ) → ∥ A ∥ₙ):
    // (a constructor term carries its type's parameters first, unknown, as Agda's do)
    // (an 'elim' is checked against a type, never inferred: applied to the later arguments it
    // (cover.rs) Agda's first-match clauses as the leaves of its case tree, so that every
    // (db::subst's σ[i] replaces index i)
    // (elim_on makes the module import the hub/spoke names the REWRITTEN truncation exports;
    // (Emitter::self_record, which spells 'R.f (g x̄)' as 'self-f', is set only on that path:
    // (Emitter::uniform_pars)
    // (left out, 'data OnlyZero : Level → Set' would be a type with no index)
    // (no level, no interval variable), and no clause matches a truncation's squash constructor
    // (no special case for a record with no fields: a user's is a type of its own, as in Agda.
    // (path head, level, the functions' type as a line 'λ i. (ȳ : D̄) → E', u, v)
    // (refer_in), and an explicit parameter that would print like a field is primed (antt
    // (Some("?") is a hole, with no where block written)
    // (taken before the helper is named, so that giving the helper up below takes its name
    // (the fewest patterns again: a short clause may have been brought up, above)
    // (the where block binds a name '<prefix>f' for every field f; 'prefix' is 'self-' or a
    // (unlift.rs) In a function with a plan a trailing pattern past the Π-spine that every clause
    // (unlift::Plan) the clauses of a function with a plan are not rearranged
    // (whose family cannot have come to mention i)
    // a (non-Σ) record constructor pattern binds one variable r; its variables, also those of
    // a clause shorter than that is brought up to it (live_clause_at_arity), the argument kinds
    // A clause's level parameters are its signature's, wherever Agda put them, and antt lets no
    // a component antt cannot bind in a tuple pattern: anything but a variable, a dot, or a
    // a field that calls the definition itself (structurally, on a prefix case — 'fst (f (suc
    // a function defined by case splits whose result is a path type cannot take the path's
    // a function that matches on a hub/spoke-rewritten truncation is one 'elim' (trunc.rs)
    // a later binder whose own type mentions the dimension ('(x : X i)') could not stand in
    // a library type with its own infinitary constructor exports whatever it declares, and its
    // a needless prime or qualification only. NOT covered: an own constructor declared in a
    // a path-valued function would need moving right, which this form does not do)
    // a sort's own level as a term ('Set ℓ' → ℓ, 'Set₂' → lsuc (lsuc lzero))
    // a truncation-shaped constructor (set or groupoid) is generated as hub/spoke (trunc.rs) and
    // a where-bound definition, where the name is not yet in scope: the literal tree, then
    // after the projection ('Iso.inv e (inl x) = …'), be absurd ('Iso.inv e ()'), bind the
    // Agda stores 'λ e → f w e' as 'f w', a call short of its last arguments (a section). Where
    // Agda's absurd clauses are cases antt wants spelled out: 'f … e … = elim e [ ]', padded
    // Agda's count of the parameters: the first 'pars' are printed as parameters, the rest as indices
    // an ABSURD clause can be cut to the others' arity only down to its last pattern that is
    // and only past the spine or the shortest clause), and the arity every clause that long can
    // and so is a RECURSIVE function that matches on an UNINDEXED type with an infinitary field
    // antt may make a function's match by index equations it takes no such call of the function,
    // antt wants every clause to take the same arguments: clauses longer than the shortest
    // applied to the prefix (which the printer spells through the where block's self-f,
    // are absurd ('fst isContr⊥→A ()', or a prefix case Agda's coverage left to absurd
    // back too)
    // becomes a definition after the declaration
    // bind their extra (variable) patterns on the right
    // capture the textual '(r).f' references)
    // cases
    // change: '{B : A → Type} (p : Σ A B)' determines B, '(a : A) (b : B a)' does not) and the
    // checked at f's own independently translated type, so a helper whose type came out wrong
    // clause 0 with the split position turned into a fresh variable: names for everything
    // clause form resolves such a call itself (matches §11.8), so the form is not needed; it is
    // clauses become its cases (when the shape allows; otherwise the ordinary clauses). antt's
    // clauses mix projection and ordinary left-hand sides is caught by the shape check below)
    // clauses) reads it off those — their prefixes are ordinary patterns — and each field
    // constructors reach the import list through the case patterns like any other name)
    // could never make f say something else — it would fail conversion there.)
    // defined (Emitter::self_record); a level argument (explicit in Agda, a prenex level
    // defines exactly that) are reduced first, as Agda has them (Emitter::reduce_own_redexes)
    // depends on its argument.
    // dimension redirected to the helper (a marked Meta, rendered as the name applied: fold.rs)
    // dimension; then, somewhere, a constructor
    // dimensions as clause patterns: trailing interval variables past the Π-spine move right
    // E under Γ, i, ȳ  ↦  E' under Γ, ȳ, i (the dimension innermost)
    // e)') can do so from the clause's right-hand side, where antt resolves the call, not from
    // earlier one through 'R.f (g x̄)', which Agda reduces): each field becomes 'self-f : T'
    // else, the left-hand side, the motive and the truncation type
    // Emitter::self_record), c0's prefix variables become c's at the same positions, and
    // endpoint terms with the dim index they sit at, translated later under all dims
    // every clause must have a Σ pattern, a variable or a dot there (an absurd or literal
    // every name the where block binds is taboo inside the fields' clauses
    // F : (A : Set) → Σ (⊥ → A) (λ f → (g : ⊥ → A) → f ≡ g) by 'fst (F A) ()' and
    // f's type: p Πs, then the path type (sig is sig::compute of this type — function_body's
    // field's own arguments, and project the definition itself (a later field mentioning an
    // Fields as where-bound definitions. A nominal record's (or Σ's) Agda clauses may split
    // followed by that field's clauses with the prefix and the projection left unprinted —
    // for this very definition where the definition is itself called 'self' ('self-λ₀' for a
    // forced names (a shared copattern/elim prefix) are reserved up front so that no other
    // fty's frame is [c0's telescope, self]: carry it into c's telescope — self becomes q
    // function without a plan (unlift.rs)
    // has a variable still lines the later names up; the dot itself takes no name)
    // has stays a pattern (antt takes it through the result type's unfolding); not in a function
    // helper binder h corresponds to f's binder j: h < k ↦ j = h, h ∈ {k, k+1} ↦ x's two
    // hidden or instance ones too: antt has no implicit Π type former and every type this node
    // how far each clause's trailing patterns can move right (variables and dot patterns only,
    // indexed family the ordinary clauses are printed (one_elim_over_infinitary)
    // indices and the universe
    // Inside the declaration antt reads a bare name as the field of that name, and a reference
    // is checked against is printed by term.rs with its Πs explicit, so one plain λ per
    // it has the variables past d moved up one and x itself replaced
    // it matches on a truncation constructor: one 'elim'
    // it splits inside a Σ pattern: a split helper
    // its path stated as Agda stores an elaborated ≡, 'PathP (λ i → (x : ⊥) → A x) f g'.
    // k, the rest being the motive's own Π binders
    // keep off them (an unnamed binder prints 'x': 'c : (λ _ → x) ≡ …' after a field x would
    // kept because dropping it would change the cubical port's committed modules. At an
    // later variables sit one index out), the endpoints applied
    // leaf: a single clause with no patterns left
    // level names in signature order
    // module called 'self' is spelled 'self-f' too, and so is a helper the emitter has made
    // n) e) = … f n e …', as opposed to projecting the record being defined, 'R.g (f (suc n)
    // name per variable-or-dot LEAF, so a clause with a forced '.p' where the first clause
    // named submodule, which is spelled by its last segment and never qualified.
    // names are names in scope in the output that are no Agda binders: Cx::reserved. Binders
    // names for the prefix's variables, in DFS order, from the first clause
    // names for the two components, fresh against every binder of the signature
    // nested pair of such (tuple patterns nest)
    // no variable ('choose b n ()' beside 'choose a = λ n _ → n': the absurd pattern is the
    // no-shared-implicit-name rule are decided exactly as for any signature. (The wrapper is
    // nothing else of c0's may occur
    // off all of them (as open_sig does with 'all_levels').
    // Only Agda's own ⊤ is written as Prim's 'Unit', and it never gets here: term.rs UNIT)
    // p and nothing is split, silently)
    // parameter here) is not compared
    // past the spine having moved right (the loop above) — and cut to it when longer there
    // pattern ('equivImplicitΠCod k .snd .equiv-proof f .fst .fst {x} = …')
    // pattern at a Σ type does not occur)
    // patterns past the spine (p0 > n) apply the result: only variables, as arguments
    // peel k Πs of the line (under Γ, i): domains must not mention i
    // peeled family afresh ('(x : ⊥*) → A x' at ℓ ⊔ ℓ', 'A x' at ℓ'; no cumulativity).
    // plan it is printed as it is, and antt's arity message is the residue)
    // position must be inside the Π-spine and no pattern may lie past it (dimension patterns of
    // primed `self'-`: copattern_fields)
    // primed until none of those names is taken (Emitter::invent_family): a definition 'f' of a
    // print 'λ x. x'), an imported name or constructor spelled like a field is qualified
    // prints as it would without a plan
    // projection node
    // projections, h > k+1 ↦ j = h − 1
    // reach: a clause that could go lower stops there, so that the clauses print alike (one
    // read off a clause that binds them; not in a function with a plan (unlift::Plan)
    // rebuilt with the same head: a line for PathP / _[_≡_], the bare type for _≡_ / Path
    // record patterns nested in it, are spelled '(r).f', '(r).f.g' in the body
    // recursion hands helpers their own sig but f's q, and then the spine runs out of Πs before
    // refuses the shared name). Every field's name is reserved, a later one's too: that costs
    // shape per case: only for a top-level clause list (no enclosing copattern prefix) of a
    // shorter than that is brought up to it below, live_clause_at_arity; in a function with a
    // so a call of 'q' that passes the matched one gets them back.
    // split column has a constructor in every clause and a copattern definition one prefix
    // stands under a 'let' that states its type)
    // term variable share a level parameter's spelling, so every variable of the clause keeps
    // that has a dimension there in some clause, which antt cannot take as a pattern: that one
    // the 'elim' expression names the field's hypothesis, 'hub (f → fᴰ) ↦ … fᴰ x …', and the
    // the binders the motive's body stands under: all of them or, with 'later' set, those up to
    // the call follows the HELPER's slots (an implicit of f may have become explicit there);
    // the clause the prefix names, cx0 and the record arguments come from (copattern_fields)
    // the definition's own copattern redexes inside its clauses ('g x̄ .f ȳ' where a clause
    // the family under Γ, i (a constant family is shifted under the binder)
    // the fields are rendered, keeps off them in turn.
    // the first argument position matched by a Σ pattern with a compound component
    // the helper is a local of this module too: no binder may capture it
    // the helper's clauses
    // the helper's clauses: f's with the dimension pattern last, and f's own calls past the
    // the helper's name, primed until it is free (Emitter::invent)
    // the helper's signature: f's own Π type with the k-th binder replaced by two — recomputed
    // the helper's type: Γ's Πs, ȳ's Πs, the pointwise path
    // the later arguments' names, as the left-hand side has them
    // the leading variables: the telescope's first p entries in order, in every clause; then a
    // the left-hand side's shape is read off the live clauses; a case ALL of whose clauses
    // the level of E' (under Γ, ȳ, i — must not mention i)
    // the motive takes the arguments after position k too where a recursive call varies one of
    // the opened path type, which binds the dimension anew inside: the plain clause then
    // the ordinary function path, so whatever it can spell, a field can.
    // the path type at the dimension: head, level, family as a line under one binder, ends
    // the path type's level is its family's: once binders are peeled it is read off the
    // the printed explicit prefix patterns: 'g' applied to exactly these is the record being
    // the projection's position, from the first clause that has one (a definition whose
    // the record variables' own names are reserved too (a later binder spelled 'r' would
    // the sort a Π-type ends in, at the given arguments
    // the split position
    // The where block's names are '<word>-f', one for every field f. The word is 'self',
    // the wrapper binds ȳ in a λ: only explicit ones have a spelling there
    // the wrapper clause: every binder a variable, the Σ one passed as its two projections
    // the wrapper: f x̄ = λ i ȳ. helper x̄ ȳ i
    // them: only if each is a plain variable in every clause, its binder is hidden or explicit
    // then comes out as an empty elimination through the field path below
    // third): where that is past 'reachable', the clauses with a body come up to it instead
    // through sig::compute so that which hidden binders may stay implicit (determinedness can
    // through the binders after the dimension: the family's Πs instantiated (under Γ, i the
    // through the field's own binders up to the dimension
    // to an earlier field is printed so (term.rs apply_def, at the local 'self'). So the field
    // to fst r), and F : Bool → Set by clauses — F true = ⊥, F false = Unit — whose emptiness
    // trailing interval variables of the prefix (past the Π-spine) are bound on the right
    // u ȳ, v ȳ under Γ, ȳ
    // under d binders of the body, the clause's variable x is d + x
    // variable of this clause is freshened INTO one of them (capture)
    // variables and '()' only; exactly one dimension; at least one '()'
    // variables under the copattern prefix, named in DFS order from the first clause (one
    // with 'later' set, the motive at the matched variable itself: the type of the whole 'elim'
    // with T the record's field type at this instance and the earlier fields spelled 'self-g',
    // with variables to the arity the other clauses PRINT — their trailing variable patterns
    // without the where block the name would dangle, so the literal tree prints it as written.)
    // λ in its signature). The names are noted as invented, so that a helper made later, while
    // λ node: every clause has a variable (or an irrefutable Σ-tuple of variables) here —
    // σ over the signature's binders from clause 0's patterns (k := this variable); the split
    // ⊥ (no constructors), Bool, a record Unit with no fields, Σ (record; snd's type applies B
    /// "name {ℓ…} : binders → result"
    /// (crate::syntax::ArgInfo::mark), so that antt does not admit the declaration.
    /// [`Self::signature_text`] of a definition that stands for one of Agda's: other modules may name it ('pub'),
    /// [`Self::signature_text`] of a helper that the emitter makes up: it is for its own module, and unfolds like
    /// abstract unless it says otherwise).
    /// and it unfolds everywhere, as every definition does in Agda ('abbrev': in antt a definition is
    /// Push the signature's binders into 'cx' (choosing names) and return the printed
    /// telescope pieces: (level names, binder texts "{x : A}" / "(x : A)" / "[φ]"), leaving
    /// the binders in scope so the caller can translate the result type.
    /// The copattern rendering of definition NAME of ABSURD_FIELDS.
    /// the definition that it is a part of.
    /// The hole that stands for the type of a binder or a field that has a mark
    antt::show(&ext)
    base_cl.pats[k] = crate::syntax::Arg {
    base_cl.tel.insert(
    bcx.pop(1);
    c0: &Clause,
    c0: &Clause,
    c0: &Clause,
    c: &Clause,
    ca: &Clause,
    call.extend(ys.iter().cloned());
    call.push(i.clone());
    cl
    cl
    cl.pats.iter().any(|p| go(&p.value))
    cl: &Clause,
    cl: &Clause,
    cl: &Clause,
    cl: &Clause,
    cl: &Clause,
    clause_cx_p(em, sig, cl, taboo, shared, None)
    clause_cx_ps(em, sig, cl, taboo, shared, prefix, None)
    ClauseCx { cx }
    clauses: &[&Clause],
    clauses: &[Clause],
    clauses: &[Clause],
    clauses: &[Clause],
    clauses: &[Clause],
    clauses: &[Clause],
    clauses_all: &[Clause],
    clauses_all: &[Clause],
    clauses_all: &[Clause],
    cons: &[QName],
    const ABSURD_FIELDS: &str = r#"
    const EMPTINESS: &str = r#"
    cx.pop(n);
    cx.pop(npars);
    cx.pop(pars);
    cx.pop(rest.binders.len());
    cx.reserved.extend(field_names.iter().cloned());
    cx0: &Cx,
    cx0: &Cx,
    cx: &Cx,
    cx: &Cx,
    cx: Cx,
    cx_live: &Cx,
    cx_self.push(
    d: usize,
    d: usize,
    db::apply(t, &[super::cubical::vis(v)])
    db::subst(&db::shift(e, (k + 1) as isize, k + 1), 0, &sigma)
    debug_assert!(
    Decl {
    dims.reverse();
    em.fired("pointwise");
    em.fired("split");
    em.fired("truncation");
    em.hole("copattern clauses that split on a constructor (or have a dot or literal pattern) after the projection")
    em: &Emitter<'_>,
    em: &Emitter<'_>,
    em: &Emitter<'_>,
    em: &Emitter<'_>,
    em: &Emitter<'_>,
    em: &Emitter<'_>,
    em: &Emitter<'_>,
    em: &Emitter<'_>,
    em: &Emitter<'_>,
    em: &Emitter<'_>,
    em: &Emitter<'_>,
    em: &Emitter<'_>,
    em: &Emitter<'_>,
    em: &Emitter<'_>,
    em: &Emitter<'_>,
    em: &Emitter<'_>,
    em: &Emitter<'_>,
    em: &Emitter<'_>,
    em: &Emitter<'_>,
    em: &Emitter<'_>,
    em: &Emitter<'_>,
    enum Keep {
    env.extend(ydoms.iter().map(|(_, _, d)| d.clone()));
    env.push(Rc::new(Term::Def(find(INTERVAL)?, vec![])));
    f: &mut impl FnMut(&[(Vec<QName>, usize)]),
    f: &mut impl FnMut(&QName, &[crate::syntax::Arg<Rc<Term>>], usize),
    fields: &[crate::syntax::Arg<QName>],
    fn a_wrapper_s_variable_is_primed_where_its_label_s_spelling_is_taken() {
    fn absurd_fields(name: &str) -> String {
    fn an_absurd_field_beside_a_path_dimension_eliminates_at_the_opened_path_type() {
    fn compound(p: &Pattern, is_sigma_con: &dyn Fn(&QName) -> bool) -> bool {
    fn compound(p: &Pattern, is_sigma_con: &dyn Fn(&QName) -> bool) -> bool {
    fn deabsurd(p: &Pattern) -> Pattern {
    fn go(p: &Pattern) -> bool {
    fn helper_signature_text(&self, local: &str, sig: &Sig, cx: &mut Cx, m: &str) -> String {
    fn open_sig(
    fn path(em: &Emitter<'_>, ty: &Term, fuel: usize) -> Option<Vec<(QName, QName)>> {
    fn public_signature_text(&self, local: &str, sig: &Sig, cx: &mut Cx, m: &str) -> String {
    fn redirect(t: &Term, q: &QName, p: usize, k: usize, mark: &str, keep: &[Keep]) -> Term {
    fn signature_text(&self, local: &str, sig: &Sig, cx: &mut Cx, m: &str) -> String {
    fn the_dimension_moves_innermost_past_two_binders() {
    fn the_path_to_an_empty_field_is_found_only_when_emptiness_does_not_depend_on_the_record_value()
    for (_, r) in &rec_r {
    for (_, s) in shared {
    for (a, f) in ps.iter().zip(&rec.fields) {
    for (d, hi, t) in ends {
    for (h, bh) in hsig.binders.iter().enumerate() {
    for (i, b) in cl.tel.iter().enumerate() {
    for (info, name, d) in ydoms.iter().rev() {
    for (j, bj) in hsig.binders.iter().enumerate().take(p) {
    for (j, bj) in sig.binders.iter().enumerate() {
    for (j, bj) in sig.binders.iter().enumerate() {
    for (j, name) in names.iter_mut().enumerate() {
    for (j, p) in base_cl.pats.iter().enumerate() {
    for (k, p) in cl.pats.iter().enumerate() {
    for (k, p) in cl.pats.iter().take(upto).enumerate().skip(from) {
    for (k, p) in clauses[0].pats[..p0].iter().enumerate() {
    for (k, p) in rest.iter().enumerate() {
    for (pos, nm) in shared {
    for _ in 0..4 {
    for _ in 0..6 {
    for _ in 0..6 {
    for _ in 0..p {
    for b in &sig.binders {
    for c in clauses {
    for c in cons {
    for cl in &live {
    for cl in &live {
    for cl in &live {
    for cl in clauses {
    for cl in clauses.iter().filter(|c| c.body.is_none()) {
    for f in &rec.fields {
    for f in &rec.fields {
    for f in fields {
    for j in 0..k {
    for k in 0..p0 {
    for l in &cx0.locals {
    for l in &ilevels {
    for level in &level_names {
    for n in pnames {
    for p in &c0.pats[n..p0] {
    for p in &cl.pats {
    for p in &ipieces {
    for p in &rest[..dim] {
    for p in &rest[dim + 1..] {
    for p in &rest[dim + 1..] {
    for p in base_cl.pats.iter().take(sig.binders.len()) {
    for p in clauses[0].pats[..p0].iter() {
    format!(
    format!("({var}).{}", fields.join("."))
    format!("{head} = {}", antt::show(&body))
    found
    found
    found: &mut Option<String>,
    from: usize,
    from: usize,
    fsig: &Sig,
    fty: &Rc<Term>,
    if !clauses
    if !holes.is_empty() {
    if !levels.is_empty() {
    if !levels.is_empty() {
    if !live.iter().any(|c| {
    if !ok_prefix {
    if (0..=n0).any(|j| !mapped[j] && fty.mentions(j)) {
    if b.slot != Slot::Explicit {
    if base_cl.pats.len() != sig.binders.len() || k >= sig.binders.len() {
    if clauses
    if clauses.iter().any(|c| c.pats.len() <= d) {
    if clauses.iter().any(|c| first_proj(c).is_some()) {
    if clauses.len() == 1 && clauses[0].pats.len() == d {
    if clauses_all
    if dims.is_empty()
    if dims.is_empty() {
    if em.is_sigma(owner) || ps.len() != rec.fields.len() {
    if em.plans.borrow().contains_key(q) {
    if fields.is_empty() {
    if found.is_some() {
    if hhead
    if hsig.binders.len() != n + 1 {
    if hsig.binders.len() != p + k {
    if hsig.binders[p..].iter().any(|b| b.slot != Slot::Explicit) {
    if irrefutable(em, &c0.pats[d].value)
    if is_def(ty, INTERVAL) {
    if k == 0 || clauses.iter().any(|c| c.pats.len() != p + 1 + k) {
    if let Pattern::Con(_, ps) = p {
    if let Pattern::Con(c, _) = &c0.pats[k].value
    if let Some((_, pnames)) = prefix {
    if let Some((p0, pnames)) = prefix {
    if let Some((sq, lv)) = &squash {
    if let Some(Defn::Record { con, .. }) = em.entry(q).map(|e| &e.defn) {
    if let Some(pw) = pointwise_split(em, q, local, sig, clauses, taboo, m) {
    if let Some(split) = sigma_split(em, q, local, sig, clauses, taboo, m) {
    if let Term::Def(f, args) = t
    if live.is_empty() && !clauses.iter().any(|c| first_proj(c).is_some()) {
    if live.is_empty() {
    if live.iter().any(|c| has_interval_pattern(c)) {
    if lv.mentions(0) {
    if out.as_deref().is_some_and(|text| text != "?") {
    if p0 < n {
    if pargs.len() != 4 {
    if pre.is_none()
    if pre.is_none()
    ix.push_str(&antt::show(&em.term(&rest.result, &mut cx, m)));
    labels
    let (dim, absurd) = (dim?, absurd?);
    let (fst_ty, snd_fam) = sigma_components(em, &b.ty)?;
    let (hpre, hbody) = function_body(em, q, &helper, &hsig, &hclauses, &taboo2, m);
    let (hpre, hbody) = function_body(em, q, &helper, &hsig, &hclauses, &taboo2, m);
    let (ilevels, ipieces, _) = em.open_sig(&rest, rest.binders.len(), &mut cx, m);
    let (lam_line, u, v) = if (ph.is(PATH_EQ) || ph.is(CORE_PATH)) && pargs.len() == 4 {
    let (levels, _, mut names) = em.open_sig(sig, n, &mut wcx, m);
    let (levels, _, mut names) = em.open_sig(sig, p, &mut wcx, m);
    let (levels, mut pieces, par_names) = em.open_sig(&sig, npars, &mut cx, m);
    let (levels, pieces, par_names) = em.open_sig(&sig, pars, &mut cx, m);
    let (mut lhs_end, mut rhs_end) = (pargs[2].value.clone(), pargs[3].value.clone());
    let (owner, _) = em.ctors.get(c)?;
    let (Pattern::Con(c, subs), Some(body)) = (&cl.pats[k].value, &cl.body) else {
    let (r, _) = name.strip_prefix('(')?.split_once(").")?;
    let (r, rargs) = record_at_lhs(em, sig, c0, p0)?;
    let _ = em;
    let absurd_need = |c: &Clause| -> usize {
    let absurd_only: Vec<&Clause> = clauses_all.iter().collect();
    let agda_pars = match em.entry(q).map(|e| &e.defn) {
    let an = fresh_in(&format!("{base}₁"), &taken);
    let arity = reachable.min(common);
    let at_y = |t: &Rc<Term>| Rc::new(db::apply(&db::shift(t, k as isize, 0), &yvars));
    let b = sig.binders.get(k)?;
    let base = clause_cx(em, sig, &base_cl, taboo, &[]);
    let base = clause_cx(em, sig, clauses[0], taboo, &[]);
    let base = cx.locals.len() - names.len();
    let base = em.term(&cur, cx, m);
    let base = if b.name == "_" || b.name.is_empty() {
    let binders: Vec<String> = std::iter::once(i).chain(ys).collect();
    let bn = fresh_in(&format!("{base}₂"), &taken2);
    let body = copattern_tree(em, sig, &live, p0, &[], (p0, &pnames), taboo, m);
    let body = Ex::lam(dims.into_iter().map(LamB::Plain).collect(), body);
    let bump = |x: usize| if x >= threshold { x + 1 } else { x };
    let c0 = *live.first()?;
    let c0 = *live.first()?;
    let c0 = clauses[0];
    let c0 = clauses_all
    let cl2 = Clause {
    let clauses = if live.is_empty() { &absurd_only } else { &live };
    let clauses: &[Clause] = if pre.is_none()
    let clauses: &[Clause] = {
    let clauses_all: &[Clause] = &reduced;
    let common = live.iter().map(|c| c.pats.len()).min().unwrap_or(0);
    let common = live.iter().map(|c| c.pats.len()).min().unwrap_or(0);
    let core = Rc::new(Term::Def(
    let dependent = ph.is(PATHP) || ph.is(CORE_PATHP);
    let dim_name = cx.lookup(*xd)?.name.clone();
    let e = &em.lib.entries[q];
    let e2 = dim_innermost(&e, k);
    let each = |args: &[crate::syntax::Arg<Rc<Term>>], f: &mut _| {
    let elim = format!(
    let elim_con = |c: &QName| em.in_squashed_type(c) || em.in_infinitary_type(c);
    let exact;
    let ext = Ex::Ext(dims, Box::new(base), faces);
    let fam_arg = if dependent {
    let fam_at = |fam: &Rc<Term>| -> Term {
    let field_names: Vec<String> = fields.iter().map(|f| em.field_local(&f.value)).collect();
    let fields: Vec<String> = path.collect();
    let fields: Vec<usize> = em
    let find = |n: &str| em.lib.order.iter().find(|x| x.is(n)).cloned();
    let find = |t: &str| em.lib.order.iter().find(|x| x.is(t)).cloned();
    let first_proj = |c: &Clause| {
    let fresh_in = |base: &str, taken: &HashSet<String>| {
    let from = pre.map_or(0, |(p, _)| p + 1);
    let fty = em.entry(q)?.ty.clone();
    let hclauses: Vec<Clause> = clauses
    let helper = em.invent(Emitter::primed(&format!("{local}-pointwise")), taboo, true);
    let helper = em.invent(Emitter::primed(&format!("{local}-split")), taboo, true);
    let hhead = em.helper_signature_text(&helper, &hsig, &mut hcx, m);
    let hhead = em.helper_signature_text(&helper, &hsig, &mut hcx, m);
    let hidden = ArgInfo {
    let holes = em.holes.borrow().clone();
    let hsig = super::sig::compute(&hty, &em.lib.entries, em.force_explicit);
    let hsig = super::sig::compute(&hty, &em.lib.entries, em.force_explicit);
    let hty: Rc<Term> = {
    let i = wcx.bind("i", LocalKind::Dim);
    let indexed = |k: &QName| {
    let irrefutable = |p: &Pattern| matches!(p, Pattern::Var(_) | Pattern::Dot(_));
    let is_dimension = |c: &Clause, p: &Pattern| match p {
    let is_sigma_con = |c: &QName| em.ctors.get(c).is_some_and(|(o, _)| em.is_sigma(o));
    let is_sigma_con = |c: &QName| em.ctors.get(c).is_some_and(|(o, _)| em.is_sigma(o));
    let k = c0
    let k = c0.pats.len().checked_sub(p + 1)?;
    let k = clauses.iter().find_map(|c| {
    let keep: Vec<Keep> = hsig.binders[..p]
    let keeps_past_spine = plan.is_some()
    let labels = names.to_vec();
    let labels = variables_beside_labels(sig, &mut names, &mut wcx);
    let labels = variables_beside_labels(sig, &mut names, &mut wcx);
    let later = live.iter().any(|cl| varies_a_later_argument(em, q, k, cl))
    let later_names: Vec<String> = base_cl.pats[under..]
    let level = if rest.len() > dim + 1 {
    let lhs_text = lhs(em, local, sig, &base_cl, 0, base_cl.pats.len(), &bcx, m)?;
    let lhs_text = lhs_absurd(em, name, fsig, c, p0 + 1, &cx, m)?;
    let lit = if em.is_sigma(r) {
    let live: Vec<&Clause> = clauses.iter().filter(|c| c.body.is_some()).collect();
    let live: Vec<&Clause> = clauses.iter().filter(|c| c.body.is_some()).collect();
    let live: Vec<&Clause> = clauses.iter().filter(|c| c.body.is_some()).collect();
    let live: Vec<&Clause> = clauses_all.iter().filter(|c| c.body.is_some()).collect();
    let live: Vec<&Clause> = if plan.is_none()
    let local = em
    let lowest = |c: &Clause| -> usize {
    let lv = db::subst(&lv, 0, &[Rc::new(Term::Unknown)]);
    let lv = if levels.is_empty() {
    let lv = if levels.is_empty() {
    let lv = level_of(em, &e2, &env)?;
    let mark = format!("{}{nlev}:{helper}", super::fold::MARK);
    let members: Vec<String> = rec.fields.iter().map(|f| em.field_local(f)).collect();
    let mk_cx = || Cx::new(taboo.clone());
    let motive = Ex::lam(vec![LamB::Plain(tname)], motive_body);
    let motive_body = em.term(&db::subst(&motive_ty, 0, &sigma_t), &mut bcx, m);
    let motive_ty = sig.binders[under..]
    let mut absurd: Option<usize> = None; // telescope index (de Bruijn) of the first '()'
    let mut base_cl = c0.clone();
    let mut bcx = base.cx.clone();
    let mut call = vec![helper.clone()];
    let mut cases: Vec<String> = Vec::new();
    let mut cl = cl.clone();
    let mut cl = cl.clone();
    let mut cur = fty.clone();
    let mut cur: Term = (**result).clone();
    let mut cx = clause_cx_p(em, fsig, c, taboo, &[], Some((p0, pnames))).cx;
    let mut cx = Cx::new(taboo.clone());
    let mut cx = Cx::new(taboo.clone());
    let mut cx = Cx::new(taboo.clone());
    let mut cx_self = cx0.clone();
    let mut dim: Option<usize> = None; // position in 'rest'
    let mut dims: Vec<String> = Vec::new();
    let mut dims: Vec<String> = Vec::new();
    let mut doms: Vec<Rc<Term>> = Vec::new(); // binder types passed, outermost first
    let mut e = lam_line.clone(); // under Γ, i, ȳ<j
    let mut ends: Vec<(usize, bool, Term)> = Vec::new();
    let mut env: Vec<Rc<Term>> = doms.clone();
    let mut extra: Vec<crate::syntax::Arg<Rc<Term>>> = Vec::new();
    let mut faces: Vec<(Cof, Ex)> = Vec::new();
    let mut fam: Rc<Term> = if dependent {
    let mut found = false;
    let mut found = false;
    let mut hclauses: Vec<Clause> = Vec::new();
    let mut hcx = Cx::new(taboo2.clone());
    let mut hcx = Cx::new(taboo2.clone());
    let mut hty = core;
    let mut ix = String::new();
    let mut level_names: Vec<String> = Vec::new();
    let mut lhs = vec![local.to_string()];
    let mut lhs = vec![local.to_string()];
    let mut lines = Vec::new();
    let mut lit: Vec<(String, Ex)> = Vec::new();
    let mut lvl_i = 0;
    let mut mapped = vec![false; n0 + 1];
    let mut names: Vec<Option<(String, LocalKind)>> = vec![None; n];
    let mut out = format!("pub data {local}{lv}{ps} : {ix} where");
    let mut out = format!("pub record {local}{lv}{ps} : {univ} where");
    let mut out = Vec::new();
    let mut parts = vec![local.to_string()];
    let mut pat_terms: Vec<Term> = Vec::new();
    let mut pnames: Vec<String> = Vec::new();
    let mut pnames: Vec<String> = Vec::new();
    let mut pty = ty?;
    let mut rec_r: Vec<(usize, String)> = Vec::new();
    let mut rhs = vec![helper.clone()];
    let mut rty = db::subst(&sig.result, 0, &sigma);
    let mut self_args: Vec<Arg<Rc<Term>>> = Vec::new();
    let mut self_args: Vec<Option<String>> = Vec::new();
    let mut sigma: Vec<Rc<Term>> = (0..=n0).map(|_| Rc::new(Term::Unknown)).collect();
    let mut squash_def = String::new();
    let mut t = ty.clone();
    let mut taboo2 = taboo.clone();
    let mut taboo2 = taboo.clone();
    let mut taboo2 = taboo.clone();
    let mut taken2 = taken.clone();
    let mut ty: Option<Rc<Term>> = Some(Rc::new(db::subst(fty, 0, &sigma)));
    let mut upto = p0;
    let mut wcx = Cx::new(taboo2);
    let mut wcx = Cx::new(taboo2);
    let mut wh: Vec<String> = Vec::new();
    let mut ydoms: Vec<(ArgInfo, String, Rc<Term>)> = Vec::new(); // under Γ, ȳ<j (i removed)
    let n = c.tel.len();
    let n = cl.tel.len();
    let n = dims.len();
    let n = sig.binders.len();
    let n = sig.binders.len();
    let n0 = base_cl.tel.len();
    let n0 = c0.tel.len();
    let nlev = hsig.binders[..p]
    let npars = em.ctors.get(&sigma_con).map_or(0, |(_, n)| *n);
    let npars = sig.binders.len();
    let ok_prefix = clauses.iter().all(|c| {
    let out = copattern_fields_body(
    let own = |j: usize, t: &Term, d: usize| {
    let own: Vec<Clause> = match em.entry(q).map(|e| &e.defn) {
    let p = cx.fresh("p");
    let p = sig.binders.len();
    let padded: Vec<Clause>;
    let pat_terms: Vec<Term> = c0.pats[..n]
    let path_ty = Term::Def(
    let pathp = find(PATHP).or_else(|| find(CORE_PATHP))?;
    let Pattern::Con(c, ps) = p else {
    let Pattern::Var(xd) = &rest[dim].value else {
    let plan = em.plans.borrow().get(q).cloned();
    let prefix = em.invent_family(Emitter::primed("self"), &members, taboo);
    let ps = if pieces.is_empty() {
    let ps = if pieces.is_empty() {
    let reachable = if plan.is_none() && splits {
    let reachable = live.iter().map(|c| lowest(c)).max().unwrap_or(0);
    let rec = em.records.get(&r)?.clone();
    let rec = em.records.get(owner)?;
    let reduced: Vec<Clause> = clauses_all
    let rest = c.pats.get(p0 + 1..)?;
    let rest = Sig {
    let scrutinee = absurd_scrutinee(
    let selfrec = super::SelfRecord {
    let sig = em.sig(q).unwrap();
    let sig = em.sig(q).unwrap();
    let sigma: Vec<Rc<Term>> = (0..k)
    let sigma: Vec<Rc<Term>> = pat_terms.iter().rev().cloned().map(Rc::new).collect();
    let sigma_con = em.sigma_con()?;
    let sigma_t: Vec<Rc<Term>> = sigma_upto(under, Some(Term::Var(0, vec![])))
    let sigma_upto = |upto: usize, with_k: Option<Term>| -> Vec<Rc<Term>> {
    let snap = em.snapshot();
    let snd_ty = fam_at(&snd_fam);
    let Some(head) = lhs(em, local, sig, clauses[0], 0, upto, &base.cx, m) else {
    let Some(p0) = clauses.iter().find_map(|c| {
    let sort_level = |s: &crate::syntax::Sort| -> Option<Term> {
    let split_var = |t: &Term, d: usize| -> Term {
    let splits = live.iter().any(|c| {
    let splits_inside = clauses.iter().any(|c| {
    let squash = em.squash_of(q);
    let squashed = clauses.iter().any(|c| {
    let t_ex = em.term(&t_term, &mut bcx, m);
    let t_term = db::subst(&sig.binders[k].ty, 0, &sigma_upto(k, None));
    let taken: HashSet<String> = sig
    let target = |ty: &Rc<Term>, args: &[crate::syntax::Arg<Rc<Term>>]| -> Option<Term> {
    let Term::Def(ph, pargs) = &*cur else {
    let Term::Def(ph, pargs) = &*pty else {
    let text = match &e.defn {
    let tname = bcx.bind("t", LocalKind::Term(None));
    let ty_text = antt::show(&em.term(&path_ty, &mut cx, m));
    let under = if later { k + 1 } else { sig.binders.len() };
    let univ = antt::show(&em.term(&sig.result, &mut cx, m));
    let var = |x: usize| Rc::new(Term::Var(x, vec![]));
    let vis = super::cubical::vis;
    let visible = crate::syntax::ArgInfo {
    let whole_ty = later.then(|| {
    let written_out: Vec<Clause>;
    let xname = bcx
    let ys: Vec<String> = ydoms
    let yvars: Vec<Arg<Rc<Term>>> = (0..k)
    lhs(em, local, sig, &cl2, from, cl2.pats.len(), cx, m)
    lines.join("\n")
    local: &str,
    local: &str,
    local: &str,
    local: &str,
    local: &str,
    local: &str,
    local: &str,
    local: &str,
    local: &str,
    local: &str,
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
    m: &str,
    m: &str,
    mapped[0] = true;
    match (p, q) {
    match (pa, pl) {
    match p {
    match p {
    match p {
    match p {
    match p {
    match t {
    match t {
    match t {
    matches!(p, Pattern::Con(c, ps) if c.is(super::term::TT) && ps.is_empty())
    n: usize,
    name: &str,
    None
    None
    out
    out
    out + &squash_def
    p0: usize,
    p0: usize,
    p0: usize,
    p0: usize,
    p: &Pattern,
    p: &Pattern,
    pa: &Pattern,
    pars: usize,
    path(em, ty, 16).unwrap_or_default()
    pl: &Pattern,
    pnames: &[String],
    pnames: &[String],
    pnames: &[String],
    pre: Option<(usize, &[String])>,
    prefix: &str,
    prefix: (usize, &[String]),
    prefix: Option<(usize, &[String])>,
    prefix: Option<(usize, &[String])>,
    projected(
    pub fn open_sig_pub(
    pub fn signature_text_pub(&self, local: &str, sig: &Sig, cx: &mut Cx, m: &str) -> String {
    pub(super) fn marked(&self, mark: &str) -> Ex {
    q: &QName,
    q: &QName,
    q: &QName,
    q: &QName,
    q: &QName,
    q: &QName,
    q: &QName,
    q: &QName,
    q: &QName,
    q: &QName,
    q: &QName,
    r: &QName,
    rargs: &[crate::syntax::Arg<Rc<Term>>],
    rec: &super::RecordInfo,
    selfrec: super::SelfRecord,
    shared: &[(usize, String)],
    shared: &[(usize, String)],
    shared: &[(usize, String)],
    shared: &[(usize, String)],
    sig: &Sig,
    sig: &Sig,
    sig: &Sig,
    sig: &Sig,
    sig: &Sig,
    sig: &Sig,
    sig: &Sig,
    sig: &Sig,
    sig: &Sig,
    sig: &Sig,
    sig: &Sig,
    sig: &Sig,
    sig: &Sig,
    sig: &Sig,
    sig: &Sig,
    sigma[0] = Rc::new(Term::Def(q.clone(), self_args));
    skip: Option<usize>,
    Some((
    Some((
    Some(format!(
    Some(format!("{}\n  where\n{}", antt::show(&lit), wh.join("\n")))
    Some(match p {
    Some(match p {
    Some(match whole_ty {
    Some(out)
    Some(parts.join(" "))
    splits_inside || squashed
    t: &Term,
    taboo2.insert(helper.clone());
    taboo2.insert(helper.clone());
    taboo: &HashSet<String>,
    taboo: &HashSet<String>,
    taboo: &HashSet<String>,
    taboo: &HashSet<String>,
    taboo: &HashSet<String>,
    taboo: &HashSet<String>,
    taboo: &HashSet<String>,
    taboo: &HashSet<String>,
    taboo: &HashSet<String>,
    taboo: &HashSet<String>,
    taboo: &HashSet<String>,
    taboo: &HashSet<String>,
    taboo: &HashSet<String>,
    taboo: &HashSet<String>,
    taboo: &HashSet<String>,
    taken2.insert(an.clone());
    upto: usize,
    use crate::syntax::Arg;
    use crate::syntax::{Arg, ArgInfo, Visibility};
    use crate::syntax::{Arg, ArgInfo, Visibility};
    use crate::syntax::{Arg, Binder};
    use super::*;
    use super::cubical::vis;
    use super::cubical::vis;
    use super::cubical::vis;
    visit_absurd(p, &mut |_| found = true);
    visit_calls(body, 0, &mut |f, args, d| {
    while cl.pats.len() < arity {
    while cl.pats.len() < arity {
    while cl.pats.len() > arity
    while upto > sig.binders.len()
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
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    } else if (ph.is(PATHP) || ph.is(CORE_PATHP)) && pargs.len() == 4 {
    } else if is_def(ty, LEVEL) {
    } else if matches!(&**ty, Term::Def(f, _) if f.is(ISONE)) {
    } else {
    } else {
    } else {
    } else {
    } else {
    } else {
    } else {
    } else {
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
    }) && clauses.iter().any(|c| {
    }) else {
    }) {
    });
    });
    });
    });
    });
    });
    });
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
"
"#;
"#;
#[cfg(test)]
(entry ["T.Bool" 2 9] (type (sort (set (def ["Agda.Primitive.lzero" 30 10880583612240331187])))) (data 0 ["T.Bool.true" 3 9] ["T.Bool.false" 4 9]) (fixity non unrelated))
(entry ["T.Bool.false" 4 9] (type (def ["T.Bool" 2 9])) (data-cons ["T.Bool" 2 9] ω) (fixity non unrelated))
(entry ["T.Bool.true" 3 9] (type (def ["T.Bool" 2 9])) (data-cons ["T.Bool" 2 9] ω) (fixity non unrelated))
(entry ["T.F" 11 9] (type (pi vrw "b" (def ["T.Bool" 2 9]) (sort (set (def ["Agda.Primitive.lzero" 30 10880583612240331187]))))) (function (clause (tel) (pats (arg vrw (pcon ["T.Bool.true" 3 9]))) (def ["T.⊥" 1 9])) (clause (tel) (pats (arg vrw (pcon ["T.Bool.false" 4 9]))) (def ["T.Unit" 5 9]))) (fixity non unrelated))
(entry ["T.F" 20 9] (type (pi vrw "A" (sort (set (def ["Agda.Primitive.lzero" 30 10880583612240331187]))) (def ["T.Σ" 7 9] (arg vrw (pi vrw "_" (def ["T.⊥" 1 9]) (var 1))) (arg vrw (lam v "f" (pi vrw "g" (pi vrw "_" (def ["T.⊥" 1 9]) (var 2)) (def ["Agda.Builtin.Cubical.Path._≡_" 12 15786302266282204606] (arg hrw (def ["Agda.Primitive.lzero" 30 10880583612240331187])) (arg hrw (pi vrw "_" (def ["T.⊥" 1 9]) (var 3))) (arg vrw (var 1)) (arg vrw (var 0))))))))) (function (absurd-clause (tel (b "A" vrw (sort (set (def ["Agda.Primitive.lzero" 30 10880583612240331187])))) (b "x" vrw (def ["T.⊥" 1 9]))) (pats (arg vrw (pvar 1)) (arg vrw (pproj ["T.Σ.fst" 9 9])) (arg vrw (pabsurd 0)))) (absurd-clause (tel (b "A" vrw (sort (set (def ["Agda.Primitive.lzero" 30 10880583612240331187])))) (b "g" vrw (pi vrw "_" (def ["T.⊥" 1 9]) (var 1))) (b "i" vrw (def ["Agda.Primitive.Cubical.I" 7 17266683046914518736])) (b "x" vrw (def ["T.⊥" 1 9]))) (pats (arg vrw (pvar 3)) (arg vrw (pproj ["T.Σ.snd" 10 9])) (arg vrw (pvar 2)) (arg vrw (pvar 1)) (arg vrw (pabsurd 0))))) (fixity non unrelated))
(entry ["T.G" 21 9] (type (pi vrw "A" (pi vrw "_" (def ["T.⊥" 1 9]) (sort (set (def ["Agda.Primitive.lzero" 30 10880583612240331187])))) (def ["T.Σ" 7 9] (arg vrw (pi vrw "x" (def ["T.⊥" 1 9]) (var 1 (arg vrw (var 0))))) (arg vrw (lam v "f" (pi vrw "g" (pi vrw "x" (def ["T.⊥" 1 9]) (var 2 (arg vrw (var 0)))) (def ["Agda.Primitive.Cubical.PathP" 110 17266683046914518736] (arg hrw (def ["Agda.Primitive.lzero" 30 10880583612240331187])) (arg vrw (lam v "i" (pi vrw "x" (def ["T.⊥" 1 9]) (var 4 (arg vrw (var 0)))))) (arg vrw (var 1)) (arg vrw (var 0))))))))) (function (absurd-clause (tel (b "A" vrw (pi vrw "_" (def ["T.⊥" 1 9]) (sort (set (def ["Agda.Primitive.lzero" 30 10880583612240331187]))))) (b "x" vrw (def ["T.⊥" 1 9]))) (pats (arg vrw (pvar 1)) (arg vrw (pproj ["T.Σ.fst" 9 9])) (arg vrw (pabsurd 0)))) (absurd-clause (tel (b "A" vrw (pi vrw "_" (def ["T.⊥" 1 9]) (sort (set (def ["Agda.Primitive.lzero" 30 10880583612240331187]))))) (b "g" vrw (pi vrw "x" (def ["T.⊥" 1 9]) (var 1 (arg vrw (var 0))))) (b "i" vrw (def ["Agda.Primitive.Cubical.I" 7 17266683046914518736])) (b "x" vrw (def ["T.⊥" 1 9]))) (pats (arg vrw (pvar 3)) (arg vrw (pproj ["T.Σ.snd" 10 9])) (arg vrw (pvar 2)) (arg vrw (pvar 1)) (arg vrw (pabsurd 0))))) (fixity non unrelated))
(entry ["T.Unit" 5 9] (type (sort (set (def ["Agda.Primitive.lzero" 30 10880583612240331187])))) (record ["T.Unit.tt" 6 9]) (fixity non unrelated))
(entry ["T.Unit.tt" 6 9] (type (def ["T.Unit" 5 9])) (data-cons ["T.Unit" 5 9] ω) (fixity non unrelated))
(entry ["T.Σ" 7 9] (type (pi vrw "A" (sort (set (def ["Agda.Primitive.lzero" 30 10880583612240331187]))) (pi vrw "B" (pi vrw "_" (var 0) (sort (set (def ["Agda.Primitive.lzero" 30 10880583612240331187])))) (sort (set (def ["Agda.Primitive.lzero" 30 10880583612240331187])))))) (record ["T.Σ._,_" 8 9] (field vrw ["T.Σ.fst" 9 9]) (field vrw ["T.Σ.snd" 10 9])) (fixity non unrelated))
(entry ["T.Σ" 7 9] (type (pi vrw "A" (sort (set (def ["Agda.Primitive.lzero" 30 10880583612240331187]))) (pi vrw "B" (pi vrw "_" (var 0) (sort (set (def ["Agda.Primitive.lzero" 30 10880583612240331187])))) (sort (set (def ["Agda.Primitive.lzero" 30 10880583612240331187])))))) (record ["T.Σ._,_" 8 9] (field vrw ["T.Σ.fst" 9 9]) (field vrw ["T.Σ.snd" 10 9])) (fixity non unrelated))
(entry ["T.Σ._,_" 8 9] (type (pi hrw "A" (sort (set (def ["Agda.Primitive.lzero" 30 10880583612240331187]))) (pi hrw "B" (pi vrw "_" (var 0) (sort (set (def ["Agda.Primitive.lzero" 30 10880583612240331187])))) (pi vrw "a" (var 1) (pi vrw "b" (var 1 (arg vrw (var 0))) (def ["T.Σ" 7 9] (arg vrw (var 3)) (arg vrw (var 2)))))))) (data-cons ["T.Σ" 7 9] ω) (fixity non unrelated))
(entry ["T.Σ._,_" 8 9] (type (pi hrw "A" (sort (set (def ["Agda.Primitive.lzero" 30 10880583612240331187]))) (pi hrw "B" (pi vrw "_" (var 0) (sort (set (def ["Agda.Primitive.lzero" 30 10880583612240331187])))) (pi vrw "a" (var 1) (pi vrw "b" (var 1 (arg vrw (var 0))) (def ["T.Σ" 7 9] (arg vrw (var 3)) (arg vrw (var 2)))))))) (data-cons ["T.Σ" 7 9] ω) (fixity non unrelated))
(entry ["T.Σ.fst" 9 9] (type (pi hrw "A" (sort (set (def ["Agda.Primitive.lzero" 30 10880583612240331187]))) (pi hrw "B" (pi vrw "_" (var 0) (sort (set (def ["Agda.Primitive.lzero" 30 10880583612240331187])))) (pi vrw "r" (def ["T.Σ" 7 9] (arg vrw (var 1)) (arg vrw (var 0))) (var 2))))) (axiom) (fixity non unrelated))
(entry ["T.Σ.fst" 9 9] (type (pi hrw "A" (sort (set (def ["Agda.Primitive.lzero" 30 10880583612240331187]))) (pi hrw "B" (pi vrw "_" (var 0) (sort (set (def ["Agda.Primitive.lzero" 30 10880583612240331187])))) (pi vrw "r" (def ["T.Σ" 7 9] (arg vrw (var 1)) (arg vrw (var 0))) (var 2))))) (axiom) (fixity non unrelated))
(entry ["T.Σ.snd" 10 9] (type (pi hrw "A" (sort (set (def ["Agda.Primitive.lzero" 30 10880583612240331187]))) (pi hrw "B" (pi vrw "_" (var 0) (sort (set (def ["Agda.Primitive.lzero" 30 10880583612240331187])))) (pi vrw "r" (def ["T.Σ" 7 9] (arg vrw (var 1)) (arg vrw (var 0))) (var 1 (arg vrw (def ["T.Σ.fst" 9 9] (arg hrw (var 2)) (arg hrw (var 1)) (arg vrw (var 0))))))))) (axiom) (fixity non unrelated))
(entry ["T.Σ.snd" 10 9] (type (pi hrw "A" (sort (set (def ["Agda.Primitive.lzero" 30 10880583612240331187]))) (pi hrw "B" (pi vrw "_" (var 0) (sort (set (def ["Agda.Primitive.lzero" 30 10880583612240331187])))) (pi vrw "r" (def ["T.Σ" 7 9] (arg vrw (var 1)) (arg vrw (var 0))) (var 1 (arg vrw (def ["T.Σ.fst" 9 9] (arg hrw (var 2)) (arg hrw (var 1)) (arg vrw (var 0))))))))) (axiom) (fixity non unrelated))
(entry ["T.⊥" 1 9] (type (sort (set (def ["Agda.Primitive.lzero" 30 10880583612240331187])))) (data 0) (fixity non unrelated))
(entry ["T.⊥" 1 9] (type (sort (set (def ["Agda.Primitive.lzero" 30 10880583612240331187])))) (data 0) (fixity non unrelated))
) -> (String, String) {
) -> ClauseCx {
) -> ClauseCx {
) -> ClauseCx {
) -> Ex {
) -> Option<(QName, Vec<crate::syntax::Arg<Rc<Term>>>)> {
) -> Option<(String, String)> {
) -> Option<(String, String)> {
) -> Option<String> {
) -> Option<String> {
) -> Option<String> {
) -> Option<String> {
) -> Option<String> {
) -> Option<String> {
) -> Option<Vec<(Vec<QName>, usize)>> {
) -> String {
) -> String {
) -> String {
) -> String {
) {
) {
) {
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! Declarations: functions (clauses, copattern groups), data types with path constructors,
//! records.
///
///   abbrev f-split : Γ → (a : A) → (b : B a) → Δ[(a , b)] → R[(a , b)]   (no 'pub'; the clauses, with
///   f : Γ → (x : Σ A B) → Δ → R
///   f γ x δ = f-split γ (x).0 (x).1 δ
///   g p̄ x q̄ = elim x as (λ t. R) [ c ȳ ↦ e | … | hub (f → fᴰ) ↦ set_hub … | spoke s (f → fᴰ) i ↦ set_spoke … i ]
///   that pattern replaced by its two components; a clause with a variable there gets two)
/// '(A , a) →∙ (B , b) = Σ …') until a record appears. (record name, its parameter arguments).
/// '(i j : 𝕀) → X p̄ ē [ faces ]'.
/// '(x).f.g' for a variable and a projection path; the bare variable for an empty path.
/// 'elim' of a truncation type? (Not the one-'elim' rewrite over an infinitary type:
/// 'f p̄ = e' and 'f p̄ x y = e x y' mean the same. The new variables are the innermost.
/// 'f x̄ = λ i y. f-pointwise x̄ y i' — whose own boundary holds by the helper's type ('p i0'
/// 'from' > 0 leaves the first patterns unprinted (a copattern definition's field rendered as
/// 'pre' = Some((p, names)): the clauses are one FIELD's of a copattern definition, rendered as
/// 'tt', such a record pattern again, or a dot pattern; None otherwise. antt's records all have
/// (`Bool→Type* false` is `Lift ⊥` by Bool→Type*'s second clause). An empty path — also the
/// (a tuple for Σ) then, indented, 'self-f : T' and self-f's clauses per field. None when the
/// (Emitter::rec_hyps). Produces
/// `Bool→Type* false`, at `Σ ⊥ B`. antt's `elim e [ ]` asks that `e` ITSELF have a data
/// A clause WITH a body brought up to 'arity' patterns, the number every clause of the function
/// a clause, 'self-1 f i x = elim x [ ]' binds the dimension on the left, so its body owes the
/// A constructor's target: 'X p̄ ē', or for an iterated PathP/≡ the explicit extension form
/// A copattern field given only by an absurd clause whose '()' stands beside one of the
/// A dot pattern inside binds nothing and is left out: another match in the clause determines
/// A function into a path of functions whose clauses bind the path's dimension and then
/// A function one of whose arguments, of a Σ type, Agda matches by constructor patterns INSIDE
/// A function that matches on a hub/spoke-rewritten truncation type (trunc.rs), or a recursive
/// A pattern as a term (constructor parameters unknown); None for projections / absurd.
/// A pattern that binds without splitting: a variable, Agda's unit pattern `tt` (Prim's `Unit` has
/// a private helper 'f-pointwise : Γ → (y : D) → PathP (λ i. E y) (u y) (v y)' takes the
/// A record's field is a type. Agda's '(i : I) → A' is one; antt's '(i : 𝕀) → A' is not, and the
/// A telescope variable's kind from its Agda type.
/// A term under (Γ, i, y₁…y_k) re-indexed to (Γ, y₁…y_k, i): the dimension, at index k, moves
/// A type read as 'Σ A B': the builtin Σ applied, possibly behind definitions that unfold to it
/// a where-bound function (copattern_body): positions < p are the enclosing definition's prefix,
/// absurd_scrutinee); empty when the type itself resolves to an empty data type or to nothing.
/// after the dimension the clauses cannot be written that way; stated pointwise they can:
/// Agda 2.8.0 stores some dotted indices '.(f a b)' as such a one (fixtures/slips RecordIndexed).
/// Agda's unit pattern `tt` (the η-record ⊤'s constructor): binds and splits nothing.
/// An absurd clause brought to 'arity' patterns, the number every clause of the function is to
/// An absurd clause's prefix pattern 'pa' against a live clause's 'pl' at the same position:
/// answer when nothing resolves — is plain `elim x [ ]`, right whenever antt itself reaches a
/// antt wants them alike. A longer clause's trailing variables move right (function_clauses);
/// any other type with a line in it comes out as Agda has it, and antt refuses the record.
/// Are these clauses printed some other way than as clauses: through a split helper, or as the one
/// argument past the signature, treated as explicit unless 'hidden_name' is given).
/// As clause_cx_p; 'skip' names a pattern position whose variables the prefix naming skips.
/// binders of 't' it stands under.
/// binds a tuple pattern's components as variables and splits only whole arguments, so the
/// body yields the "family of sets" evidence (Emitter::set_evidence); in an ordinary constructor
/// by one all-variable clause ('A × B = Σ A (λ _ → B)'). (first component's type, the family)
/// by one δ-step of an all-variable clause or by first-order matching of constructor arguments
/// Call 'f' on the variables (record_pattern_vars) of every outermost pattern in 'p' that is
/// Called directly after open_sig with the names it returned, for the left-hand side of a clause
/// Calls 'f' on every application of a definition in 't', with its arguments and the number of
/// case a recursive call through a recursive field becomes that field's hypothesis
/// case is checked per clause, under 'λ i.' on its right), and with the split argument bound
/// clause binds the same leading variables (the telescope's outermost entries, in order) for
/// clause whose right-hand side is an 'elim' — antt's clause form cannot recurse through an
/// clauses move onto a helper that takes the two components as separate arguments —
/// Clauses with projection patterns: one left-hand side (the common all-variable prefix), and
/// component by absurd_path), or a record pattern whose sub-pattern at the empty component is
/// data D {ℓ…} (params) : indices → Type ℓ where / constructors
/// data type; what antt then makes of the coverage is antt's business, not decided here.
/// defined or variable head's declared target sort at its arguments. 'env': the types of the
/// empty elimination is taken instead at the PATH type under the later binders and applied to
/// every pattern after the projection a variable or '()', exactly one of them a dimension,
/// exactly f's Π-spine, then one dimension, then the same number k ≥ 1 of further patterns;
/// f's type there is '_≡_'/PathP over a k-fold Π whose domains do not mention the dimension;
/// field (function_clauses): some clause matches a constructor of such a type and calls the
/// field type cannot be instantiated (then the caller falls back to the literal tree).
/// fields that lead to it, if every argument all the way down is a variable, Agda's unit pattern
/// For a local whose name is a projection text such as '(r).fst.snd', the record binder it
/// function bind different numbers of arguments where the type ends in a function type, and
/// function over a library type with an infinitary constructor field (∥ A ∥ n's hub), as ONE
/// function path (splits, absurd clauses, dimension binders and all), the record literal
/// function, and no clause matches a constructor of an INDEXED such type (the rewrite's
/// function_clauses asks one_elim_over_infinitary for that.)
/// functions' arguments before the dimension, its clauses are f's with the dimension moved
/// funExt by pattern matching: antt takes no dimension as a clause pattern (the boundary of a
/// has no placeholder; and f has no plan (unlift.rs).
/// i = 1 it is not 'f x'; Agda never asks, an absurd clause having no body to check). The
/// infinitary field, the eliminator's named hypothesis can. Requires: every clause splits the
/// innermost (index 0) and each y moves out by one.
/// inside a record — so the faithful spelling of `()` at a record around an empty type is the
/// irrefutable and of the same shape across clauses, and (squash case) the squash clause's
/// is the enclosing signature's binders up to p, a placeholder, then the field type's binders.
/// is to print ('infos' says of each argument whether it is visible or hidden, read off a clause
/// is u y by typing). Returns the helper's text and f's one clause. Only when: every
/// its own where-bound function: the prefix and the projection are the enclosing definition's).
/// last (so it lands on the right of each case, where its boundary computes), and
/// live pattern there is neither.
/// matched at position k with the clause's own variables before k, gives a position after k
/// may take that spelling (Cx::taboo). Returns the labels.
/// Name a clause's telescope: pattern variables at level slots take the signature's level
/// names, the rest get fresh names in telescope order. Returns the context (whole telescope
/// naming them; otherwise a record/tuple tree on the right.
/// needs it, or when the argument's type does not unfold to a Σ the emitter can read (then the
/// Nested pairs split again through the recursion into function_body. None when no argument
/// no cases against any type (there is no method whose type the motive would shape), so only
/// one-binder motive does not bind indices, so antt would refuse it).
/// ordinary path reports its usual hole).
/// p with every variable index ≥ threshold moved out by one (a binder was inserted there).
/// path's endpoints on the faces of i, which an empty elimination at 'A' does not have (at
/// Print a pattern; 'slot' says how the position is passed (None = a constructor field or an
/// print: a trailing variable (or dot) pattern past it goes; an absurd or constructor pattern
/// projection to the empty field, `elim x.lower [ ]`. This reads that projection path off
/// projects from, 'r'; None for any other name. (clause_cx_ps names a record pattern's
/// pushed) — de Bruijn index x is tel[len-1-x].
/// raises the arity so that this does not happen, but for a function with a plan (unlift.rs) or
/// read — each field as its own where-bound definition 'self-f' rendered through the ordinary
/// result path's dimensions — 'snd isContr⊥→A f i ()' at 'PathP (λ i → ⊥ → A) (fst …) f'. As
/// result type at the left-hand side does not unfold to a record the emitter can read, or a
/// same one position k by a constructor with variable arguments, every other pattern is
/// shared copattern prefix is named by, so that clauses agree position for position).
/// signature — a helper the translation needs —, the clause lines after it).
/// single-clause definitions whose patterns are variables or η-record patterns ('A ≃ B = Σ …',
/// so that the application's endpoint rule meets the boundary; antt checks an elimination with
/// something other than the clause's own variable there.
/// spelled like its label, is primed, in 'names' and in the context's locals, where no binder
/// split an argument of those functions — 'suspFunComp f g i north = …', Agda's pointwise
/// such a record pattern.
/// t applied to a dimension variable, with 'refl {..} j ↦ x' and β.
/// taken instead (recursively). The result is the text 'elim … [ ]' eliminates; None when the
/// that binds it): Agda lets the clauses of one
/// that field (fixtures/slips RecordDot). A pattern of dots and 'tt' only gives an empty list:
/// the absurd binder's Agda type: through a record's fields in order (the first field whose type,
/// The clauses of a function as antt text: (declarations to put BEFORE the function's own
/// the dimension a path type the emitter can open; None otherwise, for the plain clause.
/// the dimension — 'self-1 f i x = let p : ◌≡◌ {A = A} (self-0 x) (f x) = elim x [ ] in p i' —
/// the emitter writes itself ('{label = variable}'): a hidden argument's variable, which open_sig
/// the emptiness of x's type is asked, as before. Some(the clause line) for exactly that shape:
/// the helper's k new binders come out explicit, its name is free and its printed signature
/// The left-hand side "f {x = v} p q" of a clause, or None if a pattern has no antt form.
/// The left-hand side of an absurd clause: as 'lhs', with the absurd pattern as a variable.
/// the pair ('c2t (base , base) = point', 'c2t (loop i , base) = line1 i' over S¹ × S¹): antt
/// The projection path (record, field)… from a type to an empty data type inside it (see
/// The reason of a hole for a constructor that the dumps do not hold. (No dump of Agda's lacks one.)
/// The record literal and where block of copattern_body's field path: 'record { f = self-f; … }'
/// The record type a copattern definition builds at its left-hand side: the signature's result
/// The trigger of the one-'elim' rewrite for a RECURSIVE function over a type with an infinitary
/// The universe level of a type, read off its syntax: a sort's successor, a Π's maximum, a
/// the universe level of the pointwise codomain can be read off syntactically (level_of);
/// The variables that a constructor pattern of a declared (non-Σ) record binds, each with the
/// there stays, and antt then refuses the function with its arity message (function_clauses
/// this clause's and c0's prefix patterns plain variables position for position (the field
/// Two patterns of the same shape (constructors agree; variables anywhere match variables).
/// type 'fty' lives in c0's frame and is carried over through them), and the field's type at
/// type of lines is the extension type with no faces, '(i : 𝕀) → A [ ]', whose elements are
/// type with no constructors — it unfolds definitions on the way to the type but does not look
/// under clause c0's patterns (positions < p0, which must cover the Π-spine), δ-unfolded through
/// variable for each argument it does not bind and its right-hand side is applied to them:
/// Variables AND dot patterns, in DFS order: Some(x) for a variable, None for a dot (the leaves a
/// variables in scope, outermost first. None where that does not reach a sort.
/// variables this way; the binder itself is not a local.)
/// What an absurd pattern eliminates. Agda accepts `()` wherever its emptiness check, which
/// where 'pa' has '()', name what 'pl' binds there — a variable (projected to its empty
/// where they cannot (a constructor pattern stands there), the SHORTER clause gets a fresh
/// Whether some call of q in the clause's body, made through a recursive field of the constructor
/// whose variables take 'names' and are not printed, position p is the projection, and 'sig'
/// with the record value unknown, resolves to an empty data type), through definitions
/// without a split); a clause that is shorter is padded with variables.
/// written and applied as a line's are. Only a Π all of whose binders are dimensions is rewritten:
/// η, so the callers print the whole pattern as one variable ('_' where it binds none).
/// η-expands record types, finds a type with no constructor: at `⊥* = Lift ⊥`, at
/// η: it is written `_`), or a Σ-tuple of such.
/// — the same function: Σ has η, so f's every clause holds of the helper at (x.0 , x.1).
/// — when the result type at that left-hand side unfolds to a record whose field types can be
fn absurd_against_live(
fn absurd_clause_at_arity(cl: &Clause, arity: usize) -> Clause {
fn absurd_field_at_path(
fn apply_endpoint(t: &Term, v: Rc<Term>) -> Term {
fn clause_cx(
fn clause_cx_p(
fn clause_cx_ps(
fn copattern_body(
fn copattern_fields(
fn copattern_fields_body(
fn copattern_tree(
fn data_decl(
fn dim_innermost(e: &Term, k: usize) -> Term {
fn function_body(
fn function_clauses(
fn has_absurd(p: &Pattern) -> bool {
fn has_interval_pattern(cl: &Clause) -> bool {
fn irrefutable(em: &Emitter<'_>, p: &Pattern) -> bool {
fn is_tt(p: &Pattern) -> bool {
fn kind_of(ty: &Rc<Term>) -> LocalKind {
fn level_of(em: &Emitter<'_>, t: &Term, env: &[Rc<Term>]) -> Option<Term> {
fn lhs(
fn lhs_absurd(
fn line_as_a_type(t: Ex) -> Ex {
fn live_clause_at_arity(cl: &Clause, arity: usize, infos: &[crate::syntax::ArgInfo]) -> Clause {
fn no_entry(constructor: &QName) -> String {
fn one_elim_over_infinitary(em: &Emitter<'_>, q: &QName, clauses: &[Clause]) -> bool {
fn path_target(em: &Emitter<'_>, result: &Rc<Term>, cx: &mut Cx, m: &str) -> String {
fn pattern(em: &Emitter<'_>, p: &Pattern, cx: &Cx, m: &str) -> Option<String> {
fn pattern_as_term(em: &Emitter<'_>, p: &Pattern) -> Option<Term> {
fn pointwise_split(
fn projected(var: &str, path: impl Iterator<Item = String>) -> String {
fn record_at_lhs(
fn record_decl(
fn same_shape(p: &Pattern, q: &Pattern) -> bool {
fn shift_pat(p: &Pattern, threshold: usize) -> Pattern {
fn sigma_components(em: &Emitter<'_>, ty: &Rc<Term>) -> Option<(Rc<Term>, Rc<Term>)> {
fn sigma_split(
fn trunc_elim(
fn varies_a_later_argument(em: &Emitter<'_>, q: &QName, k: usize, cl: &Clause) -> bool {
fn visit_absurd(p: &Pattern, f: &mut impl FnMut(usize)) {
fn visit_calls(
fn visit_leaves(p: &Pattern, f: &mut impl FnMut(Option<usize>)) {
fn visit_vars(p: &Pattern, f: &mut impl FnMut(usize)) {
impl Emitter<'_> {
impl Emitter<'_> {
mod tests {
pub fn emit(em: &Emitter<'_>, q: &QName, m: &str, cyclic: bool, taboo: &HashSet<String>) -> Decl {
pub(super) fn absurd_path(em: &Emitter<'_>, ty: &Term) -> Vec<(QName, QName)> {
pub(super) fn absurd_scrutinee(em: &Emitter<'_>, var: &str, ty: &Term) -> String {
pub(super) fn not_printed_as_clauses(em: &Emitter<'_>, clauses: &[Clause]) -> bool {
pub(super) fn record_binder_of(name: &str) -> Option<&str> {
pub(super) fn record_pattern_vars(
pub(super) fn variables_beside_labels(sig: &Sig, names: &mut [String], cx: &mut Cx) -> Vec<String> {
pub(super) fn visit_record_pats(
struct ClauseCx {
use crate::antt::{self, Cof, Dim, Ex, LamB};
use crate::names::HOLE;
use crate::syntax::{Clause, Defn, Pattern, QName, Term, db};
use std::collections::{HashMap, HashSet};
use std::rc::Rc;
use super::cx::{Cx, LocalKind, level_name};
use super::sig::{self, INTERVAL, ISONE, LEVEL, Sig, Slot, imp_name, is_def};
use super::term::{CORE_PATH, CORE_PATHP, PATH_EQ, PATHP, result_body};
use super::{Decl, Emitter};
{hbody}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
