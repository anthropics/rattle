






























                            info: a.info,
                            name: "x".into(),
                            return None;
                            ty: Rc::new(anon(&b.ty)),
                            value: pat(&a.value),
                        .collect(),
                        .collect(),
                        .filter(|c| !b.names.contains(c));
                        .iter()
                        .iter()
                        .map(|a| Arg {
                        .map(|b| crate::syntax::Binder {
                        .map(|k| format!("{}-λ{}", frame.base, crate::names::subscript(k)))
                        .pats
                        .tel
                        _ => unreachable!("parameters past the levels are dimensions or typed"),
                        _ => unreachable!(),
                        b.keys.insert(k.clone(), n.clone());
                        b.names.push(name.clone());
                        b.pending.insert(name.clone());
                        e.clone()
                        free(ty, 0, &mut tv);
                        if has_unknown(&t) && !has_unknown(ty) {
                        info: a.info,
                        let mut tv = BTreeSet::new();
                        let t = db::subst(ty, 0, &sigma(p, &params[..q]));
                        let t = if canonical { anon(&t) } else { t };
                        LocalKind::Dim => "𝕀".to_string(),
                        LocalKind::Term(Some(Rc::new(t)))
                        LocalKind::Term(Some(t)) => antt::show(&self.term(t, &mut rcx, m)),
                        Rc::new(anon(e))
                        Term::PatLam(cs, _) => cs,
                        value: pat(&a.value),
                        work.extend(tv.iter().filter_map(|i| p.checked_sub(1 + i)));
                        || c.body.as_ref().is_some_and(|b| has_unknown(b))
                        || c.body.as_ref().is_some_and(|b| mentions_def(b, qs))
                        || c.pats.iter().any(|p| pat(&p.value, qs))
                        }
                        })
                        })
                      canonical: bool,
                      ety: Option<&Rc<Term>>|
                    "z".into(),
                    (false, false) => rcx.fresh(&l.name),
                    (false, true) => super::cx::level_name(&l.name, &pnames),
                    (true, false) => rcx.fresh(&format!("𝑝{q}")),
                    (true, true) => super::cx::level_name("ℓ", &pnames),
                    .all(|(_, later, _)| !mentions(t, later))
                    .all(|(_, other, t2)| std::ptr::eq(t, t2) || !mentions(t, other))
                    .any(|w| w == "_")
                    .chain(binders.iter().map(|s| s.as_str()))
                    .chain(pnames[nlev..].iter().map(|s| s.as_str()))
                    .collect(),
                    .collect(),
                    .collect();
                    .count()
                    .filter(|w| *w == name)
                    .for_each(|p| free_pat(&p.value, under + n, out));
                    .helpers
                    .iter()
                    .iter()
                    .iter()
                    .iter()
                    .map(|(_, _, t)| in_text(t))
                    .map(|a| Arg {
                    .map(|p| Lvl::Var(cx.locals[*p].name.clone()))
                    .sum::<usize>()
                    // 'base-λₖ' from the block's size on (a name the block holds already, taken
                    // a name taken over from the previous rendering, met at an occurrence
                    // over from an earlier rendering, is no candidate)
                    // that states its type: its text is rendered now
                    _ => return None,
                    antt::show(&self.term(&e, &mut rcx, m))
                    b.ambiguous.insert(body_key.clone());
                    body: c.body.as_ref().map(|b| Rc::new(anon(b))),
                    c.tel.iter().any(|b| has_unknown(&b.ty))
                    c.tel.iter().any(|b| mentions_def(&b.ty, qs))
                    clauses_r.clone()
                    continue;
                    ety,
                    Ex::Lam(bs, b) => (bs.into_iter().map(|LamB::Plain(n)| n).collect(), *b),
                    format!(" {}", crate::antt::braced(&pnames[..nlev].join(" ")))
                    format!("{} = {}", lhs.join(" "), antt::show(&body)),
                    free(&b.ty, under + i, out);
                    free(b, under + n, out);
                    if allow.contains(key) {
                    if b.pending.contains(n) {
                    let b = &st.blocks[bi];
                    let candidates = (b.names.len()..)
                    let e = if canonical {
                    let st = self.fold.borrow();
                    let ty = match &l.kind {
                    LocalKind::Dim | LocalKind::Level => {}
                    LocalKind::Term(Some(ty)) => {
                    LocalKind::Term(Some(ty)) => {
                    lv,
                    match anon(&Term::PatLam(clauses_r.clone(), vec![])) {
                    name: "a".into(),
                    name: "b".into(),
                    None => (None, false),
                    other => (Vec::new(), other),
                    other => other.clone(),
                    pats: c
                    Rc::new(Term::Var(1, vec![arg(v(4))])),
                    rcx.locals.push(l.clone());
                    return None;
                    return None;
                    return None;
                    return None;
                    self.invent(candidates, &cx.taboo, true)
                    self.restore(&snap0);
                    self.restore(&snap0);
                    self.restore(&snap0);
                    self.restore(&snap0);
                    Some(n) => (Some(n.clone()), b.pending.contains(n)),
                    String::new()
                    tel: c
                    tele,
                    tele.push_str(&format!("({} : {ty}) → ", pnames[nlev + k]));
                    ty: v(0),
                    ty: v(0),
                    Visibility::Visible,
                    }
                    }
                    }
                    }
                    }
                    } else {
                    })
                    };
                    };
                "abbrev {name}{lv} : {tele}{}\n{clause}\n\n",
                "f-λ₁₀ : A\nf-λ₁₀ y = (f-λ₂ y)".into(),
                "f-λ₁₀".into(),
                "g-λ₅ : P (f-λ₂ a)\ng-λ₅ = b".into(),
                "g-λ₅".into(),
                "k'".into(),
                "k″".into(),
                (
                )
                )))],
                + self
                .any(|c| matches!(c.pats.first().map(|p| &p.value), Some(Pattern::Proj(_))))
                .collect(),
                .collect(),
                .collect(),
                .collect();
                .filter_map(|i| len.checked_sub(1 + i))
                .into_iter()
                .iter()
                .iter()
                .iter()
                .iter()
                .iter()
                .map(|c| c.tel.iter().map(|b| (*b.ty).clone()).collect())
                .map(|c| Clause {
                .map(|p| EArg::Ex(Ex::name(cx.locals[*p].name.clone()))),
                .map(|p| super::cubical::vis(Rc::new(Term::Var(len - 1 - p, vec![]))))
                .partition(|p| matches!(cx.locals[*p].kind, LocalKind::Level));
                // a cycle of mentions: keep the rest as rendered; 'complete' reports it
                // an occurrence of unknown type takes the definition with the same clauses —
                // unless two of different types share them, when the clauses do not say which
                2,
                ambiguous: b.ambiguous.clone(),
                b.helpers.push((full_key, name.clone(), text));
                b.helpers.push((full_key?, name.clone(), text));
                b.keys.entry(body_key).or_insert_with(|| name.clone());
                b.keys.insert(full_key.clone(), name.clone());
                b.names.push(name.clone());
                b.pending.remove(&name);
                Binder {
                Binder {
                c.clone(),
                c.pats
                ety.unwrap_or_default()
                for (i, b) in c.tel.iter().enumerate() {
                for (k, l) in all.iter().enumerate() {
                for (k, n) in &prev.keys {
                for (key, name, _) in &prev.helpers {
                helpers: b.helpers.len(),
                if !params.insert(p) {
                if !self.fold.borrow().blocks[bi].may_create(&full_key) {
                if b.keys.get(&body_key).is_some_and(|n| *n != name) {
                if let Some(b) = &c.body {
                index: st.blocks.len() - 1,
                info: a.info,
                info: x.info,
                keys: b.keys.clone(),
                let (binders, body) = match body {
                let (body, _) = self.pat_lam_open(&cs, &mut rcx, m);
                let all = rcx.locals.split_off(nlev);
                let b = &mut st.blocks[bi];
                let b = &mut st.blocks[bi];
                let cs: Vec<Clause> = if canonical {
                let ety = ety.map(|e| {
                let kind = match &l.kind {
                let l = &cx.locals[p];
                let level = matches!(kind, LocalKind::Level);
                let lhs: Vec<&str> = std::iter::once(name)
                let lv = if nlev == 0 {
                let mut st = self.fold.borrow_mut();
                let mut st = self.fold.borrow_mut();
                let mut tele = String::new();
                let n = c.tel.len();
                let name = match (canonical, level) {
                let name = {
                let Some(full_key) = full_key else {
                let Some(text) = text(&name) else {
                let Some(text) = text(&name) else {
                match &cx.locals[p].kind {
                name
                name
                names: b.names.len(),
                None => (b.keys.get(&body_key).cloned(), false),
                None => break,
                None => Term::Unknown,
                None if b.ambiguous.contains(&body_key) => (None, false),
                omega: true,
                out.insert(*x - under);
                out.push(c);
                out.push_str(map.get(&word).map_or(word.as_str(), |n| n.as_str()));
                params[..nlev]
                pending: b.pending.clone(),
                pnames.push(name);
                ps.iter()
                rcx.push(name.clone(), kind);
                rcx.taboo.insert(n.clone());
                relevant: true,
                rest.iter()
                return None;
                return None;
                self.fold.borrow_mut().no_fold += 1;
                self.fold.borrow_mut().no_fold -= 1;
                self.helpers[i + 1..]
                self.restore(&snap);
                Some(i) => placed.push(rest.remove(i)),
                Some(k) => match b.keys.get(k) {
                Some(q) => Term::Var(k - 1 - q, vec![]),
                t.split(|c: char| c.is_whitespace() || "(){}[],".contains(c))
                t.split(|c: char| c.is_whitespace() || "(){}[],".contains(c))
                value: Rc::new(anon(&a.value)),
                value: Rc::new(anon(&x.value)),
                vec![arg(Rc::new(Term::Lam(
                visibility: Visibility::Visible,
                word.clear();
                word.push(c);
                || cs.iter().any(|c| {
                || cs.iter().any(|c| {
                || ety.as_deref().is_some_and(placeholder)
                || placeholder(&tele)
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
                });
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
            "f-λ₀ : (x : A) → B x\nf-λ₀ = (elim [ c ↦ d ])".into(),
            "f-λ₀".into(),
            "f-λ₁ : (x : A) → P (f-λ₀ x) (g x)\nf-λ₁ = (elim [ c ↦ refl ])".into(),
            "f-λ₁".into(),
            "k0".into(),
            "k1".into(),
            "x".into(),
            "y".into(),
            && self.helpers.iter().enumerate().all(|(i, (_, _, t))| {
            && st.blocks.len() == mark.index + 1
            (
            (
            ("k".into(), "f-λ₂".into(), "f-λ₂ : A\nf-λ₂ x = x".into()),
            (*bi, f.clone())
            ))
            )),
            ));
            ),
            ),
            ),
            *k += 1;
            *self.expected.borrow_mut() = saved;
            .collect()
            .collect()
            .count();
            .filter(|(_, name, _)| count(name) >= 4)
            .filter(|p| matches!(cx.locals[**p].kind, LocalKind::Level))
            .helpers
            .helpers
            .iter()
            .iter()
            .map(|(k, _, _)| k.clone())
            .map(|x| Arg {
            .push(h("k1", "f-λ0", "f-λ0 : A\nf-λ0 = b"));
            .push(h("k2", "f-λ1", "f-λ1 : P f-λ0\nf-λ1 = a"));
            // a copattern λ is a record literal, not an eliminator
            // a hole, or a placeholder in what becomes a declared signature (nothing antt
            // its own text names it twice (signature and left-hand side)
            // levels lead (the prenex group), then the rest in context order, which respects
            // their types' dependencies
            // would solve there): the λ stays inline
            ],
            _ => false,
            _ => unreachable!(),
            Arg {
            args(a)
            args(a),
            args(a, qs)
            args(a, under, out)
            args(a, under, out);
            args.push(EArg::Lvls(
            b.allow = Some(allow.clone());
            b.ambiguous = mark.ambiguous.clone();
            b.ambiguous = prev.ambiguous.clone();
            b.helpers.truncate(mark.helpers);
            b.keys = mark.keys.clone();
            b.names.truncate(mark.names);
            b.pending = mark.pending.clone();
            b.worth_keeping("funExt {f = f-λ₀} {g = g} f-λ₁\n  where\n  h : Q f-λ₁\n  h = (f-λ₁)");
            block: st.blocks.last().map(|b| BlockMark {
            body: Some(Rc::new(Term::Var(1, vec![arg(v(2)), arg(v(5))]))),
            continue;
            cs.iter()
            elim_on: self.elim_on.borrow().clone(),
            for (q, &p) in params.iter().enumerate() {
            for c in cs {
            for n in &self.fold.borrow().blocks[bi].names {
            format!("{MARK}{nlev}:{name}"),
            free(&a.value, under, out);
            free(b, under + 1, out);
            free(e, 0, &mut fv);
            free(l, under, out)
            h.1 = n.clone();
            holes: self.holes.borrow().len(),
            if *x >= under {
            if canonical {
            if canonical {
            if delim(c) {
            if seed {
            if self.holes.borrow().len() > snap.holes
            if st.under_face > 0 || st.no_fold > 0 {
            in_text(decl)
            info: ArgInfo {
            invented: self.invented.borrow().clone(),
            let (bi, f) = st.frames.last()?;
            let (lv, tele, ety, clause) = render(name, false, expected_r.as_ref())?;
            let (lv, tele, ety, clause) = {
            let (mut lv, rest): (Vec<usize>, Vec<usize>) = params
            let (mut rcx, pnames) = reduced(canonical)?;
            let b = &mut st.blocks[mark.index];
            let b = &st.blocks[bi];
            let in_text = |t: &str| {
            let mut params: BTreeSet<usize> = BTreeSet::new();
            let mut pnames = Vec::new();
            let mut rcx = Cx::new(frame.taboo.clone());
            let mut work: Vec<usize> = roots
            let p = len - 1 - i;
            let placeholder = |t: &str| {
            let ready = rest.iter().position(|(_, _, t)| {
            let saved = self.expected.borrow_mut().take();
            let snap = self.snapshot();
            let st = self.fold.borrow();
            let st = self.fold.borrow();
            lv.extend(rest);
            map.insert(name.clone(), new);
            match &full_key {
            match ready {
            mentions_def(l, qs)
            new = format!("{base}-λ{}", crate::names::subscript(*k));
            None => {
            other => other.clone(),
            params
            params[nlev..]
            paths: self.paths.borrow().clone(),
            pats: vec![],
            Pattern::Con(c, ps) => Pattern::Con(
            Pattern::Con(c, ps) => qs.contains(c) || ps.iter().any(|a| pat(&a.value, qs)),
            Pattern::Dot(t) => mentions_def(t, qs),
            Pattern::Dot(t) => Pattern::Dot(Rc::new(anon(t))),
            Pattern::Proj(q) => qs.contains(q),
            pattern_vars: self.pattern_vars.borrow().clone(),
            r,
            Rc::new(anon(b)),
            Rc::new(match kept.iter().position(|q| *q == p) {
            Rc::new(Term::Var(
            refs: self.refs.borrow().clone(),
            return None;
            return None;
            return None;
            return None;
            return None;
            self.frames.push((b, f));
            Some((lv, tele, ety, clause))
            Some((rcx, pnames))
            Some(format!(
            Some(lv)
            Some(n) => n,
            Some(name) if to_render => {
            support2: self.support2.borrow().clone(),
            support: self.support.borrow().clone(),
            tel: vec![
            Term::PatLam(cs, _) => cs
            Term::Sort(crate::syntax::Sort::Prop(Rc::new(anon(l))))
            Term::Sort(crate::syntax::Sort::Set(Rc::new(anon(l))))
            Term::Var(2, vec![arg(v(1)), arg(v(0)), arg(Rc::new(Term::Unknown))])
            value: t,
            Visibility::Visible,
            while let Some(p) = work.pop() {
            {
            || (live.len() == 1 && live[0].pats.iter().all(|p| self.irrefutable_pat(&p.value)))
            || expected.is_some_and(|e| mentions_def(e, &frame.avoid))
            || live
            }
            }
            }
            }
            }
            }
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
            })
            }),
            });
            },
            },
            };
            };
            };
         -> Option<(String, String, Option<String>, String)> {
        !self.frames.is_empty()
        &self,
        &self.names
        ));
        ));
        ));
        ),
        ),
        );
        );
        );
        **o = sub(o);
        *k += 1;
        *self.elim_on.borrow_mut() = s.elim_on.clone();
        *self.invented.borrow_mut() = s.invented.clone();
        *self.paths.borrow_mut() = s.paths.clone();
        *self.pattern_vars.borrow_mut() = s.pattern_vars.clone();
        *self.refs.borrow_mut() = s.refs.clone();
        *self.support.borrow_mut() = s.support.clone();
        *self.support2.borrow_mut() = s.support2.clone();
        .any(|w| w == name)
        .chain(others.iter().map(|o| o.as_str()))
        .collect()
        .collect();
        .filter(|w| !names.contains(w))
        .flat_map(|t| t.split(delim))
        .iter()
        .map(|(_, _, text)| text.as_str())
        .map(|i| {
        // "(p : T) → …", the λ's type, and one clause binding the parameters and the λ's own
        // a context of 5 locals (positions 0..5, index = 4 - position); keep positions 1, 4, 2
        // a definition whose TYPE needs locals the λ itself does not mention gets a different
        // a name another declaration of the module already took (two operators whose bases
        // a parameter
        // a pattern λ's clause body sees its telescope; telescope entry i sees i entries
        // an index past the context is the dump's error to report (the inline path does), not
        // any second use in the declaration's text counts
        // at the occurrence: the definition applied to its levels and parameters under their
        // binders. 'canonical' renders the key: invented names, Agda's name suggestions erased,
        // clause key, so that an occurrence of unknown type, which could not supply them,
        // closed in mention order: λ0 before the λ1 that names it
        // coincide), or one the texts already use for something else, is skipped
        // declared at (a λ-bound variable of unknown type, a face proof, a record self)
        // f-λ₀: once in the right-hand side, once in f-λ₁'s signature — kept; f-λ₁: once — not
        // first rendering: anything may be created
        // in that order: position 1 ↦ index 2, 4 ↦ 1, 2 ↦ 0; the rest ↦ Unknown
        // In the reduced context: the level group "{ℓ …}", the parameter telescope
        // names here, and the same as an Agda term
        // never matches it
        // no λ folded inside.
        // nothing to find and nothing to create: spare the key rendering
        // only the kind pat_lam prints as an 'elim': one clause of irrefutable patterns is a
        // print them ('λ { (inl a) → a ; (inr b) → b }' at A ⊎ A and at B ⊎ B)
        // reused for an occurrence of unknown type on that alone, for one of known type only
        // seeded: the kept name is pending until its defining occurrence renders it
        // tel[0]'s type v(0) is free 0; tel[1]'s v(0) is tel[0]; body's 1,2,5 are a, free 0, free 3
        // the clause telescope's types are part of what the λ is, though 'elim' does not
        // the definition's parameters: every local the λ (and its type) mention, closed under
        // the key is never printed: whatever rendering it referred to is not a reference
        // the key: the parameter telescope and the clause — what the λ IS; a definition is
        // the reduced context: the parameters alone
        // type)
        // unseeded (the last resort): nothing pending, creation restricted to the kept keys
        // what their own types mention; None when one of them has nothing a parameter could be
        // whatever type, nothing to share and no clause to tell two of them apart by
        // when the types agree too (textually equal λs Agda lifted separately need not share a
        // λ with tuple binders, cheap wherever it stands; 'λ ()' is 'λ x. elim x [ ]' at
        // λ y. x₂ (λ z. y x₄) — free 1 and 2: x₂ stands under one binder, x₄ under two
        ];
        _ => {}
        a.iter()
        a.iter().any(|x| has_unknown(&x.value))
        a.iter().any(|x| mentions_def(&x.value, qs))
        a.iter().for_each(|x| free(&x.value, under, out))
        Arg {
        args.extend(
        assert!(!st.close_block().complete());
        assert!(first.complete());
        assert!(has_unknown(&r) && !has_unknown(&t));
        assert!(st.blocks[0].may_create("k1") && !st.blocks[0].may_create("k2"));
        assert!(st.blocks[0].may_create("k1"));
        assert!(st.blocks[0].pending.contains("f-λ0") && !st.blocks[0].pending.contains("f-λ1"));
        assert!(st.close_block().complete());
        assert_eq!(
        assert_eq!(anon(&a), anon(&b));
        assert_eq!(first.helpers[0].1, "f-λ0");
        assert_eq!(hs[0].1, "f-λ₀");
        assert_eq!(hs[1].2, "g-λ₁ : P (f-λ₀ a)\ng-λ₁ = b");
        assert_eq!(hs[2].2, "f-λ₁ : A\nf-λ₁ y = (f-λ₀ y)");
        assert_eq!(keep, b.keys());
        assert_eq!(keep, HashSet::from(["k0".to_string()]));
        assert_eq!(out.into_iter().collect::<Vec<_>>(), vec![0, 3]);
        assert_eq!(out.into_iter().collect::<Vec<_>>(), vec![1, 2]);
        assert_eq!(rhs, "h {f = f-λ₀} (g-λ₁) f-λ₁");
        assert_ne!(a, b);
        b
        b.helpers = placed;
        b.helpers.push((
        b.helpers.push((
        clauses: &[Clause],
        cx: &mut Cx,
        expected: Option<&Rc<Term>>,
        for c in t.chars() {
        free(&t, 0, &mut out);
        free(&Term::PatLam(vec![cl], vec![]), 0, &mut out);
        free(&whole, 0, &mut fv);
        h.2 = sub(&h.2);
        if expected.is_none() && self.fold.borrow().blocks[bi].keys.is_empty() {
        if fv.iter().any(|i| *i >= len) {
        if let Some((prev, allow, seed)) = again {
        if let Some(b) = self.blocks.len().checked_sub(1) {
        if let Some(e) = expected {
        if let Some(mark) = &s.block
        if let Some(n) = map.get(&h.1) {
        if live.is_empty()
        if mentions_def(&whole, &frame.avoid)
        if new != *name {
        if nlev > 0 {
        let (bi, frame) = {
        let (existing, to_render) = {
        let (klv, ktele, kety, kbody) = render("‹helper›", true, expected_r.as_ref())?;
        let a = Term::Pi(arg(v(0)), "i".into(), Rc::new(Term::Var(0, vec![])));
        let allow = HashSet::from(["k1".to_string()]);
        let b = Term::Pi(arg(v(0)), "x'".into(), Rc::new(Term::Var(0, vec![])));
        let body_key = format!("{extra}\u{1}{klv}\u{1}{ktele}\u{1}{kbody}\u{1}{ktel:?}");
        let cl = Clause {
        let count = |name: &str| -> usize {
        let expected_r = expected.map(|e| Rc::new(db::subst(e, 0, &sg)));
        let extra = params.len() - own_params.len();
        let first = st.close_block();
        let full_key = kety.as_ref().map(|e| format!("{body_key}\u{1}{e}"));
        let h = |k: &str, n: &str, t: &str| (k.to_string(), n.to_string(), t.to_string());
        let k = next.entry(base.to_string()).or_default();
        let keep =
        let keep = b.worth_keeping("funExt {f = f-λ₀} {g = g} f-λ₁");
        let ktel: Vec<Vec<Term>> = match anon(&Term::PatLam(clauses_r.clone(), vec![])) {
        let len = cx.locals.len();
        let live: Vec<&Clause> = clauses.iter().filter(|c| c.body.is_some()).collect();
        let marker = Rc::new(Term::Meta(
        let mut args: Vec<EArg> = Vec::new();
        let mut b = Block::default();
        let mut b = Block::default();
        let mut b = self.blocks.pop().unwrap_or_default();
        let mut fv = BTreeSet::new();
        let mut hs = vec![
        let mut new = format!("{base}-λ{}", crate::names::subscript(*k));
        let mut out = BTreeSet::new();
        let mut out = BTreeSet::new();
        let mut out = String::with_capacity(t.len());
        let mut placed: Vec<(String, String, String)> = Vec::new();
        let mut rest = std::mem::take(&mut b.helpers);
        let mut rhs = "h {f = f-λ₂} (g-λ₅) f-λ₁₀".to_string();
        let mut st = self.fold.borrow_mut();
        let mut st = State::default();
        let mut word = String::new();
        let name = match existing {
        let nlev = params
        let own_params = params_of(fv.clone())?;
        let params = params_of(fv)?;
        let params_of = |roots: BTreeSet<usize>| -> Option<Vec<usize>> {
        let r = db::subst(&t, 0, &sg);
        let reduced = |canonical: bool| -> Option<(Cx, Vec<String>)> {
        let render = |name: &str,
        let sg = sigma(5, &[1, 4, 2]);
        let sg = sigma(len, &params);
        let snap0 = self.snapshot();
        let Some((base, _)) = name.rsplit_once("-λ") else {
        let st = self.fold.borrow();
        let t = Term::Lam(
        let t = Term::Var(3, vec![arg(v(0)), arg(v(2)), arg(v(4))]); // positions 1, 4, 2, 0
        let Term::PatLam(clauses_r, _) = db::subst(&whole, 0, &sg) else {
        let text = |name: &str| -> Option<String> {
        let whole = Term::PatLam(clauses.to_vec(), vec![]);
        m: &str,
        match p {
        match p {
        other => other.clone(),
        out
        out.push_str(map.get(&word).map_or(word.as_str(), |n| n.as_str()));
        Pattern::Con(_, ps) => ps.iter().for_each(|a| free_pat(&a.value, under, out)),
        Pattern::Dot(t) => free(t, under, out),
        placed.append(&mut rest);
        Rc::new(Term::Var(i, vec![]))
        renumber(&mut hs, &mut [&mut rhs], |n| n == "g-λ₀");
        return;
        self.allow.as_ref().is_none_or(|a| a.contains(key))
        self.blocks.last().map_or(&[], |b| b.names.as_slice())
        self.blocks.push(b);
        self.fired("folded-λ");
        self.frames.pop();
        self.helpers
        self.helpers.iter().map(|(k, _, _)| k.clone()).collect()
        self.holes.borrow_mut().truncate(s.holes);
        self.pending.is_empty()
        self.restore(&snap0);
        Snapshot {
        Some((Ex::app(Ex::name(name), args), marker))
        st.blocks[0]
        st.blocks[0]
        st.blocks[0].keys.insert("k1".into(), "f-λ0".into());
        st.blocks[0].keys.insert("k2".into(), "f-λ1".into());
        st.open_block(None);
        st.open_block(Some((&first, &allow, false)));
        st.open_block(Some((&first, &allow, true)));
        Term::Con(_, a) | Term::Def(_, a) | Term::Meta(_, a) => args(a, under, out),
        Term::Con(c, a) => Term::Con(c.clone(), args(a)),
        Term::Con(c, a) | Term::Def(c, a) => qs.contains(c) || args(a, qs),
        Term::Def(c, a) => Term::Def(c.clone(), args(a)),
        Term::Lam(_, _, b) => free(b, under + 1, out),
        Term::Lam(_, _, b) => has_unknown(b),
        Term::Lam(_, _, b) => mentions_def(b, qs),
        Term::Lam(v, _, b) => Term::Lam(*v, "x".into(), Rc::new(anon(b))),
        Term::Meta(c, a) => Term::Meta(c.clone(), args(a)),
        Term::PatLam(cs, a) => Term::PatLam(
        Term::PatLam(cs, a) => {
        Term::PatLam(cs, a) => {
        Term::PatLam(cs, a) => {
        Term::Pi(a, _, b) => has_unknown(&a.value) || has_unknown(b),
        Term::Pi(a, _, b) => mentions_def(&a.value, qs) || mentions_def(b, qs),
        Term::Pi(a, _, b) => Term::Pi(
        Term::Pi(a, _, b) => {
        Term::Sort(_) | Term::Lit(_) => false,
        Term::Sort(_) | Term::Lit(_) | Term::Unknown => false,
        Term::Sort(_) | Term::Lit(_) | Term::Unknown => {}
        Term::Sort(crate::syntax::Sort::Prop(l)) => {
        Term::Sort(crate::syntax::Sort::Set(l) | crate::syntax::Sort::Prop(l)) => has_unknown(l),
        Term::Sort(crate::syntax::Sort::Set(l) | crate::syntax::Sort::Prop(l)) => {
        Term::Sort(crate::syntax::Sort::Set(l) | crate::syntax::Sort::Prop(l)) => {
        Term::Sort(crate::syntax::Sort::Set(l)) => {
        Term::Unknown => true,
        Term::Var(_, a) | Term::Con(_, a) | Term::Def(_, a) | Term::Meta(_, a) => args(a),
        Term::Var(_, a) | Term::Meta(_, a) => args(a, qs),
        Term::Var(x, a) => Term::Var(*x, args(a)),
        Term::Var(x, a) => {
        while !rest.is_empty() {
        while (taken(&new) || present.contains(new.as_str())) && new != *name {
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
        })
        };
        };
        };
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
    (0..len)
    ) -> Option<(Ex, Rc<Term>)> {
    // every token of the texts that is not a helper's current name: a helper's new name must
    // not be one of them
    /// 'seed', their names are taken over from the start (so a use may precede the defining
    /// (key, name, printed text) per helper
    /// (the order they were rendered in, except where a name taken over was used early).
    /// A block for a declaration about to be rendered. 'again': the block of a previous
    /// A frame onto the innermost open block (no-op when none is open).
    /// a new one — applied to the levels and variables the λ mentions, twice: as surface
    /// A pattern λ met while rendering a function declaration; 'expected' is its Agda type
    /// base of the helpers' names: the declaration's own
    /// canonical text ↦ helper name
    /// clause keys shared by helpers of different types
    /// clause part of a key does not depend on which other helpers exist (the type part still
    /// declaration's text and the other helpers' texts (signatures included — a use inside a
    /// definition that stands for it — an existing one of the declaration, or, the type known,
    /// Every helper's text rendered, and none naming a later one (a module is read in order).
    /// Every name this rendering gave to a folded λ, kept as a helper or not.
    /// face, its helper would not be
    /// helpers' text is rendered against these, not against
    /// here, None where it is applied to arguments or no type is stated. Returns the private
    /// May a helper with this key be created in this rendering? (Any in the first; afterward
    /// names a helper an earlier argument was folded to — rightly: that is the type)
    /// names taken over from the first rendering whose text has not been rendered yet: an
    /// None: print the λ inline.
    /// occurrence of unknown type may use one before the occurrence that states its type comes
    /// occurrence); either way nothing outside 'allow' is created.
    /// on a later rendering of the declaration: the keys worth a helper (None: every candidate)
    /// only one found worth keeping.)
    /// positive while rendering a helper's canonical key: no λ folds inside it, so that the
    /// positive while rendering the branches of a system: a λ there is checked under the
    /// rendering of the declaration).
    /// rendering of the same declaration and the keys of its helpers to keep this time — with
    /// syntax, and as an Agda term (a marked Meta) for the types of later arguments to carry.
    /// the declaration: a λ that mentions it stays inline (its definition would print before it)
    /// The helper names the innermost open block holds already (taken over from an earlier
    /// The innermost block, closed: its helpers ordered so that each follows the ones it names
    /// The keys of the helpers that earn their place: used at least twice across the
    /// the names no binder of the declaration may capture (the module's set, emit_module): the
    /// then not kept, since antt builds that type for the inline λ just the same). A helper
    /// type is what antt would otherwise copy; that text counts even when its own helper is
    /// used once is an inline λ with a signature to check on top.
    /// whatever the occurrence's context has added, so that one λ renders alike everywhere
    allow: Option<HashSet<String>>,
    ambiguous: HashSet<String>,
    ambiguous: HashSet<String>,
    block: Option<BlockMark>,
    blocks: Vec<Block>,
    elim_on: HashSet<QName>,
    fn a_helper_is_worth_keeping_when_used_twice_beyond_its_own_text() {
    fn arg(t: Rc<Term>) -> Arg<Rc<Term>> {
    fn args(a: &[Arg<Rc<Term>>]) -> bool {
    fn args(a: &[Arg<Rc<Term>>]) -> Vec<Arg<Rc<Term>>> {
    fn args(a: &[Arg<Rc<Term>>], qs: &[QName]) -> bool {
    fn args(a: &[Arg<Rc<Term>>], under: usize, out: &mut BTreeSet<usize>) {
    fn free_variables_are_counted_past_each_binder() {
    fn later_renderings_create_only_what_was_found_worth_keeping_and_print_in_mention_order() {
    fn name_suggestions_do_not_tell_terms_apart() {
    fn pat(p: &Pattern) -> Pattern {
    fn pat(p: &Pattern, qs: &[QName]) -> bool {
    fn reindexing_keeps_the_chosen_positions_in_their_new_order() {
    fn surviving_helpers_are_renumbered_per_base_wherever_they_are_named() {
    fn v(i: usize) -> Rc<Term> {
    for (_, name, _) in helpers.iter() {
    for h in helpers.iter_mut() {
    for o in others.iter_mut() {
    frames: Vec<(usize, Frame)>,
    helpers: &mut [(String, String, String)],
    helpers: usize,
    holes: usize,
    if map.is_empty() {
    index: usize,
    invented: std::collections::BTreeMap<String, bool>,
    keys: HashMap<String, String>,
    keys: HashMap<String, String>,
    let (n, name) = meta.strip_prefix(MARK)?.split_once(':')?;
    let delim = |c: char| c.is_whitespace() || "(){}[],".contains(c);
    let k = kept.len();
    let mut map: HashMap<String, String> = HashMap::new();
    let mut next: HashMap<String, usize> = HashMap::new();
    let names: HashSet<&str> = helpers.iter().map(|(_, name, _)| name.as_str()).collect();
    let present: HashSet<&str> = helpers
    let sub = |t: &str| -> String {
    match p {
    match t {
    match t {
    match t {
    match t {
    names: usize,
    names: Vec<String>,
    no_fold: usize,
    others: &mut [&mut String],
    paths: std::collections::BTreeSet<&'static str>,
    pattern_vars: std::collections::BTreeSet<String>,
    pending: HashSet<String>,
    pending: HashSet<String>,
    pub avoid: Vec<QName>,
    pub base: String,
    pub fn close_block(&mut self) -> Block {
    pub fn complete(&self) -> bool {
    pub fn fold_pat_lam(
    pub fn has_frame(&self) -> bool {
    pub fn keys(&self) -> HashSet<String> {
    pub fn may_create(&self, key: &str) -> bool {
    pub fn names(&self) -> &[String] {
    pub fn names(&self) -> &[String] {
    pub fn open_block(&mut self, again: Option<(&Block, &HashSet<String>, bool)>) {
    pub fn pop_frame(&mut self) {
    pub fn push_frame(&mut self, f: Frame) {
    pub fn restore(&self, s: &Snapshot) {
    pub fn snapshot(&self) -> Snapshot {
    pub fn worth_keeping(&self, decl: &str) -> HashSet<String> {
    pub helpers: Vec<(String, String, String)>,
    pub taboo: HashSet<String>,
    pub under_face: usize,
    refs: std::collections::BTreeSet<QName>,
    Some((n.parse().ok()?, name))
    support2: std::collections::BTreeSet<&'static str>,
    support: std::collections::BTreeSet<&'static str>,
    taken: impl Fn(&str) -> bool,
    text.split(|c: char| c.is_whitespace() || "(){}[],".contains(c))
    use crate::syntax::{ArgInfo, Binder, Visibility};
    use super::*;
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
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
#[cfg(test)]
#[derive(Clone, Debug)]
#[derive(Default, Debug)]
#[derive(Default, Debug)]
) {
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//!
//! Agda lifts every 'λ { p̄ → e }' to a top-level definition over its free variables and
//! declaration or under a face is printed inline.
//! denotes. Where such a λ eliminates an indexed family and stands inside a type — the
//! elaborates as dearly as the inline λ), parameterized by the variables and levels it
//! endpoints of a 'funExt', the argument of a motive — antt elaborates, reads back and
//! Folding inline pattern-matching λs behind private definitions.
//! kernel-checks the whole lowered eliminator at every copy. This module restores Agda's
//! known (not the argument of a head whose Agda type the emitter has), one in a data or record
//! mentions, and each occurrence, including textually identical λs Agda lifted separately, is
//! printed before the declaration it serves, as Agda has it (not a where-bound one, which antt
//! refers to it by name; reflection hands it back as an anonymous 'pat-lam' with those
//! sharing where the emitter knows the λ's type: the λ becomes a private top-level definition
//! that definition applied; the types of later arguments of the same head are instantiated with
//! the definition's name, so they stay folded too. A λ keeps its definition only if it is used
//! twice (a use inside another definition's type counts); one used once, one whose type is not
//! variables already substituted, which printed at each use is the λ over an 'elim' it
/// 'taken' says yes to it (decl::emit passes Emitter::name_taken, the names this rendering gave
/// (levels, name) of a marked Meta's name, None for any other.
/// Binder names all "x": two λs (or types) that differ only in Agda's name suggestions get
/// declaration's). A helper keeps a name it already has; any other new name is skipped when
/// Does the text name the helper (as a whole token)?
/// earlier entries).
/// Free de Bruijn indices of t (relative to t's own context), shifted down by 'under'.
/// helper (names.rs sanitize_binder).
/// Helper names renumbered from ₀ per base, in block order — candidates that did not earn their
/// MARK + "<number of leading level arguments>:" + the helper's name (the emitter's own term,
/// never Agda's: Agda's metavariable names are "_N").
/// one canonical text.
/// One declaration's folded λs, in printing order (each mentions only top-level names and
/// place would otherwise leave gaps — in the helpers' own texts and in 'others' (the
/// reduced context, listed outermost first), anything else ↦ Unknown.
/// rendering leaves no trace — including the λs it folded into the open block.
/// texts are rewritten token by token; a variable's binder in them cannot be spelled like a
/// The declaration being rendered, as far as folding needs to know it.
/// The emitter state a rendering writes to besides its output, so that an abandoned or repeated
/// The innermost open block's state at a snapshot.
/// The name of a Term::Meta that stands for a folded λ applied to its parameters is
/// to folded λs aside) or when the texts already use it for something else. The
/// σ for db::subst over a context of 'len' locals: position p ↦ its index among 'kept' (the
fn anon(t: &Term) -> Term {
fn free(t: &Term, under: usize, out: &mut BTreeSet<usize>) {
fn free_pat(p: &Pattern, under: usize, out: &mut BTreeSet<usize>) {
fn has_unknown(t: &Term) -> bool {
fn mentions(text: &str, name: &str) -> bool {
fn mentions_def(t: &Term, qs: &[QName]) -> bool {
fn sigma(len: usize, kept: &[usize]) -> Vec<Rc<Term>> {
impl Block {
impl Emitter<'_> {
impl State {
mod tests {
pub const MARK: &str = "folded:";
pub fn marked(meta: &str) -> Option<(usize, &str)> {
pub fn renumber(
pub struct Block {
pub struct Frame {
pub struct Snapshot {
pub struct State {
struct BlockMark {
use crate::antt::{self, EArg, Ex, LamB, Lvl};
use crate::syntax::{Arg, Clause, Pattern, QName, Term, db};
use std::collections::{BTreeSet, HashMap, HashSet};
use std::rc::Rc;
use super::cx::{Cx, LocalKind};
use super::Emitter;
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
