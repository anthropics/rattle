
























































                                "the system {} applied in a shape that could not be inlined",
                                _ => unreachable!(),
                                f.text
                                info: a.info,
                                Term::Con(c, _) => Term::Con(c.clone(), args2),
                                Term::Def(f, _) => Term::Def(f.clone(), args2),
                                Term::Var(x, _) => Term::Var(*x, args2),
                                value: Rc::new(v),
                            )),
                            .all(|a| a.info.visibility != Visibility::Visible) =>
                            .iter()
                            args2[k] = Arg {
                            let mut args2 = args.clone();
                            match t {
                            None,
                            self.hole(format!(
                            sigma[*x] = Some(a.value.clone());
                            }
                            };
                        && parameters
                        && x < n
                        (
                        (c.clone(), (Self::component(e, 1), source))
                        ),
                        .is_some_and(|e| self.is_id_equiv(&e))
                        cof = if first { face } else { Cof::and(cof, face) };
                        default,
                        first = false;
                        if *x < n {
                        ITm::One
                        ITm::Zero
                        let e = self.interval(&a.value, cx)?;
                        let face = if c.is(I0) { cof0(&e) } else { cof1(&e) };
                        let rebuild = |v: Term| -> Term {
                        let source = source.as_deref().and_then(|t| self.pair_component(t, 1));
                        out.push(v.clone())
                        return Some(parts.into_iter().map(|(c, v)| (c, rebuild(v))).collect());
                        sigma[x] = a.value.clone();
                        }
                        };
                    "join"
                    "join_p"
                    "kjoin"
                    "kmeet"
                    "meet"
                    "meet_p"
                    && cl.pats.len() == 1
                    && cl.tel.len() <= 1 =>
                    && let [cl] = clauses.as_slice()
                    && let Some(body) = &cl.body
                    &r,
                    )]);
                    .collect();
                    .collect();
                    .iter()
                    .iter()
                    .map(|(c, (e, _))| (c.clone(), Self::component(e, 0)))
                    .map(|(c, (e, source))| {
                    [eta(&fam, cx), eta(&line, cx)],
                    [Ex::Dim(a.atomic().unwrap()), Ex::Dim(b.atomic().unwrap())],
                    _ => None,
                    _ => return None,
                    center,
                    cx,
                    cx.push(b.name.clone(), LocalKind::Proof);
                    EArg::Ex(Ex::name(b.clone())),
                    EArg::Proj("1".into()),
                    EArg::Proj(equiv_proof.clone()),
                    Ex::lam(vec![LamB::Plain(x), LamB::Plain(k)], reversed),
                    go(a, out);
                    go(b, out)
                    if !out.contains(v) {
                    if let Pattern::Var(x) = p.value
                    if let Some(parts) = self.split_on_system(&a.value, cx) {
                    if one {
                    if pair.info.visibility == Visibility::Visible
                    info: a.info,
                    inner.atomic().expect("square renders a negated compound"),
                    ITm::Max(a, b)
                    ITm::Min(a, b)
                    ITm::Var(x) => Some(mk(self, Dim::Zero, Dim::Var(x.clone()), &body, cx)),
                    name,
                    None => default.map(|d| one(d, body, cx)),
                    None => default.map(|d| one(d, body, cx)),
                    Pattern::Con(c, ps) if ps.is_empty() && is_end(c) => {
                    Pattern::Dot(_) => {}
                    Pattern::Var(x) => {
                    return None;
                    return None;
                    return self.hole("Glue with a system of unrecognized shape");
                    return self.hole("primGlue with a type system of unrecognized shape");
                    return self.hole("primGlue with an equivalence system of unrecognized shape");
                    return Some(each(parts, cx));
                    return Some(vec![(
                    self.pair_component(&pair.value, 1)
                    self.support_ex("rev_p", cx),
                    Some((v.clone(), e.clone()))
                    Some(parts) => Some(each(parts, cx)),
                    Some(parts) => Some(each(parts, cx)),
                    sq,
                    unreachable!("square renders every compound operand")
                    value: Rc::new(rewrite_connection(&a.value, op, i_idx, depth, neg_j)?),
                    vec![Dim::Var(y.clone()), Dim::Var(z.clone()), dim_a],
                    {
                    }
                    }
                    }
                    }
                    }
                    }
                    } else {
                    })
                "hcom 0 1 (p 0) [ i = 0 ↦ a. rev_f (λ k. p k) j a | i = 1 ↦ a. meet (λ k. p k) j a"
                && cs[0].body.is_some()
                && cs[0].pats.iter().all(|p| matches!(p.value, Pattern::Var(_))))
                &[vis(Rc::new(Term::Var(0, vec![])))],
                &db::shift(other, 1, 0),
                (**body).clone(),
                (Dim::Var(i), Dim::One)
                (Dim::Zero, Dim::Var(i))
                (ft, fe)
                (ITm::One, _) | (_, ITm::One) => ITm::One,
                (ITm::One, x) | (x, ITm::One) => x,
                (ITm::Zero, _) | (_, ITm::Zero) => ITm::Zero,
                (ITm::Zero, x) | (x, ITm::Zero) => x,
                (k, applied)
                (r0 == r1).then_some((Dim::Var(r0), u, Some(v)))
                (t, e)
                (x, y) => ITm::Max(Box::new(x), Box::new(y)),
                (x, y) => ITm::Min(Box::new(x), Box::new(y)),
                )
                )
                )
                );
                .any(|p| !matches!(p.value, Pattern::Var(_) | Pattern::Dot(_)))
                .any(|p| matches!(&p.value, Pattern::Con(c, ps) if ps.is_empty() && is_end(c)))
                .collect()
                .collect();
                .into_iter()
                .iter()
                .iter()
                .map(|(c, t)| (c, translated(&t, cx)))
                .map(|s| s.unwrap_or_else(|| Rc::new(Term::Unknown)))
                // (as 'square', over a line of types: Core.Everything's meet_np etc.)
                // a clause with no face pattern in a face function: a catch-all; not a system
                // primPOr {ℓ} i j {A} u v
                ]),
                ],
                _ => false,
                _ => None,
                _ => None,
                _ => None,
                _ => return None,
                at_point(
                Cof::Eq(Dim::Var(v), d) | Cof::Eq(d, Dim::Var(v)) if *d == eps => {
                cx.bind(if x == "_" { "k" } else { x }, LocalKind::Dim),
                cx.pop(1);
                cx.pop(cl.tel.len());
                cx.push("proof".into(), LocalKind::Proof);
                e.clone(),
                EArg::Ex(Ex::Dim(Dim::Var(k2.clone()))),
                EArg::Ex(Ex::name(x.clone())),
                EArg::Proj("1".into()),
                Ex::apply(
                Ex::apply(r, [Ex::Dim(inner.atomic().unwrap())])
                Ex::apply(sq, [Ex::Dim(da), Ex::Dim(dbb)])
                Ex::apply(sq, [Ex::Dim(Dim::Var(x)), Ex::Dim(Dim::Var(y))])
                Ex::Tuple(vec![
                for (k, a) in args.iter().enumerate() {
                for (p, a) in cl.pats.iter().zip(args) {
                for b in &cl.tel {
                if args.len() < cl.pats.len() {
                if let Some(parts) = self.system_faces_terms(f, args, cx) {
                if pargs.is_empty()
                if self.is_face_function(f) && !default.is_bot() {
                info: a.info,
                ITm::Max(a, b) => ITm::Max(Box::new(go(a, v, one)), Box::new(go(b, v, one))),
                ITm::Max(a, b) => ITm::Min(Box::new(ITm::Neg(a)), Box::new(ITm::Neg(b))).simplify(),
                ITm::Min(a, b) => ITm::Max(Box::new(ITm::Neg(a)), Box::new(ITm::Neg(b))).simplify(),
                ITm::Min(a, b) => ITm::Min(Box::new(go(a, v, one)), Box::new(go(b, v, one))),
                ITm::Min(a, b) | ITm::Max(a, b) => {
                ITm::Neg(a) => go(a, out),
                ITm::Neg(a) => ITm::Neg(Box::new(go(a, v, one))),
                ITm::Neg(e) => match &**e {
                ITm::Neg(inner) => *inner,
                ITm::One => ITm::Zero,
                ITm::Var(i) => (i.clone(), IMIN, false),
                ITm::Var(v) => {
                ITm::Var(w) if w == v => {
                ITm::Var(x) => Some(mk(self, Dim::Var(x.clone()), Dim::One, &body, cx)),
                ITm::Zero => ITm::One,
                ITm::Zero | ITm::One => {}
                ITm::Zero | ITm::One | ITm::Var(_) => e.clone(),
                let (r1, v) = at(Dim::One)?;
                let (Some(da), Some(dbb)) = (a.atomic(), b.atomic()) else {
                let a = Box::new(self.interval_raw(&args[0].value, cx)?);
                let applied = db::apply(&lifted, &[vis(Rc::new(Term::Var(0, vec![])))]);
                let b = Box::new(self.interval_raw(&args[1].value, cx)?);
                let body = db::subst(cl.body.as_ref()?, 0, &sigma);
                let ci = self.cof(&args[1].value, cx);
                let cj = self.cof(&args[2].value, cx);
                let cl = &cs[0];
                let crate::syntax::Defn::Function(cs) = &self.entry(f)?.defn else {
                let d = if one { Dim::One } else { Dim::Zero };
                let default = default?;
                let e: Vec<(Cof, Sourced)> = fs
                let face = e.restrict(v, one);
                let k = cx.bind("k", LocalKind::Dim);
                let lifted = db::shift(other, 1, 0);
                let mut out = self.sourced_faces(&args[4].value, ci, cx, m)?;
                let mut sigma: Vec<Rc<Term>> = (0..n).map(|_| Rc::new(Term::Unknown)).collect();
                let n = cl.tel.len();
                let name = if matches!(e, ITm::Min(..)) {
                let op = if matches!(e, ITm::Min(..)) {
                let op = if matches!(e, ITm::Min(..)) {
                let out = match self.split_on_system(body, cx) {
                let out = match self.split_on_system(body, cx) {
                let r = Ex::app(self.support_ex("rev", cx), filler_args(ann, lam));
                let r = Ex::apply(
                let Some(fe) = self.sourced_faces(e, phi_c, cx, m) else {
                let Some(fs) = self.sourced_faces(te, phi_c, cx, m) else {
                let Some(ft) = self.faces(t, phi_c.clone(), cx, m) else {
                let sq = Ex::app(self.support_ex(op, cx), filler_args(ann, lam));
                let sq = Ex::apply(self.support_ex(op, cx), [eta(&fam, cx), eta(&line, cx)]);
                let sq = Ex::apply(self.support_ex(sq.dep, cx), [eta(&fam, cx), eta(&line, cx)]);
                let t: Vec<(Cof, Ex)> = fs
                let tube = self.contraction(line, lam, ann, &face, &a, cx);
                LocalKind::Dim | LocalKind::Term(_) => Some(ITm::Var(cx.lookup(*x)?.name.clone())),
                match &p.value {
                named(
                named(cx, "rev_f", vec![Dim::Var(y.clone()), dim_a])
                named(cx, sq.staged, vec![Dim::Var(x), Dim::Var(y), dim_a])
                None
                other => ITm::Neg(Box::new(other)),
                out
                out
                out.extend(self.sourced_faces(&args[5].value, cj, cx, m)?);
                return None;
                return None;
                return None;
                return Some(Term::Var(j, vec![]));
                self.interval_raw(&body, cx)
                Some((pair, parameters))
                Some(Arg {
                Some(if f.is(IMIN) {
                Some(ITm::Neg(Box::new(self.interval_raw(&args[0].value, cx)?)))
                Some(one(default, t, cx))
                Some(out)
                tubes.push((Cof::Eq(Dim::Var(v.clone()), d), a.clone(), tube));
                value: Rc::new(rewrite_connection(&a.value, op, i_idx, depth, neg_j)?),
                vec![
                vec![LamB::Plain(b)],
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
                } else {
                } else {
                } else {
                } else {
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
            "hcom 0 1 (p 0) [ i = 0 ↦ a. p 0 | i = 1 ↦ a. kjoin (λ k. p k) j l a | j = 0 ↦ a. kmeet (λ k. p k) i l a | j = 1 ↦ a. meet (λ k. p k) i a | l = 0 ↦ a. kmeet (λ k. p k) i j a | l = 1 ↦ a. meet (λ k. p k) i a ]"
            "hcom 0 1 (p 0) [ i = 0 ↦ a. rev_f (λ k. p k) l a | i = 1 ↦ a. meet_ns (λ k. p k) l j a | j = 0 ↦ a. meet_nns (λ k. p k) i l a | j = 1 ↦ a. rev_f (λ k. p k) l a | l = 0 ↦ a. join_ns (λ k. p k) i j a | l = 1 ↦ a. p 0 ]"
            "join_nn (λ k. p k) i j"
            "join_nn (λ k. p k) j i"
            "meet_nn (λ k. p k) i j"
            "{s}"
            "{s}"
            && !super::term::is_builtin(f)
            && bs.len() == 1
            && let Some(b) = body.subst_dim(k, &d)
            && matches!(&e.defn, crate::syntax::Defn::Function(_))
            && matches!(&e.defn, crate::syntax::Defn::Function(cs) if cs.len() == 1
            (is_plain_binder(k) && !body.mentions(k)).then(|| (**body).clone())
            (None, _) => true,
            (parts.into_iter().filter(|(c, _)| !c.is_bot()))
            (Self::v_shape(&faces_t), Self::v_shape(&faces_e))
            (Some(_), None) => true,
            (Some(t), Some(b)) => crate::antt::show(t) == crate::antt::show(b),
            (Some(x), Some(y)) => (two_neg, x, y),
            )
            ),
            ),
            ),
            ),
            *v,
            .collect()
            .fields
            .find(|f| f.is("Agda.Builtin.Cubical.Equiv.isEquiv.equiv-proof"))
            .keys()
            .map(|a| {
            .map_or_else(|| "equiv-proof".to_string(), |f| self.field_local(f));
            // 'q .snd {x}' as 'snd {…} q {x}': a function applied, not the pair's component)
            // (the projection applied to the pair and to nothing more: the pair is its last
            // a constant line: transp (λ _ → A) φ a with φ = x or ~x
            // Agda's 'λ { _ → u }' / 'λ { (φ = i1) → u }': a pattern λ whose one clause binds
            // argument and its only visible one. 'q .snd x' arrives as 'snd {…} q x', and
            // be variables or dots; they are bound to unknown
            // just the proof — the same partial element as 'λ o → u'
            // over that system's faces; otherwise one face on the ambient cofibration.
            // passes the proof to a system (λ o → Te o .snd, as Glue's arguments do), split e
            // trailing patterns beyond the given arguments (the IsOne proof, typically) must
            // λ o → e : a partial element that binds the proof (which antt never names). If e
            // σ indexed by de Bruijn: unbound slots (an IsOne proof not supplied) become unknown
            1 => Some((Dim::Var(r0), u, None)),
            2 => {
            ],
            _ => "j".into(),
            _ => (Dim::Var(ivar.clone()), Dim::Zero),
            _ => false,
            _ => None,
            _ => None,
            _ => None,
            _ => None,
            _ => None,
            _ => return None,
            _ => return None,
            _ => self.filled(line, lam, ann, e, dim_a, cx),
            _ => self.hole("a dependent line applied to a nested interval expression"),
            _ => Some(one(default?, t, cx)),
            _ => unreachable!("atomic handled above"),
            _ if let Some((sq, x, y)) = named_square(e) => {
            _ if let Some((sq, x, y)) = named_square(e) => {
            Arg {
            Box::new(ITm::Max(Box::new(ITm::Min(v("j"), n(v("j")))), v("l"))),
            Box::new(ITm::Min(n(v("i")), n(v("j")))),
            Box::new(ITm::Min(v("i"), v("j"))),
            c.pats
            c.pats.iter().any(|p| matches!(&p.value, Pattern::Con(c, ps) if ps.is_empty() && (c.is(I0) || c.is(I1))))
            cx.pop(1);
            cx.push(name.clone(), kind);
            entries: HashMap::new(),
            Err((t, e)) => {
            Ex::app(
            Ex::app(e, vec![EArg::Proj("0".into())]),
            Ex::apply(f, dims.into_iter().map(Ex::Dim))
            Ex::Coe(r, s, j, Box::new(ty), Box::new(cap))
            Ex::lam(
            Ex::Tuple(xs) if xs.len() == 2 => xs[k].clone(),
            faces.iter().find_map(|(c, e)| match c {
            for (p, a) in cl.pats.iter().zip(args.iter()) {
            for one in [false, true] {
            if (is_var(a, i) && is_var(b, j)) || (is_var(a, j) && is_var(b, i)) {
            if *x == j {
            if cl.pats[args.len().min(cl.pats.len())..]
            if first {
            if forward {
            ITm::Max(a, b) => match (a.simplify(), b.simplify()) {
            ITm::Min(a, b) => match (a.simplify(), b.simplify()) {
            ITm::Min(a, b) | ITm::Max(a, b) => a.atomic().is_some() && b.atomic().is_some(),
            ITm::Min(a, b) | ITm::Max(a, b) => {
            ITm::Min(a, b) | ITm::Max(a, b) if a.atomic().is_some() && b.atomic().is_some() => {
            ITm::Min(p, q) | ITm::Max(p, q) if let (ITm::Var(y), ITm::Var(z)) = (&**p, &**q) => {
            ITm::Neg(a) => a.atomic().is_some(),
            ITm::Neg(e) => match &**e {
            ITm::Neg(e) => match e.simplify() {
            ITm::Neg(inner) => {
            ITm::Neg(inner) if inner.atomic().is_some() => {
            ITm::Neg(inner) if let ITm::Var(y) = &**inner => {
            ITm::One => at_point(line, dim_a),
            ITm::One => Some(Dim::One),
            ITm::Var(i) => (Dim::One, Dim::Var(i.clone())),
            ITm::Var(i) => (i.clone(), IMAX, true),
            ITm::Var(v) => Some(Dim::Var(v.clone())),
            ITm::Var(v) => Some(v.clone()),
            ITm::Var(y) => named(cx, "meet", vec![Dim::Var(y.clone()), dim_a]),
            ITm::Zero => at_point(line, Dim::Zero),
            ITm::Zero => Some(Dim::Zero),
            ITm::Zero | ITm::One | ITm::Var(_) => true,
            let (a, b) = (&*args[0].value, &*args[1].value);
            let (r, s) = r_to_s(ivar);
            let applied = db::apply(&reduced, &args[cl.pats.len().min(args.len())..]);
            let cap = em.term(a, cx, m);
            let f = Ex::app(self.support_ex(name, cx), filler_args(ann, lam.clone()));
            let j = cx.bind(&jname, LocalKind::Dim);
            let LamB::Plain(k) = &bs[0];
            let mut cof = Cof::top();
            let mut first = true;
            let mut sigma: Vec<Option<Rc<Term>>> = vec![None; n];
            let n = cl.tel.len();
            let name = cx.fresh_but(suggestion, |n| e.mentions(n));
            let reduced = db::subst(body, 0, &sigma);
            let sigma: Vec<Rc<Term>> = sigma
            let Some(body) = &cl.body else { continue };
            let sq = Ex::app(self.support_ex(sq.name, cx), filler_args(ann, lam));
            let ty = em.term(t, cx, m);
            match e {
            match e {
            matches!(t, Term::Def(f, a) if f.is(INEG) && a.len() == 1 && matches!(&*a[0].value, Term::Var(x, b) if *x == k && b.is_empty()))
            matches!(t, Term::Var(x, a) if *x == k && a.is_empty())
            name
            None => true,
            Ok(te) => {
            omega: true,
            order: vec![],
            other => db::apply(
            other => Ex::app(other.clone(), vec![EArg::Proj(k.to_string())]),
            other => other,
            other => {
            out.push((cof, applied));
            proof(&e),
            Rc::new(rewrite_connection(b, op, i_idx, depth + 1, neg_j)?),
            Rc::new(rewrite_connection(b, op, i_idx, depth + 1, neg_j)?),
            Rc::new(rewrite_connection(l, op, i_idx, depth, neg_j)?),
            Rc::new(rewrite_connection(l, op, i_idx, depth, neg_j)?),
            relevant: true,
            render(ITm::Max(n(v("j")), n(v("i")))),
            render(ITm::Min(n(v("i")), n(v("j")))),
            render(ITm::Neg(Box::new(ITm::Min(v("i"), v("j"))))),
            return at_point(&line, d);
            return b;
            return c;
            return c;
            return Ex::apply(line, [Ex::Dim(d)]);
            return false;
            return l.clone();
            return match &phi {
            return None;
            return None;
            return None;
            return None;
            return None;
            return self.hole("Glue along a cofibration other than the univalence shape (r = 0 [, r = 1]); V covers only that");
            return self.hole("glue along a cofibration other than the univalence shape");
            return self.hole("glue whose equivalence system is not of the univalence shape");
            return self.hole("glue whose r = 1 equivalence is not the identity (not V's shape)");
            return self.hole("Glue whose r = 1 side is not (A , idEquiv A): V's r = 1 side is the base with the identity, this would mean something else");
            return self.hole("Glue whose type and equivalence systems disagree");
            return self.hole("glue whose type and equivalence systems disagree");
            return self.hole("glue with a system of unrecognized shape");
            return self.hole("glue with an equivalence system of unrecognized shape");
            return self.hole("unglue along a cofibration other than the univalence shape");
            return self.hole("unglue whose r = 1 equivalence is not the identity (not V's shape)");
            return self.hole("unglue with an equivalence system of unrecognized shape");
            return Some(Ex::apply(sq, [Ex::Dim(Dim::Var(x)), Ex::Dim(Dim::Var(y))]));
            return Some(mk(self, Dim::Zero, Dim::One, &body, cx));
            return Some(mk(self, r, s, &rewritten, cx));
            return Some(self.term(a, cx, m));
            return sq;
            s,
            s,
            s.starts_with(
            s.starts_with("hcom 0 1 (p 0) [ i = 0 ↦ a. hcom 0 a (p 0) ["),
            self.paths.borrow_mut().remove("filler");
            Some(e) => e.as_deref().is_some_and(|t| self.is_id_equiv(t)),
            Some(Term::Def(f.clone(), go_args(args, depth)?))
            Some(Term::Var(*x, go_args(args, depth)?))
            Term::Con(c, args) if args.is_empty() && c.is(I0) => Some(ITm::Zero),
            Term::Con(c, args) if args.is_empty() && c.is(I1) => Some(ITm::One),
            Term::Def(_, args) | Term::Var(_, args) | Term::Con(_, args) => {
            Term::Def(f, _) if f.is(ID_EQUIV) => true,
            Term::Def(f, args) => {
            Term::Def(f, args) if (f.is(IMIN) || f.is(IMAX)) && args.len() == 2 => {
            Term::Def(f, args) if f.is(EMPTY) => Some(Vec::new()),
            Term::Def(f, args) if f.is(INEG) && args.len() == 1 => {
            Term::Def(f, args) if f.is(POR) && args.len() >= 6 => {
            Term::Def(f, args) if self.is_face_function(f) => self.system_faces_terms(f, args, cx),
            Term::Def(f, args) if self.is_interval_function(f) => {
            Term::Def(p, args) if p.is(SIGMA_SND) => match args.split_last() {
            Term::Lam(_, _, b) => (**b).clone(),
            Term::Lam(_, _, body) => {
            Term::Lam(_, x, _) if x != "_" => x.clone(),
            Term::Lam(_, x, body) => (
            Term::PatLam(clauses, pargs)
            Term::Var(x, args) if args.is_empty() => match &cx.lookup(*x)?.kind {
            ty = b;
            ty = b;
            v("i"),
            vec![
            visibility: crate::syntax::Visibility::Visible,
            x.clone(),
            x.clone(),
            {
            {
            |t: &Term, cx: &mut Cx| -> Sourced { (self.term(t, cx, m), Some(Rc::new(t.clone()))) };
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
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
            },
            },
            },
            },
            },
            },
            },
            };
        !s.contains(". (λ") && !s.contains("((λ") && !s.starts_with("(λ")
        && bs.len() == 1
        &self,
        &self,
        &self,
        &self,
        &self,
        &self,
        &self,
        &self,
        &self,
        (_, _, Some(y), Some(x)) => (one_neg, x, y),
        (Some(x), Some(y), _, _) => (one_neg, x, y),
        ))),
        ))),
        )),
        )),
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
        // (a face that cannot hold is dropped BEFORE its value is translated: otherwise a hole in that
        // (a face the emitter wrote itself, a hole, has no term and is not the identity)
        // (both unglue and prim^unglue hand us primGlue's {e} system: equivalences, not pairs)
        // (fold.rs) whatever is rendered from here on stands under a face
        // (i ∧ j) ∨ (~i ∧ ~j): faces i=0 ↦ rev L j, i=1 ↦ L j, j=0 ↦ rev L i, j=1 ↦ L i
        // (this 'rev' reshapes the equivalence's contraction; it stands for no interval term of
        // a face that is itself one variable met twice contracts by its own hcom to stage a
        // a line that does not mention its variable is constant: Agda's refl (~ i), refl (i ∧ j)
        // a two-variable face that is not a named shape contracts by its own hcom to stage a:
        // an expression the one-variable fillers would only render by composition ('rev (λ l.
        // compositions of constant lines, not the points Agda has there — gets one filler with
        // constant everywhere); Agda leaves 'transp (λ i → C (f (u (i ∨ i1)))) i1 x' in
        // elaborated implicit arguments, where the family need not be syntactically constant
        // every face strict instead (Core.Everything meet_n etc., or the same construction
        // i = 0 ↦ rev L l (rev_f), i = 1 ↦ L (j ∧ ~l) = meet_n L l j (meet_ns), j = 0 ↦
        // i ∨ ~i: both faces L 1 — tubes contract L 1 to L 0 along a, the cap is L 0, and every
        // i's de Bruijn index in cx, then +1 under the family's binder
        // inline): 'square'
        // isEquiv's one field, spelled as the record's declaration spells it (--qualified-labels)
        // j = 0 ↦ meet L i l (kmeet), j = 1 ↦ L i (meet L i a), l likewise
        // L ((~i ∨ j) ∧ ~l): the named two-variable faces contract by their stage-a fillers —
        // L (i ∧ (j ∨ l)): faces i = 0 ↦ L 0, i = 1 ↦ join L j l (contracted by kjoin),
        // L (i ∨ (j ∧ ~j) ∨ l) at i = 0 is L ((j ∧ ~j) ∨ l)
        // L (~i ∧ ~l) = meet_nn L i l (meet_nns), l = 0 ↦ L (~i ∨ j) = join_n L i j (join_ns),
        // l = 1 ↦ L 0
        // meet L l j) i' for L (~ i ∧ j)) — which leaves the inner variables' faces as
        // negation is pushed inward first: ~(i ∧ j) is ~i ∨ ~j
        // point of the line is p applied, never (λ k. p k) applied
        // reduce to the point, and so must the translation (a filler of a constant line is a
        // stuck composition in antt, not the point)
        // T[i ∨ ~j] under φ = i runs from 1 to i
        // the body of the family under its binder j
        // the filler idioms: every j sits inside 'i ∨ j' (φ = i) or 'i ∧ j' (φ = ~i)
        // the fillers take the line as a one-binder λ; its points (L 0, L a) are taken from
        // the line as given, β-reduced when that is a λ (antt does not infer a λ in head position)
        // the primitive shapes: ~ x, x ∧ y, x ∨ y over atoms
        // the primitives keep the one-variable fillers
        // the same with j reversed: T[i ∧ ~j] under φ = ~i runs from i (j=0) to 0 (j=1);
        // the source, so it is not what the tag "filler" records)
        // transp A i1 a = a in Agda whatever A is (φ = i1 requires the transport to be
        // value is reported though the text has none)
        // ~i ∧ j and j ∧ ~i are both L (~i ∧ j) = meet_n L i j; likewise the other three shapes
        // φ = i: the connection is ∨ and the coercion runs i → 1; φ = ~i: ∧, 0 → i
        ])
        _ => match (neg_var(a), neg_var(b)) {
        _ => None,
        _ => None,
        _ => None,
        _ => return None,
        a: &str,
        a: &Term,
        ann: Option<&Ex>,
        args.iter()
        args: &[crate::syntax::Arg<Rc<Term>>],
        assert!(
        assert!(
        assert!(no_lambda_head(&s), "{s}");
        assert!(no_lambda_head(&s), "{s}");
        assert!(no_lambda_head(&s), "{s}");
        assert!(no_lambda_head(&s), "{s}");
        assert!(no_lambda_head(&s), "{s}");
        assert!(s.contains("j = 0 ↦ a. hcom 0 a (p 0) ["), "{s}");
        assert_eq!(
        assert_eq!(
        assert_eq!(
        assert_eq!(
        assert_eq!(
        assert_eq!(cx.locals.len(), before, "a fresh dimension was not popped");
        assert_eq!(render(ITm::Max(v("i"), n(v("j")))), "join_n (λ k. p k) j i");
        assert_eq!(render(ITm::Min(n(v("i")), v("j"))), "meet_n (λ k. p k) i j");
        assert_eq!(render(ITm::Min(v("i"), v("j"))), "meet (λ k. p k) i j");
        assert_eq!(render(ITm::Min(v("j"), n(v("i")))), "meet_n (λ k. p k) i j");
        assert_eq!(render(ITm::Neg(v("i"))), "rev (λ k. p k) i");
        assert_eq!(render(ITm::Var("i".into())), "p i");
        assert_eq!(s, "hcom 0 1 (p 0) [ i = 0 ↦ a. p a | i = 1 ↦ a. p a ]");
        base: &Term,
        base: Option<&Ex>,
        Box::new(ITm::Neg(e))
        Box::new(ITm::Var(x.into()))
        clauses.iter().any(|c| {
        cx.pop(1);
        cx.pop(1);
        cx.pop(1);
        cx.pop(4);
        cx.push("i".into(), LocalKind::Dim);
        cx.push("j".into(), LocalKind::Dim);
        cx.push("l".into(), LocalKind::Dim);
        cx.push("p".into(), LocalKind::Term(None));
        cx: &mut Cx,
        cx: &mut Cx,
        cx: &mut Cx,
        cx: &mut Cx,
        cx: &mut Cx,
        cx: &mut Cx,
        cx: &mut Cx,
        cx: &mut Cx,
        default: Option<Cof>,
        default: Option<Cof>,
        default: Option<Cof>,
        default: Option<ITm>,
        e1: Option<&Option<Rc<Term>>>,
        e: &ITm,
        e_sys: &Term,
        else {
        Ex::Hcom(Dim::Zero, to, Box::new(at_point(line, Dim::Zero)), tubes)
        Ex::Lam(bs, body) if bs.len() == 1 => {
        Ex::lam(vec![LamB::Plain(k)], body)
        Ex::Tuple(vec![
        Ex::V(r, Box::new(t0), Box::new(a), Box::new(eq))
        Ex::Vin(r, Box::new(t0), Box::new(av))
        Ex::Vproj(r, Box::new(gv), Box::new(eq))
        f: &crate::syntax::QName,
        fn go(e: &ITm, out: &mut Vec<String>) {
        fn go(e: &ITm, v: &str, one: bool) -> ITm {
        for cl in clauses {
        for v in &e.vars() {
        go(self, &mut out);
        go(self, v, one).simplify()
        if !any_face {
        if !body.mentions(0) {
        if !had_filler {
        if !self.ctors.get(c).is_some_and(|(o, _)| self.is_sigma(o)) || args.len() < 2 {
        if !self.r1_is_identity(None, e1.as_ref().map(|(_, source)| source), None) {
        if !self.r1_is_identity(None, e1.as_ref().map(|(_, source)| source), None) {
        if !self.r1_is_identity(t1.as_ref(), e1.as_ref().map(|(_, source)| source), Some(&a)) {
        if e.primitive() {
        if is_plain_binder(k)
        if let Ex::Lam(bs, _) = l
        if let Some((sq, x, y)) = named_square(e) {
        if let Some(c) = constant_line(&line) {
        if let Some(c) = constant_line(&line) {
        if let Some(d) = e.atomic() {
        if let Some(d) = e.atomic() {
        if let Some(rewritten) = rewrite_connection(&body, op, i_idx, 0, false) {
        if let Some(sq) = self.square(&line, ann, e, cx) {
        if neg_j && k == j {
        if phi == ITm::One {
        if phi == ITm::Zero {
        if r != r2 {
        if r != r2 || t1.is_some() != e1.is_some() {
        info: crate::syntax::ArgInfo {
        ITm::Max(a, b) => (false, &**a, &**b),
        ITm::Max(a, b) => Cof::and(cof0(a), cof0(b)),
        ITm::Max(a, b) => Cof::or(cof1(a), cof1(b)),
        ITm::Min(a, b) => (true, &**a, &**b),
        ITm::Min(a, b) => Cof::and(cof1(a), cof1(b)),
        ITm::Min(a, b) => Cof::or(cof0(a), cof0(b)),
        ITm::Neg(a) => match &**a {
        ITm::Neg(e) => cof0(e),
        ITm::Neg(e) => cof1(e),
        ITm::One => Cof::bot(),
        ITm::One => Cof::top(),
        ITm::Var(v) => Cof::Eq(Dim::Var(v.clone()), Dim::One),
        ITm::Var(v) => Cof::Eq(Dim::Var(v.clone()), Dim::Zero),
        ITm::Var(v) => Some(v.clone()),
        ITm::Zero => Cof::bot(),
        ITm::Zero => Cof::top(),
        lam: &Ex,
        let (faces_t, faces_e) = match te {
        let (ivar, op, forward): (String, &str, bool) = match &phi {
        let (k, body): (String, Term) = match u {
        let (r, s) = match &phi {
        let (r0, u) = at(Dim::Zero)?;
        let (Some((r, t0, t1)), Some((r2, (e0, _), e1))) =
        let a = cx.bind("a", LocalKind::Dim);
        let a = self.term(base, cx, m);
        let any_face = clauses.iter().any(|c| {
        let at = |eps: Dim| {
        let av = self.term(a, cx, m);
        let b = bind("b", LocalKind::Term(None));
        let before = cx.locals.len();
        let body = Ex::apply(l.clone(), [Ex::Dim(Dim::Var(k.clone()))]);
        let body: Term = match family {
        let center = Ex::app(proof(&e), vec![EArg::Proj("0".into())]);
        let contr = Ex::app(
        let crate::syntax::Defn::Function(clauses) = &self.entry(f)?.defn else {
        let dflt = default.map(|e| cof1(&e));
        let dim_a = Dim::Var(a.to_string());
        let each = |parts: Vec<(Cof, Term)>, cx: &mut Cx| -> Vec<(Cof, Sourced)> {
        let em = Emitter::new(&lib, &names, false);
        let eq = self.to_equiv(e0, cx);
        let eq = self.to_equiv(e0, cx);
        let equiv_ok = match e1 {
        let equiv_proof = self
        let eta = |l: &Ex, cx: &mut Cx| -> Ex { self.eta_line(l, cx) };
        let faces = self.sourced_faces(t, default, cx, m)?;
        let fs = self.faces(&body, dflt, cx, m);
        let gv = self.term(g, cx, m);
        let had_filler = self.paths.borrow().contains("filler");
        let i_idx = cx.locals.iter().rev().position(|l| l.name == ivar)? + 1;
        let is_end = |c: &crate::syntax::QName| c.is(I0) || c.is(I1);
        let jname = match family {
        let k = bind("k", LocalKind::Dim);
        let k = cx.bind("k", LocalKind::Dim);
        let k2 = bind("k'", LocalKind::Dim);
        let lam = self.eta_line(&line, cx);
        let lam = self.eta_line(line, cx);
        let LamB::Plain(k) = &bs[0];
        let lib = super::super::Library {
        let mk = |em: &Self, r: Dim, s: Dim, t: &Term, cx: &mut Cx| -> Ex {
        let mut bind = |suggestion: &str, kind: LocalKind| {
        let mut cx = Cx::new(HashSet::new());
        let mut out = Vec::new();
        let mut out = Vec::new();
        let mut tubes: Vec<(Cof, String, Ex)> = Vec::new();
        let mut ty: &Term = &e.ty;
        let mut ty: &Term = &e.ty;
        let named = |cx: &Cx, name: &'static str, dims: Vec<Dim>| -> Ex {
        let names = Names::new(vec![]);
        let one = |c: Cof, t: &Term, cx: &mut Cx| each(vec![(c, t.clone())], cx);
        let out = em.at_interval(Ex::name("p"), &e.simplify(), &mut cx);
        let out = self.faces_inner(t, default, cx, m);
        let phi = self.interval(phi, cx)?;
        let phi_c = self.cof(phi, cx);
        let phi_c = self.cof(phi, cx);
        let phi_c = self.cof(phi, cx);
        let proof = |e: &Ex| {
        let r_to_s = |i: String| {
        let rev = self.support_ex("rev", cx);
        let reversed = Ex::apply(rev, [Ex::lam(vec![LamB::Plain(k2)], contr)]);
        let reversed = Ex::apply(reversed, [Ex::Dim(Dim::Var(k.clone()))]);
        let rewritten = rewrite_connection(&body, op, i_idx, 0, true)?;
        let s = render(ITm::Max(
        let s = render(ITm::Max(
        let s = render(ITm::Max(Box::new(ITm::Min(v("i"), n(v("i")))), v("j")));
        let s = render(ITm::Max(v("i"), n(v("i"))));
        let s = render(ITm::Min(Box::new(ITm::Max(n(v("i")), v("j"))), n(v("l"))));
        let s = render(ITm::Min(v("i"), Box::new(ITm::Max(v("j"), v("l")))));
        let Some((r, (e0, _), e1)) = Self::v_shape(&fe) else {
        let Some((r, t0, t1)) = Self::v_shape(&ft) else {
        let Some((r2, _, e1)) = Self::v_shape(&fe) else {
        let Some(crate::syntax::Defn::Function(clauses)) = self.entry(f).map(|e| &e.defn) else {
        let Some(e) = self.entry(f) else { return false };
        let Some(e) = self.entry(f) else { return false };
        let Some(fe) = self.sourced_faces(e_sys, phi_c, cx, m) else {
        let Some(fe) = self.sourced_faces(e_sys, phi_c, cx, m) else {
        let Some(ft) = self.faces(t_sys, phi_c.clone(), cx, m) else {
        let Term::Con(c, args) = t else {
        let translated =
        let type_ok = match (t1, base) {
        let x = bind("fib", LocalKind::Term(None));
        line: &Ex,
        m: &str,
        m: &str,
        m: &str,
        m: &str,
        m: &str,
        m: &str,
        match e {
        match e {
        match e {
        match e {
        match faces.len() {
        match self {
        match self {
        match self {
        match t {
        match t {
        match t {
        match t {
        other => Some(other.clone()),
        out
        out
        phi: &Term,
        phi: &Term,
        self.at_interval_ann(line, None, e, cx)
        self.fired("glue");
        self.fired("glue");
        self.fired("glue");
        self.fold.borrow_mut().under_face += 1;
        self.fold.borrow_mut().under_face -= 1;
        self.interval(t, cx).map(|e| cof1(&e))
        self.interval_raw(t, cx).map(ITm::simplify)
        show(&out)
        Some(args[args.len() - 2 + k].value.clone())
        Some(faces.into_iter().map(|(c, (e, _))| (c, e)).collect())
        Some(fs?.into_iter().map(|(c, e)| (c, k.clone(), e)).collect())
        Some(mk(self, r, s, &rewritten, cx))
        Some(out)
        Some(self.filled(line, &lam, ann, e, Dim::One, cx))
        super::sig::is_def(ty, super::sig::INTERVAL)
        super::sig::is_def(ty, super::sig::LEVEL)
        t1: Option<&Ex>,
        t: &Term,
        t: &Term,
        t: &Term,
        t_sys: &Term,
        te: Result<&Term, (&Term, &Term)>,
        Term::Con(c, args) => Some(Term::Con(c.clone(), go_args(args, depth)?)),
        Term::Def(f, args) => Some(Term::Def(f.clone(), go_args(args, depth)?)),
        Term::Def(f, args) if f.is(op) && args.len() == 2 => {
        Term::Lam(v, x, b) => Some(Term::Lam(
        Term::Meta(mm, args) => Some(Term::Meta(mm.clone(), go_args(args, depth)?)),
        Term::PatLam(..) => None,
        Term::Pi(a, x, b) => Some(Term::Pi(
        Term::Sort(crate::syntax::Sort::Prop(l)) => Some(Term::Sort(crate::syntax::Sort::Prop(
        Term::Sort(crate::syntax::Sort::Set(l)) => Some(Term::Sort(crate::syntax::Sort::Set(
        Term::Var(x, args) => {
        type_ok && equiv_ok
        u: &Term,
        use crate::syntax::Arg;
        v.push(EArg::Imp("A".into(), t.clone()));
        value: t,
        while let Term::Pi(_, _, b) = ty {
        while let Term::Pi(_, _, b) = ty {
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
    !k.is_empty() && !k.contains(|c: char| c.is_whitespace() || "(),".contains(c))
    #[test]
    #[test]
    #[test]
    (x != y).then_some((sq, x, y))
    ) -> bool {
    ) -> Ex {
    ) -> Ex {
    ) -> Ex {
    ) -> Option<Vec<(Cof, Ex)>> {
    ) -> Option<Vec<(Cof, Sourced)>> {
    ) -> Option<Vec<(Cof, Sourced)>> {
    ) -> Option<Vec<(Cof, String, Ex)>> {
    ) -> Option<Vec<(Cof, Term)>> {
    ///
    ///   0 ↦ L 0;  1 ↦ L a;  y ↦ meet L y a;  ~ y ↦ rev_f L y a;
    ///   contractions one variable down, so its faces are right by construction).
    ///   join run to stage a would NOT do: meet's y = 1 face at stage a is conn L a z, not
    ///   join_nns);  anything else ↦ its own 'filled', stopped at stage a (its tubes are these
    ///   meet L z a, so Core.Everything gives each a contraction with exactly these faces;
    ///   the four named squares ↦ the same hcom run to a (Core's meet_ns, meet_nns, join_ns,
    ///   y ∧ z (Core's meet) ↦ kmeet L y z a;  y ∨ z (Core's join) ↦ kjoin L y z a — meet and
    /// 'filled' agree). Per rendering:
    /// 'restrict' is confluent and each normal form has one rendering). The four common
    /// 'square' spelled out: hcom 0 → 'to' from L 0 with one contraction tube per face of 'e'
    /// 'u : (k : I) → Partial φ A' as tubes binding k.
    /// 'λ i. A i' or anything of type 𝕀 → Type) varies: through rev_p/meet_p/join_p and, for
    /// (a variable, an unrecognized shape). A face that cannot hold is left out, so there may be
    /// (e.0 , λ b. ((e.1.equiv-proof b).0 , λ x k. rev (λ k'. (e.1.equiv-proof b).1 x k') k))
    /// (split_on_system), which is that pair's second component.
    /// (which see). 'to' is 1 for the square itself, a stage variable for a contraction.
    /// A function whose result type is Level (the library's 'ℓ' : Level ; ℓ' = _' idiom for
    /// A function whose result type is the interval (φ i = i ∨ ~ i helpers): antt has no
    /// A line as a one-binder λ (η-expanded when it is not one already).
    /// A line at an interval expression that is not a primitive shape (x, ~ x, x ∧ y, x ∨ y):
    /// A system of the univalence shape: faces exactly {r = 0 ↦ u, r = 1 ↦ v} (or just r = 0);
    /// A term in cofibration position.
    /// A term mentioning a system application (a face function applied) somewhere along its
    /// Agda term, so a definition that is merely called idEquiv, with another qualified name,
    /// Agda's constant simplifications: i0 ∧ r = i0, i1 ∧ r = r, i0 ∨ r = r, i1 ∨ r = i1,
    /// Agda's equivalence (f , isEquiv-record with the contraction center-to-point) reshaped
    /// An applied λ — '(λ k. …) d' — can only stand first in a tube body, as the cap, or
    /// antt refuses text under such a face (docs/kernel/cubical.md "Dead positions").
    /// application of Cubical.Foundations.Equiv.Base.idEquiv? V makes the r = 1 side the base
    /// Apply a line (an antt expression denoting a function of one dimension) at an interval
    /// As 'at_interval', for a line whose type 'fam' (a line of types, as an antt expression
    /// As 'at_interval', giving the fillers their type argument '{A = ty}' when it is known —
    /// As 'faces', each value with the Agda term it was translated from (the term stands in
    /// atom, ~ x, and x ∧ y, x ∨ y over any two atoms (x ∧ x included: meet L x x is strict on
    /// cofibration the context says the element is defined on, used when the term is opaque
    /// contraction of e[x := ε]'s rendering (the property that makes adjacent tubes of
    /// contracts that face's own rendering to L 0 ('contraction') — so that every face of the
    /// declared in a file of another name, such as Cubical.agda ('QName::is' asks the name's
    /// definitions, so it is read as a level expression where used (Emitter::level) and not
    /// dimension 'a' from L 0 to e's rendering whose own face at each x = ε is, again, the
    /// Does 'f' have face clauses (i0/i1 patterns)? Such functions are inlined, never emitted.
    /// emitted as a declaration.
    /// expression, and adjacent tubes agree on their shared edge because both restrict there
    /// expression, through the strict-boundary fillers for the non-atomic shapes:
    /// fewer than Agda wrote, or none: Agda leaves 'i1 = i0' in elaborated implicit arguments, and
    /// file too; a file that REPLACES the library's Cubical/Foundations/Equiv/Base.agda is, for
    /// Glue at the univalence shape → V. 'base' is Agda's A (the φ-everywhere type), 'te' the
    /// glue at the univalence shape → vin r t0 a ('e_sys' is primGlue's {e}, checked for the
    /// identity on the r = 1 side like the type).
    /// If 'f' is defined by face clauses (patterns i0/i1 on interval arguments, the shape of a
    /// in any number of variables, through 'square'.
    /// interval-valued functions, so its single all-variable clause is inlined at each use.
    /// is kept off every name 'e' mentions (an import is printed bare unless a binder in scope
    /// is not taken for it however it is printed; nor is one with that very qualified name
    /// Is this face's equivalence, as Agda has it, the library's identity equivalence: an
    /// its faces too).
    /// L (~ x) = rev L x;  L (a ∧ b) = meet L a b;  L (a ∨ b) = join L a b; every other shape,
    /// leaves rev's implicit A undetermined, and antt never infers a constructor's type).
    /// lifted system λ{ (i = i0) → … } or of Prelude's doubleComp-faces), the faces of 'f args',
    /// names only). A face the emitter wrote itself, a hole, carries no term.
    /// naming an inferred level, or 'ℓ* = ℓ-maxList (…)'): antt has no Level-valued
    /// needed when the line's body does not synthesize (a constructor: 'rev (λ k. push a k) i'
    /// once); every other shape, in two variables or more, is spelled out. None for the
    /// ONE composition along a fresh direction 'a' from L 0, with a tube per face x = ε that
    /// One of the shapes the one-variable fillers render directly with every face strict: an
    /// over a system of pairs reaches here as the second projection of a literal pair
    /// parenthesized as an argument; as a filler's ARGUMENT the λ is fine.
    /// partial family of (T , e) pairs (Cubical.Core.Glue.Glue's argument) or 't' and 'e'
    /// primitive shapes (today's rev/meet/join, unchanged).
    /// primTransp (λ j → T) φ a, by the idiom table; None when no Cartesian form applies.
    /// Read a term of Agda type I as an interval expression (simplified).
    /// Read a term of Agda type I as an interval expression.
    /// reduces), so negation stands only on variables.
    /// Render L at 'e' for a named line p, in a context binding the dimensions i, j and l.
    /// replaced by the face's value. None if no system is found.
    /// result is, by hcom's tube law, exactly what this module renders for the restricted
    /// returns (r, u, v?).
    /// separately (primGlue's).
    /// spine of arguments: the term under each of that system's faces, with the application
    /// The binders are written around 'e', which was translated before they existed, so each
    /// The expression at v := 0 (one = false) or v := 1, simplified.
    /// the face's own context, which may bind a proof more than 'cx' does: look at its global
    /// The faces of a partial element: a list of (cofibration, term). 'default' is the
    /// the four named two-variable shapes, meet_np/meet_nnp/join_np/join_nnp; other shapes are holes.
    /// The k-th component of a literal pair of Agda's built-in Σ, None for any other term.
    /// The tube of 'square' for a face whose restricted expression is 'e': a line in the fresh
    /// The univalence shape's r = 1 side must be (base , idEquiv base): check the faces that
    /// The variables the expression mentions, in order of first occurrence.
    /// their values as Agda terms (substituted, β-reduced).
    /// this test, the library's). 'Te o .snd'
    /// to the contraction of the same doubly-restricted expression (De Morgan normalization by
    /// to the kernel's Equiv Σ (contraction point-to-center), inline:
    /// two-variable shapes are Core.Everything's meet_n / meet_nn / join_n / join_nn (L written
    /// type with the identity; any other equivalence there is not V. The test reads the face's
    /// unglue at the univalence shape → vproj r g (toEquiv e0).
    /// v_shape set aside. 'base' is the translated base type when known.
    /// when it is printed shadows it).
    /// ~ i0 = i1, ~ i1 = i0, ~ ~ r = r, and De Morgan's laws pushing ~ inward (as Agda's primINeg
    crate::syntax::Arg {
    dep: "join_nnp",
    dep: "join_np",
    dep: "meet_nnp",
    dep: "meet_np",
    dep: &'static str,
    Ex::apply(line.clone(), [Ex::Dim(d)])
    fn component(e: &Ex, k: usize) -> Ex {
    fn contraction(
    fn eta_line(&self, l: &Ex, cx: &mut Cx) -> Ex {
    fn faces_inner(
    fn filled(&self, line: &Ex, lam: &Ex, ann: Option<&Ex>, e: &ITm, to: Dim, cx: &mut Cx) -> Ex {
    fn interval_raw(&self, t: &Term, cx: &Cx) -> Option<ITm> {
    fn is_id_equiv(&self, t: &Term) -> bool {
    fn n(e: Box<ITm>) -> Box<ITm> {
    fn no_lambda_head(s: &str) -> bool {
    fn other_shapes_are_spelled_out_without_a_lambda_in_head_position() {
    fn pair_component(&self, t: &Term, k: usize) -> Option<Rc<Term>> {
    fn primitive(&self) -> bool {
    fn r1_is_identity(
    fn render(e: ITm) -> String {
    fn split_on_system(&self, t: &Term, cx: &mut Cx) -> Option<Vec<(Cof, Term)>> {
    fn square(&self, line: &Ex, ann: Option<&Ex>, e: &ITm, cx: &mut Cx) -> Option<Ex> {
    fn three_variable_shapes_fill_along_a_fresh_dimension_with_two_variable_contractions() {
    fn two_variable_shapes_take_the_named_fillers_in_the_right_order() {
    fn v(x: &str) -> Box<ITm> {
    fn v_shape<T: Clone>(faces: &[(Cof, T)]) -> Option<(Dim, T, Option<T>)> {
    if let Ex::Lam(bs, body) = line
    if let Some(t) = ann {
    let (min, a, b) = match e {
    let (sq, x, y) = match (neg_var(a), var(b), var(a), neg_var(b)) {
    let go_args = |args: &[Arg<Rc<Term>>], depth: usize| -> Option<Vec<Arg<Rc<Term>>>> {
    let i = i_idx + depth;
    let is_var = |t: &Term, k: usize| {
    let j = depth;
    let mut v = Vec::new();
    let neg_var = |t: &ITm| match t {
    let one_neg = if min { MEET_N } else { JOIN_N };
    let two_neg = if min { MEET_NN } else { JOIN_NN };
    let var = |t: &ITm| match t {
    match e {
    match e {
    match line {
    match t {
    Max(Box<ITm>, Box<ITm>),
    Min(Box<ITm>, Box<ITm>),
    name: "join_n",
    name: "join_nn",
    name: "meet_n",
    name: "meet_nn",
    name: &'static str,
    Neg(Box<ITm>),
    One,
    pub fn at_interval(&self, line: Ex, e: &ITm, cx: &mut Cx) -> Ex {
    pub fn at_interval_ann(&self, line: Ex, ann: Option<&Ex>, e: &ITm, cx: &mut Cx) -> Ex {
    pub fn at_interval_dep(&self, line: Ex, fam: Ex, e: &ITm, cx: &mut Cx) -> Ex {
    pub fn atomic(&self) -> Option<Dim> {
    pub fn cof(&self, t: &Term, cx: &Cx) -> Option<Cof> {
    pub fn faces(
    pub fn glue(
    pub fn glue_type(
    pub fn interval(&self, t: &Term, cx: &Cx) -> Option<ITm> {
    pub fn is_face_function(&self, f: &crate::syntax::QName) -> bool {
    pub fn is_interval_function(&self, f: &crate::syntax::QName) -> bool {
    pub fn is_level_function(&self, f: &crate::syntax::QName) -> bool {
    pub fn restrict(&self, v: &str, one: bool) -> ITm {
    pub fn simplify(self) -> ITm {
    pub fn sourced_faces(
    pub fn system_faces_terms(
    pub fn to_equiv(&self, e: Ex, cx: &mut Cx) -> Ex {
    pub fn transp(&self, family: &Term, phi: &Term, a: &Term, cx: &mut Cx, m: &str) -> Option<Ex> {
    pub fn tubes(
    pub fn unglue(&self, phi: &Term, e_sys: &Term, g: &Term, cx: &mut Cx, m: &str) -> Ex {
    pub fn vars(&self) -> Vec<String> {
    staged: "join_nns",
    staged: "join_ns",
    staged: "meet_nns",
    staged: "meet_ns",
    staged: &'static str,
    use crate::antt::show;
    use crate::names::Names;
    use crate::syntax::Arg;
    use std::collections::{HashMap, HashSet};
    use super::*;
    v
    v.push(EArg::Ex(line));
    Var(String),
    Zero,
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
    };
    };
    };
    };
    };
    };
#[cfg(test)]
#[derive(Clone, Copy)]
#[derive(Clone, Debug, PartialEq, Eq)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! Interval expressions, cofibrations, systems and the Kan-operation idioms.
/// 'neg_j', '~ (Var j)' in place of 'Var j') by 'Var j', failing if j occurs anywhere else.
/// 'λ k. C' with k not free in C: Some(C).
/// (over a line of types) and its stage-a contraction (the same hcom stopped at a).
/// (the negated, or first negated) variable and its second.
/// A De Morgan interval expression.
/// A face's value as translated, with the Agda term it was translated from (None for a value
/// A line at a dimension: 'L d', or, when the line is a one-binder λ, its body at d — a
/// A λ binder that is one name (not a tuple pattern '(q , α)' the printer packs into the
/// binder text — 'mentions' cannot see through those, so such a λ is never read as a line).
/// constant line is its point and '(λ k. t) d' would be a β-redex with a λ in head position,
/// done on this representation: Ex::subst_dim).
/// One of Core.Everything's four named two-variable fillers: its name, its dependent variant
/// Replace every 'op (Var i) (Var j)' (either order; j = Var depth, i = Var i_idx+depth; with
/// The cofibration 'e = 0'.
/// The cofibration 'e = 1'.
/// The cubical library's identity equivalence, which V has on its r = 1 side.
/// the emitter wrote itself: a hole).
/// The fillers' argument list: '{A = ty}' first when the type is known, then the line.
/// The named filler for ~x ∧ y, ~x ∧ ~y, ~x ∨ y, ~x ∨ ~y (either way round), with its first
/// The second projection of Agda's built-in Σ.
/// which antt does not infer (the application is kept only when the substitution cannot be
const ID_EQUIV: &str = "Cubical.Foundations.Equiv.Base.idEquiv";
const JOIN_N: NamedSquare = NamedSquare {
const JOIN_NN: NamedSquare = NamedSquare {
const MEET_N: NamedSquare = NamedSquare {
const MEET_NN: NamedSquare = NamedSquare {
const SIGMA_SND: &str = "Agda.Builtin.Sigma.Σ.snd";
fn at_point(line: &Ex, d: Dim) -> Ex {
fn constant_line(line: &Ex) -> Option<Ex> {
fn filler_args(ann: Option<&Ex>, line: Ex) -> Vec<EArg> {
fn is_plain_binder(k: &str) -> bool {
fn named_square(e: &ITm) -> Option<(NamedSquare, String, String)> {
fn rewrite_connection(t: &Term, op: &str, i_idx: usize, depth: usize, neg_j: bool) -> Option<Term> {
impl Emitter<'_> {
impl Emitter<'_> {
impl ITm {
impl ITm {
impl ITm {
mod tests {
pub const EMPTY: &str = "Agda.Primitive.Cubical.isOneEmpty";
pub const I0: &str = "Agda.Primitive.Cubical.i0";
pub const I1: &str = "Agda.Primitive.Cubical.i1";
pub const IMAX: &str = "Agda.Primitive.Cubical.primIMax";
pub const IMIN: &str = "Agda.Primitive.Cubical.primIMin";
pub const INEG: &str = "Agda.Primitive.Cubical.primINeg";
pub const POR: &str = "Agda.Primitive.Cubical.primPOr";
pub enum ITm {
pub fn cof0(e: &ITm) -> Cof {
pub fn cof1(e: &ITm) -> Cof {
pub fn vis(t: Rc<Term>) -> crate::syntax::Arg<Rc<Term>> {
pub type Sourced = (Ex, Option<Rc<Term>>);
struct NamedSquare {
use crate::antt::{Cof, Dim, EArg, Ex, LamB};
use crate::syntax::{Pattern, Term, Visibility, db};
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
};
};
};
};
