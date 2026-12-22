






































































































                                "constructor `{}`: the domain `{y}` of infinitary field `{name}` lives in `Type {l}`, which does not fit in the sort's `Type {most}`",
                                "is ill-scoped: a variable index past the constructor's parameters, fields and dimension",
                                "mentions a recursive field inside an external subterm — recursive fields stand only in boundary-term position (antt's docs/kernel/signatures.md R2 and the counterexample at its end)",
                                c.name
                            "constructor `{}`: field `{name}` lives in `Type {l}`, which does not fit in the sort's `Type {most}`",
                            "constructor `{}`: recursive field `{name}` targets sort #{tgt} of {}",
                            "constructor `{}`: the indices of recursive field `{name}`",
                            )
                            );
                            );
                            .filter(|(c, _)| !needs.contains_key(c))
                            .map(|&(c, _)| (c, false)),
                            // from under the j domains before it to under the field r and then them
                            budget,
                            c.name
                            c.name
                            c.name,
                            cur = b;
                            doms.push((y, budget.shift_from(ts, a, j, 1)?));
                            dst: depth_end,
                            format!(
                            hyps: &hyps,
                            method: &|k, at| var_at(ts, at, method_level(k)),
                            motive: &|s, at| var_at(ts, at, motive_level(s as usize)),
                            np,
                            repl: &repl,
                            return bad(
                            return bad(
                            sig.sorts.len()
                            src: np + info.fields.len(),
                            under: depth - depth_end,
                            unreachable!("a tube is a Bind")
                         terms: &[TmId],
                         tgt: u32,
                         w: &mut Walk<'_, 'v, T>,
                         what: &dyn Fn() -> String| {
                        "applies `{}` to {} argument(s); in a boundary it takes exactly its {} parameter(s), {} field(s) and {} dimension(s)",
                        "applies `{}` to {} field(s); it takes {}",
                        "applies a constructor of this declaration inside an external subterm, where the sorts are not in scope (R1)",
                        "applies the earlier constructor `{name}` to {} level argument(s); it takes the declaration's {nlp} — in a boundary, as elsewhere, it is written with `{{ℓ̄}}` after its name",
                        "applies the earlier constructor `{}` at a dimension argument (its #{}) that is neither a dimension in scope nor `0`/`1` (Cavallo–Harper Def. 3.1: r ::= 0 | 1 | x)",
                        "constructor `{}`: the face `{}` is given twice",
                        "has a tube whose face mentions a proposition symbol; in a constructor's boundary a tube's face may mention only dimensions",
                        "its term could never be reached or checked"
                        "mentions a sort of this declaration inside an external subterm, where the sorts are not in scope (R1)",
                        "the constructor would be its face everywhere"
                        "writes `{}`, which takes dimensions, in the point-constructor form; in a boundary, as elsewhere, it is the constant `{}{{ℓ̄}}` applied to the parameters, its fields and its dimensions",
                        "writes `{}`, which takes no dimensions, as the constant `{}{{ℓ̄}}` applied to parameters; in a boundary, as elsewhere, a point constructor is applied to exactly its fields, with no level arguments or parameters",
                        &[apps(ts, r, &ys)],
                        &cons,
                        &Dep {
                        )
                        )
                        )));
                        .as_ref()
                        .collect();
                        .collect::<Result<_, Over>>()?;
                        .collect::<Result<_, Over>>()?;
                        .expect("a recursive field has domains");
                        .iter()
                        .iter()
                        .map(|&(c, binders)| needs[&c].saturating_sub(binders))
                        .map(|&e| d.sub(ts, e))
                        .map(|e| budget.rescope(ts, *e, map.len(), &map, depth_t))
                        .map(|q| var_at(ts, depth_in, depth_b + q))
                        .max()
                        .unwrap_or(0);
                        _ => unreachable!("recursive field type has fewer Π than its arity"),
                        app_args.len(),
                        apps(ts, head(*sort, depth_in), &idx),
                        args.len(),
                        arity: doms.len() as u32,
                        c.name,
                        con.dims.len()
                        con.fields.len()
                        con.fields.len(),
                        con.name,
                        con.name,
                        con.name,
                        con.name, con.name
                        con.name, con.name
                        dcx = w.bind_stated(&dcx, (ts.name(y), *a), &here, most)?;
                        ErrorKind::BoundaryMismatch,
                        f.show(ts, &names)
                        fields.push(plain);
                        fields.push(plain);
                        format!(
                        format!(
                        found.inspect(|()| typing.found_nothing()).err()?,
                        h = ts.add(Tm::Lam(doms[q].0, h));
                        if (self.rec_level)(l) {
                        indices: ts.args(&idx),
                        k + 1
                        kids.iter()
                        largs.len(),
                        let (plain, body_d) = dep(ts, cons, body, &d1)?;
                        let (plain, h) = dep(ts, cons, a, d)?;
                        let a = budget.rescope(ts, *a, map.len(), &map, np + k + j)?;
                        let most = Some((&sig.level, &too_large as _));
                        let plain = d.sub(ts, a)?;
                        let Some(l) = (depth + under as usize).checked_sub(1 + i as usize) else {
                        let Tm::Bind(x, body) = ts.get(ts.arg(args, 5 + 2 * k)) else {
                        let too_large = |l, most| {
                        m,
                        map.push(np + k + j);
                        Ok((x, plain, body_d))
                        out.push(term(a, np + ext + j));
                        out.push(term(e, np + ext + doms.len()));
                        return Err(sig_err(format!(
                        run.push(w(phi)?);
                        run.push(w(ts.add(Tm::Bind(x, plain)))?);
                        sc.np,
                        Some(decl),
                        sort: *sort,
                        t = ts.add(Tm::App(t, plain));
                        t = ts.add(Tm::App(ts.add(Tm::App(t, plain)), h));
                        tele.push((ts.name(y), a));
                        Tm::Pi(y, a, b) => {
                        ts,
                        ts,
                        unreachable!("a shifted Bind is a Bind")
                        words![format!("constructor `{}`: the faces at {} and at {} disagree where both hold — `", c.name, face_name(fk), face_name(fl)), pk, "` versus `", pl, "` there (antt's docs/kernel/signatures.md R4; Cavallo–Harper Def. 3.2(e))"],
                        work.push((c, under + k));
                        }
                        }
                        },
                        };
                        };
                        };
                    "applies the earlier constructor `{name}` at level arguments other than the declaration's own level parameters"
                    "constructor `{}`: a boundary face must be ONE equation between its own dimensions and `0`/`1` — no conjunction, disjunction or other variable (antt's docs/kernel/signatures.md R4; Cavallo–Harper Def. 3.1)",
                    "constructor `{}`: a boundary face whose equation {} (`i = i`, `0 = 0`, `0 = 1`) says nothing — {} (antt's docs/kernel/hits.md)",
                    "is a `λ` where an element of the sort is wanted: a `λ` stands only at a recursive field that still takes an argument",
                    "is a composition whose endpoints are not dimensions in scope or `0`/`1`",
                    "is a formal coercion whose endpoints are not dimensions in scope or `0`/`1`",
                    "sort `{}`: the index `{x}` ranges over a type in `Type {l}`, which does not fit in the sort's `Type {most}` (no large indices)",
                    "the declaration gives the name `{n}` twice: its sorts and constructors take distinct names (constructors of DIFFERENT declarations may share one)"
                    "was not read to its end. Reading this declaration's boundary terms takes more than the step limit of {} (one step per node visited; a shared subterm counts once per use). If the declaration is meant to be this large, raise the step limit",
                    "{} parameters other than the declaration's own, in order (uniform in the parameters — antt's docs/kernel/signatures.md R3)",
                    &doms,
                    &format!("constructor `{}`'s face at {}", c.name, face_name(f)),
                    (
                    )
                    )
                    )
                    )));
                    ));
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
                    .at(mk));
                    .chain(field_lv.iter().copied())
                    .chain(hyp_lv.iter().map(|h| h.map(|l| var_at(ts, depth_end, l))))
                    .collect();
                    .collect();
                    .collect();
                    .collect::<Result<_, Over>>()?;
                    .collect::<Result<_, Over>>()?;
                    .map(|_| None)
                    .map(|k| d.sub(ts, ts.arg(args, 4 + 2 * k)))
                    .map(|k| {
                    .map(|l| var_at(ts, depth_end, l))
                    .map(|q| var_at(ts, depth_in, depth_h + q))
                    .map(|r| r.1)
                    .shift(ts, self.repl[l], self.under + more as usize)
                    // (ȳ : Ā) → X_sort p̄ ē', each A_j scoped params ++ externals ++ y_<j and ē'
                    // (ȳ's levels are appended to the running map for this field and taken off
                    // again after it)
                    // scoped params ++ externals ++ ȳ
                    // the instance's indices, under the infinitary binders
                    // the recursive field itself is NOT bound in ecx (R1)
                    _ => Ok(()),
                    args_plus.push(h);
                    c.name
                    c.name,
                    check_indices(&dcx, w, *tgt, indices, &|| {
                    Composes::when_it_mentions_one(mentions_between(ts, a, 0..k as u32).0)
                    d.sub(ts, ts.arg(args, 0))?,
                    d.sub(ts, ts.arg(args, 1))?,
                    d.sub(ts, ts.arg(args, 2))?,
                    dep(
                    doms,
                    doms,
                    ecx = w.bind_stated(&ecx, (ts.name(name), *ty), &here, most)?;
                    err,
                    ErrorKind::ConstructorArity,
                    ErrorKind::ConstructorArity,
                    ErrorKind::ConstructorArity,
                    ErrorKind::ConstructorArity,
                    ErrorKind::LevelArity,
                    ext += 1;
                    fields.push((ts.name(name), ty));
                    fields.push((ts.name(name), ty));
                    FieldSig::Ext { .. } => sc.external(locals, arg(k))?,
                    FieldSig::Rec { doms, .. } => bdry_term_ok(sc, locals, arg(k), doms.len())?,
                    for &(c, k) in kids.iter().rev() {
                    for (&phi, &(x, plain, _)) in phis.iter().zip(&tubes) {
                    for (j, (_, a)) in doms.iter().enumerate() {
                    for (j, (y, a)) in doms.iter().enumerate() {
                    for (y, a) in doms {
                    for e in indices {
                    for q in (0..arity).rev() {
                    format!(
                    format!(
                    format!(
                    format!(
                    format!(
                    format!("constructor `{}`: a boundary term {}", c.name, msg.1),
                    if holds {
                    if holds { "always holds" } else { "never holds" },
                    if i >= under {
                    if let FieldKind::Rec { .. } = kind {
                    if sig.sorts.get(*tgt as usize).is_none() {
                    indices,
                    indices,
                    kinds.push(FieldKind::Ext);
                    kinds.push(FieldKind::Rec {
                    let a = ts.arg(args, k);
                    let arity = *arity as usize;
                    let base_len = map.len();
                    let decl = derive(view.terms, id, sig, &limits).ok()?;
                    let depth_in = depth_b + arity;
                    let depth_t = np + k + doms.len();
                    let doms = hyp_doms[ci][i]
                    let es: Vec<TmId> = (args.iter())
                    let field = d.var(ts, l, 0)?;
                    let found = boundaries_ok(own, st, id, typing);
                    let h = d.hyp(ts, l)?.expect("a recursive field (boundary grammar)");
                    let idx = rec_indices_at(kind, &mut map, depth_b)?;
                    let idx: Vec<TmId> = indices
                    let kids = ts.children_under(e);
                    let l = d.src_depth() - 1 - i as usize;
                    let line_k = ts.add(Tm::Bind(j, ts.add(Tm::App(target_k, n_k))));
                    let most = kids
                    let most = Some((&sig.level, &too_large as _));
                    let mut dcx = ecx.clone();
                    let mut h = apps(
                    let mut run = vec![w(r)?, t, w(a)?, w(cap)?];
                    let mut tele = Vec::with_capacity(doms.len());
                    let names: Vec<Name> = c.dims.iter().map(|d| ts.name(d)).collect();
                    let own = typing.sees_itself().then(|| view.with_own_data(&decl))?;
                    let r = var_at(ts, depth_in, fbase + i);
                    let target = sort_at(*sort, depth_t, &idx);
                    let target_k = d.budget.shift(ts, target, 2)?;
                    let Tm::Bind(_, n_k) = ts.get(up(ts.add(Tm::Bind(x, plain)))?) else {
                    let too_large = |l, most| {
                    let tube = ts.add(Tm::Coe(jv, up(s)?, line_k, body_d));
                    let ty = budget.rescope(ts, *ty, map.len(), &map, np + k)?;
                    let ty = pis(ts, &tele, target);
                    let w = |x: TmId| d.budget.shift(ts, x, by);
                    let ys: Vec<_> = (0..arity)
                    map.push(np + k);
                    map.truncate(base_len);
                    match ts.get(cur) {
                    msg.0,
                    name,
                    name,
                    needs.insert(n, most);
                    Ok(ts.add(Tm::HCom(ts.args(&run))))
                    out.push(term(ty, np + ext));
                    return bad(
                    return bad(
                    return bad(
                    return bad("has a malformed tube");
                    return bad(format!(
                    return Err(Error::saying(
                    return Err(sig_err(format!(
                    return None;
                    return Ok((apps(ts, field, &es), apps(ts, h, &es)));
                    run.push(phi);
                    run.push(ts.add(Tm::Bind(x, tube)));
                    s.name
                    self.dst + (l - self.src),
                    self.dst_depth() + more as usize,
                    self.max
                    sort,
                    sort: tgt,
                    Tm::CofSym(_) => Err(()),
                    ts,
                    ts,
                    ts.add(Tm::App(apps(ts, p, &idx), apps(ts, r, &ys))),
                    ts.add(Tm::Coe(r, s, mline, v_d)),
                    ts.add(Tm::FCoe(r, s, line, v_plain)),
                    typing.found_nothing();
                    unreachable!("an fcoe line is a Bind (boundary grammar)")
                    what()
                    work.extend(
                    work.push((n, true));
                    }
                    }
                    }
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
                    });
                    })?;
                    };
                    };
                "a face scoped past its context (check_shape)"
                "a path constructor's boundary is outside the closed grammar of faces",
                "applies a constructor of ANOTHER declaration where a boundary term is required (only this declaration's earlier constructors, and its recursive fields, build boundary terms)",
                "constructor `{}` targets sort #{} of {}",
                "deriving the eliminator's treatment of constructor `{}`'s boundary built more than the step limit of {} terms ({} by the time it stopped, in the whole declaration). Its faces are read for the method type, an earlier constructor as its method and a recursive argument with its hypothesis. Compositions nested in a face make those readings grow quickly. Apart from the faces, {grows}",
                "deriving the eliminator's treatment of constructor `{}`'s boundary: a face {}",
                "deriving this declaration's constructors and eliminators built more than the step limit of {} terms ({} by the time it stopped, at {at}). In general, {grows}",
                "deriving this declaration's constructors and eliminators wrote more than {} arguments, record fields and level arguments into their terms ({} by the time it stopped, at {at}). These are held to the same number as the terms, the step limit. In general, {grows}",
                "gives a recursive field of {} domain(s) {} argument(s) at a place that takes {length} more: the two must add up to the domains",
                "is a {what} at a type other than a sort of this declaration applied to its parameters — the only type a face has (Cavallo–Harper Fig. 2)"
                "is a {what} at the sort applied to {} level argument(s); it takes the declaration's {nlp} — written with `{{ℓ̄}}` after its name",
                "mentions constructor #{} — only EARLIER constructors may appear in a boundary",
                "{} = {}",
                "{}: sort `{}` takes {} index term(s) but is given {}",
                )
                )
                )
                ))
                ))
                )));
                )));
                ));
                ));
                ));
                ));
                ));
                ));
                ));
                ),
                ),
                );
                );
                );
                );
                );
                ..*self
                ..Error::new(
                .any(|k| matches!(k, FieldKind::Rec { indices, .. } if !indices.is_empty())),
                .any(|k| ts.get(ts.field(con.fields, k).1) == Tm::Var(Ix((n + k - 1 - p) as u32)))
                .collect(),
                .collect();
                .iter()
                .map(|(k, &(_, a))| {
                .map(|e| budget.rescope(ts, e, map.len(), map, ys + arity))
                // (a copy of everything below when `by` > 0 — counted as it goes)
                // (for the terms that it makes)
                // (the walk below goes over the face as a tree, so that is counted first)
                // (two faces that cannot hold together — i = 0 with i = 1 — have no overlap)
                // a recursive variable applied to external terms — r e₁ … eₙ, an infinitary field
                // an earlier constructor WITH dimensions, applied — c'{ℓ̄} ps ē m̄ r̄ — reads as
                // at arguments — reads as its hypothesis applied, and plainly as what stands for
                // at this telescope's), the dimensions the extension type's own binders
                // cap: coe r s line ⟦M⟧ᴰ;  tube k: j. coe j s lineₖ ⟦Nₖ⟧ᴰ, where lineₖ is the line as it
                // do as well and would be longer.)
                // each tube `j. Nₖ` read both ways under its binder
                // is refused here
                // is under φₖ: j. P ē Nₖ, the filler being its k-th tube there. (A copy of `line` would
                // its method
                // j. P ē (fhcom r j …)
                // P (ē z), one binder deep: the motive at the line's own index terms
                // refuses whatever is no cofibration. A proposition symbol is a closed cofibration, so it
                // rᴰ : (ȳ : Ā) → P_sort ē' (r ȳ), the Ā peeled off the field's (placed) type
                // terms for it are one term or a disagreement — refused as saying nothing
                // the face may mention dimensions only. No cofibration variable is in scope, and the walk
                // the faces read at depth_end (parameters at their levels, fields and hypotheses
                // the field applied
                // the filler to a dimension term t at a depth `by` binders deeper: fhcom r t (…)
                // the same face twice (in either orientation): its overlap is the whole face, so two
                // w. P (ē w) (fcoe r w (z. …) M) — the line's binder reused as w (copies, one up)
                _ => {
                _ => {}
                app_args.len()
                base = w.bind(&base, x, Some(a));
                BdryVar::Level(l) => l >= self.depth - self.nd,
                BdryVar::Local(l) => l == Local::Dim,
                BdryVar::Unbound => false,
                boundary: faces_of(ts, c),
                budget.subst_levels(ts, m, depth_c, &repl)
                c.con
                c.name,
                c.name,
                c.name,
                c.sort,
                continue;
                crate::store::Tables::step_by(w.st, 64);
                Default::default(),
                delta.len(),
                dims,
                doms.len(),
                Err(no) => (no, None),
                ErrorKind::DuplicateDefinition,
                ErrorKind::ResourceLimit,
                false => crate::store::Resource::Stack,
                field_lv.last().copied().or((np > 0).then(|| np - 1))
                FieldKind::Ext => {}
                FieldKind::Rec { sort, arity, .. } => {
                FieldSig::Ext { name, ty } => {
                FieldSig::Ext { name, ty } => {
                FieldSig::Ext { ty, .. } => {
                FieldSig::Rec {
                FieldSig::Rec {
                FieldSig::Rec { doms, indices, .. } => {
                fn_ty: pis(ts, &ftele, sort_up),
                for (&phi, &(x, plain, body_d)) in phis.iter().zip(&tubes) {
                for (k, kind) in info.kinds.iter().enumerate() {
                for j in 0..*arity as usize {
                format!(
                format!(
                format!(
                format!("{} = {}", ts.name_str(dims[dim as usize]), u8::from(end))
                hyp = Some(doms);
                hyp_lv.push(None);
                hyp_lv.push(Some(depth_h));
                if !faces_seen.insert(f) {
                if !sc.is_dim(locals, r) {
                if let Some([pk, pl]) = w.typing.differ(at, [both, sort], [mk, ml]) {
                if ready || kids.is_empty() {
                if ts.fold_cof(psi, atom, |_, (), ()| ()).is_err() {
                instance(*sort, indices)?;
                l < self.src_depth(),
                largs.len()
                let (cap, cap_d) = dep(ts, cons, ts.arg(args, 3), d)?;
                let (plain, body_d) = dep(ts, cons, body, &d.enter())?;
                let (plain, h) = dep(ts, cons, a, d)?;
                let (r, s, a) = (
                let (r, s, line) = (d.sub(ts, r)?, d.sub(ts, s)?, d.sub(ts, line)?);
                let (v_plain, v_d) = dep(ts, cons, v, d)?;
                let (x, a) = ts.field(telescope, k);
                let atom = |a| match ts.get(a) {
                let both = ts.add(Tm::CofAnd(ek, el));
                let cap_c = ts.add(Tm::Coe(r, s, line, cap_d));
                let d1 = d.enter();
                let depth_h = base + mtele.len();
                let depth_in = depth_h + *arity as usize;
                let e = ts.add(if end { Tm::I1 } else { Tm::I0 });
                let ext = ext_ty(ts, b, depth_end, &target, &read)?;
                let filler = ts.add(Tm::FCoe(up(r)?, wv, up(line)?, up(v_plain)?));
                let filler = |by: usize, t: TmId| -> Result<TmId, Over> {
                let h = d.hyp(ts, l)?.expect("a recursive field (boundary grammar)");
                let hyp_ty = pis(
                let hyps: Vec<Option<TmId>> = (0..np)
                let idx = rec_indices_at(kind, &mut map, depth_h)?;
                let info = &cons[c.con as usize];
                let j = ts.name("j");
                let jv = var_at(ts, dd + 1, dd);
                let kids = ts.children_under(n);
                let l = d.src_depth() - 1 - i as usize;
                let line = ts.add(Tm::Bind(j, ts.add(Tm::App(up(target)?, filler(1, jv)?))));
                let mline = ts.add(Tm::Bind(w, ts.add(Tm::App(target, filler))));
                let mut cur = fty;
                let mut doms: Doms = Vec::new();
                let mut fields = Vec::with_capacity(info.kinds.len());
                let mut repl: Vec<TmId> = (0..np + nf).map(|l| var_at(ts, depth, l)).collect();
                let mut run = vec![r, s, ts.add(Tm::App(target, filler(0, s)?)), cap_c];
                let mut t = (d.method)(c.con as usize, dd);
                let ntubes = (args.len() - 4) / 2;
                let p = var_at(ts, depth_in, motive_level(*sort as usize));
                let phis: Vec<TmId> = (0..ntubes)
                let placed = (ts.name(x), budget.rescope(ts, *a, np + i, &map, depth + i)?);
                let plain = d.sub(ts, a)?;
                let plain = filler(0, s)?;
                let psi = ts.arg(args, 4 + 2 * k);
                let r = bdry_term_ok(sc, locals, body, 0);
                let r = var_at(ts, depth_in, depth_here);
                let read = |depth: usize, _: &[TmId], m: TmId| {
                let repl: Vec<TmId> = (0..np)
                let target = d.motive_at(ts, a, dd);
                let target = d.motive_at(ts, body, dd + 1);
                let Tm::Bind(_, body) = ts.get(line) else {
                let Tm::Bind(_, body) = ts.get(ts.arg(args, 5 + 2 * k)) else {
                let tubes: Vec<(Name, TmId, TmId)> = (0..ntubes)
                let up = |t: TmId| d.budget.shift(ts, t, 1);
                let up = |t: TmId| d.budget.shift(ts, t, 1);
                let w = ts.name("w");
                let wv = var_at(ts, dd + 1, dd);
                let ys: Vec<_> = (0..*arity as usize)
                lhs: ctor_ty,
                limit: (msg.0 == ErrorKind::ResourceLimit).then_some(limit),
                locals.pop();
                locals.push(Local::Dim);
                map.last().copied(),
                map.push(depth + i);
                match f {
                mtele.push((ts.name(&format!("{}ᴰ", ts.name_str(fname))), hyp_ty));
                needs.insert(n, i.0.saturating_add(1));
                nested_too_deep(self.stack)
                None => Ok(None),
                Ok((
                Ok(()) => {
                Ok(()) if sig.cons.iter().all(|c| c.boundary.is_empty()) => {
                Ok((d.sub(ts, m)?, h))
                Ok((plain, ts.add(Tm::HCom(ts.args(&run)))))
                Ok((ts.add(Tm::Con(c, ts.args(&fields))), t))
                Ok((ts.add(Tm::Lam(x, plain)), ts.add(Tm::Lam(x, body_d))))
                Ok(placed)
                Ok(var_at(
                pis(ts, &mtele, ext)
                plain
                plain
                r?;
                repl.extend(dims.iter().copied());
                return bad(
                return bad(
                return bad(
                return bad("has a malformed line");
                return bad("is a formal coercion at a sort that has no index to coerce between");
                return bad(format!(
                return bad(format!(
                return Err((
                return Err((
                return Err((
                return Err((
                return Err((
                return Err(e);
                return Err(sig_err(format!(
                return Err(sig_err(format!(
                return Some(NameClash::Taken(n));
                return Some(NameClash::Taken(n));
                return Some(NameClash::Twice(n));
                return Some(NameClash::Twice(n));
                rhs: ctor_ty,
                roots.extend(ts.arg_vec(*indices));
                sc.mentions(locals, psi)?;
                self.budget
                self.built(ts)
                self.built(ts)
                self.entries(ts)
                self.max,
                self.max,
                self.max,
                sig.sorts.len()
                sig.sorts[tgt as usize].name,
                Some(h) => Ok(Some(self.budget.shift(ts, h, self.under)?)),
                sort_tm,
                sorts.len() + cons.len(),
                t = ts.add(Tm::App(t, plain));
                t = ts.add(Tm::App(ts.add(Tm::App(t, plain)), h));
                terms.len()
                Tm::DataTy(s, _) | Tm::Elim(s, _) if s.data == own => {
                Tm::PathCon(c, _) => return dep_pcon(ts, cons, head, c, &args, d),
                Tm::PathCon(c, _) | Tm::Con(c, _) if c.data == own => {
                Tm::Var(Ix(i)) => {
                Tm::Var(Ix(i)) if !args.is_empty() => {
                true => crate::store::Resource::Steps,
                ts.add(Tm::CofEq(v(dim), e))
                ts.arg(args, 0),
                ts.arg(args, 1),
                ts.arg(args, 2),
                ts.arg(args, 3),
                ts.fold_cof(psi, |_| sc.budget.visit(), |_, (), ()| ())?;
                ts.name_str(dims[hi as usize])
                ts.name_str(dims[lo as usize]),
                under: self.under + 1,
                unreachable!("a boundary composition or coercion is at a sort (boundary grammar)")
                unreachable!()
                what(),
                within(
                | Tm::CofAnd(..)
                | Tm::CofBot
                | Tm::CofOr(..)
                | Tm::CofSym(_)
                | Tm::CofTop
                | Tm::Prf
                |ts: &Terms, _, i: u32, more: u32| self.var(ts, sd - 1 - i as usize, more);
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                } => {
                } => {
                } else {
                })
                };
                };
                };
                };
                };
            "constructor `{}` has a boundary but no dimension parameter",
            "is a coe/tcoe: a boundary moves a term between INDICES with `fcoe r s (z. X ps ē(z)) m` (Cavallo–Harper Fig. 2); the parameters never vary in a boundary",
            "is a {what} at sort #{} of this declaration, which declares {nsorts} sort(s)",
            "is a {what} at the sort applied to level arguments other than the declaration's own"
            "is a {what} at the sort applied to {} index term(s); it takes {nindices}",
            "is not in the closed boundary grammar: a recursive field applied to external terms, an earlier constructor at external and boundary terms, a λ over an external, a composition of boundary terms at the sort, or a formal coercion `fcoe r s (z. X ps ē(z)) m` of one between indices (antt's docs/kernel/signatures.md, BdryTm)",
            "P".to_string()
            "stands at a recursive field that takes {length} argument(s), where only a `λ` or a recursive field that takes as many may stand"
            && i.0 >= under
            && indices.contains(&(i.0 - under))
            &params,
            (0..n).any(|p| matches!(ts.get(ts.field(self.params, p).1), Tm::Type(u) if ts.get_level(u) == level))
            (None, sort_tm, con_term)
            (Over::Entries, _) => format!(
            (Over::Stack, None) => unreachable!("only the reading of a face probes the stack"),
            (Over::Stack, Some(c)) => format!(
            (Over::Terms, _) => format!(
            (Over::Terms, Some(c)) if !c.boundary.is_empty() => format!(
            (reads.reads).retain(|r| r.item() != crate::globals::ItemRef::Data(id));
            (Some(path), ty, tm)
            (w.typing.face(at, [eq_tm(f), sort, m])).map_err(|err| {
            )));
            )));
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
            );
            );
            );
            );
            );
            ..Error::new(ErrorKind::ResourceLimit, why)
            ..view.items.bound()
            .all(|k| ts.level_arg(largs, k) == Level::param(crate::level::LevelParam(k as u32), 0));
            .collect()
            .collect()
            .collect()
            .collect(),
            .collect();
            .collect();
            .collect();
            .collect::<Result<_, Over>>()?;
            .collect::<Result<_, Over>>()?;
            .cons
            .enumerate()
            .filter(|(_, c)| c.sort as usize == si)
            .fold(body, |b, &(x, _)| ts.add(Tm::Lam(x, b)))
            .iter()
            .iter()
            .iter()
            .level_names
            .map(|&r| d.sub(ts, r))
            .map(|(i, (x, a))| {
            .map(|(i, _)| i as u32)
            .map(|e| budget.rescope(ts, *e, map.len(), &map, np + nf))
            .map(|e| budget.rescope(ts, e, map.len(), &map, depth))
            .map(|i| var_at(ts, depth, from + i))
            .map(|k| var_at(ts, depth + b.dims.len(), depth + k))
            .map(|q| var_at(ts, depth_b, fbase + nf + q))
            .map(|s| Arc::from(s.as_str()))
            .rev()
            .target_indices
            // (a recursive field's type spells the sort out at all the parameters)
            // (CH Def. 6.24) — com spelled out as hcom after coe along that line. `P ē` is read off
            // (CH Def. 6.24; the eliminator's own rule on fcoe, Fig. 9, read as a term): the
            // (field k's type stands under Γ_P and the k earlier fields, its innermost variables;
            // (the walk has two limits: only a visit that was refused leaves the count above `max`)
            // a face read by substitution: parameters and fields are this context's own
            // an infinitary face λa. n reads as λa. ⟦n⟧ᴰ (CH Def. 6.24)
            // application then enforces by computation (eliminators.md; extension-types.md §7)
            // counted before the seen-test, so that every turn of this loop is counted, arrivals at a
            // it stands at — the constructor's target at the top, a recursive field's instance when
            // levels 0..np+nf, the dimensions the given terms
            // motive at the line's indices — read off the coercion's OWN type line — applied to
            // nested; in a tube that cannot hold nothing says so, and all of this stays under that tube)
            // node already scanned included
            // sort at its parameters; where the composition is typed, that is the type of the position
            // the composition's OWN type `X_s ps ē` (the grammar check made it this declaration's
            // the constructor's faces read DEPENDENTLY — the face conditions of the method, which
            // the filler to the bound dimension
            // the walk is not counted: it looks at the copy just built, which was)
            // weaken the replacement past the binders entered so far
            // … → P_s ē (c x̄): the motive at the constructor's own indices
            // … → the extension type over the dimensions around P_s ē (c ps x̄ ī) whose boundary is
            // ⟦fcoe r s (z. X ps ē(z)) M⟧ᴰ = coe r s (w. P (ē w) (fcoe r w (z. X ps ē(z)) M)) ⟦M⟧ᴰ
            // ⟦fhcom r s (M; φₖ ↦ j.Nₖ)⟧ᴰ = com r s (j. P ē (fhcom r j (M; φₖ ↦ j.Nₖ))) [φₖ ↦ j. ⟦Nₖ⟧ᴰ] ⟦M⟧ᴰ
            // ⟨ī⟩ c{ℓ̄} ps x̄ ī: con_term is at depth_c (under the dimensions) already
            _ => false,
            _ => None,
            _ => NotDerived::Shape(
            _ => unreachable!("boundary grammar (checked before derivation)"),
            _ => unreachable!("shape checked"),
            _ => {
            apps(ts, (self.motive)(s.sort, depth), &args[self.np..])
            args_plus.push(var_at(ts, depth_b, fbase + i));
            assert!(
            assert_eq!(
            assert_eq!(self.repl.len(), self.src);
            bdry_sort_instance_ok(sc, locals, ty, "composition")?;
            bdry_term_ok(sc, locals, cap, 0)?;
            bdry_term_ok(sc, locals, t, 0)
            BdryVar::Level(l) if (sc.rec_level)(l) => Some(&sc.sig.cons[sc.ci].fields[l - sc.np]),
            BdryVar::Level(self.depth - 1 - (i - nl))
            BdryVar::Local(locals[nl - 1 - i])
            BdryVar::Unbound
            budget.check(ts)?;
            budget.check(ts)?;
            c.name
            composes: (fields.iter().enumerate())
            comps.push(f.cof_tm(ts, n));
            comps.push(read(depth + n, &vars, m)?);
            cons: cons_of,
            continue;
            continue;
            continue;
            continue;
            ctor_tm,
            ctor_ty,
            datas,
            dcx = w.bind_stated(&dcx, (ts.name(x), *a), &here, most)?;
            Default::default();
            Dep {
            dims: nd as u32,
            elim_ty,
            Equation::Face(Face::End { dim: d, end: e })
            Err(Over::Entries)
            Err(Over::Terms)
            Error {
            ErrorKind::LevelArity,
            ErrorKind::ResourceLimit => NotDerived::Limit(e),
            ev,
            Face::Diag { lo, hi } => format!(
            Face::Diag { lo, hi } => ts.add(Tm::CofEq(v(lo), v(hi))),
            Face::End { dim, end } => {
            Face::End { dim, end } => {
            false => Composes::AtItsType,
            field_lv.push(depth_here);
            fields()
            fields: flds,
            fields: named(&sig.fields),
            fields_ok(locals, con, &|k| app_args[sc.np + k])?;
            fields_ok(locals, con, &|k| ts.arg(args, k))
            for &(fl, el, ml) in &faces[k + 1..] {
            for (k, &r) in app_args[sc.np + con.fields.len()..].iter().enumerate() {
            for (k, f) in con.fields.iter().enumerate() {
            for k in 0..ntubes {
            for k in 0..telescope.len() {
            format!(
            format!("constructor `{}`: the target's indices", c.name)
            format!("P{j}")
            formation_ty,
            ftele.extend(dims.iter().map(|&x| (x, ts.add(Tm::IType))));
            hi: d.max(e),
            hyps.push(hyp);
            if !con.dims.is_empty() {
            if !ok {
            if !sc.budget.own_levels(ts, largs) {
            if !sc.is_dim(locals, r) || !sc.is_dim(locals, s) {
            if !sc.is_dim(locals, r) || !sc.is_dim(locals, s) {
            if !seen.insert((e, under)) {
            if !seen.insert(n) {
            if !seen.insert(n) {
            if app_args.len() != want {
            if args.len() != con.fields.len() {
            if con.dims.is_empty() {
            if e.kind != ErrorKind::ResourceLimit {
            if l < self.src {
            if largs.len() != nlp {
            if let FieldKind::Rec { indices, .. } = kind {
            if let FieldKind::Rec { sort, arity, .. } = kind {
            if let FieldSig::Rec { sort, indices, .. } = f {
            if line_ok? == 0 {
            if taken(n) {
            if taken_for_con(n) {
            indexed_hyps: kinds
            iota: Iota {
            kinds,
            let ((fname, fty), depth_here) = (ts.field(info.fields, i), base + mtele.len());
            let (arity, before) = (arity as usize, map.len());
            let (found, decl) = match signature_ok(view, st, (id, sig), &limits, typing) {
            let (head, args) = spine(ts, m);
            let (head, args) = spine(ts, ty);
            let (name, nlp) = (&con.name, sc.sig.level_names.len());
            let (r, s, ty, cap) = (
            let a = args[d.np + k];
            let applies = || format!("applies the earlier constructor `{name}` at");
            let by = if i as usize >= from { by } else { 0 };
            let by = u32::try_from(by).expect("context depth fits u32");
            let by_subst = |depth: usize, dims: &[TmId], m: TmId| {
            let con = earlier(c)?;
            let con = earlier(c)?;
            let dims: Vec<Name> = c.dims.iter().map(|x| ts.name(x)).collect();
            let FieldKind::Rec { arity, indices, .. } = *kind else {
            let fields: Vec<TmId> = fields.collect();
            let found = crate::record::stated_ok(view, st, &stated, typing);
            let found = found.inspect(|_| typing.found_nothing()).err()?;
            let fty = budget.rescope(ts, fty, np + i, &map, depth_here)?;
            let k = fields.len(); // this field's position; full depth before it = np + k
            let level = Level::param(LevelParam(l), 0);
            let limit = match budget.visits.get() > budget.max {
            let line_ok = bdry_sort_instance_ok(sc, locals, body, "formal coercion");
            let most = Some((&sig.level, &too_large as _));
            let motive = motive_at(depth)?;
            let mut ftele = ctele.clone();
            let mut hyp = None;
            let mut reads = st.reads().clone();
            let mut var =
            let ntubes = (args.len() - 4) / 2;
            let ok = matches!(self.ts.get(p), Tm::Var(Ix(i)) if matches!(self.var(locals, i), BdryVar::Level(l) if l == k));
            let p = var_at(ts, depth, motive_level(c.sort as usize));
            let path = PathCon {
            let placed = (ts.arg_vec(indices).into_iter())
            let plain = if let FieldKind::Rec { .. } = kind {
            let r = bdry_term_ok(sc, locals, body, rest);
            let s = ts.rebuild_free_vars_each(t, None, &mut var, |ts| self.budget.check(ts))?;
            let sd = self.src_depth();
            let Some(rest) = length.checked_sub(1) else {
            let sort_there = |depth, _: &[TmId]| budget.shift(ts, sort_tm, depth - (np + nf));
            let sort_up = budget.shift(ts, sort_tm, nd)?;
            let tm = ext_abs(ts, &path, con_term);
            let Tm::Bind(_, body) = ts.get(line) else {
            let Tm::DataTy(s, _) = ts.get(head) else {
            let too_large = |l, most| {
            let ty = ext_ty(ts, &path, np + nf, &sort_there, &by_subst)?;
            let want = sc.np + con.fields.len() + con.dims.len();
            let words = too_large(self.level_words(&l), self.level_words(most));
            level: &sig.level,
            levels,
            levels: &levels,
            limit: Some(limit),
            lo: d.min(e),
            locals.pop();
            locals.pop();
            locals.push(Local::Dim);
            locals.push(Local::Term);
            map.extend((0..arity).map(|q| ys + q));
            map.push(depth_here);
            map.push(fbase + i);
            map.truncate(before);
            match (l < self.src).then(|| self.hyps[l]).flatten() {
            match f {
            match f {
            match f {
            match kind {
            match ts.get(e) {
            match ts.get(head) {
            max: limits.max_steps,
            method_index: ci as u32,
            mtele.push((fname, fty));
            name: &sig.name,
            name: c.name.as_str().into(),
            name: s.name.as_str().into(),
            NameClash::Taken(n) => taken(n),
            NameClash::Twice(n) => Error::new(
            nindices: ni as u32,
            no("a target or instance gives a sort the wrong number of indices")
            None => "the sorts' formation and eliminator types".to_string(),
            None => applied,
            None => pis(ts, &mtele, target(depth_end, &[])?),
            None => {
            NotDerived::Limit(refusal) => refusal,
            NotDerived::Shape(why) => sig_err(why),
            Ok(())
            Ok(())
            Ok(())
            Ok(())
            Ok(apps(ts, p, &target_at(ci, &field_lv, depth)?))
            Ok(s)
            Ok(ts.add(Tm::App(motive, con_at(ci, &field_lv, depth, dims))))
            Ok(ts.add(Tm::Var(Ix(raised(raised(i, by), under)))))
            out.push((*m, Place::Term, depth_b));
            out.push((*phi, Place::Cof, depth_b));
            out.push(term(a, np + i));
            out.push(term(e, np + ext));
            Over::Stack => crate::store::Resource::Stack,
            Over::Terms | Over::Entries => crate::store::Resource::Steps,
            over_limit.get_or_insert(e);
            own_levels: Default::default(),
            params: named(&sig.params),
            path,
            pis(ts, &delta_at(si as u32, np)?, ts.add(Tm::Type(lvl))),
            placed
            r
            return (true, met.len() as u64);
            return bad(
            return bad("has a dimension, a cofibration or `*` where an external term is required");
            return bad(format!(
            return bad(format!(
            return bad(format!(
            return Err((
            return Err((ErrorKind::ResourceLimit, nested_too_deep(self.stack)));
            return Err(Over::Stack);
            return Err(sig_err(format!(
            return Err(sig_err(format!(
            return Err(sig_err(words));
            return no("a term of it mentions a variable not in scope where it stands");
            return Ok(t);
            return true;
            return ts.add(Tm::Con(ConRef { data, con }, ts.args(&fields)));
            roots.extend(p.boundary.iter().map(|&(_, m)| m));
            roots.push(p.fn_ty);
            roots.push(p.sort_tm);
            roots.push(ts.field(c.fields, k).1);
            sc.external(locals, e)?;
            sc.own_params(locals, &app_args[..sc.np], &applies)?;
            self.budget.check(ts)?;
            self.budget.visit()?;
            self.budget.visit()?;
            self.check(ts)?;
            self.dst + self.under
            self.own_levels.borrow_mut().insert(largs);
            self.shift(ts, repl[ix_at(src, i as usize) as usize], under as usize)
            self.src + self.under
            self.ts.get(e),
            Some(b) => at_dims(ts, b, applied, &dim_vars),
            Some(b) => {
            Some(c) => format!("constructor `{}`", c.name),
            Some(Equation::Constant(holds)) => {
            Some(Equation::Face(f)) => (f, m),
            Some(Equation::Face(f)) => {
            Some(found.having_read(st.reads().clone()))
            Some(found.seen_with(Own { id, cons, decl }).having_read(reads))
            sort: c.sort,
            spine.push(d.sub(ts, p)?);
            spine.push(plain);
            sr.sort
            st,
            st.met.begin(Block { start: 0, end: 0 });
            st.met.begin(Block { start: 0, end: 0 });
            stack: limits.stack,
            std::collections::HashSet::with_capacity_and_hasher(
            target_indices: ts.args(&target),
            targs.len() - sc.np
            Tm::CofEq(..)
            Tm::Con(c, args) => {
            Tm::FCoe(r, s, line, v) => {
            Tm::HCom(args) => {
            Tm::I0 | Tm::I1 => true,
            Tm::Lam(x, body) => {
            Tm::Var(i) => {
            Tm::Var(Ix(i)) => match self.var(locals, i) {
            Tm::Var(Ix(i)) => {
            true => Composes::AlongEarlierFields,
            ts,
            typing,
            visits: std::cell::Cell::new(0),
            w.scope_ok(&cx, m).map_err(here)?;
            w.scope_ok(cx, e).map_err(|e| within(&what(), e))?;
            |all: &[(String, TmId)]| Vec::from_iter(all.iter().map(|(x, a)| (ts.name(x), *a)));
            || (0..n).all(is_a_fields_type) && (0..self.level_params).all(is_a_universe)
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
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
            })?;
            },
            }, // set below, once every method type exists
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
        "is nested deeper than the checker can follow on its {} MiB of stack (a limit of this build of the checker, not a judgment about the input; inputs close to it may pass on one build and not another)",
        "rescope: the level map must cover the source context"
        &mut self,
        &mut self,
        &self,
        &self,
        &self,
        &self,
        &self,
        &self,
        &self.cons[c.con as usize]
        &self.sorts[s.sort as usize]
        (0..b.dims.len())
        (Atom::Dim(d), Atom::Dim(e)) => Equation::Face(Face::Diag {
        (Atom::Dim(d), Atom::Dim(e)) if d == e => Equation::Constant(true),
        (Atom::Dim(d), Atom::End(e)) | (Atom::End(e), Atom::Dim(d)) => {
        (Atom::End(d), Atom::End(e)) => Equation::Constant(d == e),
        (b.dims.iter().rev()).fold(m, |acc, &x| ts.add(Tm::ExtLam(x, acc)))
        (id, sig): (DataId, &DataSig),
        (self.typing.bind(&cx.0, x, a), Vars { all, dims })
        (self.typing.empty(), Vars { all: 0, dims: 0 })
        (sig.sorts[s as usize].indices.iter().enumerate())
        (ts.arg_vec(cons[ci].target_indices).into_iter())
        (ts.nodes_written() - self.start) as u64
        (ts.run_entries() - self.start_entries) as u64
        (w.typing.instance([&cx.0, &pcx.0], &tys, terms)).map_err(|e| within(&what(), e))
        (x, a): (Name, TmId),
        )));
        ));
        ));
        ));
        ));
        ));
        ),
        ),
        );
        );
        ..view.items.bound()
        .collect()
        .collect();
        .collect();
        .fold(body, |b, &(x, a)| ts.add(Tm::Pi(x, a, b)))
        .iter()
        .iter()
        .level_names
        .map(|&(phi, m)| match equation_of(ts, phi, c.dims.len()) {
        .map(|a| ts.level(Level::param(crate::level::LevelParam(a), 0)))
        .map(|s| Arc::from(s.as_str()))
        .map_err(|e| within("the signature's universe", e))?;
        .map_err(|no| no.seen_with(Own { id, cons, decl }))?;
        .rev()
        // (each eliminator's type spells the whole prefix out: sorts × prefix terms in all)
        // (its dimensions are the levels after its fields', so they go along as variables)
        // (rebuilding it per entry is quadratic in the entries, and no count sees it)
        // (rebuilding it per field was quadratic in the fields: ≈1.5 s of a 100,000-field
        // (the faces by substitution)
        // `P_s ē` of `ty`, which is `X_s ps ē` at `depth`
        // a node already scanned under as many binders says nothing new (a violation returns at
        // a work list, in pre-order (leftmost child on top): the
        // c'{ℓ̄} ps ē m̄ r̄: an earlier constructor with dimensions, at this declaration's own level
        // constructor's admission)
        // declaration: `boundaries_ok`): faces `i = ε` / `i = j` over its own dimensions,
        // dimensions in scope
        // elim_X : (ps P̄ m̄) → (δ : Δ) → (x : X ps δ) → P_X δ x
        // entry i's level map, the parameters and then the earlier entries, kept as the loop goes
        // face terms scanned here are as deep as the source makes them and no probed pass has seen
        // fcoe r s (z. X ps ē(z)) m: CH's formal coercion of a boundary term between indices of
        // fn_ty: the constructor-with-dimensions as the constant it is, (ps)(x̄)(ī : 𝕀) → X ps ē
        // full context Γ_P ++ fields) of the external fields seen so far — kept as the loop goes
        // hcom r s (X ps ē) [φ ↦ j. m] m: CH's fhcom of boundary terms, at this declaration's sort
        // here — kept as the loop goes (`field_lv` with the parameters in front; rebuilding it
        // instance at its own parameters (the face's type); the tube cofibrations mention only
        // lhs: head_s ē (c …);  rhs: m_c x̄⁺, or (m_c x̄⁺) @ ī for a constructor with dimensions
        // m_c's arguments x̄⁺ at depth_b: each field, a recursive one followed by its hypothesis
        // may mention z (Fig. 2, fcoe); an indexed sort only
        // motive instance), and the target P_s ē (c …) given the dimension terms
        // none constant or repeated, each term of the closed grammar
        // once): one visit per (node, binders), linear in a term that shares subterms
        // P_j : (δ : Δ_j) → (x : X_j ps δ) → Type κ
        // P_s ē at `depth` (the sort instance the constructor and its faces inhabit, read as a
        // parameters and parameter variables, its fields, then one dimension term per dimension
        // per field was quadratic in the fields)
        // refused once the budget is spent
        // source level `l`, read `more` binders inside the term (a substitution passing under
        // the boundary's SHAPE and GRAMMAR (its typing and agreement wait for the derived
        // the constructor as a term over Γ_P ++ fields (++ its dimension): c x̄  |  c{ᾱ} ps x̄ i
        // the dimensions ī as this context's last nd variables
        // the eliminator of `sort` short of indices and scrutinee, at `depth`
        // the face's equation as a term at this depth: dimension d is index nd - 1 - d
        // the plain reading of `t` (scoped at `src_depth`): substituted, at `dst_depth`
        // the same reading one binder deeper: the bound variable reads as itself
        // the source context's level map for an external type — params ++ the levels (in the
        // the source context's level map for field i's type — params ++ the earlier fields' levels
        // the target's indices see the parameters and the external fields only
        // the term's own binders weakens what it brings in) — a copy of the replacement, so
        // them yet (`stack.rs`); binder arithmetic per child is `Terms::children_under`'s
        // this declaration's sort at its own parameters — the line's indices external terms that
        // where the parameters and the fields before field i are, kept as the loop goes
        // where the term being read is scoped, and where its readings are
        // X : (ps : Γ_P) → (δ : Δ) → Type ℓ
        // λa. m: an infinitary face, a binder over an external around a boundary term (CH →-I)
        // λȳ. head_j ē' (r ȳ)
        // — what `c{ℓ̄}` infers; ctor_ty states its boundary as the extension type over ī
        _ => bad(
        _ => None,
        _ => None,
        _ => {
        admission: crate::trust::Admission::Checked,
        all: at(all),
        apps(ts, apps(ts, head, &ps), idx)
        apps(ts, ts.add(Tm::PathCon(ConRef { data, con }, own)), &args)
        args.extend(dims.iter().copied());
        args.extend(fields);
        args.push(a);
        args: &[TmId],
        args: &[TmId],
        arity: u32,
        assert!(c.data == self.id, "a constructor of another declaration");
        assert_eq!(args.len(), d.np + nf + nd, "arity (boundary grammar)");
        assert_eq!(dims.len(), b.dims.len());
        assert_eq!(idx.len(), nindices(s));
        assert_eq!(prefix.len(), base);
        assert_eq!(repl.len(), src);
        b: &PathCon,
        base: Family<'_>,
        bdry_term_ok(&scope, &mut Vec::new(), m, 0).map_err(|msg| {
        block: crate::syntax::Block { start: 0, end: 0 },
        both: [TmId; 2],
        boundary_shape_ok(ts, id, sig, ci, c, &budget).map_err(|e| match e.kind {
        budget,
        budget.check(ts)?;
        budget.check(ts)?;
        budget.turn_to(ts, Some(ci))?;
        budget.turn_to(ts, Some(ci))?;
        budget.turn_to(ts, Some(ci))?;
        budget: &'a Budget,
        c: ConRef,
        c: ConRef,
        cd.iota = iota;
        check_indices(&ecx, w, c.sort, &c.target_indices, &|| {
        ci,
        con: std::cell::Cell::new(None),
        cons,
        cons.push(ConDecl {
        cons: &[&'a str],
        cons: &[ConDecl],
        crate::scope::declared_level_ok(self.ev.terms(), l, self.nlevels())
        ctele.extend(fields.iter().copied());
        cx: &At<T::Cx>,
        cx: [&Self::Cx; 2],
        d.budget.check(ts)?;
        d.budget.descend(ts)?;
        d: &Dep<'_>,
        datas,
        Default::default();
        depth: np + nf + nd,
        depth: usize,
        Dim(u32),
        dims: at(dims),
        doms: Vec<(String, TmId)>,
        dst: usize,
        dst: usize,
        each(ts)?;
        End(bool),
        Error {
        face_sort: [TmId; 2],
        false
        fields().any(|k| con.kinds[k] != FieldKind::Ext)
        fn dst_depth(&self) -> usize {
        fn enter(&self) -> Dep<'a> {
        fn hyp(&self, ts: &Terms, l: usize) -> Result<Option<TmId>, Over> {
        fn motive_at(&self, ts: &Terms, ty: TmId, depth: usize) -> TmId {
        fn src_depth(&self) -> usize {
        fn sub(&self, ts: &Terms, t: TmId) -> Result<TmId, Over> {
        fn var(&self, ts: &Terms, l: usize, more: u32) -> Result<TmId, Over> {
        for &(f, m) in &b.boundary {
        for &(f, m) in &path.boundary {
        for &e in terms {
        for &n in cons {
        for &n in sorts {
        for &p in &args[..d.np] {
        for (i, (_, a)) in s.indices.iter().enumerate() {
        for (i, kind) in info.kinds.iter().enumerate() {
        for (i, kind) in info.kinds.iter().enumerate() {
        for (k, &(fk, ek, mk)) in faces.iter().enumerate() {
        for (k, &p) in args.iter().enumerate() {
        for (k, kind) in info.kinds.iter().enumerate() {
        for (phi, m) in &c.boundary {
        for (x, a) in &s.indices {
        for _ in &args {
        for e in &c.target_indices {
        for e in app_args {
        for f in &c.fields {
        for f in &c.fields {
        for f in &c.fields {
        for f in &c.fields {
        for k in 0..c.fields.len() {
        for kind in &c.kinds {
        for telescope in [decl.params, c.fields] {
        found.ok()?.filter(|it| it.limit.is_none())
        found.ok()?.filter(|it| it.limit.is_none())
        head = f;
        head: TmId,
        here: &dyn Fn(Error) -> Error,
        home: 0,
        hyp_doms.push(hyps);
        hyps: &'a [Option<TmId>],
        id,
        id,
        if !met.insert((n, under)) {
        if !vars_below(ts, t, vars.all, &mut needs) {
        if !w.typing.compares() {
        if (c.con as usize) >= sc.ci {
        if app_args.len() + length != doms.len() {
        if by == 0 {
        if c.data != sc.id {
        if cof_or_proof || self.is_dim(locals, e) {
        if i < nl {
        if let Err(e) = boundary_shape_ok(ts, id, sig, ci, c, &budget) {
        if let Some((l, (most, too_large))) = l.zip(most).filter(|(l, most)| !fits(l, most.0)) {
        if let Some(p) = &c.path {
        if let Tm::Var(i) = ts.get(n)
        if needs.contains_key(&n) {
        if own {
        if path.boundary.is_empty() {
        if s.contains(' ') { format!("({s})") } else { s }
        if self.built(ts) > self.max {
        if self.own_levels.borrow().contains(&largs) {
        if self.stack.exhausted() {
        if self.stack.exhausted() {
        if self.visits.get() > self.max {
        if sig.cons[ci].dims.is_empty() {
        if sig.sorts.get(c.sort as usize).is_none() {
        if terms.len() != delta.len() {
        indices: Args,
        indices: Vec<TmId>,
        instance(c.sort, &c.target_indices)?;
        known: impl Fn(usize) -> bool,
        let (all, dims) = (cx.1.all + 1, cx.1.dims + u32::from(a.is_none()));
        let (at, sort) = ([&cx.0, &base.0], path.sort_tm);
        let (con, n) = (self.con(c), self.nparams());
        let (ctor_ty, ctor_tm) = (pis(ts, &ctele, ty), lams_over(ts, &ctele, tm));
        let (data, con) = (id, ci as u32);
        let (datas, cons) = (id.0, sig.cons.clone());
        let (head, args) = spine(self.ts, t);
        let (i, nl) = (i as usize, locals.len());
        let (nf, nd) = (info.kinds.len(), b.dims.len());
        let (path, ty, tm) = if nd == 0 {
        let (ts, depth, own) = (self.ts, self.depth, self.id);
        let (view, ts) = (self.view(), self.terms());
        let applied = apps(ts, m, &args_plus);
        let at = match con {
        let b = info.path.as_ref().expect("a constructor with dimensions");
        let base = method_level(ci);
        let body = ts.add(Tm::ExtBody(fam, sys));
        let c = &sig.cons[ci];
        let cof_or_proof = matches!(
        let con = self.con.get().map(|ci| &sig.cons[ci]);
        let con_term = con_at(ci, &Vec::from_iter(np..depth_c), depth_c, &[]);
        let con_tm = con_at(ci, &field_lv, depth_b, &dim_vars);
        let cons: Vec<&str> = self.cons.iter().map(|c| c.name.as_str()).collect();
        let cons_of: Vec<u32> = sig
        let cx = (path.dims.iter()).fold(base.clone(), |cx, &i| w.bind(&cx, i, None));
        let dd = d.dst_depth();
        let delta = &sig.sorts[tgt as usize].indices;
        let delta = delta_at(j as u32, here)?;
        let delta = delta_at(si as u32, depth_x)?;
        let depth_b = fbase + nf + nd;
        let depth_b = vars(np + c.fields.len() + c.dims.len(), c.dims.len());
        let depth_c = np + nf + nd;
        let depth_end = base + mtele.len();
        let depth_r = depth_x + ni + 1;
        let dim_vars: Vec<TmId> = (0..nd)
        let dims: Vec<TmId> = (args[d.np + nf..].iter())
        let dom = sort_generic(j as u32, here + ni, here);
        let ds: Vec<_> = (0..ni).map(|i| var_at(ts, depth_r, depth_x + i)).collect();
        let dst_level = map[ix_at(src, i as usize) as usize];
        let elim_ty = pis(ts, &tele, ts.add(Tm::App(apps(ts, p, &ds), x)));
        let eq_tm = |f: Face| f.cof_tm(ts, nd);
        let ev = view.ev_in(st);
        let face_name = |f: Face| f.show(ts, &path.dims);
        let faces = Vec::from_iter(path.boundary.iter().map(|&(f, m)| (f, eq_tm(f), m)));
        let fam = base(depth + b.dims.len(), &vars)?;
        let fbase = depth_x + ns; // level of field 0
        let field_lv: Vec<usize> = (0..nf).map(|q| fbase + q).collect();
        let fields = field_lv.iter().map(|&l| var_at(ts, depth, l));
        let fields = || (0..con.kinds.len()).filter(|k| known(*k));
        let flds = ts.fields(&fields);
        let formation_ty = pis(
        let found = self.in_small_task(limits, |_, st| {
        let found = self.in_small_task(limits, |_, st| {
        let grows = "what is built grows with the parameters × (constructors + recursive fields + sorts), with the sorts × (sorts + constructors), and with every use of a type that several fields or indices share. If the declaration is meant to be this large, raise the step limit";
        let head = ts.add(Tm::DataTy(SortRef { data: id, sort: s }, own));
        let head = |sort: u32, depth: usize| var_at(ts, depth, depth_x + sort as usize);
        let here = np + j;
        let here = |e| within(&format!("constructor `{}`", c.name), e);
        let here = |e| within(&format!("constructor `{}`'s boundary", c.name), e);
        let here = |e| within(&format!("parameter `{x}`"), e);
        let here = |e| within(&format!("the indices of sort `{}`", s.name), e);
        let idx: Vec<_> = (0..nindices(s))
        let info = &cons[c.con as usize];
        let info = &cons[ci];
        let info = &cons[ci];
        let is_a_fields_type = |p: usize| {
        let is_a_universe = |l: u32| {
        let l = self.typing.universe(&cx.0, a).map_err(here)?;
        let levels = Vec::from_iter(sig.level_names.iter().map(|s| Arc::from(s.as_str())));
        let lhs = ts.add(Tm::App(apps(ts, head(c.sort, depth_b), &tgt), con_tm));
        let limit = match over {
        let lvl = ts.level(sig.level.clone());
        let m = var_at(ts, depth_b, method_level(ci));
        let m_ty = match &info.path {
        let motive_at = |depth: usize| -> Result<TmId, Over> {
        let mut args: Vec<TmId> = (0..np).map(|l| var_at(ts, depth, l)).collect();
        let mut args_plus: Vec<TmId> = Vec::new();
        let mut base = w.empty();
        let mut comps: Vec<TmId> = Vec::with_capacity(2 * b.boundary.len());
        let mut ctele = params.clone();
        let mut dcx = pcx.clone();
        let mut ecx = pcx.clone(); // params + external fields so far: all an external type may see (R1)
        let mut ext = 0usize;
        let mut field_lv: Vec<usize> = Vec::new();
        let mut fields: Vec<(Name, TmId)> = Vec::new();
        let mut hyp_lv: Vec<Option<usize>> = Vec::new(); // level of field i's hypothesis, if recursive
        let mut hyps: Vec<Option<Doms>> = Vec::new();
        let mut kinds = Vec::new();
        let mut map: Vec<usize> = (0..np).collect();
        let mut map: Vec<usize> = (0..np).collect();
        let mut map: Vec<usize> = (0..np).collect();
        let mut map: Vec<usize> = (0..np).collect();
        let mut map: Vec<usize> = (0..np).collect();
        let mut mtele: Vec<(Name, TmId)> = Vec::new();
        let mut run = vec![t];
        let mut seen: std::collections::HashSet<&str, crate::store::FixedState> =
        let mut seen: std::collections::HashSet<(TmId, u32), crate::store::FixedState> =
        let mut spine: Vec<TmId> = Vec::with_capacity(args.len());
        let mut t = (d.method)(c.con as usize, d.dst_depth());
        let mut tele = prefix.clone();
        let mut var = |ts: &Terms, _, i: u32, under: u32| {
        let mut var = |ts: &Terms, _, i: u32, under: u32| {
        let mut work = vec![(e, locals.len() as u32)];
        let n = b.dims.len();
        let named =
        let named = |p: LevelParam| self.levels.get(p.0 as usize);
        let nd = c.dims.len();
        let nd = info.dims as usize;
        let nd = path.dims.len();
        let nf = fields.len();
        let nf = info.fields.len();
        let ni = delta.len();
        let ni = delta.len();
        let nlevels = self.nlevels();
        let own = (0..largs.len())
        let p = var_at(ts, depth_r, motive_level(si));
        let p_ty = pis(ts, &delta, ts.add(Tm::Pi(ts.name("x"), dom, type_k)));
        let pname = if ns == 1 {
        let ps: Vec<_> = (0..np).map(|l| var_at(ts, depth, l)).collect();
        let rhs = match &info.path {
        let s = l.show_with(&|p| named(p).map_or(format!("α{}", p.0), |n| n.to_string()));
        let Some(path) = &c.path else { continue };
        let sort_tm = sort_at(c.sort, np + nf, &target);
        let sorts: Vec<&str> = self.sorts.iter().map(|s| s.name.as_str()).collect();
        let stated = crate::record::Stated {
        let sys = bdry_sys(ts, b, depth, read)?;
        let target = |depth: usize, dims: &[TmId]| -> Result<TmId, Over> {
        let target: Vec<TmId> = c
        let tgt = target_at(ci, &field_lv, depth_b)?;
        let tys: Vec<TmId> = delta.iter().map(|(_, a)| *a).collect();
        let v = |d: u32| var_at(ts, nd, d as usize);
        let vars = dim_vars(ts, b, depth);
        let vars = dim_vars(ts, b, depth);
        let view = self.view();
        let view = view.within(crate::published::Bound {
        let why = match (over, con) {
        let x = var_at(ts, depth_r, depth_x + ni);
        level: sig.level.clone(),
        level_names: sig
        level_params: nlp,
        levels: &'a [Arc<str>],
        limits: Limits,
        limits: Limits,
        locals: &[Local],
        map.extend(field_lv.iter().copied());
        map.len(),
        map: &[usize],
        match clash {
        match equation_of(ts, phi, nd) {
        match mentions {
        match self {
        match self {
        match self {
        match self.ts.get(t) {
        match ts.get(m) {
        match ts.get(n) {
        max: limits.max_steps,
        mentions: Vec::new(),
        method: &'a dyn Fn(usize, usize) -> TmId,
        most: Option<Most<'_>>,
        motive: &'a dyn Fn(u32, usize) -> TmId,
        name: String,
        nd,
        None
        None
        None => no("a constructor or field targets a sort it does not declare"),
        np,
        np: usize,
        Ok(&sc.sig.cons[c.con as usize])
        Ok(())
        Ok(())
        Ok(())
        Ok(())
        Ok(())
        Ok(())
        Ok((apps(ts, head, &spine), at_dims(ts, b, t, &dims)))
        Ok((b.dims.iter().rev()).fold(body, |acc, &x| ts.add(Tm::Ext(x, acc))))
        Ok((head, args))
        Ok(Iota { lhs, rhs })
        Ok(None)
        Ok(self.bind(cx, x, Some(a)))
        Ok(ts.add(Tm::Sys(ts.args(&comps))))
        Ok(ts.add(Tm::Var(Ix(raised(ix_at(dst, dst_level), under)))))
        out.push(term(a, k));
        own
        params: ts.fields(&params),
        pcx = w.bind_stated(&pcx, (ts.name(x), *a), &here, None)?;
        prefix.push((ts.name(&format!("m{}", c.name)), m_ty));
        prefix.push((ts.name(&pname), p_ty));
        read: ReadFace<'_>,
        rec_level: &rec_level,
        repl: &'a [TmId],
        rescope_each(ts, t, src, map, dst, &|ts| self.check(ts))
        return (false, 0);
        return bad(format!(
        return bad(format!(
        return bad(format!(
        return bad(format!(
        return Err((
        return Err(sig_err("a data declaration needs at least one sort"));
        return Err(sig_err(format!(
        return no("it declares no sort");
        return None;
        return Ok(());
        return Ok(());
        roots.extend(ts.arg_vec(c.target_indices));
        roots.push(c.ctor_tm);
        roots.push(c.ctor_ty);
        roots.push(c.iota.lhs);
        roots.push(c.iota.rhs);
        roots.push(s.elim_ty);
        roots.push(s.formation_ty);
        roots.push(ts.field(d.params, k).1);
        run.extend_from_slice(dims);
        sc.external(locals, e)?;
        scope_ok_at(&self.ev, self.st, t, Place::Term, cx.1, nlevels)
        self.check(ts)
        self.check(ts)?;
        self.check(ts)?;
        self.con.set(con);
        self.elim_shared() + self.sorts[sort as usize].nindices as usize
        self.mentions(locals, e)
        self.nparams() + self.nsorts() + self.cons.len()
        self.params.len()
        self.scope_ok(cx, a).map_err(here)?;
        self.shift_from(ts, t, 0, by)
        self.sorts.iter().all(|s| s.nindices == 0) && self.cons.iter().all(|c| c.dims == 0)
        self.sorts.len()
        self.visit()
        self.visits.set(self.visits.get() + 1);
        Self::first_unavailable_of(&sorts, &cons, taken, taken_for_con)
        sig,
        sig: &crate::record::RecordSig,
        Some(_) => Ok(()),
        Some(s) if s.indices.len() != indices.len() => {
        sort: u32,
        sort: u32,
        sort_at(s, depth, &idx)
        sorts,
        sorts.push(SortDecl {
        sorts: &[&'a str],
        spine.extend_from_slice(&dims);
        src,
        src: usize,
        src: usize,
        st: &'a mut Store<'v>,
        stack.bytes() >> 20
        stack: limits.stack,
        start: ts.nodes_written(),
        start_entries: ts.run_entries(),
        t: TmId,
        taken: impl Fn(&str) -> bool,
        taken: impl Fn(&str) -> bool,
        taken_for_con: impl Fn(&str) -> bool,
        taken_for_con: impl Fn(&str) -> bool,
        tele.extend(delta.iter().copied());
        tele.iter()
        tele.push((ts.name("x"), sort_generic(si as u32, depth_x + ni, depth_x)));
        Tm::Coe(..) | Tm::TCoe(_) => bad(
        Tm::Con(c, args) if app_args.is_empty() => {
        Tm::DataTy(sr, largs) if sr.data == sc.id && targs.len() >= sc.np => (sr, largs),
        Tm::FCoe(r, s, line, t) if app_args.is_empty() => {
        Tm::HCom(args) if app_args.is_empty() => {
        Tm::I0 => Some(Atom::End(false)),
        Tm::I1 => Some(Atom::End(true)),
        Tm::Lam(_, body) if app_args.is_empty() => {
        Tm::PathCon(c, largs) => {
        Tm::Var(Ix(i)) => match sc.var(locals, i) {
        Tm::Var(Ix(i)) if (i as usize) < nd => Some(Atom::Dim((nd - 1 - i as usize) as u32)),
        trace: crate::trace::Trace::default(),
        true
        true
        ts,
        ts.add(Tm::ExtApp(ts.args(&run)))
        ts.push_children_under(n, under, &mut work);
        ts.rebuild_free_vars_each(t, None, &mut var, |ts| self.check(ts))
        ts.rebuild_free_vars_each(t, None, &mut var, |ts| self.check(ts))
        ts: &Terms,
        ts: &Terms,
        ts: &Terms,
        ts: &Terms,
        typing: &'a mut T,
        typing: &mut T,
        typing: &mut T,
        u32::try_from(self.levels.len()).expect("level parameter count fits u32")
        under: usize,
        view: &'a View<'_>,
        Walk {
        WalkBudget {
        what: &dyn Fn() -> String,
        while let Some((e, under)) = work.pop() {
        {
        {
        |kind: &FieldKind, map: &mut Vec<usize>, ys: usize| -> Result<Vec<TmId>, Over> {
        |l: usize| l >= np && l < np + nf && matches!(c.fields[l - np], FieldSig::Rec { .. });
        |locals: &mut Vec<Local>, con: &ConSig, arg: &dyn Fn(usize) -> TmId| -> Result<(), Why> {
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        } else if i - nl < self.depth {
        } else if self.entries(ts) > self.max {
        } else {
        } else {
        } else {
        } else {
        })
        }),
        });
        });
        });
        });
        });
        })?;
        })?;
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
    #[cold]
    #[derive(Clone, Copy)]
    (false, met.len() as u64)
    (head, args)
    (id, sig): (DataId, &DataSig),
    (id, sig, derived): (DataId, &DataSig, Option<&DataDecl>),
    )
    ) -> bool {
    ) -> Option<[Part; 2]>;
    ) -> Option<Error> {
    ) -> Option<Error> {
    ) -> Option<NameClash<'_>> {
    ) -> Option<NameClash<'a>> {
    ) -> Result<(), Why> {
    ) -> Result<(TmId, TmId), Over> {
    ) -> Result<At<T::Cx>, Error> {
    ) -> Result<TmId, Over> {
    ) -> Result<TmId, Over> {
    ) -> Self {
    );
    //     prefix (ps, P̄, m̄ — depth_x) ++ heads ++ fields of c ++ [i]
    // (node, whether its children are already computed)
    // (the faces, which may name the declaration's own constructors)
    // --- constructors: the full field telescope over Γ_P, and the target indices over it ---
    // --- sorts: formation and eliminator types ---
    // --- the eliminators' shared argument telescope: params | motives | methods ---
    // `(plain, dependent)`. The plain reading is assembled from the subterms' plain readings
    // `[φₕ ↦ read(depth + n, ī, mₕ) | …]` (`extension-types.md` §7).
    // `elim_s ps P̄ m̄` (so that a rule costs its fields, not the whole prefix again).
    // `Ext (ī). base(depth + n, ī) [φₕ ↦ read(depth + n, ī, mₕ) | …]` — diagonal, one-sided and
    // `hyps[l]`, both scoped at target depth `dst`; the source levels from `src` on — the
    // `locals` is one stack for the whole term, pushed and popped around each binder (a copy per
    // `src + k` reading as level `dst + k`, with no hypothesis. Entering a binder is a count,
    // `t` (an element of the extension type) applied at the dimension terms `dims`, all of them: `t @ r̄`.
    // `terms`, written in `cx` (an extension of `pcx`), instantiate sort `tgt`'s index telescope:
    // `ys`, in a context of depth `ys + arity`. `map` comes back as it was.
    // `⟨ī⟩ m` — an element of that type: `m` a term already at `depth + n` (under the dimensions)
    // a constructor's target indices (scoped Γ_P ++ fields) placed likewise at `depth`
    // all the dimensions: by substitution (the constructor's own type) or dependently (a method's).
    // an own-sort INDEX out of range: the text front end cannot write one, a term built directly
    // and a replacement is weakened where a variable occurrence asks for it: weakening every
    // and the earlier terms
    // application spine already peeled into `args`: parameters, fields, dimension terms): its
    // as many as it is long, each checked against its index type under the parameters (generic)
    // as their hypotheses, applied where they are applied), produced as a term in a target context
    // binder, all alive down the recursion, was quadratic: a λ with 160,000 binders took 14 GB);
    // can, and derivation indexes the motives with it
    // clause: R⟨r̄/x̄⟩[…]); with the application's plain reading, assembled from the arguments'.
    // composition's cap and tubes, a coercion's argument), so that a boundary term nested n
    // constructor's dimensions, then the binders of the term entered so far (a face's λ over an
    // constructors deep is substituted once, not once per enclosing constructor (which was n²
    // constructors read as their methods applied to fields and hypotheses, recursive variables
    // constructors. A limit met while reading a boundary is reported last, as one met at
    // dimensions, `c{ᾱ} ps x̄ r̄`, r̄ the terms `dims`
    // entry at every binder entered made a face's λ with n binders cost n² terms. Constructor k's
    // external subterm — the subterm is read whole by `Dep::sub`. The reading makes no β-redex: a
    // external, a tube's dimension) — are
    // face WROTE stays as written.
    // field, external or recursive, reads as a variable, and so does a hypothesis. A redex that a
    // grammar was checked (check_shape's boundary_shape_ok), so anything else here is unreachable.
    // How a face term `m` (scoped Γ_P ++ fields ++ dims) reads at `depth`, given terms there for
    // method at the fields and hypotheses, applied at the dimension terms r̄ (CH Def. 6.24's intro
    // method is the term `method(k, depth)`, sort s's motive variable `motive(s, depth)`. The
    // method types first (they extend `prefix` one by one); the hypothesis domains are kept for
    // peel the applications down to the head (arguments outermost-last)
    // per constructor, besides its method type: the ι-rule's two sides as open terms (`Iota`).
    // placed where `map` says the parameters and the fields before it are and the ȳ start at level
    // preparation is: what this check finds outside the boundary terms keeps its own error.
    // scoped at `depth`
    // scoped Γ_P ++ δ<i, lands at level depth + i
    // sorts: one universe for all of them (R6: `sig.level`), each with its index telescope over
    // terms: a face `w (w (… b))` 20,000 deep exhausted 20 GiB); where it does not descend — an
    // The boundary as a system at `depth + n`, the dimensions the n innermost binders:
    // The DEPENDENT reading ⟦m⟧ᴰ of a boundary term of constructor ci (eliminators.md: earlier
    // The extension type over ALL of `b`'s dimensions at `depth`:
    // the grammar, at depth Γ_P ++ fields ++ dims
    // the helpers read it as it stands where they are called
    // the index terms of recursive field i of constructor ci (scoped Γ_P ++ fields[..i] ++ ȳ),
    // the n dimension variables of `b`, bound innermost at `depth + n`
    // the target's own innermost `under` binders, level
    // the term `repl[l]` and a recursive field's level additionally has its hypothesis term
    // the term for constructor `ci` at `depth`: `c x̄`, x̄ the variables at `field_lv`; or, for a constructor with
    // The type an extension type is over, at `depth`, given terms there for all the dimensions.
    // the ι sides' λȳ (names) — one entry per field, `Some` for a recursive one
    // The ι-rule's right-hand side; an earlier path constructor's dependent reading.
    // to. Source level l < `src` (of Γ_P ++ fields(ci)) reads as
    // together with the PLAIN reading of the same term, which the dependent one applies methods
    // unconstrained dimensions alike (one rule: `extension-types.md` §7, letter (e)).
    // universe (no large indices)
    // where `heads` is one variable per sort standing for the shared eliminator head
    // wherever the dependent reading descends (a constructor's fields, a λ's body, a
    // X_s p̄ δ̄ where δ̄ are the `nindices(s)` variables at levels from..: the generic instance
    // X_s{ᾱ} p̄ ē in a context of depth `depth` whose first np levels are the parameters; ē already
    // Γ_P
    // Γ_P — the sorts themselves are not in scope there (R5), and every index type fits the
    // Δ_s placed at `depth` (a context whose first np levels are the parameters): entry i, given
    // ι: per constructor both sides, as OPEN terms in the context
    // κ, the eliminator's own level parameter, after {α₀ … α_{n-1}}
    // λ x₁ … xₙ. body over a telescope (names only)
    // ⟦c'{ℓ̄} ps ē m̄ r̄⟧ᴰ for an earlier constructor WITH dimensions (`head` the constant, the
    ///
    ///
    /// # Panics
    /// # Panics
    /// (`Ext (i j. X ps ē) [i=0 ↦ m | …]` for the torus).
    /// (external and recursive, in order) + the dimensions, in the order written. Empty for a
    /// (unindexed), or the formal coercion `fcoe` after total-space coercion (indexed).
    /// [`crate::Globals::set_home`]
    /// [`DataSig::first_unavailable_name`] on the names alone — the rule reads nothing else —,
    /// [`rescope`]. It and the copies below check the counts before every node they
    /// [`spine`], each application a visit.
    /// `(ps : Γ_P) → (fields) → X ps ē` — the constructor read as a function. For a constructor with
    /// `(ps : Γ_P) → (x̄ : fields) → (ī : 𝕀) → X ps ē`, closed: the type `c{ℓ̄}` infers.
    /// `(ps : Γ_P) → (δ : Δ) → Type ℓ`, closed.
    /// `(x : (ȳ : Ā) →ext X_sort ē') →` — each `Aₖ` scoped in `Γ_P` + earlier external fields +
    /// `(x : A) →Ext` — `A` scoped in `Γ_P` + the constructor's earlier *external* fields only (R1).
    /// `args` are exactly Γ_P's own variables, in order (R3: a constructor, and the sort instance a face lives in, is uniform
    /// `com` in the motive) and `coe` is the identity (closed), CH Fig. 8's corrected composite
    /// `e` is an external term. It is a TERM: it stands as the argument of an application, where the
    /// `i = j`, `lo < hi`
    /// `i = ε`
    /// `l` for a message: by the names of the parameters, parenthesized to stand after `Type`.
    /// `t` weakened by `by` more binders put in `from` binders out, wherever it stands: every free
    /// `t` — scoped in a source context of depth `src` — with every free variable replaced: the
    /// `terms` of the first context instantiate the telescope `tys` over the second, which is a prefix of it.
    /// `X ps ē`, the sort instance the constructor lands in, scoped in `Γ_P` followed by all
    /// `y₁…yₖ₋₁`; `sort` by position; `indices`: the instance's index terms `ē'`, scoped likewise +
    /// `|ᾱ|`; the eliminator takes one more (`κ`, last).
    /// `Γ_P` as a field list (name, type), each type scoped in the previous parameters.
    /// `Γ_P`: each type scoped in the previous parameters.
    /// `λ ps x̄. c x̄` (resp. `λ ps x̄. ⟨i⟩⟨j⟩ c{ℓ̄} ps x̄ i j`, one abstraction per dimension), of the type `ctor_ty`.
    /// a constructor's, whichever sort it constructs), or is `taken_for_con` — by a definition,
    /// A declared universe: scoped and small.
    /// A dimension term: one of the constructor's dimensions, a tube's, or `0`/`1`.
    /// a face is nested.
    /// A PLAIN declaration: no constructor takes a dimension parameter and every index
    /// A recursive field into `sort` with `arity` infinitary binders (0: `r : X ps ē'`); `indices`
    /// add, so that the one copy that crosses the limit is abandoned part-way rather than
    /// after the motives: methods are in constructor declaration order.
    /// against the target sort's `Δ` instantiated at the parameters; as many as `Δ` is long.
    /// all `ȳ`, as many as the sort's `Δ` is long.
    /// ALL the fields: what `c t̄ ⇐ X ps ē₀` instantiates and compares with `ē₀`.
    /// and a value of its own when none does. Possibly empty.
    /// are the instance's index terms `ē'` (`|ē'| = |Δ|` of `sort`), each scoped in `Γ_P` followed
    /// boundary grammar (`signatures.md`, BdryTm): a recursive field, possibly applied to external
    /// By `com` along the earlier fields' fillers: its type as declared mentions one of them.
    /// By `hcom` at its type, which as declared mentions no earlier field.
    /// by all the EARLIER fields and then the `arity` binders `ȳ` — what the ι-rule instantiates to
    /// Called when the walk ends and has found no fault.
    /// Checks the counts, then records `con` as the constructor being derived from. In that order,
    /// constructor and coercion goes through the constructor's field telescope. Computed from the
    /// constructor's own dimensions and `0`/`1` — `i = ε` or `i = j` (CH Def. 3.1; R4); any set of
    /// constructors are addressed by declaration and index, and written `X.c` where the bare name
    /// Constructors of this sort, by `ConRef::con`, in declaration order.
    /// constructors' and eliminators' terms this budget cannot build.
    /// context (and weakened as the substitution passes under `t`'s own binders). [`rescope`] is
    /// Count a visit to one node.
    /// declaration's own sorts, constructors or eliminators. `Ok` if it is fine; also `Err` once the budget is spent.
    /// dimensions the target is the extension type over them whose boundary is the declared faces
    /// either change the answer here without anyone remembering to. An indexed sort, or one
    /// Every other item the declaration's terms mention (`globals::ItemRef`; set at installation,
    /// fields `0..k` (external AND recursive — externals weakened accordingly).
    /// finished. A type from a Rust caller or a cache artifact can be as large as the arena.
    /// FIRST face whose equation `r̄` satisfies (CH Fig. 5),
    /// For a constructor with dimension parameters, its derived terms (`PathCon`); `None` for a
    /// For a field whose type does, or does not, mention an earlier field.
    /// for a front end that refuses a declaration before building its signature.
    /// For messages: `i = 0`, `i = j`.
    /// From here on terms may name the data declaration itself. False: this checker cannot take it in.
    /// has to fit in that universe (R6). `here` puts a refusal of the checker's in its place.
    /// How a composite through this constructor composes each field ([`Composes`]).
    /// If `c` is a constructor of another declaration, or names a position that this
    /// If the face names a dimension that is not among the `nd`.
    /// in order, then the constructors' (`docs/kernel/signatures.md`, "Names"): a sort name that
    /// in the parameters; parameter k is context level k, seen through the locals entered). `what` begins the refusal.
    /// included; a constructor name that repeats any earlier name of the declaration (a sort's or
    /// Index terms `ē` of the target `X ē`, scoped in `Γ_P` + the external fields (R1), checked
    /// indices.
    /// infinitary domains and index types must fit in it; recursive fields need no check.
    /// innermost (dimension `d` is index `nd − 1 − d`).
    /// itself.
    /// kernel's words, for a driver that refuses the declaration before submitting it too.
    /// known, or each parameter is a known field's type and each level a parameter's universe.
    /// Length of the index telescope `Δ`.
    /// like `trace`): its static dependencies, within which `trace` stays.
    /// Likewise of a record.
    /// limit or the end of the stack.
    /// Names of the dimension parameters `[ī]`, which come after all fields (CH's x̄); any number.
    /// Names of the prenex level parameters `{ᾱ}` shared by everything derived.
    /// Number of arguments `elim_X` takes before its scrutinee: the shared ones, then `X`'s
    /// Number of dimension parameters (0 for a point constructor).
    /// Number of eliminator arguments shared by every sort's eliminator: parameters, one motive
    /// One entry of a telescope that a declaration states: `a` is scoped and typed in `cx`, and `x` is bound. With `most` the type
    /// one has not (in Rust's own words).
    /// One more variable: of the type `a`, or a dimension.
    /// parameters (a path constructor only), external terms, boundary terms at its recursive
    /// parameters, are those parameters in order. A list found so is remembered: the walk visits a
    /// path constructor's dimensions at an endpoint or at an annotation's binders (`derive`'s
    /// per sort, one method per constructor.
    /// point constructor (with or without dimensions). Each `φₖ` is one equation between the
    /// point constructor without any.
    /// Position of this constructor's method among the eliminator's arguments, counted from
    /// positions and, for a path constructor, dimension terms over `ī ∪ {0, 1}`; external
    /// Probe the stack, then [`Budget::check`]: called on entering a level of a recursion as deep as
    /// Probe the stack, then [`WalkBudget::visit`]: called on entering a level of the recursion.
    /// Reading its boundaries ([`check_shape`]) or deriving from them ([`derive`]) met the step
    /// reading of a boundary by substitution).
    /// recorded index-telescope lengths and dimension counts, so the stages that admit more of
    /// repeats an earlier sort's or is `taken` — by anything outside the declaration, constructors
    /// scope walk would take a dimension, a cofibration or `*` too, and in a
    /// shared node once per use, and comparing its n arguments each time would cost visits × n, of
    /// so that an overrun is reported against what built it.
    /// Some recursive field is at an indexed sort.
    /// Something outside the declaration bears it.
    /// sort or record outside the declaration (another declaration's constructor may bear it:
    /// state the hypothesis `λȳ. elim ps P̄ m̄ ē' (r ȳ)`.
    /// subterms seeing the parameters, the external fields and the dimensions only.
    /// telescope is empty (`kan-data.md`) — composition is structural through a shared
    /// terms; an earlier constructor of this declaration — point or path — applied to the
    /// The boundary `[φₖ ↦ mₖ]`: pairs (cofibration, term), both scoped in `Γ_P` + ALL fields
    /// The constructor being derived from (`None`: the sorts' own types), for the refusal.
    /// the declaration is admitted (`Checked` from derivation until then).
    /// the declaration is prepared.
    /// The dimensions' names, in order, for messages and printing; at least one.
    /// The eliminator's type, closed, over `level_params + 1` parameters (`κ` last).
    /// The entry of constructor `c`.
    /// The error a front door gives for `clash` ([`DataSig::first_unavailable_name`]): the
    /// The faces `[φ ↦ m]` (`φ` an `i = ε` or an `i = j`) in the order declared, each term scoped in `Γ_P` followed by ALL
    /// the fields and then the dimensions: the value of the constructor at `r̄` is the term of the
    /// the fields: what the faces are checked against.
    /// The final range of the term arena that holds the derived terms (`syntax::Block`); set when
    /// The first of the declaration's names a front door refuses it for, considering the sorts'
    /// The full field telescope as a field list: field `k`'s type is scoped in `Γ_P` followed by
    /// The index telescope `Δ`, each type scoped in `Γ_P` + previous indices; each must fit in
    /// The lists of level arguments found to be the declaration's own ([`WalkBudget::own_levels`]).
    /// The one universe `Type ℓ` every sort of the signature lives in (R6): external field types,
    /// The refusal of a declaration whose signature has the shape to derive from but whose
    /// The signature's shape does not allow deriving ([`check_shape`]): the condition that failed, in words.
    /// the signature's universe (no large indices).
    /// The signature's universe (R6).
    /// the special case where every replacement is a variable; this general form instantiates a
    /// The target sort (by position in [`DataSig::sorts`]).
    /// The target's index terms `ē` (`|ē| = |Δ|` of the sort), each scoped in `Γ_P` followed by
    /// The universe of the type `a`; none if this checker does not tell.
    /// The values of `both`, if they differ where the face holds.
    /// The ι-rule's two sides as open terms.
    /// them is a boundary (`hits.md`, "This stage"). Each `mₖ` is a term of the closed
    /// This face's equation as a cofibration TERM over the constructor's `nd` dimensions bound
    /// tube that cannot hold nothing types it. (No variable here is a cofibration or a proof.)
    /// Two of the declaration's own sorts and constructors bear it.
    /// untouched ([`rescope`] into a context `by` deeper, without building the map). `by == 0` is `t`
    /// variable at source *level* `l` becomes the TERM `repl[l]`, all of them scoped in one target
    /// variable of index `from` or more raised by `by`, the nearer ones and the binders inside `t`
    /// What installing this declaration read of other admitted items (`trace.rs`).
    /// What is wrong with a data declaration that this session has refused under the id `id`, as far as `typing` finds it. It admits nothing.
    /// Where the face holds, the term has the sort, which stands in the second context.
    /// Whether `largs`, which the caller has found to be as many as the declaration's level
    /// Whether the types of the fields of `c` that are `known` (the value of such a field has one type) leave one choice for the parameters and levels: some recursive field is
    /// Whether the walk calls `differ` on each pair of faces.
    /// Whether this session's kernel checked it, or took it on trust (`crate::trust`): set when
    /// which only the visits are counted.
    /// Why the subterm `e`, which stands under `locals`, is not external: it mentions a recursive field, or this
    /// with a higher constructor, is not plain: `hcom` there is the value `fhcom` (eliminated by
    /// would be ambiguous).
    AlongEarlierFields,
    Args, Block, ConRef, DataId, Fields, Ix, LevelArgs, Name, SortRef, Terms, Tm, TmId, ix_at,
    args.reverse();
    assert_eq!(
    assert_eq!(prefix.len(), depth_x);
    AtItsType,
    boundaries_ok(own, st, id, &mut ())
    budget.check(ts)?;
    budget.turn_to(ts, None)?;
    budget.turn_to(ts, None)?;
    budget: &'a WalkBudget,
    budget: &WalkBudget,
    c.boundary
    c: &ConSig,
    ci: usize,
    ci: usize,
    con: std::cell::Cell<Option<usize>>,
    Constant(bool),
    depth: usize,
    derive_within(ts, id, sig, &budget).map_err(|over| budget.stopped(ts, sig, over))
    Diag { lo: u32, hi: u32 },
    Dim,
    dst: usize,
    e.after(format!("in {what}: "))
    each: Each<'_, E>,
    End { dim: u32, end: bool },
    Entries,
    enum Atom {
    Err((ErrorKind::InvalidSignature, why.into()))
    Error::new(ErrorKind::InvalidSignature, msg)
    ev: Ev<'a, 'v>,
    Ext { name: String, ty: TmId },
    Ext,
    Face(Face),
    fn at_dims(ts: &Terms, b: &PathCon, t: TmId, dims: &[TmId]) -> TmId {
    fn bdry_sys(ts: &Terms, b: &PathCon, depth: usize, read: ReadFace<'_>) -> Result<TmId, Over> {
    fn bind(&mut self, _: &(), _: Name, _: Option<TmId>) {}
    fn bind(&mut self, cx: &At<T::Cx>, x: Name, a: Option<TmId>) -> At<T::Cx> {
    fn bind(&mut self, cx: &Self::Cx, x: Name, a: Option<TmId>) -> Self::Cx;
    fn built(&self, ts: &Terms) -> u64 {
    fn check(&self, ts: &Terms) -> Result<(), Over> {
    fn compares(&self) -> bool {
    fn compares(&self) -> bool {
    fn dep(ts: &Terms, cons: &[ConDecl], m: TmId, d: &Dep<'_>) -> Result<(TmId, TmId), Over> {
    fn dep_pcon(
    fn descend(&self) -> Result<(), Why> {
    fn descend(&self, ts: &Terms) -> Result<(), Over> {
    fn differ(
    fn differ(&mut self, _: [&(); 2], _: [TmId; 2], _: [TmId; 2]) -> Option<[Part; 2]> {
    fn dim_vars(ts: &Terms, b: &PathCon, depth: usize) -> Vec<TmId> {
    fn empty(&mut self) -> Self::Cx;
    fn empty(&mut self) {}
    fn entries(&self, ts: &Terms) -> u64 {
    fn ext_abs(ts: &Terms, b: &PathCon, m: TmId) -> TmId {
    fn ext_ty(
    fn external(&self, locals: &[Local], e: TmId) -> Result<(), Why> {
    fn face(&mut self, _: [&(); 2], _: [TmId; 3]) -> Result<(), Error> {
    fn face(&mut self, cx: [&Self::Cx; 2], face_sort_term: [TmId; 3]) -> Result<(), Error>;
    fn found_nothing(&mut self) {}
    fn instance(&mut self, _: [&(); 2], _: &[TmId], _: &[TmId]) -> Result<(), Error> {
    fn instance(&mut self, cx: [&Self::Cx; 2], tys: &[TmId], terms: &[TmId]) -> Result<(), Error>;
    fn is_dim(&self, locals: &[Local], t: TmId) -> bool {
    fn level_words(&self, l: &Level) -> String {
    fn mentions(&self, locals: &[Local], e: TmId) -> Result<(), Why> {
    fn nlevels(&self) -> u32 {
    fn own_levels(&self, ts: &Terms, largs: LevelArgs) -> bool {
    fn own_params(
    fn rescope(
    fn scope_ok(&mut self, cx: &At<T::Cx>, t: TmId) -> Result<(), Error> {
    fn sees_itself(&mut self) -> bool {
    fn shift(&self, ts: &Terms, t: TmId, by: usize) -> Result<TmId, Over> {
    fn shift_from(&self, ts: &Terms, t: TmId, from: usize, by: usize) -> Result<TmId, Over> {
    fn spine(&self, t: TmId) -> Result<(TmId, Vec<TmId>), Why> {
    fn stopped(&self, ts: &Terms, sig: &DataSig, over: Over) -> Error {
    fn subst_levels(&self, ts: &Terms, t: TmId, src: usize, repl: &[TmId]) -> Result<TmId, Over> {
    fn turn_to(&self, ts: &Terms, con: Option<usize>) -> Result<(), Over> {
    fn universe(&mut self, _: &(), _: TmId) -> Result<Option<Level>, Error> {
    fn universe(&mut self, cx: &Self::Cx, a: TmId) -> Result<Option<Level>, Error>;
    fn var(&self, locals: &[Local], i: u32) -> BdryVar {
    fn visit(&self) -> Result<(), Why> {
    fn when_it_mentions_one(mentions: bool) -> Composes {
    for &(_, m) in &c.boundary {
    for &(phi, _) in &c.boundary {
    for &e in &targs[sc.np..] {
    for (cd, iota) in cons.iter_mut().zip(rules) {
    for (ci, c) in sig.cons.iter().enumerate() {
    for (ci, c) in sig.cons.iter().enumerate() {
    for (ci, c) in sig.cons.iter().enumerate() {
    for (ci, c) in sig.cons.iter().enumerate() {
    for (k, (_, a)) in sig.params.iter().enumerate() {
    for (si, s) in sig.sorts.iter().enumerate() {
    for (t, _, vars) in sig_terms(sig) {
    for (x, a) in &sig.params {
    for c in &d.cons {
    for c in &decl.cons {
    for c in &sig.cons {
    for c in &sig.cons {
    for j in 0..ns {
    for k in 0..np {
    for s in &d.sorts {
    for s in &sig.sorts {
    for s in &sig.sorts {
    format!(
    id: DataId,
    id: DataId,
    id: DataId,
    id: DataId,
    id: DataId,
    if !sc.budget.own_levels(ts, largs) {
    if indices.is_empty() {
    if largs.len() != nlp {
    if length != 0 && !matches!(ts.get(head), Tm::Lam(..)) {
    if let Some(FieldSig::Rec { doms, .. }) = field {
    if nd == 0 && !c.boundary.is_empty() {
    if sig.sorts.is_empty() {
    if sig.sorts.is_empty() {
    if sr.sort as usize >= nsorts {
    if targs.len() != sc.np + nindices {
    impl<'a> Dep<'a> {
    l_a.max(l_x) == *l_x
    length: usize,
    let (datas, cons, decl) = (id.0, sig.cons.clone(), None);
    let (head, app_args) = sc.spine(m)?;
    let (head, targs) = sc.spine(ty)?;
    let (mut head, mut args) = (t, Vec::new());
    let (sr, largs) = match ts.get(head) {
    let applied = || format!("is a {what} at the sort applied to");
    let at = |n: usize| u32::try_from(n).expect("context depth fits u32");
    let atom = |t| match ts.get(t) {
    let budget = Budget {
    let budget = WalkBudget::new(limits);
    let budget = WalkBudget::new(limits);
    let build = |ci: usize| -> Result<Iota, Over> {
    let check_indices = |cx: &At<T::Cx>,
    let con_at = |ci: usize, field_lv: &[usize], depth: usize, dims: &[TmId]| {
    let decl = (view.items.data(id)).expect("the view shows the declaration being checked");
    let delta_at = |s: u32, depth: usize| -> Result<Vec<(Name, TmId)>, Over> {
    let depth_x = np + ns + nc;
    let earlier = |c: ConRef| -> Result<&ConSig, Why> {
    let field = match ts.get(head) {
    let fields_ok =
    let ids: Vec<_> = (0..n)
    let instance = |sort: u32, indices: &[TmId]| match sig.sorts.get(sort as usize) {
    let kappa = Level::param(crate::level::LevelParam(nlp), 0);
    let klvl = ts.level(kappa.clone());
    let lams_over = |ts: &Terms, tele: &[(Name, TmId)], body: TmId| {
    let method_level = |ci: usize| np + ns + ci;
    let motive_level = |j: usize| np + j;
    let mut cons: Vec<ConDecl> = Vec::with_capacity(sig.cons.len());
    let mut faces_seen = std::collections::BTreeSet::new();
    let mut hyp_doms: Vec<Vec<Option<Doms>>> = Vec::with_capacity(nc);
    let mut met: std::collections::HashSet<(TmId, u32), crate::store::FixedState> =
    let mut needs = ScopeNeeds::default();
    let mut out = Vec::new();
    let mut over_limit = None;
    let mut pcx = w.empty();
    let mut prefix: Vec<(Name, TmId)> = params.clone();
    let mut roots: Vec<TmId> = Vec::new();
    let mut sorts = Vec::with_capacity(ns);
    let mut var = |ts: &Terms, _, i: u32, under: u32| {
    let mut work = vec![(t, 0u32)];
    let mut work = vec![(t, false)];
    let names: Arc<[Arc<str>]> = sig
    let nc = sig.cons.len();
    let nd = c.dims.len();
    let nf = c.fields.len();
    let nindices = sc.sig.sorts[sr.sort as usize].indices.len();
    let nindices = |s: u32| sig.sorts[s as usize].indices.len();
    let nlp = sc.sig.level_names.len();
    let nlp = sig.level_names.len() as u32;
    let no = |why| Err(NotDerived::Shape(why));
    let np = d.params.len();
    let np = sig.params.len();
    let np = sig.params.len();
    let np = sig.params.len();
    let ns = sig.sorts.len();
    let nsorts = sc.sig.sorts.len();
    let Ok(placed) = rescope_each(ts, t, src, map, dst, &unlimited);
    let own = identity_level_args(ts, nlp);
    let params: Vec<(Name, TmId)> = sig.params.iter().map(|(x, a)| (ts.name(x), *a)).collect();
    let rec_indices_at =
    let rec_level =
    let rules: Vec<Iota> = (0..nc).map(build).collect::<Result<_, Over>>()?;
    let scope = BdryScope {
    let Some(own) = derived.map(|it| view.with_own_data(it)) else {
    let sort_at = |s: u32, depth: usize, idx: &[TmId]| {
    let sort_generic = |s: u32, depth: usize, from: usize| {
    let target_at = |ci: usize, field_lv: &[usize], depth: usize| -> Result<Vec<TmId>, Over> {
    let term = |t: &TmId, depth: usize| (*t, Place::Term, vars(depth, 0));
    let Tm::CofEq(a, b) = ts.get(phi) else {
    let ts = sc.ts;
    let ts = sc.ts;
    let ts = view.terms;
    let ts = view.terms;
    let type_k = ts.add(Tm::Type(klvl));
    let vars = |all: usize, dims: usize| Vars {
    let view = view.within(crate::published::Bound {
    let w = &mut Walk::new(&view, st, &decl.level_names, typing);
    let w = &mut Walk::new(&view, st, &names, typing);
    Level(usize),
    levels: &'a [Arc<str>],
    Limit(Error),
    limits: &Limits,
    limits: &Limits,
    limits: &Limits,
    limits: &Limits,
    Local(Local),
    locals: &[Local],
    locals: &mut Vec<Local>,
    m: TmId,
    map: &[usize],
    match ts.get(head) {
    max: u64,
    max: u64,
    nd: usize,
    needs[&t] <= depth
    np: usize,
    Ok(())
    Ok(())
    Ok(())
    Ok(())
    Ok(DataDecl {
    Ok(nindices)
    out
    over_limit.map_or(Ok(()), Err)
    own_levels: std::cell::RefCell<std::collections::HashSet<LevelArgs, crate::store::FixedState>>,
    placed
    pub admission: crate::trust::Admission,
    pub block: crate::syntax::Block,
    pub boundary: Vec<(Face, TmId)>,
    pub boundary: Vec<(TmId, TmId)>,
    pub composes: Vec<Composes>,
    pub cons: Vec<ConDecl>,
    pub cons: Vec<ConSig>,
    pub cons: Vec<u32>,
    pub ctor_tm: TmId,
    pub ctor_ty: TmId,
    pub dims: u32,
    pub dims: Vec<Name>,
    pub dims: Vec<String>,
    pub elim_ty: TmId,
    pub fields: Fields,
    pub fields: Vec<FieldSig>,
    pub fn cof_tm(self, ts: &Terms, nd: usize) -> TmId {
    pub fn con(&self, c: ConRef) -> &ConDecl {
    pub fn elim_prefix(&self, sort: u32) -> usize {
    pub fn elim_shared(&self) -> usize {
    pub fn fault_of_data<T: Typing>(
    pub fn fault_of_record<T: Typing>(
    pub fn fields_fix_the_type(
    pub fn first_unavailable_of<'a>(
    pub fn is_plain(&self) -> bool {
    pub fn name_error(clash: NameClash<'_>, taken: impl FnOnce(&str) -> Error) -> Error {
    pub fn nparams(&self) -> usize {
    pub fn nsorts(&self) -> usize {
    pub fn_ty: TmId,
    pub formation_ty: TmId,
    pub home: u32,
    pub id: DataId,
    pub indexed_hyps: bool,
    pub indices: Vec<(String, TmId)>,
    pub iota: Iota,
    pub kinds: Vec<FieldKind>,
    pub level: Level,
    pub level: Level,
    pub level_names: Arc<[Arc<str>]>,
    pub level_names: Vec<String>,
    pub level_params: u32,
    pub lhs: TmId,
    pub mentions: Vec<crate::globals::ItemRef>,
    pub method_index: u32,
    pub name: Arc<str>,
    pub name: Arc<str>,
    pub name: String,
    pub name: String,
    pub nindices: u32,
    pub params: Fields,
    pub params: Vec<(String, TmId)>,
    pub path: Option<PathCon>,
    pub rhs: TmId,
    pub sort: u32,
    pub sort: u32,
    pub sort_tm: TmId,
    pub sorts: Vec<SortDecl>,
    pub sorts: Vec<SortSig>,
    pub target_indices: Args,
    pub target_indices: Vec<TmId>,
    pub trace: crate::trace::Trace,
    pub(crate) fn bind_stated(
    pub(crate) fn empty(&mut self) -> At<T::Cx> {
    pub(crate) fn first_unavailable_name(
    pub(crate) fn into_error(self) -> Error {
    pub(crate) fn level_ok(&self, l: &Level) -> Result<(), Error> {
    pub(crate) fn new(
    pub(crate) fn new(limits: &Limits) -> WalkBudget {
    pub(crate) fn show(self, ts: &Terms, dims: &[Name]) -> String {
    pub(crate) fn sort(&self, s: SortRef) -> &SortDecl {
    raised,
    Rec {
    Rec {
    rec_level: &'a dyn Fn(usize) -> bool,
    roots
    sc.budget.descend()?;
    sc.own_params(locals, &targs[..sc.np], &applied)?;
    sc: &BdryScope<'_>,
    sc: &BdryScope<'_>,
    Shape(&'static str),
    sig: &'a DataSig,
    sig: &DataSig,
    sig: &DataSig,
    sig: &DataSig,
    sig_terms(sig).into_iter().map(|(t, ..)| t).collect()
    signature_ok(view, st, (id, sig), limits, &mut ())
    Some(match (atom(a)?, atom(b)?) {
    src: usize,
    st: &'a mut Store<'v>,
    st: &mut Store<'v>,
    st: &mut Store<'v>,
    st: &mut Store<'v>,
    Stack,
    stack: StackBudget,
    stack: StackBudget,
    start: usize,
    start_entries: usize,
    struct Dep<'a> {
    t: TmId,
    Taken(&'a str),
    tele.iter()
    Term,
    Terms,
    ts.add(Tm::Var(Ix(ix_at(depth, l))))
    ts.level_args(&ids)
    ts.rebuild_free_vars_each(t, None, &mut var, each)
    ts: &'a Terms,
    ts: &Terms,
    ts: &Terms,
    ts: &Terms,
    ts: &Terms,
    Twice(&'a str),
    ty: TmId,
    type Cx = ();
    type Cx: Clone;
    type Doms = Vec<(Name, TmId)>;
    type Family<'a> = &'a dyn Fn(usize, &[TmId]) -> Result<TmId, Over>;
    type ReadFace<'a> = &'a dyn Fn(usize, &[TmId], TmId) -> Result<TmId, Over>;
    typing: &'a mut T,
    typing: &mut T,
    typing: &mut T,
    Unbound,
    view: View<'_>,
    view: View<'_>,
    view: View<'_>,
    visits: std::cell::Cell<u64>,
    w.level_ok(&sig.level)
    what: &str,
    while let Some((n, ready)) = work.pop() {
    while let Some((n, under)) = work.pop() {
    while let Tm::App(f, a) = ts.get(head) {
    xs.iter().fold(f, |f, &x| ts.add(Tm::App(f, x)))
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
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
#[cfg(debug_assertions)]
#[cold]
#[derive(Clone, Copy)]
#[derive(Clone, Copy, Debug)]
#[derive(Clone, Copy, PartialEq, Eq)]
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
#[derive(Clone, Debug)]
#[derive(Clone, Debug)]
#[derive(Clone, Debug)]
#[derive(Clone, Debug)]
#[derive(Debug)]
#[derive(Debug)]
#[derive(Debug)]
#[derive(Debug)]
#[derive(Debug)]
) -> Result<(), Error> {
) -> Result<(), Error> {
) -> Result<(), Error> {
) -> Result<(), Error> {
) -> Result<(), NotDerived> {
) -> Result<(), Why> {
) -> Result<DataDecl, Error> {
) -> Result<TmId, E> {
) -> Result<usize, Why> {
// ------------------------------------------------------------------------------------------
// ------------------------------------------------------------------------------------------
// ------------------------------------------------------------------------------------------
// ------------------------------------------------------------------------------------------
// arithmetic of "how many binders are between here and there" is done in one place.
// by *level* (position from the outside), converted to indices when a node is built — so the
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
// Term construction helpers for the derivations: a context of names with variables addressed
// The walk over a signature (R1–R6: indexed sorts, higher constructors) and its boundaries
//!
//!
//!
//!
//!
//!   (m_c : method)꜀ → (δ : Δ) → (x : X ps δ) → P_X δ x`, where a method takes each field and,
//!   `rᴰ : (ȳ : Ā) → Pⱼ ē' (r ȳ)`, ending in `P_X ē (c fields)` — the motive *refined at the
//!   after each recursive field `r : (ȳ : Ā) → Xⱼ ps ē'`, its hypothesis
//!   constructor's indices*, with no equation in sight — KK's displayed-algebra sections, CH
//!   Def. 6.21–6.26 for this schema; `κ` is an extra level parameter of the eliminator (large
//!   elimination).
//!   recursive fields they cannot see, recursive fields as `(ȳ : Ā) → X{ᾱ} ps ē'` — and its
//!   target indices `ē` over that telescope;
//! # What is derived ([`DataDecl`])
//! # What is stated ([`DataSig`])
//! ([`Iota`]).
//! (`indexed-families.md`). On a PATH constructor it is `elim ps P̄ m̄ ē (c ps v̄ r) ≡ (m_c v̄⁺) @ r`
//! **index telescope** and constructors with **target indices** (Cavallo–Harper's indexed
//! - per constructor, its full field telescope over `Γ_P` — external types weakened past the
//! - per sort, the eliminator's type `(ps : Γ_P) → (P̄ : (δ : Δᵢ) → (x : Xᵢ ps δ) → Type κ)ᵢ →
//! - per sort, the formation type `(ps : Γ_P) → (δ : Δ) → Type ℓ` of the constant `X{ᾱ}`;
//! `Id` whose eliminator J computes exactly on `refl`), and **higher constructors** of any
//! `λȳ. elim ps P̄ m̄ ē'[ps, v̄, ȳ] (r ȳ)` ([`ConDecl::kinds`]). At the identity family it is J's exact
//! A telescope of **uniform parameters** `Γ_P` and a **signature**: sorts `X : (δ : Δ) → Type ℓ`,
//! after the fields, a boundary of faces `i = ε` / `i = j` in the closed grammar agreeing on
//! and a walk that says what is wrong with one (R1–R6), which asks a checker for the typing ([`Typing`]).
//! checked in `Γ_P` extended by the constructor's earlier external fields — the sorts and the
//! Data declarations (`docs/kernel/signatures.md`, `docs/kernel/eliminators.md`): sorts with an
//! dimension and boundary shape (`docs/kernel/hits.md`, "This stage": dimension parameters
//! domains `Ā` and instance indices `ē'` external in the same sense, target a sort of this
//! each with its index telescope `Δ` over `Γ_P` (every index type fits in `Type ℓ` — no large
//! families, `docs/kernel/indexed-families.md` — `Vec`, `Fin`, `≤`, `Acc`, and the identity family
//! grammar, not of a checker) or *recursive* (an argument type `(ȳ : Ā) →ext X ē'`: infinitary
//! indices, `core.md` (levels)), and constructors whose fields are *external* (an ambient type
//! Ordinary core terms, taken as correct (`eliminators.md`):
//! overlaps — S¹, the interval, suspensions, pushouts, ‖–‖₋₁, the set quotient by hub and spokes,
//! recursive fields are not in scope there, R1, so strict positivity is a property of the
//! signature), ending in a target `X ē` whose index terms are external too. Nothing of `Γ_P` is
//! the torus, the 2-simplex): the signature language, its shape, what is derived from a signature,
//! The ι-rule is `elim ps P̄ m̄ ē (c v̄) ≡ m_c v̄⁺`, each recursive field followed by its hypothesis
//! type, and requires its own target indices `ē[ps, t̄]` to be convertible with `ē₀`.
//! written in constructor terms (R3): `c t̄` is checked against `X ps ē₀`, takes `ps` from the
//! β-rule on `refl` (CH §7.6), which is what clauses lowered to eliminators rely on
///
///
///
///
///
///
///
///
///
///   "ill-scoped"), with λ and tube binders counted as locals — all inside `boundary_shape_ok`;
///   "targets sort #k of n" tests;
///   ([`sig_terms`]) — for parameters, index types, field types, infinitary domains and index
///   `0`/`1` passes; any other variable is "not ONE equation"); for a boundary's terms:
///   `bdry_term_ok`, which meets every variable in one of five positions and refuses an index
///   boundary's composition is taken at, or a boundary coercion's line, names a sort index this
///   by it.
///   cofibrations: `equation_of` (only an equation between the constructor's own dimensions and
///   count test, made for the target and for every recursive field;
///   declaration actually has (`bdry_sort_instance_ok`), since derivation indexes the motives
///   or composition endpoint (`is_dim`: a dimension's level or a tube's binder), and any
///   past the context in each — a head (must be a recursive field's level), a parameter of a
///   path constructor or of the sort instance (must be parameter level k), a dimension argument
///   so every refusal in it is the signature check's too) — among its conditions: the type a
///   terms: `Walk::scope_ok` in exactly those contexts (`UnboundVariable`); for a boundary's
///   variable inside an external subterm or an index term of the sort instance (`mentions`:
/// # Panics
/// ([`Budget`]).
/// (`kan-data.md`, "Composition"). A fact of the declaration's text, found once
/// (`signatures.md`'s BdryTm as `hits.md` lists it). Everything here is syntactic; the faces are
/// (`Terms::rebuild_free_vars_each`), and, for terms made one at a time (`apps`, `pis`, `var_at`), at
/// (`Tm::PathCon`) applied to the parameters, the fields and the dimensions — unlike a point
/// (CH Fig. 2), as many as the sort has indices. Returns that number. `locals` as for
/// (times the binder depths a shared node is met at), not its tree.
/// - `boundary_shape_ok` itself, which `signature_ok` runs per constructor (the same call,
/// - as many target / instance index terms as that sort's telescope is long — `check_indices`'s
/// - at least one sort — `signature_ok`'s first test;
/// - every constructor's target sort and every recursive field's sort in range — its
/// - every signature term's free de Bruijn indices below the depth it is scoped at
/// 0 for a face's term, a cap, a tube's body and what an `fcoe` moves, and at a recursive field of
/// [`bdry_term_ok`].
/// [`boundaries_ok`]. A face is ONE equation between the constructor's own dimensions and
/// [`NotDerived::Limit`], which says nothing about the shape: the invariant above is about
/// [`NotDerived::Shape`] alone.
/// [`signature_ok`] establishes, checked without evaluating anything so that a whole file's
/// [`signature_ok`] rejects. Condition by condition, with where it makes the same refusal:
/// `(f, [a₁, …, aₙ])` of `f a₁ … aₙ`, where `f` is no application.
/// `(m_c x̄⁺) @ ī`) — scoped
/// `(x₁ : A₁) → … → (xₙ : Aₙ) → B` from a telescope already scoped correctly.
/// `0`/`1` — `i = ε` or a diagonal `i = j` (Cavallo–Harper Def. 3.1); any set of them is a
/// `[i = ε ↦ m]` of a constructor whose boundary shape was checked (`boundary_shape_ok`), in the
/// `depth` = `np` parameters ++ the fields ++ `nd` dimensions (innermost); `rec_level` says which
/// `extension-types.md` §7 — the eliminator's method is typed by one extension type over all
/// `f a₁ … aₙ`.
/// `Globals` it is handed to; each is scoped as its field says (de Bruijn, innermost last).
/// `i = 1`) the two terms are convertible under the conjunction of their equations. Faces are real terms here (an
/// `i = ε` (a face), `i = j` (a diagonal), or an equation between constants. `None` when it is
/// `limits` bounds the reading of the boundaries ([`WalkBudget`]). Past it the answer is
/// `m ::= x ē | c' ē m̄ | c'{ℓ̄} ps ē m̄ r̄ | λa. m | hcom r s (X ps ē) [φ ↦ j. m] m | fcoe r s (z. X ps ē(z)) m`
/// `m` is read at a `length`, the number of arguments that it still takes (`theory-data.md`, 17.3):
/// `needs` holds those depths and is kept for all the terms of one declaration. A Rust caller or a
/// `rescope`/`subst_levels` and are copied through; whether they exist, and everything about
/// `ty` is this declaration's sort at its own level parameters and exactly its parameter
/// `ī`, under each face's equation, `m_k ⇐ X ps ē`, now that the sorts
/// `ℓ_A ≤ ℓ_X` on normal forms: `ℓ_A ⊔ ℓ_X = ℓ_X`.
/// A binder a boundary term has gone under: a `λ`'s (an external TERM variable, at an infinitary
/// A boundary cofibration read as a CH equation over the constructor's `nd` dimensions (the
/// a boundary term (an infinitary position; CH →-I); a composition at the sort instance whose
/// a boundary that may mention them with no type in hand (`signatures.md` R3; cctt's `HCon` and
/// A context of the checker's, and its size.
/// A data declaration as handed to [`crate::Globals::add_data`]. Terms are in the arena of the
/// a parameter, index or field type is one `App` per argument deep (`stack.rs`). It computes,
/// a signature cannot even *state* a non-positive occurrence, nor index a sort over a sort (R5).
/// a superset of Fig. 2's equational theory on the closed grammar. (What is typed is the derived
/// A variable by level `l` in a context of `depth` binders, as an index.
/// A walk over a declaration: the scope pass is its own, and the typing is asked for.
/// agreement on overlaps wait until the derived declaration is in view (`boundaries_ok`).
/// An [`Each`] that never stops the copy.
/// an earlier constructor the number of that field's infinitary domains. A `λ` takes one off it, a
/// An installed data declaration: the signature's shape plus every derived term.
/// an interned list — what derived terms use to refer to the declaration's own constants.
/// and `rhs = m_c x̄⁺` (for a constructor with dimensions
/// and, in its recursive positions, boundary terms; an earlier constructor WITH dimensions
/// applied to exactly the declaration's parameter variables (R3), then likewise, then dimension
/// applied to external terms; an earlier POINT constructor of this declaration at external terms
/// arena held when it started, the most of either it may add, and the stack of the thread it runs
/// at the parameters and the earlier index terms; and each constructor's boundary SHAPE and
/// be far larger than the signature. The dependent reading of a path constructor's boundary grows
/// be its face everywhere) or never (`0 = 1`: a dead face whose term would never be checked) is
/// binders is skipped, as in [`Terms::rebuild_free_vars`], so the cost follows the term's graph
/// both under its dimensions `ī`, with `rhs` the method applied at all of them at once,
/// boundary (their "empty or valid" condition, Def. 3.2(d), is not imposed: antt's composition
/// boundary: in the context of the parameters, ALL the constructor's fields and its dimensions
/// by [`derive`]: the two rules have different normal forms, so every use must get one answer.
/// by node, which is linear in the signature.
/// cache artifact can give K fields one N-node type, and with a memo per field the walk would visit
/// Called by [`rescope_each`] before each node it adds. An `Err` stops the copy there, which is how [`derive`] holds what it builds to a limit
/// cap and tubes are boundary terms (CH `fhcom`). A dimension term is one of the constructor's
/// constructor it carries the level arguments and parameters, because its value must reduce to
/// constructor taking dimensions with an empty boundary). Its TERM is the constant `c{ℓ̄}`
/// constructor's fields, then its dimensions.
/// context levels are recursive fields.
/// copy of each face. The grammar was checked on the face as stated.)
/// counted or probed pass has read the faces before it, and a Rust caller or a cache artifact can
/// counted: the test of the faces' own shape, one turn per face, and the level arguments, of which
/// declaration's own sorts, constructors or eliminators (R1/R2). `locals` are the binders entered.
/// declarations can be derived and frozen before any of it is typed (`docs/parallelism.md`, stage
/// dimensions, a tube's, or `0`/`1`. An external term mentions neither a recursive field nor this
/// documentation; the contexts [`signature_ok`] checks them in and [`derive`] re-scopes them
/// domains, the instance's indices under all the domains; the target's indices under Γ_P and the
/// each constructor, field and sort, between nodes of a reading, and at the end. So a count
/// each list in the arena is compared once.
/// earlier domains): the sorts do not exist in `g` and the recursive fields are never bound, so
/// earlier external fields (plus, for an infinitary domain or an instance's indices, the
/// earlier path constructor at its own face reduces, so the torus's corners meet), which decides
/// equations are jointly satisfiable (`i = 0` with `j = ε` or with `i = j`; never `i = 0` with
/// every external type a type whose universe fits it (R6); sort references in range; every
/// every index term is checked in a context holding only the parameters and the constructor's
/// Every term a declaration holds, in a fixed order: parameter types, formation and eliminator
/// Every term of a signature with the class that its place asks for and the size of the context it
/// exist (CH Def. 3.2(e), Fig. 2). The grammar check already kept recursive fields and the sorts
/// exponentially larger as a tree (`Terms::rebuild_free_vars`, which the derivation then runs on
/// extension type over the constructor's dimensions — `extension-types.md` §7). An equation that holds outright (`i = i`, `0 = 0`: the constructor would
/// externals; a boundary's cofibrations and terms under Γ_P, ALL fields and the dimensions.
/// field variable has as many domains as it has arguments and `length` together, and every other
/// For each node [`vars_below`] has visited, the least context depth its free variables fit in.
/// form stands at 0.
/// from): parameter k under k parameters; sort index i under Γ_P and i indices; an external field
/// GRAMMAR (`boundary_shape_ok`: single-equation faces over the constructor's own dimensions,
/// How `hcom` at a plain sort composes one field of the constructor it goes through
/// If `map` is not `src` long, if `t` has a free variable that is not among the `src`, or if `map`
/// in [`derive`] rely on (an index past the source context would underflow there). Holes and
/// in the eliminator's shared telescope `ps P̄ m̄`, then one variable `E_s` per sort standing for
/// innermost `nd` binders at the boundary's depth, dimension `d` being index `nd - 1 - d`):
/// instance index terms, and a path constructor's faces, sort instance and function type: what
/// is evaluated. Contexts are built outside-in and variables addressed by level; every term the
/// is scoped in (`DataSig`'s field
/// it adds, and the entries they write in the arena's run tables (`Terms::run_entries`; a node
/// It runs when a declaration is PREPARED, outside any task and its budget, and what it builds can
/// it takes up, every application it peels off a spine and every node it scans in an external
/// its mentions are read from.
/// its types and index terms need not have been checked yet (a whole file is derived before any
/// larger as the tree this check walks. So it counts against the step limit every boundary term
/// many nodes were looked at to tell. It uses a work list, not recursion, so a term as deep as flat
/// node wherever it stands — so it is linear in the term's graph, not its tree: an elaborator's
/// nodes the faces have as trees (but for the atoms of a tube's face, which it counts once more).
/// none constant or repeated, terms in the closed grammar) — the faces' TYPING and their
/// not a single such equation (a conjunction, a disjunction, a foreign variable).
/// nothing was derived from it (`Globals::prepare_data`).
/// of it is typed; an ill-typed signature yields derived terms nobody uses, since its check then
/// on a prepared signature BEFORE its probed check, and a front end's flat application spine in
/// on.
/// once per NODE, the least context depth the node's free variables fit in — a property of the
/// One face of a constructor's boundary, an equation over the constructor's dimensions (by
/// one N-node type, which is copied K times. So two counts are held to `limits.max_steps` (a term built is a
/// order written.
/// out of external subterms, so binding the recursive fields here admits nothing R1 forbids.
/// outside the kernel, how the elaborator weakens a term it built under a shorter context.
/// overshoots by one node and its run, or by what one constructor, field, face or sort adds node
/// position) or a tube's (a DIMENSION).
/// position, 0 = the first written): `i = ε` or the diagonal `i = j` (Cavallo–Harper Def. 3.1;
/// R1–R6 for sorts with indices and higher constructors. Every external type and
/// Re-scope `t` from a source context of depth `src` into a target context of depth `dst`, where
/// redtt's intro form do the same).
/// references to items are leaves, whatever they name. A work list, not a recursion: this runs
/// refused.
/// Refuses a boundary term that is outside the grammar. `why` ends the sentence that begins "a boundary term …".
/// rejects it). `id` is the `DataId` the declaration will have. Pure term construction; nothing
/// scope (R1) is placed into the full constructor telescope, the method types, and so on — and,
/// sends one to a level that is not among the `dst`.
/// signature supplies (scoped as its `DataSig` field says) is placed with [`rescope`].
/// source can make it does not overflow the stack. A node met again under the same number of
/// source variable at *level* `l` becomes target level `map[l]`; binders inside `t` map to
/// step): the terms
/// subterm, and every level of the recursion probes the stack. Two parts of its work are not
/// supply one nested deeper than the stack, or one whose shared subterms make it exponentially
/// takes any tube cofibration, so every boundary shape has its eliminator method typed by the
/// target and instance index list as long as its sort's telescope and typed by it, instantiated
/// telescope a telescope of types fitting that universe (no large indices, `core.md` (levels));
/// terms (CH Fig. 2: `intro` of an earlier label at `r dim [Ψ, x̄]`); a `λ` over an external around
/// that the declaration's check reports, naming the constructor in hand or the sorts'
/// The boundary shapes the schema admits, and the closed grammar of boundary terms
/// The count is this check's own: it adds nothing to a task's steps. It never exceeds the number of
/// The counts are checked ([`Budget`]) before every node a copy adds
/// The derivations for a signature that has the SHAPE [`check_shape`] demands — and only that:
/// The derived data of a constructor WITH dimension parameters (a path constructor, or a point
/// the dimensions, so every such face has a type).
/// The end of a refusal that begins "a face …" or "a boundary term …".
/// The identity level arguments `{α₀, …, α_{n-1}}` of a declaration with `n` level parameters, as
/// The roots of a signature's terms: what a prepared declaration's mentions are read from when
/// the same terms, keeps that sharing likewise).
/// The shape and the scope of a signature, with nothing typed.
/// the shared head `elim_s ps P̄ m̄` (a hypothesis reads `λȳ. E_j ē' (r ȳ)`), then the
/// The universe that a stated type has to fit in, and the words for one that does not, given its level and the universe's.
/// The ι-rule of one constructor as two OPEN terms — `lhs = E_s ē (c x̄)`, the redex,
/// themselves. This is how a field type written where only parameters and external fields are in
/// Then AGREEMENT on overlaps (R4; CH Def. 3.2(e)'s second clause): for every two faces whose
/// those N nodes K times, outside any count.
/// thread's stack (`limits.stack`) can follow is refused the same way: `dep` probes at every level.
/// to definitions, sorts, constructors, eliminators and records of ANY id are leaves to
/// two, Phase A). Exactly derive's needs and nothing more. Whatever this refuses,
/// Type the faces of every constructor of declaration `id` (in view for this task alone) that has a
/// TYPED, and their agreement on overlaps checked, with the derived declaration in view, by
/// types, constructor types and terms, both sides of each ι statement, field types, target and
/// types, instead of a process that runs out of memory. A face nested deeper than the preparing
/// types, is the signature check's and the boundary check's to judge, in their words.
/// under Γ_P and the earlier EXTERNAL fields; an infinitary domain under those and the earlier
/// variables, with EXTERNAL index terms — the only type a boundary composition or coercion has
/// What a variable of a boundary term names: a binder entered, or a level of the context.
/// What bounds [`derive`]: how many terms and how many run entries ([`Terms::run_entries`]) the
/// What bounds the grammar check of one declaration's boundaries ([`boundary_shape_ok`]). No
/// What derive does NOT need is deliberately not looked at: holes (`Tm::Meta`) and references
/// What is checked: the parameter telescope; the signature's universe well-scoped; each index
/// What the walk over a declaration asks of a checker. Each term has passed the scope walk where it stands.
/// Where a boundary term is read: declaration `id`/`sig`, constructor `ci`, at context depth
/// Whether `sig` has the SHAPE [`derive`] needs — the purely syntactic part of what
/// Whether `t` mentions a variable of its context whose de Bruijn index lies in `indices`, and how
/// Whether every free de Bruijn index of `t` is below `depth` — what `rescope`/`subst_levels`
/// Which part of the budget is spent.
/// Why a data declaration's name is refused ([`DataSig::first_unavailable_name`]).
/// Why a prepared declaration carries no derived content.
/// With no checker, the walk finds what the shape and the scope of a declaration tell.
/// with the compositions nested in the faces, and a Rust caller or a cache artifact can give K fields
/// with W arguments is one term and W entries). Past either it is `Err`, the resource-limit refusal
/// zonked type shares a β-reduct's argument among the bound variable's occurrences and can be
/// — a recursive field
enum BdryVar {
enum Equation {
enum Local {
enum Over {
fn bad<T>(why: impl Into<String>) -> Result<T, Why> {
fn bdry_sort_instance_ok(
fn bdry_term_ok(
fn boundaries_ok<'v, T: Typing>(
fn boundary_shape_ok(
fn derive_within(ts: &Terms, id: DataId, sig: &DataSig, budget: &Budget) -> Result<DataDecl, Over> {
fn equation_of(ts: &Terms, phi: TmId, nd: usize) -> Option<Equation> {
fn faces_of(ts: &Terms, c: &ConSig) -> Vec<(Face, TmId)> {
fn fits(l_a: &Level, l_x: &Level) -> bool {
fn nested_too_deep(stack: StackBudget) -> String {
fn rescope_each<E>(
fn signature_ok<'v, T: Typing>(
fn spine(ts: &Terms, t: TmId) -> (TmId, Vec<TmId>) {
fn unlimited(_: &Terms) -> Result<(), std::convert::Infallible> {
impl BdryScope<'_> {
impl Budget {
impl Composes {
impl DataDecl {
impl DataSig {
impl Face {
impl Globals {
impl NotDerived {
impl Typing for () {
impl WalkBudget {
impl<'a, 'v, T: Typing> Walk<'a, 'v, T> {
pub enum Composes {
pub enum Face {
pub enum FieldKind {
pub enum FieldSig {
pub enum NameClash<'a> {
pub fn rescope(ts: &Terms, t: TmId, src: usize, map: &[usize], dst: usize) -> TmId {
pub struct ConDecl {
pub struct ConSig {
pub struct DataDecl {
pub struct DataSig {
pub struct Iota {
pub struct PathCon {
pub struct SortDecl {
pub struct SortSig {
pub trait Typing {
pub(crate) enum NotDerived {
pub(crate) fn apps(ts: &Terms, f: TmId, xs: &[TmId]) -> TmId {
pub(crate) fn check_shape(
pub(crate) fn decl_roots(ts: &Terms, d: &DataDecl) -> Vec<TmId> {
pub(crate) fn derive(
pub(crate) fn identity_level_args(ts: &Terms, n: u32) -> LevelArgs {
pub(crate) fn in_shape<'v>(
pub(crate) fn mentions_between(ts: &Terms, t: TmId, indices: std::ops::Range<u32>) -> (bool, u64) {
pub(crate) fn pis(ts: &Terms, tele: &[(Name, TmId)], body: TmId) -> TmId {
pub(crate) fn sig_err(msg: impl Into<String>) -> Error {
pub(crate) fn sig_roots(sig: &DataSig) -> Vec<TmId> {
pub(crate) fn sig_terms(sig: &DataSig) -> Vec<(TmId, Place, Vars)> {
pub(crate) fn var_at(ts: &Terms, depth: usize, l: usize) -> TmId {
pub(crate) fn vars_below(ts: &Terms, t: TmId, depth: u32, needs: &mut ScopeNeeds) -> bool {
pub(crate) fn within(what: &str, e: Error) -> Error {
pub(crate) mod as_stated;
pub(crate) struct Walk<'a, 'v, T> {
pub(crate) struct WalkBudget {
pub(crate) type At<C> = (C, Vars);
pub(crate) type ScopeNeeds = std::collections::HashMap<TmId, u32, crate::store::FixedState>;
pub(crate) type Why = (ErrorKind, String);
struct BdryScope<'a> {
struct Budget {
type Each<'a, E> = &'a dyn Fn(&Terms) -> Result<(), E>;
type Most<'a> = (&'a Level, &'a dyn Fn(String, String) -> String);
use crate::error::{Error, ErrorKind, Own, Part, words};
use crate::eval::Ev;
use crate::Globals;
use crate::level::{Level, LevelParam};
use crate::published::View;
use crate::scope::{Place, Vars, scope_ok_at};
use crate::stack::StackBudget;
use crate::store::Limits;
use crate::syntax::{
use crate::value::Store;
use std::sync::Arc;
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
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
