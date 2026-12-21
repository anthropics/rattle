

















                            continue;
                            l = tr.cx.level(y) + 1;
                            let g = tr.first_tag(d);
                            let y = local_at(tr, u, l, d, g);
                            u = tr.cx.inst(e, &[y]);
                            ys.push(y);
                        continue;
                        if let Pi(d, e) = tr.cx.n(u) {
                        if let Some(fam) = xs.iter().position(|&x| x == h) { rec = Some(RecField { fam, ys: ys.clone(), idx }); break }
                        if w == u { fail!("nested", "{}", show(k)) }
                        let (h, idx) = tr.cx.spine(u);
                        let body = tr.l.o.call(&format!("{}_{p}", w.labels[1]), "", &ps);
                        let line = w.line.iter().map(|x| named(x)).chain([items[j]]).collect::<Vec<_>>();
                        let ps: Vec<A> = bs.iter().filter(|x| x.mode == Mode::Explicit).map(|x| tr.l.o.var(x.var)).collect();
                        let w = tr.cx.whnf(u);
                        r.push(Slot { unfolding: tr.line(&line), ..slot(items[j], name(items[j], p), "opaque", bs, result, Body::Term(body)) });
                        u = w;
                        }
                    by.insert(v, p);
                    for y in ys.iter().rev() { let g = o.lam(y.v, r); r = o.call("ind_branches", &format!("{}, {}", y.lev, self.tau), &[y.ty, y.code, g]) }
                    h += 1;
                    if !prop { a = tr.cx.bind(Pi, &ys, u) }
                    if !tr.cx.defeq(u, *res) { fail!("ind", "the indices of {}", show(f.c)) }
                    if i < n { if let PK::Proof(h) = s.params[d.params + i].kind { proof_tag(h) } else { DATA } } else if proof { proof_tag(flat_shape(tr, a)) } else { DATA }
                    if k.recs[i].is_some() { vs.push(tr.v(ys[h], false)); h += 1; shape.push_str("rh") } else { shape.push('x') }
                    if let Some(w) = crate::base::twin(items[j]) {
                    if let Some(x) = x { let x = tr.l.o.lams(&vs, x); tr.l.rterms.insert(name(items[j], p), x); }
                    let (_, d, v, p) = member(tr, f.fam, &is, ys[i]);
                    let (a, c) = (self.line(o, t.ty, &mi), self.line(o, t.code, &mi));
                    let (g, is) = (at(tr, j, "data", &levels, false).1, [&xs[d.params..], &ys[..]].concat().iter().map(|&y| tr.var(y, false)).collect::<Vec<A>>());
                    let (g, is) = (at(tr, j, "data", &levels, false).1, xs[d.params..].iter().map(|&y| tr.var(y, false)).collect::<Vec<A>>());
                    let (g, vs) = (tr.l.o.apps(g, &is), vars(tr, &ys));
                    let (hx, vs) = (tr.var(h, false), vars(tr, &[&b.fams[j].idx[..], &[h]].concat()));
                    let (k, (goal, gx), m) = (free("κ"), new_var(tr, "C"), tr.l.o.new_var("m", 0));
                    let (mut u, mut ys, mut l) = (a, vec![], top + 1);
                    let (q, r, w) = (o.call("ind_fst", &self.tau, &[p]), o.call("ind_snd", &self.tau, &[p]), o.new_var("p", 0));
                    let (result, bs) = (tr.form_ty(s, t), at(tr, j, p, &levels, false).0);
                    let (t, f) = (arrow(tr, g, el), implicit(&mut tr.l.o, "prf", l, &[("P", g)]));
                    let (t, mx) = (arrow(tr, el, t), tr.l.o.var(m));
                    let (t, s, e, se) = fold_type(tr, &b, j, k == 0);
                    let (u, mere, step) = (tr.l.o.univ(&k), tr.l.o.call("Mere", &k, &[gx]), arrow(tr, g, gx));
                    let (ys, _) = open_tagged(tr, u, usize::MAX, b.top, &mut |tr, _, a| tr.first_tag(a));
                    let all: Vec<Binder> = bs.iter().map(|b| Binder { mode: if b.mode == Mode::Explicit { Mode::Implicit } else { b.mode }, ..b.clone() }).collect();
                    let body = if k == 0 { tr.to_el(hx, se, e) } else { tr.from_el(hx, se, e) };
                    let body = tr.l.o.lams(&vs, body);
                    let f = implicit(&mut tr.l.o, "Prf-open", &format!("{l}, {k}"), &[("P", g), ("C", gx)]);
                    let f = tr.l.o.named(f, Mode::Inst, "m", mx);
                    let free = |s: &str| { let mut s = s.to_string(); while all.iter().any(|b| b.name == s) || level::level_params(it).contains(&s) || crate::names::levels(it).iter().any(|l| l.1 == s) { s.push('\'') } s };
                    let g = tr.l.o.apps(g, &is);
                    let g = tr.l.o.call("⟪◌⟫", l, &[g]);
                    let h = tr.cx.local(b.top, e, proof_tag(if k == 0 { se } else { EL }));
                    let is: Vec<E> = f.idx.iter().map(|&x| tr.cx.subst(x, &k.fields, &ys[..n])).collect();
                    let more = [Binder { mode: Mode::Implicit, name: "Goal".into(), var: goal, ty: u }, Binder { mode: Mode::Inst, name: "mGoal".into(), var: m, ty: mere }];
                    let mut open = Slot { name: name(it, "open"), binders: [&all[..], &more].concat(), result: t, body: Body::Term(f), ..shut.clone() };
                    let mut r = o.apps(hyps[v], &vs);
                    let plain = b.cons.iter().all(|k| k.fields.is_empty());
                    let r = o.call("ind_field", &format!("{}, {}", t.lev, self.tau), &[t.ty, t.code, x]);
                    let shut = Slot { unfolding: vec![name(it, part)], ..slot(it, name(it, "close"), "opaque", all.clone(), t, Body::Term(f)) };
                    let Some(f) = &k.recs[i] else { vs.push(tr.v(ys[i], false)); shape.push('x'); continue };
                    let t = arrow(tr, step, gx);
                    let u = tr.cx.infer(e);
                    let vs: Vec<A> = ys.iter().map(|y| o.var(y.v)).collect();
                    let x = attempt(|| if !plain { None } else if k == 0 { tr.enc_term(hx, se, e) } else { tr.dec_term(hx, se, e) }).ok().flatten().filter(|&x| crate::rec::bound(tr, x, &bs));
                    let x = o.var(t.v);
                    let x = x.or_else(|| tr.with_dec(&name(items[j], p), &[], |t| { t.l.dec.bare = true; let r = attempt(|| if k == 0 { t.to_el(hx, se, e) } else { t.from_el(hx, se, e) }); t.l.dec.bare = false; r.ok() }).filter(|&x| crate::rec::bound(tr, x, &bs)));
                    lets.push((w, r));
                    loop {
                    o.call("ind_field_path", &format!("{}, {}", t.lev, self.tau), &[a, c, x, y, q])
                    open.levels.push(k);
                    p = o.var(w);
                    q
                    r.extend([shut, open]);
                    r.push(Slot { unfolding: vec![name(items[j], part)], ..slot(items[j], name(items[j], p), "opaque", bs, result, Body::Term(body)) });
                    shape.push_str("rh");
                    tr.l.o.lams(&vs, g)
                    vs.extend([d, tr.v(ys[h], false)]);
                    vs.push(tr.v(ys[i], false));
                    xs.push(subst(o, r, m))
                    xs.push(subst(o, r, m))
                    }
                    }
                (enc, dec, line) = (tr.l.o.call("Prf-intro", &lev, &[form]), tr.l.o.call("Prf-elim", &lev, &[form, same]), vec![]);
                (enc, dec, line) = (tr.l.o.lam(h, x), tr.l.o.lam(h, y), vec![]);
                (p, d, v, tr.l.o.app(f, dx))
                // the left end stays
                _ => { let w = tr.cx.whnf(r); if w == r { fail!("ind", "no sort") } r = w }
                AN::App(g, x)
                AN::Coe(v, o.list(&xs))
                dx
                e = o.var(z);
                FieldA::Data(t) => {
                FieldA::Law(..) => {}
                FieldA::Rec { v, ys, .. } => {
                fields.push(x);
                for (k, p) in ["fold", "unfold"].into_iter().enumerate() {
                for i in 0..n {
                for i in 0..n {
                for k in 0..4 { xs[k] = if k == 2 { under(o, v, xs[k], m, seen) } else { go(o, xs[k], m, seen) } }
                if !s.form { r.push(Slot { abbrev: true, ..slot(it, name(it, "form"), "def", bs.clone(), zero, Body::Term(el)) }); continue }
                if l == *t { mi.insert(v, x); continue }
                if let (true, Some(l)) = (by_family(c), &data) {
                if let FieldA::Data(t) = f {
                if let Some(f) = &rec { top = top.max(tr.cx.above(&f.ys)) }
                if mentions(&tr.cx, a, &xs) {
                if s.res != Res::Pred { continue }
                left -= 1;
                let ((p, t), hint) = (family(tr, f.fam, &f.idx), { let v = tr.v(x, false); tr.l.o.text(tr.l.o.vars[v as usize].hint).to_string() });
                let (a, b) = (o.new_var("a", 0), o.new_var("_", 0));
                let (a, z) = (arrow(tr, form, el), arrow(tr, el, form));
                let (body, u) = (subst(&mut tr.l.o, body, &by), tr.use_sig(k.c, ls).0);
                let (bs, u) = (at(tr, j, "data", "", false).0, tr.l.o.univ(l));
                let (e, mut vs, (_, d, v, h)) = (tr.ty(e), vars(tr, &ys[..n]), member(tr, j, &ys[..n], ys[n]));
                let (e, n) = (tr.cx.apps(m, &ys), ys.len() - 1);
                let (e, vs) = (tr.ty(e), vars(tr, &ys));
                let (from, own) = (subst(o, to, m0), o.new_var("own", 0));
                let (g, x) = (go(o, f, m, seen), go(o, x, m, seen));
                let (h, (d, dx)) = (tr.check(x, t, EL), new_var(tr, &format!("{hint}'")));
                let (i, y, total, z) = (nest(o, idx), o.var(v), self.total(o, *fam), o.new_var("e", 0));
                let (is, v) = (index_values(tr, b.fams[j].x, is), tr.v(h, false));
                let (line, eta) = (tr.l.o.lam(v, line), tr.l.o.app(eta, t));
                let (ls, xs) = (o.list(&ls), o.list(&xs));
                let (ls, xs): (Vec<Sym>, Vec<A>) = fs[0].iter().zip(&labels).map(|(f, l)| (o.sym(l), mi[&f.v()])).unzip();
                let (mut a, mut rec) = (a, None);
                let (mut vs, mut shape, mut h) = (vec![], String::new(), n);
                let (mut vs, mut shape, mut h, mut by) = (vec![], String::new(), n, Map::default());
                let (n, t) = (k.fields.len(), tr.cx.local_type(m));
                let (n, t) = (k.fields.len(), tr.cx.local_type(m));
                let (p, (d, dx)) = (tr.l.o.apps(heads[j], &is), new_var(tr, &hint));
                let (params, result) = (bs.len(), pis(tr, &b.fams[j].idx, u));
                let (u, s) = tr.use_sig(k.c, ls);
                let (x, line, v, t) = (tr.data_arg(e, from), tr.ty(r), tr.v(major, false), tr.var(major, false));
                let (x, y) = (tr.l.o.proj(hx, "out"), record(tr, &["out".into()], &[hx]));
                let (y, i) = (tr.l.o.new_var("y", 0), tr.l.o.new_var("i", 0));
                let (ys, _) = open_tagged(tr, t, usize::MAX, b.top, &mut |tr, _, a| tr.first_tag(a));
                let (ys, _) = open_tagged(tr, t, usize::MAX, b.top, &mut |tr, _, a| tr.first_tag(a));
                let (ys, end) = open_tagged(tr, t, all, b.top, &mut |_, i, _| if i < n { tags[i] } else { proof_tag(EL) });
                let (ys, end) = open_tagged(tr, t, all, b.top, &mut |tr, i, a| {
                let all = n + k.recs.iter().flatten().count();
                let all = n + k.recs.iter().flatten().count();
                let body = finish(tr, e, end, if proof { Res::Proof(EL) } else { Res::Data });
                let body = if let Some(l) = &data {
                let body = tr.check(e, end, EL);
                let body = tr.l.o.call("⟪◌⟫", &lev, &[form]);
                let ctors = b.cons.iter().filter(|k| k.fam == j).map(|k| (name(item_at(tr, k.c, ls), "con"), family_con(tr, &b, k, &bare))).collect();
                let e = encoding(tr, &b, j, &f.idx);
                let e = subst(&mut tr.l.o, e, &[(v, h)].into_iter().collect());
                let e = tr.cx.apps(m, &ys);
                let e = tr.cx.apps(m, &ys);
                let e = tr.cx.apps(m, &ys);
                let e = tr.cx.beta(e, &xs[d.params..]);
                let e = tr.cx.bind(Lam, &f.idx, e);
                let f = &b.fams[j];
                let f = implicit(&mut tr.l.o, "prf", &l, &[("P", p)]);
                let f = tr.l.o.global(&f, "");
                let f = tr.l.o.global(&f, "");
                let f = tr.name(u.item, "con");
                let f = tr.name(u.item, "con");
                let from = tr.cx.infer(e);
                let fs = b.cons[0].fields.iter().enumerate().map(|(i, &x)| (label(it, i), tr.v(x, false), tr.local_ty(x, false))).collect();
                let g = if !proof { DATA } else if prop && as_data(t) { proof_tag(if rec.is_some() { EL } else { tr.shape_of(a, Style::Native, false) }) } else if prop && !like { proof_tag(EL) } else { proof_tag(tr.stored_shape(a, Some(fams[0].sort), like)) };
                let h = o.call("same_refl", lev, &[ty, x]);
                let h = o.lams(&[a, b], h);
                let hint = tr.l.o.text(tr.l.o.vars[v as usize].hint).to_string();
                let hole = o.var(own);
                let l = o.lam(self.i.0, l);
                let l = subst(o, *t, &mi);
                let m = tr.cx.mark();
                let mut xs = o.lists[l as usize].clone();
                let n = xs.len() - d.params;
                let needs = tr.items_of(t);
                let o = &mut tr.l.o;
                let part = if sigs[j].res == Res::Pred { "code" } else { "main" };
                let proof = tr.cx.is_prop(a);
                let q = if left == 0 { p } else {
                let same = tr.l.o.lams(&[h, y, i], hx);
                let t = tr.cx.local_type(m);
                let t = tr.cx.local_type(m);
                let t = tr.cx.take(m);
                let tags: Vec<u32> = k.fields.iter().map(|&x| tr.cx.tag(x)).collect();
                let to = o.tuple(&[i, y]);
                let v = tr.l.o.new_var("out", 0);
                let x = local_at(tr, r, top, a, g);
                let x = o.var(a);
                let z = o.new_var("h", 0);
                m.insert(own, from);
                m.insert(v, o.var(z));
                moved.insert(v);
                None => (if let Const(..) = cx.n(f) { f } else { replace(cx, f, all, np, xs, seen) }, 0),
                o.call("ind_law", lev, &[l, x])
                o.mk(AN::Record(ls, xs))
                Pi(a, b) => { let g = tr.first_tag(a); let y = local_at(tr, r, top, a, g); top = tr.cx.level(y) + 1; idx.push(y); r = tr.cx.inst(b, &[y]) }
                proofs &= proof;
                r = tr.cx.inst(b, &[x]);
                r.push(Slot { abbrev: true, ..slot(it, name(it, part), "def", bs.clone(), result, Body::Term(body)) });
                r.push(Slot { mutual: (items.len() > 1) as u32, ..slot(items[j], name(items[j], "data"), "data", bs, result, Body::Data { params, ctors }) });
                r.push(Slot { unfolding: line, ..slot(it, name(it, "dec"), "opaque", bs.clone(), z, Body::Term(dec)) });
                r.push(Slot { unfolding: line.clone(), ..slot(it, name(it, "enc"), "opaque", bs.clone(), a, Body::Term(enc)) });
                r.push(Slot { unfolding: tr.line(&needs), ..slot(it, name(it, part), "def", bs.clone(), result, Body::Term(body)) });
                r.push(slot(it, name(it, "form"), "data", bs.clone(), zero, Body::Record(fs)));
                r.push(slot(it, name(it, "form"), "data", bs.clone(), zero, Body::Record(vec![("out".into(), v, el)])));
                recs.push(rec);
                return tr.l.o.call("std.Path.subst", "", &[line, eta, x]);
                Some(k) => { if ys.len() < np { fail!("ind", "a type lacks its parameters") } (xs[k], np) }
                Sort(l) => break l,
                steps.push((p, h, d));
                top = tr.cx.level(x) + 1;
                tr.l.o.case(f, &shape, &vs, body)
                tr.l.o.case(f, &shape, &vs, body)
                tr.l.o.lams(&vs, e)
                tr.l.o.lams(&vs, e)
                Ty { v, ty, code: o.call("same_law", lev, &[ty, h]), lev: lev.clone(), sort }
                vs.push(d);
                zs.push((e, z, o.call("Id", &self.tau, &[total, hole, to])));
                zs.push((m1[&v], z, ty));
                }
                }
                }
                }
                }
                }
                }
                } else if let Some(w) = crate::base::twin(it) { let f = family(tr, &w.labels[0], xs, s); tr.l.o.call("⟪◌⟫", "", &[f]) } else if n == f.idx.len() { tr.val(e) } else { tr.data_arg(e, *res) };
                } else { self.below(o, f, 0, (x, y, hyps[&v], q), &mi, m1) }
                });
                };
            &FieldA::Law(v, ty, sort, ref lev) if named.contains(&v) => {
            (tr.l.o.apps(heads[j], &is), tr.cx.apps(c, &[&b.ps[..], &idx[..]].concat()))
            // the family at the indices of h : T ps is, a variable d of it, and the proof that stands for h
            _ => continue,
            _ => true,
            _ => {}
            AN::Ann(t, e) => { let t = go(o, t, m, seen); AN::Ann(t, go(o, e, m, seen)) }
            AN::App(f, x) => {
            AN::Case(c, s, b) => AN::Case(c, s, go(o, b, m, seen)),
            AN::Coe(v, l) => {
            AN::Elim(x, ms, cs) => { let x = go(o, x, m, seen); let ms = list(o, ms, m, seen); AN::Elim(x, ms, list(o, cs, m, seen)) }
            AN::Lam(v, b) => AN::Lam(v, under(o, v, b, m, seen)),
            AN::Let(v, t, e, b) => { let t = if t == NONE { t } else { go(o, t, m, seen) }; let e = go(o, e, m, seen); AN::Let(v, t, e, under(o, v, b, m, seen)) }
            AN::Mark(k, e) => AN::Mark(k, go(o, e, m, seen)),
            AN::Named(f, k, s, x) => { let f = go(o, f, m, seen); AN::Named(f, k, s, go(o, x, m, seen)) }
            AN::Pi(k, v, t, b) => { let t = go(o, t, m, seen); AN::Pi(k, v, t, under(o, v, b, m, seen)) }
            AN::Proj(x, l) => AN::Proj(go(o, x, m, seen), l),
            AN::Raw(s, xs) => AN::Raw(s, list(o, xs, m, seen)),
            AN::Record(l, xs) => AN::Record(l, list(o, xs, m, seen)),
            AN::Sigma(v, t, b) => { let t = go(o, t, m, seen); AN::Sigma(v, t, under(o, v, b, m, seen)) }
            AN::TLam(v, t, b) => { let t = go(o, t, m, seen); AN::TLam(v, t, under(o, v, b, m, seen)) }
            AN::Tuple(xs) => AN::Tuple(list(o, xs, m, seen)),
            AN::Unfold(k, e) => AN::Unfold(k, go(o, e, m, seen)),
            AN::Var(v) => return m.get(&v).copied().unwrap_or(a),
            args.extend([m1[&v], qs[n - recs.len() + known.len()]]);
            args.extend([y, q]);
            args.push(cx.bind(Lam, &r.ys, l));
            args.push(if let Some(f) = &con.recs[i] {
            at.insert(v, m0[&v]);
            at.insert(v, ux);
            close_folds(tr, &b, &fs, a)
            cons.push(Con { c: k, fam: j, ty, fields, recs, idx: tr.cx.spine(r).1 });
            Const(k, _) => match decl(k).kind { Kind::Ind(_) => has_trees(tr, k), Kind::Quot | Kind::Axiom | Kind::Opaque(_) => false, _ => true },
            cs.paths(&mut tr.l.o, &fs[0], &m0, &m1, &none, px, |o, mi| {
            cx.apps(g, &ys)
            e
            e = o.apps(f, &[g, h]);
            es.push(if let FieldA::Data(_) = x { o.call("leaf_inj", "", &[here]) } else { let (x, y) = (o.var(vs[i]), o.var(ws[i])); o.apps(inj, &[x, y, here]) });
            FieldA::Data(t) => t.clone(),
            finish(tr, e, r, res)
            for &(_, z, ty) in zs.iter().rev() { let ty = subst(o, ty, &m); g = o.mk(AN::Pi(Mode::Explicit, z, ty, g)) }
            for (p, t, e) in [("store", to, store), ("law", from, back)] { r.push(Slot { unfolding: line.clone(), ..slot(item, name(item, p), "opaque", bs.clone(), t, Body::Term(e)) }) }
            for (v, y) in k.vs.iter().zip(parts(o, wx, k.all.n)) { m.insert(*v, y); }
            for f in fields_of(tr, &b, k) { match f { FieldA::Data(t) => terms.push(t.code), FieldA::Rec { ys, .. } => terms.extend(ys.iter().map(|y| y.code)), _ => {} } }
            for j in 0..items.len() {
            for j in 0..items.len() {
            for z in &zs { r = o.app(r, z.0) }
            hyps.push(cx.bind(Lam, &r.ys, q));
            if !free.contains(&v) { continue }
            if !is.is_empty() { let l = nest(o, &is); e0 = self.fiber(o, fam, "same_refit", l, m0[&v], to, e0) }
            if b.class == Class::PropRecord {
            if d.structure_like() {
            if i + 1 == n { qs.push(p); break }
            if i + 2 == n { p = r } else { lets.push((w, r)); p = o.var(w) }
            if idx.is_empty() { return r }
            if let (Res::Data, Some(eta)) = (res, made(tr, w, "eta", true, "")) {
            if moves {
            if moves {
            inner.push(o.case(any, "", &[], t));
            Kind::Ind(_) => return type_takes(tr, item, s),
            Kind::Rec(d) if !matches!(s.res, Res::Proof(_)) => for i in d.major() - d.indices..d.major() { if let PK::Type { .. } = s.params[i].kind { plain_indices(s, i, i + 1, false) } },
            known.push(e);
            let ((p, x, ..), q, h) = (member(tr, j, idx, major), tr.val(r), tr.check(major, tr.cx.local_type(major), EL));
            let ((u, s), t) = (tr.use_sig(p, ls), tr.cx.const_type(p, ls));
            let (body, result, bs) = (sigma(tr, &ts).code, tr.l.o.call("Coded", &cs.tau, &[cs.heads[0]]), at(tr, 0, "coded", "", true).0);
            let (code, form, zero, result) = (all(tr, part), all(tr, "form"), tr.l.o.univ(&lev), tr.ty(*res));
            let (e, f) = (o.lam(x, e), implicit(o, "Prf-ind", &l, &[("P", p), ("q", q)]));
            let (e, l) = (o.apps(vi, &[&is[..], &[x], &is[..], &[y, p]].concat()), nest(o, &is));
            let (enc, dec, line);
            let (f, ys) = cx.spine(e);
            let (from, to, ls) = (self.tuple(o, k, m0), self.tuple(o, k, m1), format!("{}, {}", k.all.lev, self.tau));
            let (g, all) = (o.global(&format!("{head}{blanks} {0}{blanks} {0} $", con_pattern(&w[k], own.len())), ""), [&own[..], &ws[..], &[p]].concat());
            let (g, from) = match k {
            let (g, t) = (tr.global(&u, part), tr.cx.const_type(b.fams[j].c, b.ls));
            let (g, vs) = (o.global(&format!("{head}{blanks} {}", con_pattern(&w[k], fs[k].len())), ""), fs[k].iter().map(|f| f.v()).collect::<Vec<V>>());
            let (h, hx) = new_var(tr, "h");
            let (h, xs) = tr.cx.spine(p);
            let (is, c) = (index_values(tr, b.fams[j].x, &idx), tr.cx.mk(Const(b.fams[j].c, b.ls)));
            let (l, heads) = (family_level(tr, &b), (0..b.fams.len()).map(|j| family_head(tr, &b, j, false)).collect::<Vec<A>>());
            let (l, q) = (cx.mk(Proj(and, 0, x)), cx.mk(Proj(and, 1, x)));
            let (last, dx) = (i + 1 == steps.len(), o.var(d));
            let (law, v, xv, xt) = (tr.ty(p), tr.v(x, false), tr.var(x, false), tr.local_ty(x, false));
            let (line, p, bs) = (tr.line(&line), tr.cx.local_type(h), tr.binders(&b.ps, &sigs[0], &vec![false; b.ps.len()], true));
            let (motive, base) = (o.lams(&[w, e], g), o.lams(&zs.iter().map(|z| z.1).collect::<Vec<_>>(), r));
            let (motive, case) = (o.lam(x, t), o.case(con, &"x".repeat(vs.len()), &vs, y));
            let (mut r, mut fields, mut recs) = (ty, vec![], vec![]);
            let (r, w) = (o.call("rest_of", "", &[p]), o.new_var("p", 0));
            let (result, body) = (o.mk(AN::Pi(Mode::Explicit, x, cs.heads[j], t)), o.lam(z, body));
            let (result, bs) = (tr.l.o.call("Coded", &cs.tau, &[cs.heads[0]]), at(tr, 0, "coded", "", true).0);
            let (result, bs) = (tr.l.o.call("Coded", &cs.tau, &[cs.heads[0]]), at(tr, 0, "coded", "", true).0);
            let (s, (xs, res), it) = (&sigs[j], &opened[j], items[j]);
            let (t, (bs, f)) = (tr.local_ty(y, false), at(tr, j, part_of_field(i), &levels, false));
            let (t, i, k) = (self.total(o, j), nest(o, is), nest(o, js));
            let (t, y) = (subst(o, t, &m), o.var(vs[i]));
            let (to, blank, first) = (o.app(stored, xv), o.blank(), o.proj(sx, &labels[0]));
            let (to, from) = (o.mk(AN::Pi(Mode::Explicit, v, xt, to)), subst(o, law, &[(v, first)].into_iter().collect()));
            let (to, mut e0, is) = (at[&v], known[i], idx.iter().map(|&a| subst(o, a, m0)).collect::<Vec<A>>());
            let (u, e) = (o.new_var("u", 0), o.new_var("_", 0));
            let (u, s) = tr.use_sig(b.fams[j].c, b.ls);
            let (v, ty) = match f { &FieldA::Law(v, ty, ..) => (v, ty), FieldA::Rec { v, fam, idx, .. } => (*v, o.apps(self.heads[*fam], idx)), _ => continue };
            let (w, e) = (o.new_var("w", 0), o.new_var("_", 0));
            let (x, h) = (b.cons[0].fields[0], b.cons[0].fields[1]);
            let (x, y) = (m0.get(&v).copied().unwrap_or_else(|| o.var(v)), m1[&v]);
            let (x, y) = (o.tuple(&[i, x]), o.tuple(&[k, y]));
            let [stored, store, back] = ["Stored", ".store", ".law"].map(|p| made(tr, whole, p, false, "").unwrap());
            let [x, y, p] = vs.map(|v| o.var(v));
            let a = finish(tr, e, r, res);
            let all = |tr: &mut Tr, p: &str| { let f = tr.l.o.global(&name(it, p), &levels); tr.at_vars(f, &bs) };
            let arrow = |tr: &mut Tr, a, z| { let v = tr.l.o.blank(); tr.l.o.mk(AN::Pi(Mode::Explicit, v, a, z)) };
            let bare: Vec<A> = (0..items.len()).map(|j| at(tr, j, "data", "", false).1).collect();
            let body = o.elim(zv, &[motive], &[case]);
            let bs = tr.binders(xs, s, &s.takes, false);
            let by = if last { "Prf-map" } else { "Prf-bind" };
            let cases: Vec<A> = b.cons.iter().zip(minors).map(|(k, &m)| {
            let cases: Vec<A> = b.cons.iter().zip(minors).map(|(k, &m)| {
            let code = code.unwrap_or_else(|| { let o = &mut tr.l.o; let (f, h) = (o.global("by_law", lev), o.lams(&[blank, blank], refl)); let f = o.named(f, Mode::Implicit, "P", ty); o.app(f, h) });
            let code = if tr.cx.tag(x) == proof_tag(EL) { Some(tr.code(p)) } else if let (Const(c, ls), Shape::Rec) = (tr.cx.n(h), tr.shape(tr.cx.tag(x) - 2)) { crate::rec::instance(tr, c, ls, &xs, "coded") } else { None };
            let e = if let FieldA::Law(_, t, _, lev) = f {
            let e = if matches!(res, Res::Proof(_)) { induction(tr, &b, &fs, top, motives, minors, j, idx, major) } else { large(tr, &b, &fs, top, motives[0], minors, idx, major, r) };
            let e = if trees { cs.fiber(o, j, "same_refit", l, x, y, e) } else { let l = o.lam(cs.i.0, l); cs.refit(o, j, l, x, y, e) };
            let e = o.apps(f, &[e, h]);
            let e = o.call("leaf_inj", "", &[qs[0]]);
            let e = o.elim(xv, &ms, &cases);
            let e = o.var(w);
            let e = tr.cx.apps(fs[r.fam][1], &[&r.idx[..], &[h], &bound[..]].concat());
            let e = tr.cx.apps(minors[0], &fs);
            let e = tr.from_el(e, s, r);
            let el = tr.l.o.call("El", "", &[code]);
            let f = if short { o.global(by, "") } else { implicit(o, by, &both, &[("P", p), ("Q", q)]) };
            let FieldA::Rec { fam, idx, .. } = f else { continue };
            let from = o.mk(AN::Pi(Mode::Explicit, s, cs.heads[0], from));
            let fs = folds(tr, &b);
            let fs: Vec<E> = (0..b.cons[0].fields.len()).map(|i| tr.cx.mk(Proj(d.ind, i as u32, major))).collect();
            let g = goal(o, &at);
            let g = match o.n(e) { AN::App(g, x) if short && last && x == dx => g, _ => o.lam(d, e) };
            let g = tr.global(&u, "main");
            let h = tr.cx.apps(x, &r.ys);
            let h = tr.l.o.apps(f, &[vs[0], h]);
            let h = tr.proof_arg(fields[1], tr.cx.local_type(fields[1]), EL);
            let here = if i + 1 == f.len() { q } else { o.call("first_of", "", &[q]) };
            let idx: Vec<E> = idx.iter().map(|&i| tr.cx.subst(i, &con.fields, fields)).collect();
            let k = if let Const(c, _) = cx.n(f) { all.iter().position(|&t| t == c) } else { None };
            let l = nest(o, idx);
            let l = self.line(o, l, mi);
            let lev = { let f = tr.cx.mk(Const(d.all[j], ls)); tr.record_sort(f).map_or("0".to_string(), |l| level::alevel(&tr.cx, l)) };
            let line: Vec<ItemId> = crate::base::made(item).unwrap().line[2..].iter().map(|x| named(x)).collect();
            let member = |tr: &mut Tr, j: usize, is: &[E], h: E| {
            let moves = !moved.contains(&v) && o.variables(&[ty]).iter().any(|u| moved.contains(u));
            let ms: Vec<A> = motives.iter().enumerate().map(|(j, &m)| {
            let ms: Vec<A> = motives.iter().map(|&m| {
            let mut args: Vec<A> = idx.iter().map(|&a| subst(o, a, m1)).collect();
            let mut args: Vec<A> = idx.iter().map(|&a| subst(o, a, m1)).collect();
            let mut e = o.apps(hyps[&v], &args);
            let mut g = goal(o, &m);
            let o = &mut tr.l.o;
            let o = &mut tr.l.o;
            let o = &mut tr.l.o;
            let own = con.fields[i];
            let p = tr.cx.local_type(x);
            let part = if s.res == Res::Pred { "code" } else { "main" };
            let proof = matches!(res, Res::Proof(_));
            let q = cx.app(q, l);
            let r = o.apps(hyp, &args);
            let Res::Proof(s) = res else { unreachable!() };
            let Some(r) = r else { args.push(k.fields[i]); continue };
            let t = from(o, wx);
            let t = if trees { o.call("same_apart", "", &[any, any, any, any, any, px, tt]) } else { o.call("ind_apart", "", &[px, tt]) };
            let t = o.lam(p, t);
            let to = o.mk(AN::Pi(Mode::Explicit, blank, law, to));
            let top = b.top + 2 * fs.len() as u32;
            let ts: Vec<Ty> = fs[0].iter().zip(&b.cons[0].fields).map(|(f, &x)| if let FieldA::Data(t) = f { t.clone() } else { coded_ty(tr, x) }).collect();
            let tt = o.global("tt", "");
            let ty = at_params(tr, k, ls, ps);
            let ty = replace(&mut tr.cx, ty, all, ps.len(), &xs, &mut Map::default());
            let ux = o.var(u);
            let v = f.v();
            let v = tr.v(x, false);
            let vs = ["x", "y", "p"].map(|h| o.new_var(h, 0));
            let vs: Vec<A> = fields.iter().zip(vs).map(|(&x, v)| if tr.cx.tag(x) > 1 { tr.proof_arg(x, tr.cx.local_type(x), EL) } else { v }).collect();
            let w = o.new_var("e", 0);
            let w = o.new_var("p", 0);
            let w = tr.cx.local_type(major);
            let was = std::mem::replace(&mut tr.l.in_proof, true);
            let wx = o.var(w);
            let wx = o.var(w);
            let x = cx.apps(k.fields[i], &r.ys);
            let x = tr.var(major, false);
            let xv = o.var(x);
            let ys: Vec<E> = ys[from..].iter().map(|&y| replace(cx, y, all, np, xs, seen)).collect();
            let z = o.new_var("z", 0);
            let zv = o.var(z);
            lets.push((w, e));
            m.insert(v, tr.telescope(g, t, &s, &s.takes, &b.ps, false).0);
            m.insert(vs[i], o.app(f, xv));
            match f {
            match tr.cx.n(r) {
            mi.insert(v, o.app(e, self.i.1));
            n => n,
            o.call(if trees { "Id" } else { "Path" }, &self.tau, &[t, x, y])
            o.lams(&vs, e)
            o.mk(AN::Let(w, any, q, t))
            Pi(..) | Sort(_) => false,
            q = o.call("rest_of", "", &[q]);
            qs.push(o.call("first_of", "", &[p]));
            r = o.call("J", &ls, &[k.all.ty, from, motive, base, to, e]);
            r.extend(crate::rec::form_slots(tr, it, &bs, b.class != Class::PropRecord, &lev));
            r.push(Slot { abbrev: true, ..slot(item, name(item, "coded"), "def", bs, result, Body::Term(body)) });
            r.push(Slot { abbrev: true, ..slot(item, name(item, "coded"), "def", bs, result, Body::Term(body)) });
            r.push(Slot { abbrev: true, ..slot(item, name(item, "coded"), "def", bs, result, Body::Term(short)) });
            r.push(Slot { abbrev: true, ..slot(items[j], name(items[j], part_of_field(i)), "def", bs, result, Body::Term(body)) });
            return o.case(g, &"x".repeat(all.len()), &all, same);
            return o.case(g, &"x".repeat(vs.len()), &vs, t);
            return r;
            return r;
            return r;
            return self.refit(o, *fam, l, x, y, r);
            return Some(tr.telescope(g, t, &s, &s.takes, &xs, false).0)
            return tr.l.o.apps(f, &vs);
            return viewed(tr, t, vs[0], h);
            steps.push((o.apps(self.heads[fam], &is), m0[&v], o.lams(&[u, e], g), to, e0));
            tr.cx.bind(Lam, &r.ys, e)
            tr.l.in_proof = was;
            tr.l.o.elim(x, &ms, &cases)
            Ty { v, ty, code, lev: lev.clone(), sort }
            while let Pi(a, b) = tr.cx.n(r) {
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            } else if tr.cx.tag(own) > 1 { tr.check(x, tr.cx.local_type(x), tr.cx.tag(own) - 2) } else { tr.val(x) });
            } else {
            } else {
            })
            }).collect();
            }).collect();
            }).collect();
            }).collect();
            };
            };
            };
        && find(&format!("{}.rec", show(c))).is_some_and(|r| decl(r).levels.len() == decl(c).levels.len())
        &FieldA::Law(v, ty, sort, ref lev) => {
        (bs, f)
        (t, h, cx.bind(Pi, &[h], m))
        (w, o.apps(self.heads[j], &ps))
        // what moves with the kept fields: proofs, and recursive fields with what is known of them
        App(..) | Const(..) => {
        b.cons.iter().map(|k| k.fields.iter().zip(&k.recs).map(|(&x, r)| r.is_none().then(|| tr.cx.tag(x))).collect()).collect()
        cases.push(o.case(g, "x", &[p], t));
        Class::Data => {
        Class::Pred => {
        Class::Pred if as_data(d.ind) => {
        Class::Record | Class::PropRecord => {
        code = tr.l.o.call("Σ_coded'", &ls, &[t.ty, f, t.code, g]);
        codes.push(o.case(g, &"x".repeat(vs.len()), &vs, t));
        crate::rec::code_names(tr, &codes, &mut named, 4);
        cx.bind(Lam, &ys, e)
        cx.n(e).map(|x, _| { todo.push(x); x });
        cx.subst(t, &f.idx, is)
        fams.push(Fam { c, x, idx, sort });
        FieldA::Data(t) => t.clone(),
        FieldA::Rec { .. } => unreachable!(),
        for &(a, from, motive, to, e) in steps.iter().rev() { r = o.call("J", &format!("{}, {}", self.tau, self.tau), &[a, from, motive, r, to, e]) }
        for &f in &ind(t).all { let (u, s) = tr.use_sig(f, ls); line.push(tr.name(u.item, if s.res == Res::Pred { "code" } else { "main" })) }
        for &k in &ind(c).ctors {
        for (i, &(p, h, d)) in steps.iter().enumerate().rev() {
        for (i, &(v, fam, idx)) in recs.iter().enumerate() {
        for (i, &x) in fields.iter().enumerate() {
        for (i, &y) in k.fields.iter().enumerate() {
        for (i, r) in k.recs.iter().enumerate() {
        for (i, x) in f.iter().enumerate() {
        for (x, part) in [(f[0], "fold"), (f[1], "unfold")] {
        for f in &b.fams { let u = bundle(tr, &f.idx); if u.n > 0 { terms.push(u.code) } }
        for f in fs {
        for f in fs {
        for f in fs {
        for i in 0..n {
        for j in 0..items.len() {
        for k in &b.cons {
        for k in &b.cons { terms.push(family_con(tr, &b, k, &heads)) }
        for k in (0..n - 1).rev() { let (ls, a, fam) = steps[k]; t = cx.call("PSigma.mk", &ls, &[a, fam, f.idx[k], t]) }
        for k in (0..ws.len()).rev() { let u = subst(o, idx[j][k].1, &map); t = o.mk(AN::Pi(Mode::Explicit, ws[k], u, t)) }
        for v in &k.vs { at.insert(*v, m0[v]); }
        for z in ys[k + 1..].iter().rev() { rest = o.mk(AN::Pi(Mode::Explicit, z.v, z.ty, rest)) }
        go(o, b, &m, &mut Map::default())
        got.push(cx.apps(fs[0][1], &[idx, &[major, c, step], &got[..]].concat()));
        if !alone(b.cons[k].fam) { let n = o.nat(crate::big::Big::of(number(k) as u32)); t = o.call("ind_tag", &cs.tau, &[n, t]) }
        if !alone(j) {
        if !m.contains_key(&v) { return go(o, b, m, seen) }
        if !matches!(tr.cx.n(r), Sort(_)) { return tr.var(x, false) }
        if !pi { return o.lams(&[&ws[..], &[x]].concat(), t) }
        if b.class == Class::Data { let f = raw_con(tr, &b, con); return tr.l.o.apps(f, &vs) }
        if b.class == Class::Pred && data.is_none() {
        if crate::base::view(item) {
        if cx.level(e) < low || !seen.insert(e) { continue }
        if explicit { p.mode = Mode::Explicit }
        if f.len() > 6 || f.iter().any(|x| matches!(x, FieldA::Law(..)) || named.contains(&x.v())) { return None }
        if has_trees(tr, c) {
        if k == ys.len() {
        if k.all.n > 0 {
        if k.all.n > 0 { let t = self.tuple(o, k, m); xs.push(o.call("ind_field", &format!("{}, {}", k.all.lev, self.tau), &[k.all.ty, k.all.code, t])) }
        if labels.first().is_some_and(|l| l == "0") {
        if let (true, Some(f)) = (crate::base::view(t), made(tr, r, "store", false, "")) {
        if let FieldA::Rec { v, .. } = f { let h = o.new_var("ih", 0); vs.push(h); shape.push_str("rh"); hyps.insert(*v, o.var(h)); } else { shape.push('x') }
        if let Some(&r) = seen.get(&a) { return r }
        if let Some(body) = made(tr, whole, "coded", true, "") {
        if let Some(f) = made(tr, r, "mk", true, "") {
        if let Some(l) = &data {
        if let Some(own) = ["store", "law"].into_iter().find(|&p| p == part) { let (g, t) = (tr.global(&u, own), tr.cx.const_type(c, ls)); return Some(tr.telescope(g, t, &s, &vec![false; xs.len()], &xs, true).0) }
        if let Some(p) = crate::inst::projection(c, 1).filter(|&p| part == "law" && crate::base::view_labels(u.item).is_some() && decl(p).module != here) {
        if let Some(w) = &written {
        if let Some(w) = &written {
        if light(c) { s.form = false }
        if many { let n = o.nat(crate::big::Big::of(k as u32)); t = o.call("ind_tag", tau, &[n, t]) }
        if many { q = o.call("untag", "", &[q]) }
        if matches!(part, "eta" | "mk") { return None }
        if s == rec { return e }
        if steps.is_empty() { let f = if short { o.global("prf", "") } else { implicit(o, "prf", &l, &[("P", q)]) }; e = o.app(f, e) }
        if tr.cx.is_prop(t) { return true }
        if trees { from = o.call("Prf", &self.above, &[from]) }
        if written.is_some() { hyps = calls(o, vcodes[0], k) }
        if written.is_some() { hyps = calls(o, vinj, k) }
        if xs.contains(&e) { return true }
        injs.push(o.case(g, "x", &[p], t));
        injs.push(o.case(g, &"x".repeat(all.len()), &all, t));
        l = tr.cx.lmk(LN::Max(l, k));
        l = tr.cx.lmk(LN::Max(t.sort, l));
        let ((q, _), f, both) = (family(tr, con.fam, &con.idx), raw_con(tr, &b, con), format!("{l}, {l}"));
        let ((s, sx), (t, tx), (p, px)) = (new_var(tr, "s"), new_var(tr, "t"), new_var(tr, "p"));
        let ((ws, _, m1), p) = (copies(o, &own), o.new_var("p", 0));
        let (a, b) = (o.app(a, x), o.app(b, y));
        let (again, _) = cx.open_pis(t, top, i);
        let (b, (w, f)) = (&self.bundles[j], self.family(o, j));
        let (body, result, bs) = (by_paths(&mut tr.l.o, &cs.tau, cs.heads[0], both), tr.l.o.call("Coded", &cs.tau, &[cs.heads[0]]), at(tr, 0, "coded", "", true).0);
        let (c, d, cc) = (self.line(o, t.ty, mi), self.line(o, rest, mi), self.line(o, t.code, mi));
        let (c, ls) = tr.own(item);
        let (c, m) = (cx.bind(Lam, &f.idx, no), cx.mk(Lam(no, r)));
        let (c, step) = (cx.subst(t, &data, &own), cx.bind(Lam, &k.fields, step));
        let (e, blank) = (o.call("ind_branches_path", &ls, &[c, cc, q, l]), o.global("_", ""));
        let (e, vs) = (tr.ty(e), vars(tr, &zs));
        let (f, g) = (tr.l.o.lam(t.v, ty), tr.l.o.lam(t.v, code));
        let (f, h) = (o.global("by_law", &cs.tau), o.lams(&[blank, blank], refl));
        let (g, all) = (o.global(&format!("{head} {0} {0} $", shape(k)), ""), [&vs[..], &ws[..], &[p]].concat());
        let (j, con, vs) = (k.fam, raw_con(tr, &b, k), vars(tr, &k.fields));
        let (l, heads) = (family_level(tr, &b), (0..b.fams.len()).map(|j| family_head(tr, &b, j, false)).collect::<Vec<A>>());
        let (l, q2, d0, d1) = (o.var(lv), o.var(qv), o.mk(AN::Dim(0)), o.mk(AN::Dim(1)));
        let (l0, l1, li) = (o.app(l, d0), o.app(l, d1), o.app(l, self.i.1));
        let (lv, qv, ls) = (o.new_var("l", 0), o.new_var("q", 0), format!("{}, {}", t.lev, self.tau));
        let (made, e) = (cx.apps(f, &[&b.ps[..], &args[..]].concat()), cx.apps(m, &[&args[..], &hyps[..]].concat()));
        let (mut args, mut hyps) = (vec![], vec![]);
        let (mut args, mut steps) = (vec![], vec![]);
        let (mut at, mut steps) = (m.clone(), vec![]);
        let (mut m, mut known) = (m1.clone(), vec![]);
        let (mut mi, mut lets): (Map<V, A>, Vec<(V, A)>) = Default::default();
        let (mut mi, mut m1) = (mi.clone(), m1.clone());
        let (mut moved, mut zs): (Set<V>, Vec<(A, V, A)>) = (k.vs.iter().copied().collect(), vec![]);
        let (mut qs, mut lets) = (vec![], vec![]);
        let (mut r, mut idx) = (at_params(tr, c, ls, ps), vec![]);
        let (n, blank) = (recs.len() + (k.all.n > 0) as usize, o.global("_", ""));
        let (p, tt, g) = (o.new_var("p", 0), o.global("tt", ""), o.global(&format!("{head} _ _ $"), ""));
        let (p, tt, g) = (o.new_var("p", 0), o.global("tt", ""), o.global(&format!("{head}{blanks} _{blanks} _ $"), ""));
        let (r, blank) = (o.lam(self.i.0, r), o.global("_", ""));
        let (result, body) = (over(o, j, true, &mut |_, _, _| universe), if written.is_some() { clauses(o, &cases) } else { over(o, j, false, &mut |o, _, x| o.elim(x, &motives, &cases)) });
        let (result, body) = (over(o, j, true, &mut |o, is, x| claim(o, j, is, x)), if written.is_some() { clauses(o, &cases) } else { over(o, j, false, &mut |o, _, x| o.elim(x, &motives, &cases)) });
        let (s, xs) = (&sigs[j], &opened[j].0);
        let (short, o) = (tr.l.dec.on, &mut tr.l.o);
        let (space, point) = if ends[k].is_empty() { (cs.heads[j], x) } else { let i = nest(o, &ends[k]); (cs.total(o, j), o.tuple(&[i, x])) };
        let (t, code) = (o.apps(cs.heads[j], &is), o.apps(vc, &is));
        let (t, h, all) = both(cx, k.fam, &k.idx, top + ys.len() as u32);
        let (t, ls) = (&ts[k], format!("{}, {}", ts[k].lev, level::alevel(&tr.cx, l)));
        let (t, s, ..) = fold_type(tr, b, j, fold);
        let (u, a, b) = (o.global("V⁰", &self.tau), o.apps(vcode, is), o.apps(vcode, js));
        let (vc, vi) = (at(tr, j, "vcode", &levels, true).1, at(tr, j, "vinj", &levels, true).1);
        let (vs, shape, mut hyps) = pattern(o, &fs[k]);
        let (vs, shape, mut hyps) = pattern(o, &fs[k]);
        let (ws, is, map) = copies(o, &idx[j].iter().map(|y| y.0).collect::<Vec<_>>());
        let (x, xv) = new_var(tr, "x");
        let (xs, _) = tr.open_sig(t, &s);
        let (xs, result, body, _) = member(tr, item, s);
        let (ys, _) = cx.open_pis(t, top, k.fields.len());
        let (zs, r) = open_tagged(tr, t, usize::MAX, top, &mut |_, _, _| DATA);
        let [m0, m1] = [sx, tx].map(|x| fs[0].iter().zip(&labels).map(|(f, l)| (f.v(), tr.l.o.proj(x, l))).collect::<Map<V, A>>());
        let a = cx.local_type(f.idx[k]);
        let any = o.global("_", "");
        let b = open_block(tr, c, ls, &xs[..ind(c).params], xs.len() as u32 + 1);
        let body = if trees { record(tr, &two, &[code, inj]) } else { by_paths(o, &cs.tau, t, [code, inj]) };
        let both = [tr.l.o.lam(s, code), tr.l.o.lams(&[s, t, p], inj)];
        let bs = at(tr, 0, "main", "", false).0;
        let bs = tr.binders(&b.ps, s, if coded { &s.coded_takes } else { &s.takes }, coded);
        let bs = tr.binders(&opened[j].0, &sigs[j], &sigs[j].takes, false);
        let bs = tr.binders(xs, s, &s.coded_takes, true);
        let c = cx.bind(Lam, &f.idx, c);
        let c = level::item_const(item).0;
        let code = cs.chain(&mut tr.l.o, &fs[0], &m0, &none);
        let codes: Vec<A> = fs.iter().filter_map(|f| if let FieldA::Data(t) = f { Some(t.code) } else { None }).collect();
        let ctors = b.cons.iter().filter(|k| k.fam == j).map(|k| { let (t, i) = (con_type(tr, &b, k), item_at(tr, k.c, ls)); let t = subst(&mut tr.l.o, t, &bare); (name(i, "con"), crate::rec::braced(tr, i, t)) }).collect();
        let data = as_data(c).then(|| family_level(tr, &b));
        let e = cx.apps(fs[0][1], &[idx, &[major, c]].concat());
        let e = cx.bind(Lam, &[h], e);
        let e = cx.call("And.intro", &[], &[t, all, made, e]);
        let e = cx.subst(e, &k.fields, &ys);
        let e = record(tr, &crate::base::labels(i), &vs);
        let e = tr.cx.apps(x, &zs);
        let e = tr.from_el(e, s, r);
        let e = tr.l.o.mk(AN::Ann(u, e));
        let end = |o: &mut Out, mi: &Map<V, A>| subst(o, point, mi);
        let f = cx.mk(Const(k.c, b.ls));
        let f = o.apps(f, &xs);
        let f = o.global("by_fields", &format!("{}, {}", all.lev, cs.tau));
        let f = o.lam(w, f);
        let f = o.named(f, Mode::Implicit, "P", cs.heads[0]);
        let f = o.named(f, Mode::Implicit, "R", cs.heads[0]);
        let f = tr.at_vars(f, &bs);
        let f = tr.l.o.global(&name(items[j], part), levels);
        let fam = cx.bind(Lam, &f.idx[k..k + 1], ty);
        let family = |tr: &mut Tr, j: usize, idx: &[E]| {
        let FieldA::Rec { fam, ys, idx, .. } = f else { unreachable!() };
        let fields = b.cons[0].fields.iter().zip(&labels).map(|(&x, l)| (l.clone(), tr.v(x, false), tr.local_ty(x, false))).collect();
        let from = |o: &mut Out, q: A| if trees { cs.same(o, &fs[k], &ks[k], (space, point, point), &m0, &m1, &hyps, q) } else { cs.paths(o, &fs[k], &none, &m1, &hyps, q, end) };
        let g = o.global(&format!("{head} {}", shape(k)), "");
        let g = tag(tr, ys.len(), a);
        let goal = |o: &mut Out, m: &Map<V, A>| { let y = subst(o, made, m); o.call("Id", &self.tau, &[t, x, y]) };
        let h = cx.local(top, t, DATA);
        let h = o.raw(&if xs.len() == 1 { "c hlevel $g".into() } else { format!("c hlevel ({})", vec!["$g"; xs.len()].join(", ")) }, &xs);
        let heads: Vec<A> = b.fams.iter().map(|f| tr.var(f.x, false)).collect();
        let here = decl(level::item_mask(tr.l.item).0).module;
        let i = item_at(tr, t, ls);
        let inj = if fs[0].iter().all(|f| matches!(f, FieldA::Law(..))) { tr.l.o.lam(cs.i.0, sx) } else {
        let inj = if is.is_empty() { vi } else {
        let is: Vec<A> = xs[d.params..].iter().map(|&x| tr.var(x, false)).collect();
        let j = b.cons[k].fam;
        let k = if tr.cx.tag(x) > 1 { law_level(tr, x).0 } else { let t = tr.cx.local_type(x); data_sort(tr, t) };
        let labels = crate::base::labels(item);
        let ls = [cx.sort_of(a), cx.sort_of(ty)];
        let m = cx.apps(motives[j], &[is, &[h]].concat());
        let m0: Map<V, A> = own.iter().copied().zip(xs.iter().copied()).collect();
        let motive = over(o, j, false, &mut |o, js, y| cs.goal(o, j, vcodes[j], trees, (&ends[k], x), (js, y)));
        let mut e = o.apps(f, &args);
        let mut es = vec![cons[k]];
        let mut from = o.call("Path", &self.above, &[u, a, b]);
        let mut inner = vec![o.case(cons[k], &"x".repeat(ws.len()), &ws, same)];
        let mut left = fs.iter().filter(|f| !matches!(f, FieldA::Law(..))).count();
        let mut m = m.clone();
        let mut m: Map<V, A> = (0..items.len()).map(|j| (tr.v(b.fams[j].x, false), cs.heads[j])).collect();
        let mut named = vec!["codes".to_string()];
        let mut q = o.var(p);
        let mut r = o.raw("c Id.refl", &[]);
        let mut rest = o.apps(self.heads[*fam], idx);
        let mut t = body(o, &is, xv);
        let mut t = f.idx[n - 1];
        let mut t = if trees { cs.tree_chain(o, &fs[k], &ks[k], &own, &hyps) } else { cs.chain(o, &fs[k], &none, &hyps) };
        let mut t = match xs.split_last() { None => o.global("ind_nil", tau), Some((&l, r)) => r.iter().rev().fold(l, |t, &x| o.call("ind_pair", tau, &[x, t])) };
        let mut terms: Vec<A> = xs.iter().map(|&x| tr.local_ty(x, false)).collect();
        let mut xs = vec![];
        let mut xs = vec![];
        let n = match o.n(a) {
        let named = tr.l.o.variables(&f.iter().flat_map(|x| if let FieldA::Data(t) = x { vec![t.ty, t.code] } else { vec![] }).collect::<Vec<A>>());
        let next = (o.app(x, l0), o.app(y, l1), o.app(hyp, l0), q2);
        let no = cx.call("False", &[], &[]);
        let o = &mut tr.l.o;
        let o = &mut tr.l.o;
        let o = &mut tr.l.o;
        let own: Map<V, A> = fs[k].iter().map(|f| (f.v(), o.var(f.v()))).collect();
        let own: Vec<V> = fs[k].iter().map(|f| f.v()).collect();
        let p = &mut s.params[i];
        let p = o.new_var("p", 0);
        let params = bs.len() - b.fams[j].idx.len();
        let ps = parts(o, x, self.bundles[j].n);
        let px = o.var(p);
        let px = o.var(p);
        let px = o.var(p);
        let q = if alone(j) { px } else if written.is_some() { o.call("untag", "", &[px]) } else if trees { o.call("same_untag", &cs.tau, &[any, any, any, px]) } else { o.call("ind_untag", &cs.tau, &[px]) };
        let r = end(o, &mi);
        let r = o.app(f, h);
        let r = o.lam(lv, r);
        let r = o.mk(AN::Let(qv, blank, e, r));
        let r = o.mk(n);
        let r = self.below(o, f, k + 1, next, &mi, &m1);
        let rec = tr.sh(Shape::Rec);
        let recs: Vec<(V, usize, &[A])> = fs.iter().filter_map(|f| if let FieldA::Rec { v, fam, idx, .. } = f { Some((*v, *fam, &idx[..])) } else { None }).collect();
        let Res::Proof(s) = res else { return e };
        let Res::Proof(s) = res else { unreachable!() };
        let rest = o.lam(t.v, rest);
        let result = o.call("Coded", &cs.tau, &[t]);
        let s = &sigs[j];
        let s = slot(items[j], crate::base::item_name(items[j], "vinj"), if trees { "def" } else { "opaque" }, binders[j].clone(), result, Body::Term(body));
        let same = if fs[k].iter().filter(|f| !matches!(f, FieldA::Law(..))).count() < 2 || alone(j) { from(o, q) } else {
        let same = o.lam(p, same);
        let short = short_code(tr, &b, &cs, &fs[0], &labels, &name(item, "coded"));
        let Some((&l, r)) = xs.split_last() else { return o.global("ind_nil", &self.tau) };
        let Some((&l, r)) = xs.split_last() else { return o.global("ind_nil", &self.tau) };
        let sort = loop {
        let step = cx.bind(Lam, &again, h);
        let t = &ys[k];
        let t = cx.apps(t, &[&b.ps[..], is].concat());
        let t = cx.bind(Pi, &laws[..i], t);
        let t = cx.local_type(h);
        let t = cx.mk(Const(b.fams[j].c, b.ls));
        let t = cx.subst(k.ty, &xs, &cs);
        let t = if f.is_empty() { o.raw("c Id.refl", &[]) } else { o.call(&format!("Id-cong{}", ["", "₂", "₃", "₄", "₅", "₆"][f.len() - 1]), "", &es) };
        let t = match f {
        let t = match f { Some(f) => { let is = index_values(tr, b.fams[f.fam].x, &f.idx); tr.l.o.apps(heads[f.fam], &is) } None => tr.local_ty(x, false) };
        let t = o.call("tags_apart", "", &[px, tt]);
        let t = o.call("tags_apart", "", &[px, tt]);
        let t = over(o, j, false, &mut |o, _, y| o.elim(y, &[motive], &inner));
        let t = tr.cx.const_type(c, ls);
        let t = tr.cx.local_type(x);
        let t = tr.cx.local_type(x);
        let to = if is.is_empty() { o.call(if trees { "Id" } else { "Path" }, &self.tau, &[self.heads[j], x, y]) } else {
        let ty = tr.cx.bind(Pi, &idx, r);
        let u = o.apps(cs.heads[j], &is);
        let u = tr.form_ty(rec, r);
        let v = o.blank();
        let v = tr.v(x, false);
        let vs: Vec<A> = fields.iter().map(|&x| tr.var(x, false)).collect();
        let vs: Vec<V> = f.iter().map(|x| x.v()).collect();
        let w = o.new_var("w", 0);
        let w = tr.cx.quiet(|cx| cx.whnf(t));
        let was = std::mem::replace(&mut tr.l.in_proof, true);
        let whole = tr.cx.apps(whole, &b.ps);
        let whole = tr.cx.mk(Const(c, ls));
        let ws: Vec<V> = vs.iter().map(|&v| { let h = format!("{}'", o.text(o.vars[v as usize].hint)); o.new_var(&h, 0) }).collect();
        let x = o.apps(cons[k], &xs);
        let x = o.new_var("x", 0);
        let x = o.var(w);
        let x = tr.cx.local(base + j as u32, ty, if tr.cx.is_zero(sort) { DATA } else { UNBUNDLED });
        let xs = [ty, o.lam(s, to), o.lam(t, from), o.lam(blank, refl)];
        let xs: Vec<A> = f.iter().map(|x| { let (v, g) = (o.var(x.v()), if let FieldA::Data(t) = x { at_field(o, "leaf", t) } else { code }); o.app(g, v) }).collect();
        let xs: Vec<A> = named.iter().map(|n| o.global(n, "")).collect();
        let xs: Vec<A> = o.lists[l as usize].clone().into_iter().map(|x| go(o, x, m, seen)).collect();
        let xs: Vec<A> = own.iter().map(|&v| o.var(v)).collect();
        let xv = o.var(x);
        let y = local_at(tr, t, top, a, g);
        lets.iter().rev().fold(r, |r, &(w, e)| o.mk(AN::Let(w, blank, e, r)))
        lets.iter().rev().fold(r, |r, &(w, e)| o.mk(AN::Let(w, blank, e, r)))
        m.remove(&v);
        m1.insert(t.v, l1);
        match &decl(c).kind {
        match tr.cx.n(tr.cx.head(w)) {
        mi.insert(t.v, li);
        n => { let m = n.map(|x, _| replace(cx, x, all, np, xs, seen)); cx.remk(e, m) }
        named.extend(tr.l.o.variables(&[t.ty, t.code]));
        None => FieldA::Data(coded_ty(tr, x)),
        None => x,
        None if tr.cx.tag(x) > 1 => { let (l, lev) = law_level(tr, x); FieldA::Law(tr.v(x, false), tr.local_ty(x, false), l, lev) }
        o.call("ind_fun_path", &ls, &[c, d, x, y, r])
        o.call(by, &format!("{}, {}", b.lev, self.tau), &[b.ty, b.code, f, line, x, y, e])
        o.case(cons[k], &shape, &vs, t)
        o.case(cons[k], &shape, &vs, t)
        o.list(&xs)
        o.mk(AN::Pi(Mode::Explicit, v, from, to))
        o.named(f, Mode::Inst, "c", all.code)
        p.kind = if let PK::Proof(_) = p.kind { PK::Proof(EL) } else { PK::Data };
        r
        r = tr.l.o.mk(AN::Pi(Mode::Explicit, v, t, r));
        r.iter().rev().fold(l, |t, &x| o.call("ind_pair", &self.tau, &[x, t]))
        r.iter().rev().fold(l, |t, &x| o.call("ind_pair", &self.tau, &[x, t]))
        r.push(if trees { Slot { abbrev: true, ..s } } else { Slot { unfolding: names.clone(), ..s } });
        r.push(Slot { abbrev: trees, ..slot(items[j], name(items[j], "coded"), if trees { "def" } else { "opaque" }, bs, result, Body::Term(body)) });
        r.push(Slot { abbrev: trees, ..slot(items[j], names[j].clone(), "def", binders[j].clone(), result, Body::Term(body)) });
        r.push(Slot { mutual: (items.len() > 1) as u32, ..slot(items[j], name(items[j], "main"), "data", bs, univ, Body::Data { params, ctors }) });
        r.push(slot(item, name(item, "coded"), "opaque", bs, result, Body::Term(body)));
        r.push(slot(item, name(item, "main"), "data", bs, univ, Body::Record(fields)));
        return cx.call("False.rec", &[level], &[m, e]);
        return e;
        return r;
        return r;
        return r;
        return tr.coerce(e, rec, r, s, r);
        s.coded_takes[i] = false;
        s.takes = tr.codes_in(&xs, &terms);
        s.takes[i] = false;
        seen.insert(a, r);
        short = if all.lev == cs.tau { h } else { let AN::Named(f, m, c, _) = o.n(short) else { unreachable!() }; o.mk(AN::Named(f, m, c, h)) };
        Some(r) => FieldA::Rec { v: tr.v(x, false), fam: r.fam, ys: r.ys.iter().map(|&y| coded_ty(tr, y)).collect(), idx: index_terms(tr, b.fams[r.fam].x, &r.idx) },
        Some(r) => {
        steps.push((ls, a, fam));
        t
        t = o.mk(AN::Pi(Mode::Explicit, x, u, t));
        t = tr.cx.inst(b, &[y]);
        terms.extend([result, body]);
        top = tr.cx.level(y) + 1;
        tr.cx.local(b.top + 2 * j as u32 + fold as u32, t, proof_tag(s))
        tr.l.in_proof = was;
        tr.l.o.lams(&vs, e)
        tr.l.rterms.insert(name.into(), r);
        ts.push(t);
        ty = cx.call("PSigma", &ls, &[a, fam]);
        ty = tr.l.o.mk(AN::Sigma(t.v, t.ty, ty));
        vs.push(f.v());
        xs.extend(fs.iter().filter_map(|f| hyps.get(&f.v())));
        ys.push(y);
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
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
        };
        };
    !i.reflexive && i.nested == 0 && env().former(decl(c).ty) != Some(true) && crate::base::all(c).is_empty() && crate::base::twin(c).is_none()
    &PARTS[i]
    (0..b.fams.len()).map(|j| [true, false].map(|fold| {
    (tr.cx.bind(Pi, &f.idx, r), s, e, se)
    (tr.form_sort(s, p).unwrap_or_else(|| tr.cx.lsucc(z)), tr.form_lev(s, p))
    (vs, shape, hyps)
    (ws, xs, m)
    (xs, result, body, line)
    (ys, t)
    // (is) (x : T is) → body, over new variables
    // by clauses: the head, each constructor's pattern behind blanks for the indices, and calls for the hypotheses
    // each datum among the fields is an index; the proofs come out one by one
    // the declarations
    // the head of a part at the parameters
    // the indices as one type, by PSigma
    // the projections of a recursive structure
    /// From p, an equation of two chains, the path that 'end' makes of the fields' lines.
    /// Id t x (made at m1), where x is 'made' at m0 and p equates their chains.
    /// The code of the fields, which m gives; hyps has the codes below the recursive ones.
    /// The path between two recursive fields, below their binders from k on.
    /// What the code tells apart: x at is and y at js, of the family j.
    as_data(c) && ind(c).all.len() == 1 && env().former(decl(c).ty) == Some(false)
    Block { ls, ps: ps.to_vec(), fams, cons, class, top }
    Bundle { ty, code, lev: level::alevel(&tr.cx, l), n: ts.len() }
    close_folds(tr, &b, &fs, a)
    crate::base::made(c)?;
    crate::base::made(u.item)?;
    cx.app(e, major)
    cx.call("Eq.rec", &[level, l], &[ty, from, m, at, to, e, major])
    data_codes(tr, &b, &cs, &fs, &items, &levels, &at, trees, &mut r);
    else { for k in &b.cons { for &x in &k.fields { terms.push(tr.local_ty(x, false)) } if b.class == Class::Data { terms.push(con_type(tr, &b, k)) } } }
    exact
    false
    fn below(&self, o: &mut Out, f: &FieldA, k: usize, (x, y, hyp, q): (A, A, A, A), mi: &Map<V, A>, m1: &Map<V, A>) -> A {
    fn chain(&self, o: &mut Out, fs: &[FieldA], m: &Map<V, A>, hyps: &Map<V, A>) -> A {
    fn family(&self, o: &mut Out, j: usize) -> (V, A) {
    fn fiber(&self, o: &mut Out, j: usize, by: &str, line: A, x: A, y: A, e: A) -> A {
    fn go(o: &mut Out, a: A, m: &Map<V, A>, seen: &mut Map<A, A>) -> A {
    fn goal(&self, o: &mut Out, j: usize, vcode: A, trees: bool, (is, x): (&[A], A), (js, y): (&[A], A)) -> A {
    fn line(&self, o: &mut Out, a: A, m: &Map<V, A>) -> A { let a = subst(o, a, m); o.lam(self.i.0, a) }
    fn list(o: &mut Out, l: List, m: &Map<V, A>, seen: &mut Map<A, A>) -> List {
    fn paths(&self, o: &mut Out, fs: &[FieldA], m0: &Map<V, A>, m1: &Map<V, A>, hyps: &Map<V, A>, mut p: A, end: impl FnOnce(&mut Out, &Map<V, A>) -> A) -> A {
    fn refit(&self, o: &mut Out, j: usize, line: A, x: A, y: A, e: A) -> A { self.fiber(o, j, "ind_refit", line, x, y, e) }
    fn same(&self, o: &mut Out, fs: &[FieldA], k: &Kept, (t, x, made): (A, A, A), m0: &Map<V, A>, m1: &Map<V, A>, hyps: &Map<V, A>, mut p: A) -> A {
    fn total(&self, o: &mut Out, j: usize) -> A { let (w, f) = self.family(o, j); o.mk(AN::Sigma(w, self.bundles[j].ty, f)) }
    fn tree_chain(&self, o: &mut Out, fs: &[FieldA], k: &Kept, m: &Map<V, A>, hyps: &Map<V, A>) -> A {
    fn tuple(&self, o: &mut Out, k: &Kept, m: &Map<V, A>) -> A { let xs: Vec<A> = k.vs.iter().map(|&v| m[&v]).collect(); nest(o, &xs) }
    fn under(o: &mut Out, v: V, b: A, m: &Map<V, A>, seen: &mut Map<A, A>) -> A {
    for &x in xs.iter().rev() { let (t, v) = (tr.local_ty(x, false), tr.v(x, false)); r = tr.l.o.mk(AN::Pi(Mode::Explicit, v, t, r)) }
    for &y in f.idx.iter().rev() { let d = (tr.cx.tag(y) > 1).then_some(EL); s = tr.sh(Shape::Pi(d, s)) }
    for (&x, f) in k.fields.iter().zip(&k.recs).rev() {
    for (i, &h) in laws.iter().enumerate() {
    for (i, k) in b.cons.iter().enumerate() { bound.push(tr.cx.local(top + i as u32, k.ty, DATA)) }
    for (j, &c) in all.iter().enumerate() {
    for (j, &c) in all.iter().enumerate() {
    for (j, f) in fs.iter().enumerate() {
    for (k, f) in fs.iter().enumerate() {
    for _ in &b.fams { se = tr.sh(Shape::Pi(None, se)) }
    for _ in ps { let Pi(_, b) = tr.cx.n(t) else { fail!("ind", "hidden parameters") }; t = b }
    for f in &b.fams { for &y in &f.idx { terms.push(tr.local_ty(y, false)) } }
    for f in fs {
    for f in fs {
    for f in fs.iter().rev() {
    for i in from..to.min(s.params.len()) {
    for j in 0..items.len() {
    for j in 0..items.len() {
    for j in 0..m {
    for j in 0..m {
    for k in (0..n - 1).rev() {
    for k in (0..ts.len() - 1).rev() {
    for k in 0..n { if k + 1 == n { is.push(x) } else { let s = named("PSigma"); is.push(cx.mk(Proj(s, 0, x))); x = cx.mk(Proj(s, 1, x)) } }
    for k in 0..n { if k + 1 == n { r.push(w) } else { r.push(o.proj(w, "0")); w = o.proj(w, "1") } }
    for k in b.cons.iter().filter(|k| ind(b.fams[k.fam].c).fields.is_some()) {
    for k in b.cons.iter().rev() { let d = flat_shape(tr, k.ty); se = tr.sh(Shape::Pi(Some(d), se)) }
    for k in b.cons.iter().rev() { r = tr.cx.mk(Pi(k.ty, r)) }
    for x in b.fams.iter().flat_map(|f| f.idx.iter().copied()).chain(fields).collect::<Vec<E>>() {
    if !d.structure_like() { return true }
    if !has_trees(tr, b.fams[0].c) {
    if !others.is_empty() && own.iter().any(|&y| mentions(cx, cx.local_type(y), &others)) { fail!("large", "{}: a field whose type moves with an index", show(f.c)) }
    if !tr.cx.side { return tr.aside(|t| has_trees(t, c)).unwrap_or_else(|f| std::panic::resume_unwind(Box::new(f))) }
    if as_data(t) && extra == 0 {
    if as_data(t) {
    if b.class != Class::Pred {
    if b.class == Class::Data && b.fams.iter().any(|f| env().binders(decl(f.c).ty).len() < np + f.idx.len()) { fail!("ind", "hidden indices") }
    if b.class == Class::Pred && as_data(c) {
    if b.class == Class::Record {
    if b.cons.is_empty() {
    if crate::base::view(u.item) {
    if crate::rec::constructor(item, &s) { member(tr, item, &s); return vec![] }
    if d.all[0] != c { let i = item_at(tr, d.all[0], ls); tr.name(i, "main"); return vec![] }
    if d.reflexive { return false }
    if fs.iter().all(|f| matches!(f, FieldA::Law(..))) {
    if ind(c).structure_like() { return None }
    if k.idx.iter().any(|&i| !laws.is_empty() && mentions(cx, i, &laws)) { fail!("large", "{}: an index names a proof", show(f.c)) }
    if k.recs.iter().any(|r| r.is_some()) { fail!("large", "{}: a recursive predicate, into data", show(f.c)) }
    if let Err(f) = r { std::panic::panic_any(f) }
    if let Kind::Ind(_) = decl(level::item_const(item).0).kind { return type_slots(tr, item) }
    if let Res::Proof(_) = s.res { let t = tr.cx.take(m); let needs = tr.items_of(t); line = tr.line(&needs) }
    if let Some(&p) = env().ids.get("P") { tr.cx.binder.insert(r, (p, Bi::Explicit)); }
    if let Some(&r) = KNOWN.lock().unwrap().get(&c) { return r }
    if let Some(&r) = seen.get(&e) { return r }
    if m.is_empty() { a } else { go(o, a, m, &mut Map::default()) }
    if many {
    if matches!(b.class, Class::PropRecord | Class::Pred) {
    if matches!(b.class, Class::Record | Class::Data) {
    if n == 0 { s } else { format!("({s})") }
    if others.is_empty() { return minor }
    if proof && tr.open.is_some() { if let Some(x) = tr.with_dec(&name, &unfolding, |t| { t.l.in_proof = false; Some(member(t, item, &s).2) }).filter(|&x| crate::rec::bound(tr, x, &bs)) { tr.l.rterms.insert(name.clone(), x); } }
    if trees && m == 1 && b.fams[0].idx.is_empty() && !fs.is_empty() { if let Some(two) = code_clauses(tr, b, cs, fs, items[0], levels, at) { r.extend(two); return } }
    if written.is_some() && !alone(0) {
    k.fields.iter().zip(&k.recs).map(|(&x, r)| match r {
    Kept { vs: ts.iter().map(|t| t.v).collect(), all: sigma(tr, &ts) }
    KNOWN.lock().unwrap().insert(c, r);
    let ((bs, code), inj) = (at(tr, 0, "vcode", levels, true), at(tr, 0, "vinj", levels, true).1);
    let ((s, sx), (t, tx)) = (new_var(tr, "s"), new_var(tr, "t"));
    let (_, ls) = tr.own(d.ctors[0]);
    let (a, z, made) = (tuple(cx, &start_own), tuple(cx, &f.idx), tuple(cx, &k.idx));
    let (bs, proof) = (tr.binders(&xs, &s, &s.takes, false), matches!(s.res, Res::Proof(_)));
    let (c, ls) = tr.own(item);
    let (c, ls) = tr.own(item);
    let (c, ls) = tr.own(item);
    let (c, refl) = (cx.bind(Lam, &f.idx, c), cx.bind(Lam, &k.fields, refl));
    let (c, refl) = (cx.call("Eq", &[l], &[ty, a, z]), cx.call("Eq.refl", &[l], &[ty, made]));
    let (con, fields) = (&b.cons[k], &xs[params..]);
    let (data, laws): (Vec<E>, Vec<E>) = k.fields.iter().partition(|&&x| cx.tag(x) == DATA);
    let (e, t) = (encoding(tr, b, j, &f.idx), tr.cx.mk(Const(f.c, b.ls)));
    let (f, level) = (&b.fams[0], tr.cx.sort_of(r));
    let (f, xs) = tr.cx.spine(w);
    let (f, xs) = tr.cx.spine(w);
    let (g, cons): (A, Vec<A>) = (o.global(crate::clauses::CLAUSES, ""), names.iter().map(|c| o.global(&format!("\u{3}{c}"), "")).collect());
    let (g, t) = (tr.global(&u, part_of_field(i)), tr.cx.const_type(c, ls));
    let (g, t) = (tr.l.o.global(&crate::base::made_name(c, part), &[first, &u.alevels].into_iter().filter(|l| !l.is_empty()).collect::<Vec<_>>().join(", ")), tr.cx.const_type(c, ls));
    let (g, t) = (tr.l.o.global(&n, if bare { "" } else { &u.alevels }), tr.cx.const_type(c, b.ls));
    let (head, blanks) = ((0..binders[0].len()).fold("\u{1}".to_string(), |s, k| format!("{s} @{k}")), " _".repeat(idx[0].len()));
    let (idx, major) = (&xs[d.params + d.motives + d.minors..d.major()], xs[d.major()]);
    let (l, from, to) = (cx.sort_of(ty), tuple(cx, &start), tuple(cx, idx));
    let (low, mut todo, mut seen) = (cx.level(xs[0]), vec![e], Set::default());
    let (ls, xs) = (tr.l.o.list(&ls), tr.l.o.list(xs));
    let (m, at) = (cx.bind(Lam, &[w, q], m), cx.mk(Lam(t0, minor)));
    let (motives, minors) = (&xs[d.params..][..d.motives], &xs[d.params + d.motives..][..d.minors]);
    let (mut a, mut r) = (tr.ty(e), vec![]);
    let (mut a, mut r) = (tr.val(e), vec![]);
    let (mut codes, mut injs) = (vec![], vec![]);
    let (mut cons, mut proofs) = (vec![], true);
    let (mut fams, mut top) = (vec![], base + m);
    let (mut is, mut x) = (vec![], w);
    let (mut m, free) = (Map::default(), tr.l.o.variables(&[a]));
    let (mut ts, mut named): (Vec<Ty>, Set<V>) = Default::default();
    let (mut ty, mut code, mut l) = (last.ty, last.code, last.sort);
    let (mut vs, mut shape, mut hyps) = (vec![], String::new(), Map::default());
    let (none, two) = (Map::default(), ["code".to_string(), "inj".to_string()]);
    let (o, tau, many) = (&mut tr.l.o, &cs.tau, fs.len() > 1);
    let (own, given): (Vec<E>, Vec<E>) = place.iter().map(|&i| (f.idx[i], idx[i])).unzip();
    let (refl, blank, any) = (tr.l.o.raw("c Id.refl", &[]), tr.l.o.blank(), tr.l.o.global("_", ""));
    let (s, p, z) = (tr.cx.tag(x) - 2, tr.cx.local_type(x), tr.cx.lzero());
    let (t, extra) = match &decl(c).kind { Kind::Ctor { ind, .. } => (*ind, 0), Kind::Rec(d) => (d.ind, decl(c).levels.len() - decl(d.ind).levels.len()), _ => unreachable!() };
    let (t, t0) = (cx.apps(head, &[&b.ps[..], &is[..]].concat()), cx.apps(head, &[&b.ps[..], &start[..]].concat()));
    let (tau, above) = (level::alevel(&tr.cx, b.fams[0].sort), level::value(&tr.cx, b.fams[0].sort));
    let (to, ys) = (nest(&mut tr.l.o, &xs), parts(&mut tr.l.o, tx, ts.len()));
    let (u, s) = tr.use_sig(c, b.ls);
    let (u, s) = tr.use_sig(c, ls);
    let (u, s) = tr.use_sig(c, ls);
    let (x, y, blank, u) = (o.new_var("x", 0), o.new_var("y", 0), o.blank(), o.global("V⁰", tau));
    let (xs, _) = tr.cx.open_pis(t, 1, usize::MAX);
    let (xs, _) = tr.open_sig(t, s);
    let (xs, r) = tr.open_sig(t, s);
    let (xs, result, body, unfolding) = member(tr, item, &s);
    let (xv, yv) = (o.var(x), o.var(y));
    let [exact, short] = [all.ty, shape].map(|ty| {
    let [start, start_own] = [&given, &own].map(|ys| k.idx.iter().map(|&i| cx.subst(i, &data, ys)).collect::<Vec<E>>());
    let a = finish(tr, e, r, res);
    let all = &ind(t).all;
    let all = sigma(tr, &ts);
    let all = tr.codes_in(&b.ps, &terms);
    let alone = |j: usize| b.cons.iter().filter(|c| c.fam == j).count() == 1;
    let and = named("And");
    let args: Vec<E> = con.fields.iter().zip(&con.recs).map(|(&x, r)| match r {
    let args: Vec<E> = k.fields.iter().map(|x| match data.iter().position(|y| y == x) { Some(i) => given[i], None => got[laws.iter().position(|y| y == x).unwrap()] }).collect();
    let at = |tr: &mut Tr, j: usize, part: &str, levels: &str, coded: bool| -> (Vec<Binder>, A) {
    let at_field = |o: &mut Out, f: &str, t: &Ty| { let f = implicit(o, f, &format!("{}, {tau}", t.lev), &[("A", t.ty)]); o.named(f, Mode::Inst, "c", t.code) };
    let b = open_block(tr, c, ls, &opened[0].0[..d.params], base);
    let b = open_block(tr, c, ls, &xs[..np], xs.len() as u32 + 1);
    let b = open_block(tr, d.all[0], ls, &xs[..d.params], xs.len() as u32 + 1);
    let b = open_block(tr, t, ls, &xs[..params], xs.len() as u32 + 1);
    let b = tr.cx.inst(b, &[x]);
    let bare: Map<V, A> = (0..items.len()).map(|j| (tr.v(b.fams[j].x, false), at(tr, j, "main", "", false).1)).collect();
    let base = opened.iter().map(|x| x.0.len()).max().unwrap() as u32 + 1;
    let binders: Vec<Vec<Binder>> = (0..m).map(|j| at(tr, j, "vcode", levels, true).0).collect();
    let bodies = [o.elim(g, &cons, &codes), o.elim(g, &cons, &injs)];
    let body = if let Kind::Ctor { .. } = decl(c).kind { con_body(tr, c, ls, &xs, r, s.res) } else { rec_body(tr, c, ls, &xs, r, res) };
    let both = |cx: &mut Cx, j: usize, is: &[E], top: u32| {
    let c = b.fams[j].c;
    let c = flat_shape(tr, b);
    let calls = |o: &mut Out, f: A, k: usize| -> Map<V, A> { fs[k].iter().filter_map(|x| if let FieldA::Rec { v, idx, .. } = x { let (g, y) = (o.apps(f, idx), o.var(*v)); Some((*v, o.app(g, y))) } else { None }).collect() };
    let cases: Vec<A> = (0..cons.len()).map(|k| {
    let claim = [y, x].iter().fold(claim, |t, &v| o.mk(AN::Pi(Mode::Explicit, v, cs.heads[0], t)));
    let claim = cs.goal(o, 0, code, true, (&[], xv), (&[], yv));
    let claim = |o: &mut Out, j: usize, is: &[A], x: A| over(o, j, true, &mut |o, js, y| cs.goal(o, j, vcodes[j], trees, (is, x), (js, y)));
    let class = match (prop, like) { (false, true) => Class::Record, (false, false) => Class::Data, (true, true) if proofs && !as_data(t) => Class::PropRecord, _ => Class::Pred };
    let clauses = |o: &mut Out, cases: &[A]| { let (g, cons): (A, Vec<A>) = (o.global(crate::clauses::CLAUSES, ""), written.iter().flatten().map(|c| o.global(&format!("\u{3}{c}"), "")).collect()); o.elim(g, &cons, cases) };
    let cons: Vec<A> = b.cons.iter().map(|k| raw_con(tr, b, k)).collect();
    let cons: Vec<A> = b.cons.iter().map(|k| raw_con(tr, b, k)).collect();
    let Const(c, ls) = tr.cx.n(f) else { return None };
    let Const(c, ls) = tr.cx.n(f) else { return None };
    let cs = Codes { tau, above, heads, bundles: b.fams.iter().map(|f| bundle(tr, &f.idx)).collect(), i: new_var(tr, "i") };
    let cs: Vec<E> = (0..b.fams.len()).map(|j| { let (t, _, m) = both(cx, j, &b.fams[j].idx, top); let e = cx.call("And", &[], &[t, m]); cx.bind(Lam, &b.fams[j].idx, e) }).collect();
    let cx = &mut tr.cx;
    let cx = &mut tr.cx;
    let d = ind(c);
    let d = ind(c);
    let d = tr.cx.is_prop(a).then_some(EL);
    let e = cx.apps(fs[0][1], &[idx, &[major, c, refl]].concat());
    let e = cx.apps(fs[j][1], &[idx, &[major], &cs[..], &steps[..]].concat());
    let e = cx.mk(Proj(and, 1, e));
    let e = tr.cx.apps(bound[b.fams.len() + k], &args);
    let e = tr.cx.apps(fs[con.fam][0], &[&idx[..], &[e]].concat());
    let e = tr.cx.apps(x, idx);
    let e = tr.cx.apps(x, idx);
    let e = tr.cx.bind(Lam, &bound, e);
    let e = tr.cx.subst(e, &con.fields, fields);
    let ends: Vec<Vec<A>> = b.cons.iter().map(|k| index_terms(tr, b.fams[k.fam].x, &k.idx)).collect();
    let f = &b.fams[j];
    let fields = b.cons.iter().flat_map(|k| k.fields.iter().zip(&k.recs).filter(|x| x.1.is_none()).map(|x| *x.0));
    let floor = tr.cx.local(level - 1, s, DATA);
    let from = record(tr, labels, &ys);
    let fs = folds(tr, &b);
    let fs: Vec<Vec<FieldA>> = b.cons.iter().map(|k| fields_of(tr, &b, k)).collect();
    let g = tr.telescope(g, t, &s, &s.takes, &xs, false).0;
    let h = cx.local(top + 2, t, DATA);
    let head = (0..bs.len()).fold("\u{1}".to_string(), |s, k| format!("{s} @{k}"));
    let head = cx.mk(Const(f.c, b.ls));
    let heads: Vec<A> = (0..items.len()).map(|j| at(tr, j, "main", &levels, false).1).collect();
    let idx: Vec<E> = con.idx.iter().map(|&i| tr.cx.subst(i, &con.fields, fields)).collect();
    let idx: Vec<Vec<(V, A)>> = b.fams.iter().map(|f| f.idx.iter().map(|&y| (tr.v(y, false), tr.local_ty(y, false))).collect()).collect();
    let is = index_values(tr, b.fams[k.fam].x, &k.idx);
    let items: Vec<ItemId> = d.all.iter().map(|&t| item_at(tr, t, ls)).collect();
    let j = d.all.iter().position(|&t| t == d.ind).unwrap();
    let k = &b.cons[0];
    let k = b.cons.iter().position(|k| k.c == c).unwrap();
    let Kind::Ctor { ind: t, params, .. } = decl(c).kind else { unreachable!() };
    let Kind::Ind(i) = &decl(c).kind else { return false };
    let Kind::Rec(d) = &decl(c).kind else { unreachable!() };
    let ks: Vec<Kept> = if trees { fs.iter().map(|f| kept(tr, f)).collect() } else { vec![] };
    let levels = level::level_params(item).join(", ");
    let like = ind(t).structure_like();
    let ls = tr.cx.levels(&own[own.len() - decl(d.all[0]).levels.len()..]);
    let ls: Vec<Sym> = labels.iter().map(|l| tr.l.o.sym(l)).collect();
    let m = all.len() as u32;
    let m = cx.apps(motive, &[&is[..], &[h]].concat());
    let m = cx.bind(Pi, &[h], m);
    let m = items.len();
    let m = tr.cx.mark();
    let m = vs.iter().copied().zip(xs.iter().copied()).collect();
    let main = tr.codes_in(&b.ps, &terms);
    let minor = cx.apps(minors[0], &args);
    let motives: Vec<A> = (0..m).map(|j| over(o, j, false, &mut |_, _, _| universe)).collect();
    let motives: Vec<A> = (0..m).map(|j| over(o, j, false, &mut |o, is, x| claim(o, j, is, x))).collect();
    let mut bound: Vec<E> = b.fams.iter().map(|f| f.x).collect();
    let mut cases: Vec<A> = (0..cons.len()).map(|k| {
    let mut got: Vec<E> = vec![];
    let mut l = tr.cx.lsucc(z);
    let mut line = vec![];
    let mut r = tr.cx.apps(b.fams[j].x, idx);
    let mut r = tr.l.o.apps(heads[k.fam], &is);
    let mut r = vec![];
    let mut r = vec![];
    let mut s = tr.sh(if fold { Shape::Pi(Some(se), EL) } else { Shape::Pi(Some(EL), se) });
    let mut se = EL;
    let mut short = short;
    let mut steps = vec![];
    let mut t = tr.cx.const_type(c, ls);
    let mut terms: Vec<A> = b.ps.iter().map(|&x| tr.local_ty(x, false)).collect();
    let mut ty = cx.local_type(f.idx[n - 1]);
    let mut ys = vec![];
    let n = f.idx.len();
    let n = tr.name(u.item, "data");
    let name = tr.name(item, "main");
    let name = |i: ItemId, p: &str| crate::base::item_name(i, p);
    let names: Vec<String> = b.cons.iter().map(|k| { let i = item_at(tr, k.c, b.ls); crate::rec::con_name(tr, k.c, i) }).collect::<Option<_>>()?;
    let names: Vec<String> = items.iter().map(|&i| crate::base::item_name(i, "vcode")).collect();
    let none = Map::default();
    let np = ind(c).params;
    let number = |k: usize| b.cons[..k].iter().filter(|c| c.fam == b.cons[k].fam).count();
    let o = &mut tr.l.o;
    let o = &mut tr.l.o;
    let opened: Vec<(Vec<E>, E)> = d.all.iter().zip(&sigs).map(|(&t, s)| { let t = tr.cx.const_type(t, ls); tr.open_sig(t, s) }).collect();
    let others: Vec<E> = f.idx.iter().copied().filter(|y| !own.contains(y)).collect();
    let over = |o: &mut Out, j: usize, pi: bool, body: &mut dyn FnMut(&mut Out, &[A], A) -> A| {
    let own = tr.cx.ls(ls);
    let part = part.trim_start_matches('.');
    let Pi(a, b) = tr.cx.n(t) else { return EL };
    let place: Vec<usize> = data.iter().map(|x| k.idx.iter().position(|i| i == x).unwrap()).collect();
    let prop = tr.cx.is_zero(fams[0].sort);
    let q = cx.call("Eq", &[l], &[ty, from, w]);
    let q = cx.local(top + 1, q, DATA);
    let r = attempt(|| {
    let r = match cx.n(e) {
    let r = tr.cx.apps(b.fams[k.fam].x, &k.idx);
    let r = tr.cx.bind(Pi, &xs, r);
    let r = tr.cx.mk(if fold { Pi(e, t) } else { Pi(t, e) });
    let r = tr.ty(r);
    let r = xs[d.params..].iter().all(|&x| {
    let res = if let Res::Proof(h) = s.res { Res::Proof(tr.own_shape(h, r)) } else { s.res };
    let Res::Proof(s) = res else { return tr.data_arg(e, r) };
    let result = if let Res::Proof(h) = res { tr.form_ty(h, r) } else { tr.ty(r) };
    let s = if s.contains('◌') { s.replace('◌', " $ ").split_whitespace().collect::<Vec<_>>().join("\u{2}") } else { format!("{s}{}", "\u{2}$".repeat(n)) };
    let s = tr.cx.mk(Sort(z));
    let s = tr.sig(item);
    let s = tr.sig(item);
    let shape = (1..ts.len()).fold(any, |r, _| o.mk(AN::Sigma(blank, any, r)));
    let shape = |k: usize| con_pattern(&names[k], fs[k].len());
    let sigs: Vec<_> = items.iter().map(|&i| tr.sig(i)).collect();
    let Some(last) = ts.last() else { return Bundle { ty: NONE, code: NONE, lev: String::new(), n: 0 } };
    let steps: Vec<E> = b.cons.iter().zip(minors).map(|(k, &m)| {
    let t = tr.check(e, r, s);
    let t = tr.cx.apps(t, &[&b.ps[..], &f.idx[..]].concat());
    let t = tr.cx.const_type(c, ls);
    let t = tr.cx.const_type(c, ls);
    let t = tr.cx.const_type(d.ctors[0], ls);
    let top = b.top + 2 * fs.len() as u32;
    let top = xs.len() as u32 + 1;
    let trees = d.all.iter().all(|&t| has_trees(tr, t));
    let ts: Vec<Ty> = fs.iter().zip(&b.cons[0].fields).map(|(f, &x)| match f {
    let ts: Vec<Ty> = idx.iter().map(|&y| coded_ty(tr, y)).collect();
    let tuple = |cx: &mut Cx, is: &[E]| {
    let types = [o.mk(AN::Pi(Mode::Explicit, blank, cs.heads[0], u)), claim];
    let univ = tr.l.o.univ(&tau);
    let universe = o.global("V⁰", &cs.tau);
    let vcodes: Vec<A> = (0..m).map(|j| at(tr, j, "vcode", levels, true).1).collect();
    let vinj = at(tr, 0, "vinj", levels, true).1;
    let w = cx.local(top, ty, DATA);
    let was = std::mem::replace(&mut tr.l.in_proof, true);
    let was = tr.open.take();
    let written: Option<Vec<String>> = if trees && m == 1 && !fs.is_empty() { b.cons.iter().map(|k| { let i = item_at(tr, k.c, b.ls); crate::rec::con_name(tr, k.c, i) }).collect() } else { None };
    let ws: Vec<V> = vs.iter().map(|&v| { let h = o.text(o.vars[v as usize].hint).to_string(); o.new_var(&h, 0) }).collect();
    let x = tr.fresh(t, a, DATA, &[t]);
    let xs: Vec<A> = labels.iter().map(|l| tr.l.o.proj(sx, l)).collect();
    let xs: Vec<A> = ws.iter().map(|&w| o.var(w)).collect();
    let xs: Vec<E> = b.fams.iter().map(|f| f.x).collect();
    let xs: Vec<E> = b.fams.iter().map(|f| f.x).collect();
    let xs: Vec<E> = fams.iter().map(|f| f.x).collect();
    let ys: Vec<A> = xs.iter().zip(&s.params).filter(|x| x.1.mode == Mode::Explicit).map(|(&x, _)| {
    let z = tr.cx.lzero();
    let z = tr.cx.lzero();
    level::alevel(&tr.cx, l)
    match b.class {
    o.replaced.extend(m.keys());
    pis(tr, &k.fields, r)
    plain_indices(s, np, usize::MAX, true);
    r
    r
    r
    r
    r
    r
    r
    r
    r
    r.reverse();
    r.reverse();
    s.coded_takes[..np].copy_from_slice(&all);
    s.takes[..np].copy_from_slice(&main);
    seen.insert(e, r);
    sigma(tr, &ts)
    Slot { name, lean: show(level::item_const(item).0).into(), kind, levels: level::level_params(item), binders, result, body, abbrev: false, instance: false, unfolding: vec![], mutual: 0 }
    Some([0, 1].map(|k| Slot { abbrev: true, ..slot(item, crate::base::item_name(item, ["vcode", "vinj"][k]), "def", bs.clone(), types[k], Body::Term(bodies[k])) }))
    Some(tr.l.o.app(g, v))
    Some(tr.telescope(g, t, &s, &vec![codes; xs.len()], &xs, true).0)
    static KNOWN: std::sync::LazyLock<std::sync::Mutex<Map<Name, bool>>> = std::sync::LazyLock::new(Default::default);
    static PARTS: std::sync::LazyLock<Vec<String>> = std::sync::LazyLock::new(|| (0..64).map(|i| format!("proj{i}")).collect());
    steps.reverse();
    subst(&mut tr.l.o, a, &m)
    t
    tr.apart(|tr| {
    tr.cx.inst(t, ps)
    tr.fresh(b, ty, tag, &[floor])
    tr.l.in_proof = was;
    tr.l.o.call(name, "", &ys)
    tr.l.o.mk(AN::Record(ls, xs))
    tr.l.rterms.insert(name.into(), short);
    tr.l.used.retain(|u| u.1 != "con");
    tr.l.used.retain(|u| u.1 != "con");
    tr.open = was;
    tr.sh(Shape::Pi(d, c))
    tr.telescope(g, t, &s, &s.takes, &b.ps, false).0
    ts.reverse();
    vec![Slot { abbrev: !proof, unfolding, ..slot(item, name, if proof { "opaque" } else { "def" }, bs.clone(), result, Body::Term(body)) }]
    while let (Pi(a, b), true) = (tr.cx.n(t), ys.len() < n) {
    while let AN::App(f, y) = tr.l.o.n(a) { r.push(y); a = f }
    while let AN::App(f, y) = tr.l.o.n(a) { r.push(y); a = f }
    while let Some(e) = todo.pop() {
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    } else if b.class == Class::Pred { let e = encoding(tr, &b, 0, &b.fams[0].idx); terms.push(tr.val(e)) }
    })).collect()
    }).collect()
    }).collect();
    }).collect();
    }).collect();
    }).collect();
    }).collect();
    }).collect();
    }).ok()
    });
    });
    });
    };
    };
    };
    };
    };
#[derive(Clone)]
#[derive(Clone)]
#[derive(Clone)]
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
// Codes
// Constructors and recursors
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
// Types
//! Inductive types: records, data types and impredicative predicates, with constructors, recursors and codes.
/// A local at this level or above, named as the binder b.
/// A predicate whose code is the truth of a data family: its recursive premises are finitary, and it eliminates into Prop alone.
/// A type of the block; the local x stands for it at the parameters.
/// A type with its code and level, over the variables of the fields.
/// a with terms for variables. The terms' variables are bound by no binder of a whose scope names the keys.
/// a with the constants for the locals of folds.
/// By the family of T idx ∧ ∀ h, motive idx h.
/// Can a closed tree of constructors have this type? Then its code's inj computes.
/// e with the locals xs for the types of the block at their np parameters.
/// Field i of v : w, where w is a recursive structure at its parameters, and so no record.
/// For each constructor of the family, the tags of its fields; None for a recursive one.
/// Indices are first-class, and explicit if asked.
/// Into data: by False.rec, or along the equation between the indices.
/// Locals for fold and unfold of each family, from the level b.top on.
/// Opens the written Π of t with these tags, above the level top.
/// Proofs take such a predicate apart by its family's elim, through the parts open and close.
/// Sets s.takes, s.coded_takes (and s.form) for a type, a constructor or a recursor.
/// The binders' locals, the result, the body and the names to unfold.
/// The block of t at the levels ls and the parameters ps, with locals from the level base on.
/// The code of a plain data type by clauses: no field is a proof, and none names another.
/// The family of a predicate, at the parameters; bare: inside its declaration.
/// The fields of a constructor for an inj that computes: those that go into one Σ-type, which are the data and the proofs that they name.
/// The impredicative reading of the family j at idx.
/// The indices of a family as one type.
/// The indices of the predicate x at idx, as terms.
/// The indices of x at idx, as terms.
/// The label of field i of a structure.
/// The library's family at the explicit arguments; a relation goes in as its proofs.
/// The member of a view with this datum and this stored law.
/// The part of the module of a twin without η, at the parameters of its type w. first: a level in front.
/// The readable code of a record: an exact term whose inj computes; the short text goes to rterms.
/// The slots of a type (its block at the first member; parts main, coded or code, form, enc, dec), of a constructor's wrapper, or of a recursor.
/// The sort of t, and 1 for a proposition.
/// The type of a constructor of a predicate's family.
/// The type of c behind its parameters.
/// The type of fold or unfold with its shape, and the encoding with its shape.
/// The variables and the shape of a case; each recursive field has a new variable for its hypothesis.
/// ty: at the parameters, over the locals of the families.
/// Π into El, with El for bound proofs.
enum Class { Record, PropRecord, Data, Pred }
enum FieldA { Data(Ty), Law(V, A, L, String), Rec { v: V, fam: usize, ys: Vec<Ty>, idx: Vec<A> } }
fn at_params(tr: &mut Tr, c: Name, ls: Ls, ps: &[E]) -> E {
fn bundle(tr: &mut Tr, idx: &[E]) -> Bundle {
fn by_paths(o: &mut Out, tau: &str, t: A, xs: [A; 2]) -> A { let f = o.global("by_paths", tau); let f = o.named(f, Mode::Implicit, "α", t); o.apps(f, &xs) }
fn close_folds(tr: &mut Tr, b: &Block, fs: &[[E; 2]], a: A) -> A {
fn code_clauses(tr: &mut Tr, b: &Block, cs: &Codes, fs: &[Vec<FieldA>], item: ItemId, levels: &str, at: At) -> Option<[Slot; 2]> {
fn coded_ty(tr: &mut Tr, x: E) -> Ty { let t = tr.cx.local_type(x); Ty { v: tr.v(x, false), ty: tr.ty(t), code: tr.code(t), lev: tr.alev(t), sort: data_sort(tr, t) } }
fn con_body(tr: &mut Tr, c: Name, ls: Ls, xs: &[E], r: E, res: Res) -> A {
fn con_pattern(s: &str, n: usize) -> String {
fn con_type(tr: &mut Tr, b: &Block, k: &Con) -> A {
fn copies(o: &mut Out, vs: &[V]) -> (Vec<V>, Vec<A>, Map<V, A>) {
fn data_codes(tr: &mut Tr, b: &Block, cs: &Codes, fs: &[Vec<FieldA>], items: &[ItemId], levels: &str, at: At, trees: bool, r: &mut Vec<Slot>) {
fn data_sort(tr: &mut Tr, t: E) -> L { let l = tr.cx.sort_of(t); if tr.cx.is_zero(l) { tr.cx.lsucc(l) } else { l } }
fn encoding(tr: &mut Tr, b: &Block, j: usize, idx: &[E]) -> E {
fn family(tr: &mut Tr, name: &str, xs: &[E], s: &Sig) -> A {
fn family_con(tr: &mut Tr, b: &Block, k: &Con, heads: &[A]) -> A {
fn family_head(tr: &mut Tr, b: &Block, j: usize, bare: bool) -> A {
fn family_level(tr: &mut Tr, b: &Block) -> String {
fn fields_of(tr: &mut Tr, b: &Block, k: &Con) -> Vec<FieldA> {
fn finish(tr: &mut Tr, e: E, r: E, res: Res) -> A {
fn flat_shape(tr: &mut Tr, t: E) -> Sh {
fn fold_type(tr: &mut Tr, b: &Block, j: usize, fold: bool) -> (E, Sh, E, Sh) {
fn folds(tr: &mut Tr, b: &Block) -> Vec<[E; 2]> {
fn has_trees(tr: &mut Tr, c: Name) -> bool {
fn implicit(o: &mut Out, f: &str, levels: &str, xs: &[(&str, A)]) -> A { let f = o.global(f, levels); xs.iter().fold(f, |f, x| o.named(f, Mode::Implicit, x.0, x.1)) }
fn ind(c: Name) -> &'static Ind { if let Kind::Ind(i) = &decl(c).kind { i } else { fail!("ind", "{} is no inductive type", show(c)) } }
fn index_terms(tr: &mut Tr, x: E, idx: &[E]) -> Vec<A> {
fn index_values(tr: &mut Tr, x: E, idx: &[E]) -> Vec<A> {
fn induction(tr: &mut Tr, b: &Block, fs: &[[E; 2]], top: u32, motives: &[E], minors: &[E], j: usize, idx: &[E], major: E) -> E {
fn item_at(tr: &mut Tr, c: Name, ls: Ls) -> ItemId { level::resolve(&mut tr.cx, c, ls).item }
fn kept(tr: &mut Tr, fs: &[FieldA]) -> Kept {
fn large(tr: &mut Tr, b: &Block, fs: &[[E; 2]], top: u32, motive: E, minors: &[E], idx: &[E], major: E, r: E) -> E {
fn law_level(tr: &mut Tr, x: E) -> (L, String) {
fn local_at(tr: &mut Tr, b: E, level: u32, ty: E, tag: u32) -> E {
fn member(tr: &mut Tr, item: ItemId, s: &Sig) -> (Vec<E>, A, A, Vec<String>) {
fn mentions(cx: &Cx, e: E, xs: &[E]) -> bool {
fn nest(o: &mut Out, xs: &[A]) -> A { let (&l, r) = xs.split_last().unwrap(); r.iter().rev().fold(l, |t, &x| o.tuple(&[x, t])) }
fn new_var(tr: &mut Tr, hint: &str) -> (V, A) { let v = tr.l.o.new_var(hint, 0); (v, tr.l.o.var(v)) }
fn open_block(tr: &mut Tr, t: Name, ls: Ls, ps: &[E], base: u32) -> Block {
fn part_of_field(i: usize) -> &'static str {
fn parts(o: &mut Out, mut w: A, n: usize) -> Vec<A> {
fn pattern(o: &mut Out, fs: &[FieldA]) -> (Vec<V>, String, Map<V, A>) {
fn pis(tr: &mut Tr, xs: &[E], mut r: A) -> A {
fn plain_indices(s: &mut Sig, from: usize, to: usize, explicit: bool) {
fn raw_con(tr: &mut Tr, b: &Block, k: &Con) -> A { let i = item_at(tr, k.c, b.ls); let n = crate::base::item_name(i, "con"); tr.l.o.global(&n, "") }
fn rec_body(tr: &mut Tr, c: Name, ls: Ls, xs: &[E], r: E, res: Res) -> A {
fn record(tr: &mut Tr, labels: &[String], xs: &[A]) -> A {
fn replace(cx: &mut Cx, e: E, all: &[Name], np: usize, xs: &[E], seen: &mut Map<E, E>) -> E {
fn short_code(tr: &mut Tr, b: &Block, cs: &Codes, fs: &[FieldA], labels: &[String], name: &str) -> A {
fn sigma(tr: &mut Tr, ts: &[Ty]) -> Bundle {
fn slot(item: ItemId, name: String, kind: &'static str, binders: Vec<Binder>, result: A, body: Body) -> Slot {
fn type_slots(tr: &mut Tr, item: ItemId) -> Vec<Slot> {
fn type_takes(tr: &mut Tr, item: ItemId, s: &mut Sig) {
fn vars(tr: &mut Tr, xs: &[E]) -> Vec<V> { xs.iter().map(|&x| tr.v(x, false)).collect() }
impl Codes {
impl Codes {
impl FieldA { fn v(&self) -> V { match self { FieldA::Data(t) => t.v, FieldA::Law(v, ..) | FieldA::Rec { v, .. } => *v } } }
pub fn as_data(c: Name) -> bool {
pub fn by_family(c: Name) -> bool {
pub fn family_tags(tr: &mut Tr, item: ItemId) -> Option<Vec<Vec<Option<u32>>>> {
pub fn label(item: ItemId, i: usize) -> String { crate::names::field(level::item_const(item).0, i) }
pub fn made(tr: &mut Tr, w: E, part: &str, codes: bool, first: &str) -> Option<A> {
pub fn open_tagged(tr: &mut Tr, mut t: E, n: usize, mut top: u32, tag: &mut dyn FnMut(&mut Tr, usize, E) -> u32) -> (Vec<E>, E) {
pub fn project(tr: &mut Tr, v: A, w: E, i: usize) -> Option<A> {
pub fn slots(tr: &mut Tr, item: ItemId) -> Vec<Slot> {
pub fn subst(o: &mut Out, a: A, m: &Map<V, A>) -> A {
pub fn takes(tr: &mut Tr, item: ItemId, s: &mut Sig) {
pub fn viewed(tr: &mut Tr, t: ItemId, x: A, h: A) -> A { match crate::base::view_labels(t) { Some(l) => record(tr, &l.map(String::from), &[x, h]), None => tr.l.o.tuple(&[x, h]) } }
struct Block { ls: Ls, ps: Vec<E>, fams: Vec<Fam>, cons: Vec<Con>, class: Class, top: u32 }
struct Bundle { ty: A, code: A, lev: String, n: usize }
struct Codes { tau: String, above: String, heads: Vec<A>, bundles: Vec<Bundle>, i: (V, A) }
struct Con { c: Name, fam: usize, ty: E, fields: Vec<E>, recs: Vec<Option<RecField>>, idx: Vec<E> }
struct Fam { c: Name, x: E, idx: Vec<E>, sort: L }
struct Kept { vs: Vec<V>, all: Bundle }
struct RecField { fam: usize, ys: Vec<E>, idx: Vec<E> }
struct Ty { v: V, ty: A, code: A, lev: String, sort: L }
type At<'a> = &'a dyn Fn(&mut Tr, usize, &str, &str, bool) -> (Vec<Binder>, A);
use crate::env::*;
use crate::fail;
use crate::level::{self, ItemId};
use crate::out::*;
use crate::sig::*;
use crate::term::{N::*, *};
use crate::tr::*;
use crate::util::*;
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
