


                        if cx.head(end) == motive && cx.head(xs[k]) == xs[k] && !matches!(cx.n(xs[k]), LetLocal(..)) && e == whole { let t = cx.subst(t, &ps[..k], &xs[..k]); ys[k] = cx.let_local(top, t, xs[k], crate::rec::ALT) }
                        let end = cx.open_pis(t, ps.len() as u32 + 1, usize::MAX).1;
                        let t = cx.local_type(ps[k]);
                    // the alternatives are marked, so that it is known when one has been reached
                    cx.beta(v, &ys)
                    for k in 0..ps.len() {
                    if xs.len() < ps.len() { return Next::Leaf(whole) }
                    let (motive, top, mut ys) = (cx.head(r), cx.above(&xs), xs.clone());
                    let (ps, r) = cx.open_pis(t, 1, usize::MAX);
                    let (t, v) = (cx.const_type(c, ls), cx.const_value(c, ls).unwrap());
                    }
                // the codes alone: the goal tells the rest
                _ => return Next::Leaf(whole),
                _ => return None,
                continue;
                for &(l, x) in codes.iter().rev() { g = tr.l.o.mk(AN::Named(g, Mode::Inst, l, x)) }
                for &x in &xs { let Lam(_, b) = cx.n(w) else { break }; if let Some(&(n, _)) = cx.binder.get(&w).filter(|n| vars.contains(&x) && show(n.0) != "x" && !show(n.0).contains("._@.")) { names.insert(x, n); } w = b }
                if case.args[i] == xs[i] { for _ in 0..1 + sig.takes[i] as usize { text.push_str(&format!(" @{k}")); k += 1 } continue }
                if case.args[i] == xs[i] { for _ in 0..1 + sig.takes[i] as usize { text.push_str(&format!(" @{k}")); k += 1 } continue }
                if reached.is_none() { *reached = Some((v, xs.clone())) }
                k += 1;
                k += 1;
                Kind::Def(..) if decl(c).matcher || decl(c).aux_rec || show(c).contains("._sparseCasesOn") => {
                Kind::Def(..) if decl(c).matcher || decl(c).aux_rec || show(c).contains("._sparseCasesOn") => { let v = cx.const_value(c, ls)?; cx.beta(v, &xs) }
                Kind::Rec(d) if xs.len() > d.major() && d.indices == 0 => match iota(cx, d, c, ls, &xs) { Some(r) => r, None => return if vars.contains(&xs[d.major()]) { Next::Split(xs[d.major()]) } else { Next::Leaf(whole) } },
                Kind::Rec(d) if xs.len() > d.major() && d.indices == 0 => match iota(cx, d, c, ls, &xs) { Some(r) => r, None => return Some(xs[d.major()]).filter(|x| vars.contains(x)) },
                let ((u, s), args, t) = (tr.use_sig(c, ls), tr.cx.spine(lemma).1, tr.cx.const_type(c, ls));
                let (body, mut vs) = (tr.data_arg(*e, to), vec![]);
                let (d, b) = tr.cx.quiet(|cx| cx.ensure_pi(ys[0]));
                let (mut f, mut codes) = (tr.telescope(g, t, &s, &s.takes, &args[..k], false).0, vec![]);
                let (n, k) = (tr.name(u.item, "main"), s.params.iter().take_while(|p| p.mode != Mode::Explicit).count());
                let (u, v) = (tr.cx.sort_of(d), { let b = tr.cx.inst(b, &[x]); tr.cx.sort_of(b) });
                let (vs, body) = crate::clauses::bound(tr, &case.args, &vs, body);
                let Const(c, ls) = tr.cx.n(tr.cx.head(lemma)) else { unreachable!() };
                let family = tr.cx.mk(Lam(d, b));
                let mut g = tr.l.o.global(&n, "");
                let mut more = split(tr, &case, y, top)?;
                let mut w = v;
                let no = case.args.clone().into_iter().find_map(|h| refute(tr, h))?;
                let t = tr.cx.infer(p);
                let to = tr.cx.subst(end, &own, &case.args);
                let v = cx.lets[i as usize].0;
                let w = case.args.iter().map(|&a| pattern(tr, a, &mut vs, &mut cons)).collect::<Option<Vec<String>>>()?.join(" ");
                let w = pattern(tr, case.args[i], &mut vs, &mut cons)?;
                let w = pattern(tr, case.args[i], &mut vs, &mut cons)?;
                let x = tr.fresh(u32::MAX, d, DATA, &[t]);
                let y = waits(&mut tr.cx, step, &case.vars)?;
                let ys = tr.cx.spine(t).1;
                let z = tr.cx.lzero();
                more.reverse();
                Next::Leaf(e) => cases.push((case, e)),
                Next::Split(y) => { let mut more = split(tr, &case, y, top)?; more.reverse(); todo.extend(more) }
                out.push((w, vs, body));
                p = tr.cx.call("congrFun", &[u, v], &[d, family, ys[1], ys[2], p, a]);
                text.push_str(&match q.mode { Mode::Explicit => format!(" {w}"), Mode::Implicit => format!(" {{{}\u{2}=\u{2}{w}}}", q.name), Mode::Inst => format!(" ⦃{}\u{2}=\u{2}{w}⦄", q.name) });
                text.push_str(&match q.mode { Mode::Explicit => format!(" {w}"), Mode::Implicit => format!(" {{{}\u{2}=\u{2}{w}}}", q.name), Mode::Inst => format!(" ⦃{}\u{2}=\u{2}{w}⦄", q.name) });
                todo.extend(more);
                tr.cx.call("False.elim", &[z], &[goal, no])
                tr.l.o.raw("c rw $", &[g])
                while let AN::Named(h, m, l, x) = tr.l.o.n(f) { if m == Mode::Inst { codes.push((l, x)) } f = h }
                whole
                whole = cx.beta(v, &xs);
                }
            (tr.l.rec.on, tr.l.rec.lets) = (short, short);
            _ => return Next::Leaf(whole),
            _ => return None,
            args.push(tr.cx.bind(Lam, &case.vars, b));
            both.push((out, cons));
            Const(c, ls) => match &decl(c).kind {
            Const(c, ls) => match &decl(c).kind {
            for &a in &rest {
            for (case, e) in &cases {
            for (i, q) in sig.params.iter().enumerate() {
            for (i, q) in sig.params.iter().enumerate() {
            if !done {
            if case.args == xs { return None }
            if case.args == xs { return Some(body) }
            if cases.len() + todo.len() > 40 { return None }
            if let Const(f, fl) = tr.cx.n(tr.cx.head(left)) { if !decl(f).matcher { let (v, ys) = (tr.cx.const_value(f, fl)?, tr.cx.spine(left).1); left = tr.cx.beta(v, &ys) } }
            if let Some(y) = waits(&mut tr.cx, left, &case.vars) { let mut more = split(tr, &case, y, top)?; more.reverse(); todo.extend(more); continue }
            if out.len() + todo.len() > 40 { return None }
            if out.len() + todo.len() > 90 { return None }
            if xs.len() < f.2 { return None }
            Lam(..) if !xs.is_empty() => cx.beta(h, &xs),
            Lam(..) if !xs.is_empty() => cx.beta(h, &xs),
            let (e, t) = (tr.cx.subst(e, &[y], &case.args), tr.cx.subst(t, &[y], &case.args));
            let (g, cons): (A, Vec<A>) = (o.global(CLAUSES, ""), cons.iter().map(|c| o.global(&format!("\u{3}{c}"), "")).collect());
            let (h, ends) = tr.cx.spine(goal);
            let (mut out, mut cons) = (vec![], vec![]);
            let (mut p, rest) = equation(&mut tr.cx, ends[1])?;
            let (mut text, mut vs, mut k) = (String::from("\u{1}"), vec![], 0);
            let (mut text, mut vs, mut k) = (String::from("\u{1}"), vec![], 0);
            let (vs, body) = crate::clauses::bound(tr, &case.args, &vs, body);
            let at: Vec<E> = whole.iter().map(|&a| tr.cx.subst(a, &own, &case.args)).collect();
            let b = tree(tr, e, t, &more, fuel)?;
            let body = if short && same { tr.l.o.global("refl", "") } else { tr.check(p, goal, s) };
            let body = if short {
            let Const(_, ls) = tr.cx.n(h) else { return None };
            let done = tr.soft(step, ends[2]);
            let e = tr.cx.beta(f, &at);
            let ends = tr.cx.spine(goal).1;
            let g = cx.mk(Const(find(f.1)?, ls));
            let g = tr.l.o.global(&text, "");
            let g = tr.l.o.global(&text, "");
            let goal = { let e = tr.cx.abstr(r, xs); tr.cx.inst(e, &case.args) };
            let goal = { let e = tr.cx.abstr(r, xs); tr.cx.inst(e, &case.args) };
            let lemma = p;
            let m = tr.cx.mark();
            let m = tr.cx.mark();
            let more: Vec<E> = vars.iter().copied().filter(|&v| v != y).chain(case.vars.iter().copied()).collect();
            let mut left = ends[1];
            let out: Vec<A> = out.into_iter().map(|(w, vs, body)| { let g = o.global(&format!("{head} {w}"), ""); o.case(g, &"x".repeat(vs.len()), &vs, body) }).collect();
            let p = if same { let f = tr.cx.mk(Const(named("Eq.refl"), ls)); tr.cx.apps(f, &ends[..2]) } else {
            let same = tr.soft(ends[1], ends[2]);
            let step = tr.cx.spine(t).1[2];
            let t = tr.cx.infer(p);
            let vs: Vec<V> = vs.iter().map(|&x| tr.v(x, false)).collect();
            Let(_, v, b) => { let b = cx.inst(b, &[v]); cx.beta(b, &xs) }
            LetLocal(_, _, i) if cx.lets[i as usize].1 == crate::rec::ALT => {
            Local(..) => return Next::Leaf(e),
            match next(&mut tr.cx, e, &case.vars, &mut tr.l.hints, &mut None) {
            o.elim(g, &cons, &out)
            out.push(tr.l.o.case(g, &"x".repeat(vs.len()), &vs, body));
            out.push(tr.l.o.case(g, &"x".repeat(vs.len()), &vs, body));
            return below.into_iter().flatten().map(|(t, ws, b)| { fs[i] = if t.contains('\u{2}') { format!("({t})") } else { t }; (text(&fs), [&vs[..i], &ws[..], &vs[i + 1..]].concat(), b) }).collect();
            return Some((cx.apps(g, &xs[..f.2]), xs[f.2..].to_vec()));
            tr.cx.drop_to(m);
            tr.cx.drop_to(m);
            tr.cx.k.steps = 0;
            tr.l.forget_data();
            tr.l.in_proof = false;
            tr.l.in_proof = false;
            tr.l.in_proof = true;
            tr.l.in_proof = true;
            tr.l.rec.on = false;
            tr.l.rec.on = short;
            }
            }
            }
            }
            }
            }
            }
            } else { tr.l.rec.on = false; let b = tr.check(p, goal, s); tr.l.rec.on = short; b };
            },
            },
            };
        (q == tr.known.eq).then(|| { let f = tr.cx.mk(Const(named("Eq.refl"), ls)); tr.cx.apps(f, &s[..2]) })
        (tr.l.rec.on, tr.l.rec.lets) = (false, false);
        *fuel = fuel.checked_sub(1)?;
        // and so do those of the same type, which Lean compares with them
        // main, with a variable for the step
        e = cx.beta(v, &xs);
        e = match cx.n(h) {
        e = match cx.n(h) {
        env().constants(v).into_iter().filter(|&k| sparse[k as usize]).collect()
        env().decls.iter().flatten().map(|d| d.name).filter(|&k| show(k).rsplit('.').next().unwrap().starts_with("_sparseCasesOn") && types.contains(&of(k))).collect()
        f == g && xs.len() == zs.len() && !xs.is_empty() && xs.iter().zip(&zs).all(|(&x, &z)| fit(cx, x, z, ys, got))
        for _ in 0..o.text(s).len() { let AN::Lam(_, r) = o.n(b) else { break }; b = r }
        for case in split(tr, &Case { vars: vec![y], args: vec![y] }, y, top)? {
        for short in [false, true] {
        if !env().names_any(v, |k| sparse[k as usize]) { return vec![] }
        if !matches!(decl(c).kind, Kind::Def(..)) || !crate::base::all(c).is_empty() { return None }
        if !tr.line(&needs).is_empty() { return None }
        if bs.len() >= xs.len() - 1 + parts.len() { for (k, b) in bs[xs.len() - 1..][..parts.len()].iter().enumerate() { if !show(b.0).contains("._@.") { tr.l.hints.insert(own[k], b.0); } } }
        if cases.len() < 2 && parts.len() < 2 { return None }
        if d.matcher || s.contains("._sparseCasesOn") || s.ends_with(".splitter") || s.contains(".match_") && s.rsplit('.').next().unwrap().starts_with("eq_") { return vec![] }
        if let (Some(i), false) = (at, below.iter().any(|x| x.is_empty())) {
        if let Some(f) = FIX.iter().find(|f| f.0 == show(c)) {
        if p == a { return true }
        if vars.iter().any(|&v| { let u = tr.cx.local_type(v); tr.cx.abstr(u, &[y]) != u }) { return None }
        if ys.contains(&p) { return *got.entry(p).or_insert(a) == a }
        let ((f, xs), (g, zs)) = (cx.spine(p), cx.spine(a));
        let (e, s) = tr.cx.spine(u);
        let (g, cons): (A, Vec<A>) = (o.global(CLAUSES, ""), cons.iter().map(|c| o.global(&format!("\u{3}{c}"), "")).collect());
        let (g, cons): (A, Vec<A>) = (o.global(CLAUSES, ""), cons.iter().map(|c| o.global(&format!("\u{3}{c}"), "")).collect());
        let (g, v) = (tr.l.o.global(&name, &level::level_params(item).join(", ")), tr.v(s, false));
        let (h, ps) = tr.cx.spine(w);
        let (h, xs) = cx.spine(e);
        let (h, xs) = cx.spine(e);
        let (h, xs) = cx.spine(e);
        let (mut todo, mut out, mut cons, top) = (vec![Case { vars, args: xs.to_vec() }], vec![], vec![], xs.len() as u32 + 1);
        let (mut todo, mut out, mut cons, top) = (vec![Case { vars, args: xs.to_vec() }], vec![], vec![], xs.len() as u32 + 1);
        let (s, v) = (show(d.name), match d.kind { Kind::Thm(v) | Kind::Def(v, _) | Kind::Opaque(v) => v, _ => return vec![] });
        let (y, s) = (start.vars[k], named("PSigma"));
        let AN::Case(_, s, mut b) = o.n(c) else { continue };
        let at = vs.iter().position(|&v| o.n(x) == AN::Var(v)).filter(|&i| !o.variables(&o.lists[cs as usize]).contains(&vs[i]));
        let below: Vec<Vec<_>> = if at.is_some() { o.lists[cs as usize].clone().into_iter().map(|c| flat(o, c, cons)).collect() } else { vec![] };
        let both: Vec<A> = both.into_iter().map(|(out, cons)| {
        let bs = env().binders(decl(p).ty);
        let bs: Vec<Binder> = all.iter().filter(|b| kept.contains(&b.var) || named.contains(&b.var)).cloned().collect();
        let Const(c, ls) = cx.n(h) else { return None };
        let Const(j, jl) = tr.cx.n(h) else { return None };
        let Const(q, ls) = tr.cx.n(e) else { return None };
        let e = crate::ind::subst(&mut tr.l.o, e, &[(v, g)].into_iter().collect());
        let e = tr.cx.apps(h, &[&a[..n - 2], &[g], &a[n - 1..]].concat());
        let e = tr.data_arg(e, r);
        let f = tr.cx.konst(find(&format!("{}.casesOn", show(j)))?, &[&[l], &tr.cx.ls(jl)[..]].concat());
        let g = if parts.len() == 1 { s } else { let g = tr.cx.apps(s, &parts); let g = tr.cx.subst(g, &ys[..1], &[x]); tr.cx.bind(Lam, &[x], g) };
        let g = tr.at_vars(g, &bs);
        let head = (0..bs.len()).fold("\u{1}".to_string(), |s, k| format!("{s} @{k}"));
        let kept: Vec<V> = places.iter().map(|&p| tr.v(xs[p], false)).collect();
        let l = tr.cx.sort_of(t);
        let m = tr.cx.mark();
        let mut args = [&ps[..], &[tr.cx.bind(Lam, &[y], t), y]].concat();
        let mut both = vec![];
        let mut cases = vec![];
        let mut cx = Cx::default();
        let mut of = |k: Name| { let ls: Vec<L> = (0..decl(k).levels.len()).map(|i| cx.lmk(LN::Param(i as Name + 1))).collect(); cx.import(decl(k).ty, &decl(k).levels, &ls) };
        let mut todo = vec![Case { vars: own.clone(), args: own.clone() }];
        let named = tr.l.o.variables(&terms);
        let named: Set<Name> = env().decls.iter().flatten().flat_map(|d| {
        let needs = tr.cx.take(m);
        let needs = tr.items_of(needs);
        let o = &mut tr.l.o;
        let o = &mut tr.l.o;
        let o = &mut tr.l.o;
        let p = parts[k];
        let result = tr.ty(t);
        let s = tr.cx.local(top - 2, t, DATA);
        let sparse: Vec<bool> = env().names.iter().map(|s| s.rsplit('.').next().unwrap().starts_with("_sparseCasesOn")).collect();
        let terms: Vec<A> = both[0].0.iter().map(|x| x.2).chain([result]).chain(fixed.iter().map(|&x| tr.local_ty(x, false)).collect::<Vec<A>>()).collect();
        let top = tr.cx.above(&[&[e, t], vars].concat());
        let types: Set<E> = named.iter().map(|&k| of(k)).collect();
        let u = tr.cx.local_type(y);
        let v = cx.const_value(c, ls)?;
        let vars: Vec<E> = xs.iter().zip(&sig.params).filter(|x| !matches!(x.1.kind, PK::Type { .. })).map(|x| *x.0).collect();
        let vars: Vec<E> = xs.iter().zip(&sig.params).filter(|x| !matches!(x.1.kind, PK::Type { .. })).map(|x| *x.0).collect();
        let w = { let u = tr.cx.local_type(y); tr.cx.quiet(|cx| cx.whnf(u)) };
        let x = tr.cx.local(top - 1, tr.cx.local_type(ys[0]), DATA);
        let y = match next(&mut tr.cx, e, vars, &mut Map::default(), &mut None) { Next::Leaf(e) => return matches!(tr.cx.n(tr.cx.head(e)), Local(..)).then_some(e), Next::Split(y) => y };
        match o.n(b) { AN::Lam(v, _) | AN::TLam(v, ..) => name(o, v), AN::Elim(_, _, cs) => todo.extend(o.lists[cs as usize].clone()), _ => {} }
        parts.splice(k..k + 1, [tr.cx.mk(Proj(s, 0, p)), tr.cx.mk(Proj(s, 1, p))]);
        Some(e)
        Some(o.elim(g, &cons, &out))
        Some(o.elim(g, &cons, &out))
        Some(tr.cx.apps(f, &args))
        start = split(tr, &start, y, top)?.pop()?;
        tr.l.forget_data();
        tr.l.forget_data();
        tr.l.rec.on = false;
        tr.l.rec.on = short;
        tr.l.rec.on = true;
        tr.l.rec.steps = Some(Slot { name: name.clone(), lean: String::new(), kind: "def", levels: level::level_params(item), binders: bs, result, body: Body::Term(both[0]), abbrev: true, instance: false, unfolding: vec![], mutual: 0 });
        tr.l.rterms.insert(main.into(), e);
        tr.l.rterms.insert(name.clone(), both[1]);
        while let Some(case) = todo.pop() {
        while let Some(case) = todo.pop() {
        while let Some(case) = todo.pop() {
        }
        }
        }
        }
        }
        }
        }
        }).collect();
        }).collect();
        };
        };
    (tr.l.rec.on, tr.l.rec.lets, tr.l.shut_body) = (false, false, shut);
    // a tuple goes in by its components
    // Lean's own cases stay where something names them that is not made again
    equation(&mut tr.cx, sides[1])?;
    fn fit(cx: &mut Cx, p: E, a: E, ys: &[E], got: &mut Map<E, E>) -> bool {
    fn tree(tr: &mut Tr, e: E, t: E, vars: &[E], fuel: &mut u32) -> Option<E> {
    for &y in &ys { let u = tr.cx.local_type(y); let (e, s) = tr.cx.spine(u); if tr.cx.head_const(e) == Some(tr.known.eq) && !fit(&mut tr.cx, s[2], s[1], &ys, &mut got) { let w = tr.cx.quiet(|cx| cx.whnf(s[2])); if !fit(&mut tr.cx, w, s[1], &ys, &mut got) { return None } } }
    for _ in 0..200 {
    for _ in 0..3 {
    for _ in 0..400 {
    for _ in 0..n - 2 { let Pi(_, b) = tr.cx.n(t) else { return None }; t = b }
    for _ in 0..o.text(s).len() { let AN::Lam(v, r) = o.n(b) else { return vec![] }; vs.push(v); b = r }
    if !crate::rec::has_default(c) || crate::clauses::off(c) || matches!(decl(c).kind, Kind::Def(v, _) if env().constants(v).iter().any(|k| KEPT.contains(k))) { return None }
    if !env().constants(v).iter().any(|&k| show(k).contains("._sparseCasesOn")) || show(c).contains("._sparseCasesOn") { return None }
    if !show(level::item_mask(item).0).ends_with(".eq_def") || crate::clauses::off(level::item_mask(item).0) { return None }
    if !tr.cx.is(end, "False") { return None }
    if all.iter().all(|x| !x.is_empty()) { for (t, vs, b) in all.into_iter().flatten() { let g = o.global(&format!("\u{1}{t}"), ""); out.push(o.case(g, &"x".repeat(vs.len()), &vs, b)) } }
    if let AN::Elim(x, _, cs) = o.n(b) {
    if let Some(&ih) = env().ids.get("ih") { tr.l.hints.insert(own[parts.len()], ih); }
    if let Some(p) = show(level::item_mask(item).0).strip_suffix("._unary").and_then(find) {
    if name != "_" && !cons.contains(&name) { cons.push(name.clone()) }
    if o.n(y) != AN::Var(ih) || o.n(z) != AN::Var(x) || free.contains(&x) || free.contains(&ih) { return f }
    if o.text(s).contains('h') { let free = o.variables(&[b]); let s = o.text(s).as_bytes().to_vec(); if (0..vs.len()).any(|i| s[i] == b'h' && free.contains(&vs[i])) { return vec![] } vs = (0..vs.len()).filter(|&i| s[i] != b'h').map(|i| vs[i]).collect() }
    if out.is_empty() { let none = o.list(&[]); return o.mk(AN::Elim(g, none, cs)) }
    if tag < 2 { return None }
    if tr.cx.head_const(h) != Some(tr.known.eq) || sides.len() != 3 { return None }
    if tr.cx.head_const(h) != Some(tr.known.eq) || sides.len() != 3 { return None }
    if tr.open.is_none() || crate::clauses::off(level::item_mask(item).0) { return None }
    let (AN::Global(g, _), mut vs) = (o.n(g), vec![]) else { return vec![] };
    let (e, vars) = (tr.cx.beta(v, &xs), tr.cx.spine(r).1);
    let (g, cons): (A, Vec<A>) = (o.global(FUNCTION, ""), cons.iter().map(|c| o.global(&format!("\u{3}{c}"), "")).collect());
    let (h, a) = tr.cx.spine(b);
    let (h, sides) = tr.cx.spine(r);
    let (h, sides) = tr.cx.spine(r);
    let (mut cons, mut out) = (vec![], vec![]);
    let (mut start, mut parts, top) = (Case { vars: ys.clone(), args: ys.clone() }, vec![ys[0]], top + 2);
    let (name, shut) = (crate::base::item_name(item, "step"), std::mem::take(&mut tr.l.shut_body));
    let (t, top) = (tr.cx.inst(t, &a[..n - 2]), xs.len() as u32 + 1);
    let (t, v) = (tr.cx.const_type(c, ls), tr.cx.const_value(c, ls)?);
    let (whole, own) = (start.args.clone(), start.vars.clone());
    let (xs, r) = tr.cx.open_pis(t, 1, usize::MAX);
    let (ys, end) = crate::ind::open_tagged(tr, t, 2, top, &mut |_, _, _| DATA);
    let (ys, end) = tr.cx.open_pis(t, top, usize::MAX);
    let all = tr.binders(xs, sig, &sig.takes, false);
    let all: Vec<Vec<_>> = o.lists[cs as usize].clone().into_iter().map(|c| flat(o, c, &mut cons)).collect();
    let AN::App(g, y) = o.n(b) else { return f };
    let AN::Case(g, s, mut b) = o.n(c) else { return vec![] };
    let AN::Elim(z, _, cs) = o.n(g) else { return f };
    let AN::Lam(ih, b) = o.n(b) else { return f };
    let AN::Lam(x, b) = o.n(f) else { return f };
    let args: Vec<E> = ys.iter().map(|&y| got.get(&y).copied().or_else(|| {
    let b = attempt(|| tree(tr, e, r, &vars, &mut 80)).ok().flatten();
    let both = [false, true].map(|short| crate::clauses::guarded(tr, |tr| {
    let both = [false, true].map(|short| crate::clauses::guarded(tr, |tr| {
    let c = level::item_mask(item).0;
    let Const(c, ls) = tr.cx.n(h) else { return None };
    let end = tr.cx.subst(end, &ys, &whole);
    let f = *a.get(n - 2)?;
    let fixed = tr.free_locals(&[f]);
    let free = o.variables(&o.lists[cs as usize]);
    let Kind::Thm(v) = decl(c).kind else { return None };
    let Local(_, t, tag) = tr.cx.n(h) else { return None };
    let m = tr.cx.mark();
    let made = crate::clauses::guarded(tr, |tr| {
    let mut fs = vec!["$".to_string(); vs.len()];
    let mut got = Map::default();
    let mut t = tr.cx.const_type(c, ls);
    let mut todo = o.lists[cs as usize].clone();
    let mut whole = e;
    let n = FIX.iter().find(|f| f.0 == show(c))?.2;
    let name = o.text(g).to_string();
    let name = |o: &mut Out, v: V| { let h = o.sym("ih"); o.vars[v as usize].hint = h };
    let Pi(t, _) = tr.cx.n(t) else { return None };
    let places: Vec<usize> = fixed.iter().map(|y| xs.iter().position(|x| x == y)).collect::<Option<_>>()?;
    let Res::Proof(s) = sig.res else { return None };
    let Res::Proof(s) = sig.res else { return None };
    let t = tr.cx.bind(Pi, &own, end);
    let text = |fs: &[String]| if name.contains('◌') { let mut fs = fs.iter(); name.replace('◌', " ◌ ").split_whitespace().map(|w| if w == "◌" { fs.next().map_or("_", |f| f) } else { w }).collect::<Vec<_>>().join("\u{2}") } else { [&[name.clone()], fs].concat().join("\u{2}") };
    let top = tr.cx.above(&[t]);
    made?;
    name(o, ih);
    Next::Leaf(whole)
    None
    None
    o.elim(g, &cons, &out)
    Some((both[0]?, both[1]?))
    Some((both[0]?, both[1]?))
    Some(tr.cx.apps(h, &args))
    Some(tr.cx.bind(Lam, &xs, b?))
    static KEPT: std::sync::LazyLock<Set<Name>> = std::sync::LazyLock::new(|| {
    tr.cx.drop_to(m);
    tr.l.rec.on = false;
    tr.l.rec.on = false;
    tr.l.rec.steps.take()
    vec![(text(&fs), vs, b)]
    while let Some(c) = todo.pop() {
    while let Some(k) = (0..parts.len()).find(|&k| { let t = tr.cx.local_type(start.vars[k]); tr.cx.is(t, "PSigma") }) {
    }
    }
    }
    }
    }
    }
    }
    }
    }
    })).collect::<Option<_>>()?;
    }));
    }));
    });
    });
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! Well-founded definitions: eq_def from the fixed point's equation, by the cases that the step makes; and the step in the function form of elim.
/// A case as patterns with their variables and bodies, where it goes on by cases on a field; none if it names a hypothesis.
/// An equation of such a match, by cases: refl, or a hypothesis that rules the case out.
/// e as a fixed point: the equation at its arguments, and the further arguments.
/// e with the matches on constructors carried out, up to one that waits.
/// False from h : ∀ ys, a = p ys → … → False, where each a is an instance of its p.
/// reached: the first alternative, with its arguments.
/// The proof of eq_def, exact and readable.
/// The scrutinee of an elim that is a function.
/// The step f of a fixed point: λ x ih. (elim x as M […]) ih is elim […].
/// The step of the definition 'main', whose value is b, by clauses; the readable body of main names it.
/// The value of a matcher that has a default, by whole cases: the default stands at each constructor that is left.
/// The variable on which e waits.
const FIX: [(&str, &str, usize); 2] = [("WellFounded.fix", "WellFounded.fix_eq", 6), ("WellFounded.Nat.fix", "WellFounded.Nat.fix_eq", 5)];
fn equation(cx: &mut Cx, mut e: E) -> Option<(E, Vec<E>)> {
fn flat(o: &mut Out, c: A, cons: &mut Vec<String>) -> Vec<(String, Vec<V>, A)> {
fn refute(tr: &mut Tr, h: E) -> Option<E> {
fn waits(cx: &mut Cx, mut e: E, vars: &[E]) -> Option<E> {
pub const FUNCTION: &str = "\u{1}function";
pub enum Next { Leaf(E), Split(E) }
pub fn eq_by_cases(tr: &mut Tr, item: ItemId, sig: &Sig, xs: &[E], r: E) -> Option<(A, A)> {
pub fn eq_def(tr: &mut Tr, item: ItemId, sig: &Sig, xs: &[E], r: E) -> Option<(A, A)> {
pub fn next(cx: &mut Cx, mut e: E, vars: &[E], names: &mut Map<E, Name>, reached: &mut Option<(E, Vec<E>)>) -> Next {
pub fn step(o: &mut Out, f: A) -> A {
pub fn step_slot(tr: &mut Tr, item: ItemId, sig: &Sig, xs: &[E], b: E, r: E, main: &str) -> Option<Slot> {
pub fn whole_cases(tr: &mut Tr, c: Name, ls: Ls) -> Option<E> {
use crate::clauses::{iota, pattern, split, Case, CLAUSES};
use crate::env::*;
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
