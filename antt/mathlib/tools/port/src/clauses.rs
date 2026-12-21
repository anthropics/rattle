




                        break 'r self.at(cx, &t, &ys).ok_or(None)?;
                        for x in xs { ys.push(self.resolve(cx, x, seen)?) }
                        if i == 1 { return Err(Some(t[self.k])) }
                        let l = tr.cx.quiet(|cx| cx.sort_of(t));
                        let mut ys = vec![];
                        let r = if xs.len() > 4 && show(c) == "absurd" { tr.cx.call("absurd", &[l], &[xs[0], t, xs[2], xs[3]]) } else { tr.cx.call("False.elim", &[l], &[t, xs[1]]) };
                        let t = tr.cx.head_beta(t);
                        let t = tr.cx.quiet(|cx| cx.infer(e));
                        None => return self.leaf(tr, e, vars),
                        None if d.indices == 0 && vars.contains(&xs[d.major()]) && !tr.cx.is_proof(xs[d.major()]) => return Some(Step::Split(xs[d.major()])),
                        return self.leaf(tr, r, vars);
                        Some(r) => r,
                    (*tr.cx.spine(f).1.get(2)?, Some((ys[d.major() - d.indices..].to_vec(), rest)))
                    // while the signature is made, a code that is named counts as the binder's own
                    _ => match crate::rec::unfold_cases(tr, c, ls, &xs, true) { Some(r) => r, None => return self.leaf(tr, e, vars) },
                    _ if self.pushed(tr, c, ls, &xs, vars).is_some() => { let r = self.pushed(tr, c, ls, &xs, vars).unwrap(); return self.leaf(tr, r, vars) }
                    _ if show(c) == "False.elim" && xs.len() > 2 || show(c) == "absurd" && xs.len() > 4 => {
                    else if sig.takes[p] { text.push_str(&format!(" ⦃{}\u{2}=\u{2}$⦄", q.code)); codes.push(vs.len()); vs.push(case.args[p]); n += 1 }
                    if !places.contains(&p) && !q.name.is_empty() { for _ in 0..1 + sig.takes[p] as usize { text.push_str(&format!(" @{n}")); n += 1 } continue }
                    if sig.takes[p] && tr.l.rec.me.as_ref().is_some_and(|m| m.args.iter().all(|a| a.1 != q.code)) { let by = (tr.v(case.args[p], true), tr.var(xs[p], true)); body = crate::ind::subst(&mut tr.l.o, body, &[by].into_iter().collect()) }
                    Kind::Def(..) if show(c).ends_with("._f") && crate::base::all(c).is_empty() => { let v = tr.cx.const_value(c, ls)?; tr.cx.beta(v, &xs) }
                    Kind::Rec(d) if xs.len() > d.major() => match iota(&mut tr.cx, d, c, ls, &xs) {
                    let mut f = ys[d.major() - d.indices - 1];
                    let s = if places[..k].contains(&p) { "_".into() } else { pattern(tr, case.args[p], &mut vs, &mut cons)? };
                    n += 1;
                    Pair::At(t) => {
                    Pair::Both(a, b) => { let r = cx.beta(if i == 0 { a } else { b }, &xs); break 'r self.resolve(cx, r, seen)? }
                    Pair::No => {}
                    Pair::Stuck(t) => return Err(Some(t)),
                    text.push_str(&match q.mode { Mode::Explicit => format!(" {s}"), Mode::Implicit => format!(" {{{}\u{2}=\u{2}{s}}}", q.name), Mode::Inst => format!(" ⦃{}\u{2}=\u{2}{s}⦄", q.name) });
                    while let Lam(_, b) = tr.cx.n(f) { f = b }
                    }
                    }
                    },
                _ => return self.leaf(tr, e, vars),
                _ => { let (p, k) = indices(show(r).strip_suffix(".brecOn.go")?)?; if ys.len() != p + k + 3 { return None } (ys[p + k + 2], Some((ys[p + 1..p + k + 2].to_vec(), rest))) }
                App(..) if matches!(cx.n(cx.head(e)), LetLocal(..)) => { let (h, xs) = cx.spine(e); let LetLocal(_, _, i) = cx.n(h) else { unreachable!() }; let v = cx.lets[i as usize].0; let r = cx.beta(v, &xs); self.resolve(cx, r, seen)? }
                args.push((q.mode, q.name.clone(), match places.iter().position(|&k| k == p) { Some(k) => Err(k), None => Ok(tr.var(xs[p], false)) }));
                Const(c, ls) => match &decl(c).kind {
                for (p, q) in sig.params.iter().enumerate() {
                for j in codes { vs[j] = tr.v(own[j], true) }
                if show(s) == "PProd" && cx.is(y, "PProd.mk") { cx.spine(y).1.get(2 + i as usize).map_or(x, |&z| part(cx, z)) } else { x }
                if sig.takes[p] { match places.iter().position(|&k| k == p) { Some(k) => if !first { args.push((q.code_mode, q.code.clone(), Err(k + CODE))) }, None => if !first { args.push((q.code_mode, q.code.clone(), Ok(tr.var(xs[p], true)))) } } }
                Kind::Rec(d) if ys.len() == d.major() + 1 && d.minors > 0 => {
                Lam(..) if !xs.is_empty() => tr.cx.beta(h, &xs),
                let (mut text, mut vs, mut n, mut codes) = (String::from("\u{1}"), vec![], 0, vec![]);
                let (own, (mut vs, body)) = (vs.clone(), bound(tr, &case.args, &vs, body));
                let g = tr.l.o.global(&text, "");
                let mut body = leaf(tr, &case.args, e);
                let Proj(s, i, y) = cx.n(x) else { return x };
                let y = part(cx, y);
                LetLocal(..) if tr.cx.tag(h) == ALT => { let r = crate::rec::alternative_at(tr, h, &xs); return self.leaf(tr, r, vars) }
                LetLocal(_, _, i) if cx.lets[i as usize].1 == ALT => { let v = cx.lets[i as usize].0; self.resolve(cx, v, seen)? }
                match self.pair(cx, x, i == 0) {
                n => { let mut bad = None; let m = n.map(|x, _| match self.resolve(cx, x, seen) { Ok(y) => y, Err(w) => { bad = bad.or(Some(w)); x } }); if let Some(w) = bad { return Err(w) } cx.remk(e, m) }
                out.push(tr.l.o.case(g, &"x".repeat(vs.len()), &vs, body));
                }
                }
                }
                },
            (*xs.get(p + k + 2)?, Some((xs[p + 1..p + k + 2].to_vec(), &xs[p + k + 3..])))
            (v, r) = (tr.cx.inst(b, &[y]), tr.cx.inst(end, &[y]));
            (xs[n..=n + k].to_vec(), &xs[n + k + 2..])
            _ => None,
            Const(c, _) if xs.len() >= 3 && matches!(show(c), "PProd.fst" | "PProd.snd") => Some(((show(c) == "PProd.snd") as u32, xs[2], xs[3..].to_vec())),
            e = match tr.cx.n(h) {
            fn part(cx: &Cx, x: E) -> E {
            for (p, q) in sig.params.iter().enumerate() {
            for _ in 0..fields { let Lam(a, b) = tr.cx.n(f) else { return None }; let z = tr.cx.local(top + zs.len() as u32, a, DATA); nodes.push(f); zs.push(z); f = tr.cx.inst(b, &[z]) }
            for n in nodes { if let Some(&h) = tr.cx.binder.get(&n) { tr.cx.binder.entry(w).or_insert(h); } let Lam(_, b) = tr.cx.n(w) else { break }; w = b }
            found.push((e, x));
            from.push(z); to.push(n); vars.push(n);
            if !checked { return at.map_or(b, |i| tr.l.o.lam(i, b)) }
            if !tr.cx.is_ctor_app(xs[n + k]) || !tr.cx.head_const(x).is_some_and(|r| matches!(decl(r).kind, Kind::Rec(_)) || show(r).ends_with(".brecOn.go")) { return None }
            if e == self.rec { return Err(None) }
            if let Some(&h) = tr.l.hints.get(&z) { tr.l.hints.insert(n, h); }
            if let Some((i, x, xs)) = self.projection(cx, e) {
            if let Some(e) = if z == y { Some(made) } else { idx.iter().position(|&v| v == z).map(|k| ends[i.params + k]) } { from.push(z); to.push(e); continue }
            if show(level::item_mask(tr.l.item).0).ends_with(".nat_eq") { return None }
            if show(r) == "PProd.mk" && ys.len() == 4 { let e = tr.cx.beta(ys[2], rest); return fold_at(tr, e) }
            if tr.cx.loose(dom) > 0 { return None }
            let (f, tt) = (tr.cx.apps(me, &ys), tr.cx.call("PUnit.unit", &[one], &[]));
            let (f, tt, l, ty) = (tr.val(f), tr.val(tt), tr.alev(r), tr.ty(r));
            let (h, xs) = tr.cx.spine(e);
            let (l, g) = (top.max(tr.cx.above(&vars)), tr.cx.tag(z));
            let (me, ys): (E, Vec<E>) = (tr.l.rec.me.as_ref().unwrap().x, moving.borrow().iter().map(|&p| args[p]).collect());
            let (mut f, mut zs, mut nodes, top) = (xs[i.params + 2 + j], vec![], vec![], tr.cx.above(xs));
            let (p, k) = indices(show(c).strip_suffix(".brecOn")?)?;
            let (r, ys) = tr.cx.spine(part(&tr.cx, x));
            let (same, i, x) = (o.call("Path", &l, &[ty, f, b]), o.blank(), o.new_var("same", 0));
            let (x, rest) = match n { Proj(s, 0, x) if show(s) == "PProd" => (x, &xs[..]), Const(c, _) if show(c) == "PProd.fst" && xs.len() >= 3 => (xs[2], &xs[3..]), _ => return None };
            let b = match self.step(tr, b, &[])? { Step::Leaf(b) => b, _ => return None };
            let b = tr.cx.beta(f, rest);
            let b = tr.cx.inst(b, &[y, a]);
            let b = tr.data_arg(e, r);
            let below = *xs.get(n + k + 1)?;
            let Const(r, _) = tr.cx.n(r) else { return None };
            let end = tr.cx.ensure_pi(r).1;
            let g = tr.first_tag(d);
            let head = tr.own_global(item, if at.is_some() { "brec" } else if sig.res == Res::Pred { "code" } else { "main" });
            let Kind::Ctor { fields, .. } = decl(k).kind else { return None };
            let mut args = vec![];
            let mut w = r;
            let mut x = below;
            let n = tr.cx.local(l, t, g);
            let o = &mut tr.l.o;
            let Pi(dom, b) = tr.cx.n(m) else { return None };
            let r = tr.cx.bind(Lam, &zs, b);
            let r = tr.cx.inst(t, args);
            let refl = o.lam(i, f);
            let refl = o.mk(AN::Ann(same, refl));
            let t = cx.head_beta(t);
            let t = cx.infer(e);
            let t = tr.cx.local_type(z);
            let t = tr.cx.subst(t, &from, &to);
            let top = tr.cx.above(xs);
            let x = cx.local(top + found.len() as u32, t, DATA);
            let y = tr.cx.local(top, d, DATA);
            let y = tr.fresh(v, d, g, &xs);
            m = tr.cx.abstr(b, &[y]);
            match &decl(r).kind {
            match cx.n(e) {
            moving.replace(places.to_vec());
            o.mk(AN::Let(x, same, refl, tt))
            Proj(s, i, x) if s == self.pprod => Some((i, x, xs)),
            return match self.pair(cx, x, false) { Pair::Both(a, b) => { let r = cx.beta(if i == 0 { a } else { b }, &xs); self.pair(cx, r, stop) } Pair::At(t) if i == 1 => Pair::Stuck(t[self.k]), Pair::Stuck(t) => Pair::Stuck(t), _ => Pair::No };
            sig.params.push(Param { name: String::new(), mode: Mode::Explicit, kind: if g > 1 { PK::Proof(EL) } else { PK::Data }, ..sig.params.first()?.clone() });
            sig.takes.push(false);
            Some(())
            Step::Leaf(e) => {
            Step::Split(y) => { let mut more = split(tr, &case, y, top + 1).or_else(|| why(line!()))?; more.reverse(); todo.extend(more) }
            t = tr.cx.abstr(r, &xs);
            tr.l.rec.me = Some(Me { x, head, args, n: places.len(), kinds: places.iter().map(|&p| sig.params[p].kind).collect(), at: at.map(|i| tr.l.o.var(i)), k });
            while let Some(y) = tr.cx.spine(x).1.get(2).copied().filter(|_| tr.cx.is(x, "PProd.mk")) { x = y }
            x
            xs.push(y);
            ys.push(r);
            }
            }
            }
            }
            }
            }
            };
        // antt splits the leftmost argument first, so what stands left of the recursion stays whole
        // binders that the value has and the written type hides get patterns too; they have no names
        by.insert(std::mem::replace(&mut out[at], stored), tr.coerce(x, EL, p, s, p));
        cases(tr, c, ls, xs, xs, sig, at.is_some(), &mut |tr, x, places, k| {
        Const(c, _) if decl(c).aux_rec && show(c).ends_with(".brecOn") => {
        Const(c, _) if show(c).ends_with("._f") => (e, None),
        deep();
        for &a in rest {
        for &z in &case.vars[at..] {
        for (i, &x) in xs[params..].iter().enumerate() { let (l, p) = (crate::base::view_labels(t).map_or_else(|| crate::base::field_label(t, i), |l| l[i].into()), pattern(tr, x, vars, cons)?); fs.push(if l == "0" || l == "1" || l == "law" && crate::base::view(t) { if p.starts_with('(') && !p.contains(',') { p[1..p.len() - 1].to_string() } else { p } } else { format!("{l}\u{2}=\u{2}{p}") }) }
        for (j, &k) in i.ctors.iter().enumerate() {
        for _ in &ps { let Pi(_, b) = tr.cx.n(t) else { return None }; t = b }
        for _ in 0..200 {
        for _ in t { let Pi(_, r) = cx.n(b) else { return None }; b = r }
        for _ in xs { let Pi(_, b) = tr.cx.n(t) else { return None }; t = b }
        if !crate::base::view(t) { continue }
        if !tr.soft(s[1], s[2]) { crate::fail!("clauses", "no refl") }
        if crate::base::is_base(t) && crate::base::row(t, "fields").is_none() || crate::base::made(t).is_some() && !crate::base::view(t) { return None }
        if cx.level(e) < cx.level(me.x) { return e }
        if cx.loose(f) > 0 { return None }
        if i.indices > 0 || xs.len() <= n || vars.contains(&xs[i.params + 1]) || tr.cx.is_ctor_app(xs[i.params + 1]) { return None }
        if let Some(&r) = seen.get(&e) { return Ok(r) }
        if let Some(&r) = seen.get(&e) { return r }
        if let Some((i, x, xs)) = self.projection(cx, e) {
        if let Some(result) = check { let u = tr.cx.call("PUnit", &[one], &[]); let u = tr.cx.bind(Pi, &xs[named..], u); *result = tr.ty(u) }
        if me.args.iter().any(|y| y.2 == Err(ys.len() + CODE)) { codes.insert(ys.len() + CODE, tr.family_arg(x, a, arity, Want::Code)); }
        if out.len() + todo.len() > 60 { return why(line!()) }
        if short { return tr.l.o.global("refl", "") }
        if show(c) == "PProd.mk" && xs.len() == 4 { return Pair::Both(xs[2], xs[3]) }
        if Some(c) == self.go { let v = cx.const_value(c, ls).unwrap(); let r = cx.beta(v, &xs); return self.pair(cx, r, stop) }
        if stop { return Pair::At(t) }
        if xs.len() != d.major() + 1 || xs.len() <= self.k || cx.apps(h, &xs[..xs.len() - 1 - self.k]) != self.rec { return Pair::No }
        if xs.len() + t.len() >= self.n { return Some(cx.apps(f, xs)) }
        let (_, e, _) = plan.projection(&tr.cx, e).or_else(|| why(line!()))?;
        let (_, s) = tr.use_sig(k, ls);
        let (f, xs) = tr.cx.spine(e);
        let (fs, end) = crate::ind::open_tagged(tr, t, usize::MAX, top, &mut |_, f, _| if let PK::Proof(h) = s.params[i.params + f].kind { proof_tag(h) } else { DATA });
        let (h, xs) = cx.spine(e);
        let (h, xs) = cx.spine(e);
        let (h, xs) = cx.spine(e);
        let (l, t, a) = (tr.alev(s[0]), tr.ty(s[0]), tr.val(s[1]));
        let (law, i, stored) = (crate::ind::made(tr, w, "law", false, "").unwrap(), tr.val(xs[params]), tr.l.o.new_var("h", depth));
        let (moving, checked) = (std::cell::RefCell::new(vec![]), check.is_some());
        let (mut from, mut to, mut vars) = (vec![], vec![], [&case.vars[..at], &fs[..]].concat());
        let (mut v, mut r) = (tr.cx.beta(v, &xs), tr.cx.inst(t, &xs));
        let (named, mut xs, mut sig) = (xs.len(), xs.to_vec(), sig.clone());
        let (w, p, s, depth) = (tr.cx.infer(e), tr.cx.local_type(h), tr.cx.tag(h) - proof_tag(0), tr.l.o.vars[out[at] as usize].depth);
        let (xs, sig) = (&xs[..], &sig);
        let (ys, _) = cx.open_pis(b, top, self.n - t.len());
        let args = case.args.iter().map(|&a| tr.cx.subst(a, &from, &to)).collect();
        let at: Vec<E> = places[..=k].iter().map(|&p| case.args[p]).collect();
        let b = cx.head_beta(b);
        let b = cx.inst(b, t);
        let Const(c, ls) = cx.n(h) else { return Pair::No };
        let Const(k, ls) = tr.cx.n(f) else { continue };
        let e = cx.apps(f, &ys);
        let e = cx.bind(Lam, &ys, e);
        let e = cx.head_beta(e);
        let e = start(tr, &at);
        let e = tr.cx.beta(e, &ys);
        let ends = tr.cx.spine(end).1;
        let f = cx.apps(self.me, t);
        let f = tr.cx.konst(c, &own);
        let f = tr.cx.mk(Const(k, ls));
        let h = xs[params + 1];
        let Kind::Ctor { params, ind, .. } = decl(k).kind else { continue };
        let Kind::Ind(i) = &decl(find(show(c).strip_suffix(".casesOn")?)?).kind else { return None };
        let Kind::Rec(d) = &decl(c).kind else { return Pair::No };
        let l = { let r = tr.cx.inst(m, &[xs[i.params + 1]]); tr.cx.quiet(|cx| cx.sort_of(r)) };
        let Lam(d, mut m) = tr.cx.n(xs[i.params]) else { return None };
        let later: Vec<E> = case.vars.iter().copied().filter(|v| all || !case.args[..places[k]].contains(v) || places[..k].iter().any(|&p| case.args[p] == *v)).collect();
        let made = tr.cx.apps(f, &[&ps[..], &fs[..]].concat());
        let motive = tr.cx.remk(xs[i.params], Lam(d, m));
        let mut b = cx.local_type(self.me);
        let mut fs = vec![];
        let mut own = tr.cx.ls(ls);
        let mut t = tr.cx.const_type(c, ls);
        let mut t = tr.cx.const_type(k, ls);
        let mut ys = [&xs[..i.params], &[motive, xs[i.params + 1]]].concat();
        let n = i.params + 2 + i.ctors.len();
        let one = { let z = tr.cx.lmk(LN::Zero); tr.cx.lsucc(z) };
        let Pair::Both(e, _) = plan.pair(&mut tr.cx, e, false) else { return why(line!()) };
        let r = 'r: {
        let r = if h == me.x && xs.len() == me.n && cx.loose(e) == 0 {
        let rest = &xs[n..];
        let s: Vec<E> = sides.iter().map(|&e| { let e = tr.cx.abstr(e, xs); tr.cx.inst(e, args) }).collect();
        let Some(at) = vs.iter().position(|&x| x == h) else { continue };
        let t = tr.cx.inst(t, &ps);
        let t = tr.use_sig(ind, ls).0.item;
        let t = tr.use_sig(ind, ls).0.item;
        let t = xs[xs.len() - 1 - self.k..].to_vec();
        let top = cx.above(&[f, b]);
        let v = tr.cx.const_value(c, ls)?;
        let was = std::mem::replace(&mut tr.l.in_proof, true);
        let x = crate::ind::viewed(tr, t, i, x);
        let x = tr.l.o.app(law, x);
        let x = tr.l.o.var(stored);
        let ys: Vec<E> = places[k + 1..].iter().map(|&p| case.args[p]).collect();
        match cx.n(h) {
        match iota(cx, d, c, ls, &xs) { Some(r) => self.pair(cx, r, false), None => Pair::At(t) }
        match plan.step(tr, e, &later).or_else(|| why(line!()))? {
        match self.resolve(&mut tr.cx, e, &mut Map::default()) { Ok(r) => Some(Step::Leaf(r)), Err(Some(t)) if vars.contains(&t) => Some(Step::Split(t)), Err(_) => { if logs("clauses") { eprintln!("  left: {}", tr.cx.show(e, 5)) } None } }
        n => {
        None
        None => {
        Ok(r)
        own[0] = l;
        r
        return Some(if show(ind) == "Prod" || crate::base::field_label(t, 0) == "0" && fs.len() > 1 { format!("({})", fs.join(",\u{2}")) } else { format!("(record\u{2}{{\u{2}{}\u{2}}})", fs.join(";\u{2}")) });
        seen.insert(e, r);
        seen.insert(e, r);
        Some(Case { vars, args })
        Some(cx.beta(e, xs))
        Some(tr.cx.apps(f, &ys))
        Some(x) => x,
        todo.extend(&xs[params..]);
        tr.at("rfl", &l, &[("{α", t), ("{a", a)])
        tr.family_arg(x, a, arity, Want::Ty)
        tr.l.in_proof = false;
        tr.l.in_proof = true;
        tr.l.in_proof = was;
        while let (Lam(d, b), true) = (tr.cx.n(v), at.is_none()) {
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        } else { let m = cx.n(e).map(|x, _| go(cx, x, me, top, found, seen)); cx.remk(e, m) };
        })
        }, &mut |tr, args, e| {
        };
    (out, if by.is_empty() { body } else { crate::ind::subst(&mut tr.l.o, body, &by) })
    (result, body)
    // antt reads the argument of recursion off the text, so it stays written
    // the step, the indices with the value, and the other arguments; or the step at all of these
    // what the type's parameters name stands before the indices
    /// Cases on what is not split, with the further arguments put into the branches.
    /// e with calls for the results below. Err: this variable is to be split first.
    /// stop: the recursor stays as it is.
    /// The function at t, as λs over its other arguments.
    f
    fn at(&self, cx: &mut Cx, t: &[E], xs: &[E]) -> Option<E> {
    fn go(cx: &mut Cx, e: E, me: &Me, top: u32, found: &mut Vec<(E, E)>, seen: &mut Map<E, E>) -> E {
    fn leaf(&self, tr: &mut Tr, e: E, vars: &[E]) -> Option<Step> {
    fn pair(&self, cx: &mut Cx, e: E, stop: bool) -> Pair {
    fn projection(&self, cx: &Cx, e: E) -> Option<(u32, E, Vec<E>)> {
    fn pushed(&self, tr: &mut Tr, c: Name, ls: Ls, xs: &[E], vars: &[E]) -> Option<E> {
    fn resolve(&self, cx: &mut Cx, e: E, seen: &mut Map<E, E>) -> Result<E, Option<E>> {
    fn step(&self, tr: &mut Tr, mut e: E, vars: &[E]) -> Option<Step> {
    for &x in &xs[..me.n] { let Pi(a, b) = tr.cx.n(t) else { crate::fail!("clauses", "the type of a call") }; let y = if ys.len() == me.k { written(tr, x, a) } else if let PK::Type { arity, .. } = me.kinds[ys.len()] {
    for &x in &xs[params..] { fs.push(pattern(tr, x, vars, cons)?) }
    for &y in &xs[params..] { let y = if let Local(..) = tr.cx.n(y) { tr.var(y, false) } else { let t = tr.cx.infer(y); written(tr, y, t) }; f = tr.l.o.app(f, y) }
    for (k, &x) in at.iter().enumerate() { if let Some(b) = bs.get(k).filter(|b| !show(b.0).contains("._@.")) { tr.l.hints.insert(x, b.0); } }
    for _ in 0..=k { let App(g, _) = tr.cx.n(f) else { return why(line!()) }; f = g }
    i.ctors.iter().map(|&k| {
    if !a[..i.params + 1].iter().chain([&step]).all(|&e| free(&mut tr.cx, e)) || !xs.iter().all(|&x| vars.contains(&x) || { let t = tr.cx.local_type(x); free(&mut tr.cx, t) }) { return why(line!()) }
    if !cons.contains(&s) { cons.push(s.clone()) }
    if !DONE.read().unwrap().contains(&u.item) && (crate::base::twin(u.item).is_none() || decl(c).structural.is_none()) { return None }
    if !DONE.read().unwrap().contains(&u.item) && crate::base::twin(u.item).is_none() { return None }
    if !env().twin.contains_key(&c) || tr.open.is_none() || !DONE.read().unwrap().contains(&item) { return None }
    if !first && r.is_none() { crate::fail!("clauses", "{}", show(c)) }
    if !main.abbrev { unfolding.push(main.name.clone()) }
    if !matches!(tr.cx.head_const(f).map(|r| &decl(r).kind), Some(Kind::Rec(d)) if d.ind == plan.ind) { return why(line!()) }
    if !show(level::item_mask(item).0).ends_with(".eq_def") { return None }
    if (1..places.len()).any(|k| places[..k].contains(&places[k])) || places.iter().enumerate().any(|(j, &p)| matches!(sig.params[p].kind, PK::Type { .. }) && j <= k) { return why(line!()) }
    if crate::table::held() && matches!(&decl(ind).kind, Kind::Ind(i) if i.structure_like()) { return tr.first_arg(x, a) }
    if decl(c).levels != decl(f).levels || level::item_mask(tr.l.item).0 == c || !matches!(decl(c).kind, Kind::Def(..)) { return None }
    if decl(c).structural.is_none() || !matches!(sig.res, Res::Data | Res::Pred) || off(c) || !first && !DONE.read().unwrap().contains(&item) { return None }
    if env().twin.contains_key(&c) && !crate::table::has(item) && sig.params.iter().any(|p| p.mode != Mode::Explicit || !matches!(p.kind, PK::Data | PK::Proof(EL))) { return None }
    if first && r.is_none() && logs("clauses") { eprintln!("no clauses: {}", show(c)) }
    if first && r.is_some() { DONE.write().unwrap().insert(item); }
    if found.is_empty() { return None }
    if fs.len() != params + fields { return None }
    if given.len() < n || rest.len() < a.len() - step - 1 { return None }
    if i.all.len() > 1 || i.nested > 0 || a.len() < i.params + 3 + k { return why(line!()) }
    if i.ctors.is_empty() || ps.len() != i.params + i.indices || ps[i.params..] != *idx { return None }
    if let (Const(g, gl), ys) = { let (h, ys) = tr.cx.spine(e); (tr.cx.n(h), ys) } { if Some(g) == plan.go { let v = tr.cx.const_value(g, gl).or_else(|| why(line!()))?; e = tr.cx.beta(v, &ys) } }
    if let Some(&first) = places[..k].iter().min() { if a[..i.params].iter().any(|&p| tr.cx.level(p) as usize > first) || places[..k].iter().any(|&p| p > places[k]) || (1..k).any(|j| places[j - 1] > places[j]) { return why(line!()) } }
    if matches!(&decl(ind).kind, Kind::Ind(i) if i.structure_like()) {
    if me.args.iter().any(|y| y.0 == Mode::Implicit && y.2 == Err(me.k)) { ys[me.k] = tr.l.o.raw("ikeep$", &[ys[me.k]]) }
    if r.is_none() { tr.cx.drop_to(m); tr.l.give_up(aux); (tr.l.in_proof, tr.cx.k.mode, tr.l.rec.me) = (false, mode, None) }
    if tr.cx.head_const(h) != Some(tr.known.eq) || sides.len() != 3 { return None }
    if xs.len() < me.n { crate::fail!("clauses", "a call lacks arguments") }
    let (_, mut e, _) = plan.projection(&tr.cx, e).or_else(|| why(line!()))?;
    let (a, p) = (go(&mut tr.cx, a, &me, top, &mut found, &mut seen), go(&mut tr.cx, p, &me, top, &mut found, &mut seen));
    let (b, a) = tr.cx.spine(v);
    let (c, ls) = tr.own(item);
    let (c, ls) = tr.own(item);
    let (f, at) = tr.cx.spine(sides[1]);
    let (f, at): (E, Option<(Vec<E>, &[E])>) = match tr.cx.n(h) {
    let (f, given) = peel(&tr.cx, f);
    let (f, l, t, b) = (tr.own_global(item, if sig.res == Res::Pred { "code" } else { "main" }), tr.alev(r), tr.ty(r), tr.val(v));
    let (g, cons): (A, Vec<A>) = (o.global(CLAUSES, ""), cons.iter().map(|c| o.global(&format!("\u{3}{c}"), "")).collect());
    let (h, a) = tr.cx.spine(v);
    let (h, ps) = tr.cx.spine(w);
    let (h, sides) = tr.cx.spine(r);
    let (h, xs) = tr.cx.spine(e);
    let (h, xs) = tr.cx.spine(e);
    let (h, xs) = tr.cx.spine(x);
    let (i, was) = (tr.l.o.new_var("i", 0), tr.l.rec.me.clone());
    let (k, fs) = cx.spine(*xs.get(d.major())?);
    let (l, t, a, b, z) = (tr.alev(xs[0]), tr.ty(xs[0]), tr.val(xs[1]), tr.val(v), tr.val(xs[2]));
    let (m, aux, mode) = (tr.cx.mark(), tr.l.aux.len(), tr.cx.k.mode);
    let (major, rest) = match at {
    let (motive, idx, major, step, rest) = (a[i.params], &a[i.params + 1..][..k], a[i.params + 1 + k], a[i.params + 2 + k], &a[i.params + 3 + k..]);
    let (mut out, mut cons) = (vec![], vec![]);
    let (mut out, mut todo, mut by): (Vec<V>, _, _) = (vs.iter().map(|&x| tr.v(x, false)).collect(), args.to_vec(), Map::default());
    let (mut t, mut ys, mut codes) = (tr.cx.local_type(me.x), vec![], Map::default());
    let (mut v, mut ps) = (tr.cx.beta(v, &ps), ps);
    let (n, f) = (tr.sig(c).params.len(), tr.name(c, "brec"));
    let (ps, _) = tr.cx.open_pis(t, 1 << 20, env().binders(decl(c).ty).len());
    let (top, mut found, mut seen) = (tr.cx.above(&[a, p]), vec![], Map::default());
    let (xs, ls) = (tr.cx.spine(r).1, tr.cx.levels(&[]));
    let a = tr.at_vars(f, &main.binders);
    let args: Vec<E> = ps.iter().map(|p| from.iter().position(|y| y == p).map(|k| to[k])).collect::<Option<_>>()?;
    let at = case.vars.iter().position(|&v| v == y || idx.contains(&v))?;
    let body = lines(tr, item, sig, xs, false, None, Some(&mut result)).unwrap();
    let body = lines(tr, item, sig, xs, false, Some(i), None);
    let both = [false, true].map(|short| guarded(tr, |tr| { tr.l.rec.on = short; cases(tr, c, ls, &at, xs, sig, true, &mut |_, _, _, _| Some(()), &mut |tr, args, _| {
    let bs = env().binders(decl(c).ty);
    let bv = tr.cx.const_value(b, bl).or_else(|| why(line!()))?;
    let by: Map<V, A> = found.iter().map(|&(e, x)| (tr.v(x, false), tr.val(e))).collect();
    let c = find(show(f).strip_suffix("._f")?)?;
    let Const(b, bl) = tr.cx.n(h) else { return why(line!()) };
    let Const(c, ls) = tr.cx.n(f) else { return None };
    let Const(f, ls) = tr.cx.n(f) else { return None };
    let Const(j, ls) = tr.cx.n(h) else { return None };
    let Const(k, _) = cx.n(k) else { return None };
    let Const(k, ls) = tr.cx.n(h) else { return tr.first_arg(x, a) };
    let Const(k, ls) = tr.cx.n(h) else { vars.push(e); return Some("$".into()) };
    let e = start(tr, &moving[..=k]);
    let f = cx.import(rule.rhs, &decl(c).levels, &own);
    let f = me.args.iter().fold(me.head, |f, (m, n, x)| tr.l.o.named(f, *m, n, x.unwrap_or_else(|k| if k >= CODE { codes[&k] } else { ys[k] })));
    let f = me.at.map_or(f, |i| tr.l.o.app(f, i));
    let fixed = peel(&tr.cx, a[step]).1;
    let free = |cx: &mut Cx, e: E| cx.abstr(e, &vars) == e;
    let from = [&fixed[..], &a[step - 1 - k..step], &a[step + 1..]].concat();
    let h = tr.cx.mk(Const(c, ls));
    let h = tr.proof_arg(a, p, s);
    let ind = find(show(b).strip_suffix(".brecOn")?).or_else(|| why(line!()))?;
    let indices = |t: &str| match &decl(find(t)?).kind { Kind::Ind(i) => Some((i.params, i.indices)), _ => None };
    let k = i.indices;
    let k = indices(show(tr.cx.head_const(b)?).strip_suffix(".brecOn")?)?.1;
    let Kind::Ctor { params, fields, .. } = decl(k).kind else { return None };
    let Kind::Ctor { params, ind, .. } = decl(k).kind else { return None };
    let Kind::Ctor { params, ind, .. } = decl(k).kind else { return tr.first_arg(x, a) };
    let Kind::Ind(i) = &decl(ind).kind else { return why(line!()) };
    let Kind::Ind(i) = &decl(j).kind else { return None };
    let m = tr.cx.beta(motive, &moving[..=k]);
    let m = tr.cx.bind(Pi, &moving[..=k], m);
    let me = tr.l.rec.me.clone().unwrap();
    let me = tr.l.rec.me.clone()?;
    let moving: Vec<E> = [idx, &[major], rest].concat();
    let mut f = e;
    let mut f = tr.l.o.global(&n, "");
    let mut fs = vec![];
    let mut plan = Plan { ind, go: find(&format!("{}.go", show(b))), rec: 0, me: x, n: moving.len(), k, pprod: named("PProd") };
    let mut result = NONE;
    let mut todo = split_at(tr, &Case { vars, args: xs.to_vec() }, major, idx, top + 1).or_else(|| why(line!()))?;
    let mut unfolding = main.unfolding.clone();
    let mut vars: Vec<E> = moving.clone();
    let n = crate::rec::con_name(tr, k, u.item);
    let n = fixed.len();
    let o = &mut tr.l.o;
    let o = &mut tr.l.o;
    let own = cx.ls(ls);
    let p = o.call(&f, "", &ys);
    let p = o.lams(&vs, p);
    let peel = |cx: &Cx, mut f: E| { while let Lam(_, b) = cx.n(f) { f = b } let (h, mut xs) = cx.spine(f); xs.truncate(xs.iter().position(|&x| cx.loose(x) > 0).unwrap_or(xs.len())); (h, xs) };
    let places: Vec<usize> = moving.iter().map(|y| xs.iter().position(|x| x == y)).collect::<Option<_>>().or_else(|| why(line!()))?;
    let ps = ps[..i.params].to_vec();
    let r = attempt(|| f(tr)).inspect_err(|f| if logs("clauses") { eprintln!("  {} {}", f.kind, f.msg) }).ok().flatten();
    let r = guarded(tr, |tr| {
    let r = tr.first_apply(f, t, &xs[me.n..]);
    let rule = d.rules.iter().find(|r| r.ctor == k)?;
    let s = crate::rec::con_name(tr, k, u.item)?;
    let s = if s.contains('◌') { let mut fs = fs.iter(); s.replace('◌', " ◌ ").split_whitespace().map(|w| if w == "◌" { fs.next().map_or("_", |f| f) } else { w }).collect::<Vec<_>>().join("\u{2}") } else { [&[s], &fs[..]].concat().join("\u{2}") };
    let Some(c) = show(level::item_mask(item).0).strip_suffix(".nat_eq").and_then(find).filter(|c| DONE.read().unwrap().contains(c)) else { return old };
    let Some(n) = n else { crate::fail!("clauses", "a constructor") };
    let start = |tr: &mut Tr, at: &[E]| tr.cx.beta(bv, &[&a[..i.params + 1], at, &[step]].concat());
    let step = a.iter().position(|&y| matches!(tr.cx.n(peel(&tr.cx, y).0), Const(g, _) if g == f))?;
    let t = tr.cx.const_type(c, ls);
    let t = tr.cx.local_type(y);
    let to = [&given[..n], &major[..], rest].concat();
    let top = top.max(tr.cx.above(&case.vars));
    let top = xs.len() as u32 + 1;
    let u = tr.use_sig(c, ls).0;
    let u = tr.use_sig(c, ls).0;
    let u = tr.use_sig(k, ls).0;
    let u = tr.use_sig(k, ls).0;
    let v = tr.cx.beta(v, at);
    let v = tr.cx.beta(v, xs);
    let v = tr.cx.const_value(c, ls).or_else(|| why(line!()))?;
    let v = tr.cx.const_value(c, ls).unwrap();
    let v = tr.cx.const_value(c, ls)?;
    let v = tr.cx.const_value(c, ls)?;
    let vs: Vec<V> = (0..=n).map(|k| o.new_var(if k == 0 { "i" } else { "x" }, 0)).collect();
    let w = tr.cx.whnf(t);
    let was = std::mem::take(&mut tr.l.rec.on);
    let x = tr.cx.local(top, m, DATA);
    let ys: Vec<A> = vs[1..].iter().chain(&vs[..1]).map(|&v| o.var(v)).collect();
    me(tr, x, &places, k).or_else(|| why(line!()))?;
    NOT.contains(show(c)) || NOT.contains("*")
    plan.rec = f;
    r
    r
    Some((both[0]?, both[1]?))
    Some((tr.cx.apps(h, &[&args[..], &to[from.len()..]].concat()), ps.iter().position(|&p| p == a[step - 1])?))
    Some(crate::ind::subst(&mut tr.l.o, h, &by))
    Some(cx.beta(f, &[&xs[..d.params + d.motives + d.minors], &fs[params..], &xs[d.major() + 1..]].concat()))
    Some(if fs.is_empty() { s } else { format!("({s})") })
    Some(o.elim(g, &cons, &out))
    Some(Slot { name: crate::base::item_name(item, "brec"), kind: "opaque", result: tr.l.o.call("Path", &l, &[t, a, b]), body: Body::Term(body?), abbrev: false, instance: false, unfolding, ..main.clone() })
    static NOT: LazyLock<Set<String>> = LazyLock::new(|| include_str!("../base/NOCLAUSE.txt").lines().map(String::from).collect());
    todo.reverse();
    tr.at("Eq-trans", &l, &[("{α", t), ("{a", a), ("{b", b), ("{c", z), ("", p), ("", old)])
    tr.l.forget_data();
    tr.l.forget_data();
    tr.l.in_proof = false;
    tr.l.in_proof = false;
    tr.l.in_proof = true;
    tr.l.in_proof = true;
    tr.l.rec.both = Some((crate::base::item_name(item, "brec"), was, tr.l.rec.me.take()));
    tr.l.rec.me = None;
    tr.l.rec.on = false;
    tr.l.rec.on = was;
    tr.unbundle(r, want)
    vars.sort_by_key(|&x| tr.cx.level(x));
    while let Lam(d, b) = tr.cx.n(v) { let y = tr.cx.local((1 << 20) + ps.len() as u32, d, 0); ps.push(y); v = tr.cx.inst(b, &[y]) }
    while let Some(case) = todo.pop() {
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
    } else if let PK::Proof(s) = me.kinds[ys.len()] { tr.proof_arg(x, a, s) } else { tr.first_arg(x, a) }; ys.push(y); t = tr.cx.inst(b, &[x]); t = tr.cx.head_beta(t) }
    }) }));
    }).collect()
    });
    };
    };
#[derive(Clone)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! A definition by structural recursion as clauses, in place of brecOn; and its eq_def by the same cases.
/// A recursive call.
/// A term that Lean's unfolding has left of a function that is given by clauses, as a call of it.
/// Added to the place of a type, for its code.
/// By the same cases, a check that the library's function has each clause; with its result type.
/// c = c.nat, from the proof that Lean's value of c is c.nat.
/// idx: the indices of y's type, which are variables.
/// In a template @i is the binder i as it stands, and $ a variable of the pattern.
/// The argument that gets smaller, with the constructors of the patterns.
/// The body of the item as clauses. first: the signature is being made, and says nothing yet of the codes that are taken.
/// The cases of c at 'at', which are among the locals xs of a telescope with the signature sig; leaf makes each right side.
/// The local that stands for the function at its fixed parameters, and what each binder of a call is given.
/// The mark of a body that is clauses: an elim of this name, with the constructors for motives and a template for each case's head.
/// The path from the function to Lean's value, for a function that has a twin.
/// The proof a of p with variables for its recursive calls, so that it can be a lemma; then at the calls.
/// The proof of eq_def of a function that is given by clauses, exact and readable.
/// The variables of a clause's patterns, and its body. Where a pair stores its law in another form, the pattern binds that, and the body reads the law from it.
/// These keep Lean's form.
/// vars: the variables of the patterns, of rising levels; args: what stands for each binder of the telescope.
/// With the place of the argument that gets smaller.
const CODE: usize = 1000;
enum Pair { Both(E, E), /** the indices and the value */ At(Vec<E>), Stuck(E), No }
enum Step { Leaf(E), Split(E) }
fn cases(tr: &mut Tr, c: Name, ls: Ls, at: &[E], xs: &[E], sig: &Sig, all: bool, me: &mut dyn FnMut(&mut Tr, E, &[usize], usize) -> Option<()>, leaf: &mut dyn FnMut(&mut Tr, &[E], E) -> A) -> Option<A> {
fn lines(tr: &mut Tr, item: ItemId, sig: &Sig, xs: &[E], first: bool, at: Option<V>, check: Option<&mut A>) -> Option<A> {
fn split_at(tr: &mut Tr, case: &Case, y: E, idx: &[E], top: u32) -> Option<Vec<Case>> {
fn why<T>(line: u32) -> Option<T> { if logs("clauses") { eprintln!("  line {line}") } None }
impl Plan {
pub const CLAUSES: &str = "\u{1}clauses";
pub fn body(tr: &mut Tr, item: ItemId, sig: &Sig, xs: &[E], first: bool) -> Option<A> { lines(tr, item, sig, xs, first, None, None) }
pub fn bound(tr: &mut Tr, args: &[E], vs: &[E], body: A) -> (Vec<V>, A) {
pub fn call(tr: &mut Tr, xs: &[E], want: Want) -> A {
pub fn done(i: ItemId) -> bool { DONE.read().unwrap().contains(&i) }
pub fn eq_def(tr: &mut Tr, item: ItemId, sig: &Sig, xs: &[E], r: E) -> Option<(A, A)> {
pub fn fold(tr: &mut Tr, e: E) -> Option<E> { fold_at(tr, e).map(|r| r.0) }
pub fn fold_at(tr: &mut Tr, e: E) -> Option<(E, usize)> {
pub fn guarded(tr: &mut Tr, f: impl FnOnce(&mut Tr) -> Option<A>) -> Option<A> {
pub fn held(tr: &mut Tr, item: ItemId, sig: &Sig, xs: &[E]) -> (A, A) {
pub fn iota(cx: &mut Cx, d: &Rec, c: Name, ls: Ls, xs: &[E]) -> Option<E> {
pub fn mark(i: ItemId) { DONE.write().unwrap().insert(i); }
pub fn nat_eq(tr: &mut Tr, item: ItemId, r: E, old: A) -> A {
pub fn off(c: Name) -> bool {
pub fn over_calls(tr: &mut Tr, a: E, p: E, s: Sh) -> Option<A> {
pub fn pattern(tr: &mut Tr, e: E, vars: &mut Vec<E>, cons: &mut Vec<String>) -> Option<String> {
pub fn split(tr: &mut Tr, case: &Case, y: E, top: u32) -> Option<Vec<Case>> { split_at(tr, case, y, &[], top) }
pub fn to_brec(tr: &mut Tr, item: ItemId, sig: &Sig, xs: &[E], main: &Slot, r: E) -> Option<Slot> {
pub fn written(tr: &mut Tr, x: E, a: E) -> A {
pub struct Case { pub vars: Vec<E>, pub args: Vec<E> }
pub struct Me { pub x: E, head: A, args: Vec<(Mode, String, Result<A, usize>)>, n: usize, kinds: Vec<PK>, at: Option<A>, /** the indices come first */ k: usize }
static DONE: LazyLock<RwLock<Set<ItemId>>> = LazyLock::new(Default::default);
struct Plan { ind: Name, go: Option<Name>, /** the recursor at its parameters, motive and minor premises */ rec: E, me: E, n: usize, k: usize, pprod: Name }
use crate::env::*;
use crate::level::{self, ItemId};
use crate::out::*;
use crate::rec::ALT;
use crate::sig::*;
use crate::term::{N::*, *};
use crate::tr::*;
use crate::util::*;
use std::sync::{LazyLock, RwLock};
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
