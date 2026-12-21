


                                c.beta(xs[minor], &[&fs[..], &xs[n..]].concat())
                                let (f, ys) = c.spine(xs[major]);
                                let fs: Vec<E> = if c.head_const(f) == Some(ctors(s)[0]) && ys.len() == params + fields { ys[params..].to_vec() } else { (0..fields).map(|i| c.mk(Proj(s, i as u32, xs[major]))).collect() };
                                let Kind::Ctor { params, fields, .. } = decl(ctors(s)[0]).kind else { unreachable!() };
                            if more == 0 && r != v { r } else { *left += more; plain }
                            if xs.len() < n || a != b { *left += 1; plain } else {
                            let (n, z) = (major.max(minor) + 1, c.lzero());
                            let (v, mut more) = (c.beta(v, &xs), 0);
                            let [a, b] = [z, one].map(|l| { let x = c.mk(Sort(l)); xs.get(n - 3).map(|&m| { let m = c.beta(m, &[x]); c.head_beta(m) }) });
                            let one = c.lsucc(z);
                            let r = go(c, v, cases, &mut more, &mut Map::default());
                            let v = c.const_value(k, ls).unwrap();
                            }
                        _ => plain,
                        let (mut from, mut to) = (vec![f], vec![v]);
                        let at: Vec<E> = at.iter().map(|&a| cx.replace(a, &from, &to)).collect();
                        let b = cx.replace(b, &from, &to);
                        let ds = cx.copies(hang, &mut from, &mut to, level);
                        let h = self.dc(h, st);
                        let r = cx.new_minor(cs, &[fields, ws, &ds].concat(), &at, b, level + ds.len() as u32)?;
                        let xs: Vec<E> = xs.iter().map(|&x| self.dc(x, st)).collect();
                        self.apps(h, &xs)
                        Some(&Some((s, major, minor))) if c.made(s, h) => {
                        Some(cx.bind(Lam, &ds, r))
                        Some(None) if xs.len() >= env().binders(decl(k).ty).len() => {
                        }
                        }
                    *p = c.beta(v, &zs)
                    _ => plain,
                    Const(k, ls) => match cases.get(&k) {
                    for &g in fields { let t = self.local_type(g); if self.mentions(t, &hang) { hang.push(g) } }
                    if !fields.contains(&f) { return None }
                    if let (true, Some(n)) = (st.proofs, self.binder_name(e)) { st.names.insert(x, n); }
                    if let Some(r) = self.idle(h, &xs, st.proofs).or_else(|| self.direct_cases(h, &xs, st)) { self.dc(r, st) } else {
                    if zs.len() == 6 { r = c.call("Quot.rec", &ls, &zs) }
                    let (a, level) = (self.dc(a, st), self.next_level(st));
                    let (Const(_, ls), rec) = (c.n(h), named("Quot.rec")) else { unreachable!() };
                    let (h, mut zs) = c.spine(ys[4]);
                    let (h, xs) = self.spine(e);
                    let (h, zs) = c.spine(*p);
                    let b = self.abstr(b, &[x]);
                    let b = self.dc(b, st);
                    let b = self.kinst(b, &[x]);
                    let Const(k, ls) = c.n(h) else { unreachable!() };
                    let f = self.whnf(a);
                    let hang = &hang[1..];
                    let ls: Vec<L> = decl(rec).levels.iter().map(|u| c.lss[ls as usize][decl(mark).levels.iter().position(|v| v == u).unwrap()]).collect();
                    let m = self.bind(Lam, &[f], m);
                    let m = self.bind(Pi, hang, m);
                    let m = self.kbeta(cs.motive, at);
                    let mut hang = vec![f];
                    let r = self.split((*ty, *ls, ps), m, f, level, |cx, _, ws, v, level| {
                    let v = c.const_value(k, ls).unwrap();
                    let v = if let Let(_, v, _) = self.n(e) { self.dc(v, st) } else { 0 };
                    let x = if let Let(..) = self.n(e) { self.let_local(level, a, v, 0) } else { self.local(level, a, 0) };
                    return Some(self.apps(r, hang));
                    self.remk(e, match self.n(e) { Lam(..) => Lam(a, b), Pi(..) => Pi(a, b), _ => Let(a, v, b) })
                    st.ctx.pop();
                    st.ctx.push(x);
                    zs.push(xs[4]);
                    }
                    })?;
                    },
                _ => e,
                App(..) => {
                break;
                e = self.unfold(e, h)
                e = self.whc(e, false);
                for &f in &fields { let Lam(_, r) = self.n(old) else { break }; if let Some(n) = self.binder_name(old) { names.insert(f, n); } old = r }
                for (x, a, b) in [("rec", 2, 1), ("casesOn", 1, 2), ("recOn", 1, 2)] { if let Some(k) = find(&format!("{}.{x}", show(s))) { m.insert(k, Some((s, i.params + a, i.params + b))); } }
                if !(ci(d).kind == CK::Def && (confusion(d) || decl(d).aux_rec || casts().contains_key(&d) || !written && show(d) == "id")) { return Some(e) }
                if attempt(|| self.check_against(p, v)).is_err() { r = w; CHANGED.lock().unwrap().push((c, "statement")) }
                if ci(d).kind == CK::Rec { return None }
                if l == l2 && ys.len() == 6 && c.is(l, "Quot.lift") && ys[5] == xs[4] && c.head_const(ys[4]) == Some(mark) {
                if let Some(&r) = st.has.get(&e) { return r }
                if let Some(p) = ys.get_mut(4).filter(|p| c.head_const(**p).is_some_and(|k| k != mark && matches!(decl(k).kind, Kind::Thm(_)))) {
                Lam(a, b) | Pi(a, b) | Let(a, _, b) => {
                let (l, l2) = (*c.spine(xs[1]).1.last().unwrap(), *c.spine(xs[3]).1.last().unwrap());
                let (mut old, mut names) = (minor, Map::default());
                let a = self.general(a, level, g);
                let b = self.abstr(b, &[x]);
                let b = self.general(b, level + 1, g);
                let b = self.kinst(b, &[x]);
                let Const(d, _) = self.n(h) else { return Some(e) };
                let h = go(c, h, cases, left, seen);
                let h = self.head(e);
                let Kind::Ind(i) = &decl(s).kind else { unreachable!() };
                let l = self.ls(ls);
                let mut r = false;
                let mut ys = c.spine(l).1;
                let p = self.import(*p, &decl(c).levels, &l);
                let plain = c.apps(h, &xs);
                let x = self.local(level, a, 0);
                let xs: Vec<E> = xs.iter().map(|&x| go(c, x, cases, left, seen)).collect();
                match c.n(h) {
                None => {
                Proj(s, i, x) => { let x = self.dc(x, st); self.mk(Proj(s, i, x)) }
                r
                self.n(e).map(|x, _| { r = r || self.has_cast(x, st); x });
                self.name_binders(made, &fields, &names)
                self.remk(e, if let Lam(..) = self.n(e) { Lam(a, b) } else { Pi(a, b) })
                Some((d, _, _, ws)) if d == *c => todo.extend(zs.iter().zip(ws).rev()),
                Some(_) => return Some(if self.is_zero(cs.level) { self.call("True.intro", &[], &[]) } else { self.call("PUnit.unit", &[cs.level], &[]) }),
                st.has.insert(e, r);
                }
                }
                }
                }
                }
                }
            (self.head_const(self.local_type(x))?, ys.len())
            // the proofs inside may speak of the old body
            // the result is the motive at the indices and the major premise
            _ => e,
            _ => false,
            App(..) => { let (f, xs) = self.spine(e); let xs: Vec<E> = xs.iter().map(|&x| self.general(x, level, g)).collect(); self.apps(f, &xs) }
            App(..) | Lam(..) | Pi(..) | Let(..) | Proj(..) => {
            b = r
            Const(c, _) => casts().contains_key(&c) || confusion(c),
            e = self.kinst(r, &[refl])
            for &s in all.iter().filter(|&&s| crate::base::made(s).is_some() && !crate::base::view(s)) {
            for _ in ps { let Pi(_, r) = self.n(t) else { return None }; t = r }
            if !(self.is(t, "Eq") && a.len() == 3 || self.is(t, "HEq") && a.len() == 4) || !(0..n).any(|i| a[1] == args[i] && a[a.len() - 1] == own[i]) { return None }
            if d == c { return cx.new_motive(cs, &vals, todo.iter().cloned().chain(zs.iter().cloned().zip(ws.iter().copied()).rev()).collect(), from, to, level) }
            if j < n - 1 { return self.new_motive(cs, &with(vals, &cs.own[j..=j]), vec![(cs.ixs[j].clone(), cs.own[j])], from, to, level) }
            if let (None, Kind::Thm(p)) = (ty, &decl(c).kind) {
            if let LetLocal(_, _, v) = self.n(y) { let v = self.lets[v as usize].0; if self.mentions(v, &all) || self.mentions(t, &all) { return None } }
            if let Some(&r) = seen.get(&e) { return r }
            if let Some(&r) = seen.get(&e) { return r }
            if self.general(t, level, g) != t { self.give_way(e, g); r = g.done[&e] }
            if self.mentions(a, vars) || !plain && j + 1 < n && self.level(a) >= base { return None }
            if self.mentions(t, &all) { hang.push(y); all.push(y) }
            if st.proofs {
            if st.proofs { self.name_binders(b, &used, &st.names) }
            if vars.contains(&y) { continue }
            if w == v || ty.is_none() && !st.fired { break }
            if xs.len() == 6 && c.is(r, "Eq.rec") && c.is(xs[1], "PSigma.fst") && c.is(xs[3], "PSigma.snd") {
            Lam(a, b) | Pi(a, b) => {
            let (_, a) = self.spine(t);
            let (_, at) = self.spine(at);
            let (_, xs) = c.spine(r);
            let (all, mut m) = (crate::items::all_constants(), Map::default());
            let (fields, at) = self.open_pis(a, base + 1, usize::MAX);
            let (h, xs) = c.spine(e);
            let (mut from, mut to) = (with(from, &[major]), with(to, &[x]));
            let (q, a) = self.spine(d);
            let (ws, _) = self.open_pis(t, level, usize::MAX);
            let (ys, r) = self.open_pis(t, 1, usize::MAX);
            let a = self.kinst(a, &own);
            let a = self.kinst(a, &ys);
            let b = f(self, c, &ws, v, level + ws.len() as u32)?;
            let b = self.kbeta(minor, &fields);
            let b = self.new_minor(&cs, &fields, &at, b, base + 1 + fields.len() as u32)?;
            let Const(_, l) = self.n(q) else { return None };
            let ds = self.copies(&cs.used, &mut from, &mut to, level + 1);
            let g = self.bind(Pi, &ds, g);
            let g = self.replace(cs.goal, &from, &to);
            let h = self.mk(Const(c, ls));
            let Ix::Con(c, ty, ls, ps, zs) = ix else { let Ix::Var(z) = ix else { unreachable!() }; from.push(*z); to.push(a); continue };
            let Ix::Var(major) = cs.ixs[j] else { unreachable!() };
            let l = self.ls(l);
            let Lam(a, r) = self.n(b) else { return None };
            let made = self.bind(Lam, &fields, b);
            let more: Vec<Name> = all.iter().copied().filter(|&k| decl(k).matcher && matches!(decl(k).kind, Kind::Def(v, _) if env().names_any(v, |x| m.contains_key(&x)))).collect();
            let mut e = self.apps(h, xs);
            let mut r = c.remk(e, n);
            let mut st = St { cases, ..St::default() };
            let mut t = self.const_type(c, ls);
            let n = c.n(e).map(|x, _| go(c, x, mark, seen));
            let none = self.levels(&[]);
            let ok = attempt(|| { self.check_against(w, ty.unwrap()); let t = self.take(old.0); self.hard_kinds(t) & if boxes() { 7 } else { 15 } == 0 });   // the seal casts where a box opens
            let Pi(a, r) = self.n(t) else { return None };
            let Pi(d, r) = self.n(e) else { return None };
            let r = if xs.is_empty() { let n = c.n(e).map(|x, _| go(c, x, cases, left, seen)); c.remk(e, n) } else {
            let refl = self.call(if a.len() == 3 { "Eq.refl" } else { "HEq.refl" }, &l, &a[..2]);
            let t = self.const_type(c, ls);
            let t = self.infer(e);
            let t = self.kbeta(cs.fam, vals);
            let t = self.kinst(t, ps);
            let t = self.local_type(d);
            let t = self.local_type(eqs[j]);
            let t = self.local_type(y);
            let t = self.replace(t, xs, ys);
            let unit = if cx.is_zero(cs.level) { cx.call("True", &[], &[]) } else { cx.call("PUnit", &[cs.level], &[]) };
            let v = self.apps(h, ps);
            let v = self.apps(v, &ws);
            let vals: Vec<E> = vals.iter().map(|&a| cx.subst(a, &[w], &[v])).collect();
            let w = self.dc(v, &mut st);
            let x = *self.spine(r).1.last()?;
            let x = self.local(level, t, 0);
            let y = self.local(level + k as u32, t, 0);
            Let(..) => { let b = self.zeta(e); self.general(b, level, g) }
            loop {
            m
            m.extend(more.into_iter().map(|k| (k, None)));
            match ok { Ok(true) => { r = w; CHANGED.lock().unwrap().push((c, if st.fired { "body: case analysis" } else { "body: idle cast" })); break } Err(f) if f.kind == "steps" => std::panic::resume_unwind(Box::new(f)), _ => {} }
            match self.as_con(a) {
            match self.n(e) {
            out.push(made);
            out.push(self.bind(Lam, &ws, b))
            own.push(self.local(base + j as u32, a, 0));
            Proj(s, i, x) => { let x = self.general(x, level, g); self.mk(Proj(s, i, x)) }
            r
            r
            refls.push(refl);
            return Some(match self.nats[i as usize].pred() { None => (known().zero, none, vec![], vec![]), Some(q) => (known().succ, none, vec![], vec![self.nat(q)]) });
            return Some(self.bind(Lam, &[x], g));
            seen.insert(e, r);
            seen.insert(e, r);
            self.drop_to(old.0);
            self.k.mode = 0; self.k.eager = false;
            Some(over(cx, &vals, Lam, unit))
            t = r
            xs.push(d); ys.push(y);
            y
            ys.push(minor);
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
        (k.eager, k.mode, k.proofs, k.minimize) = (old.1, old.2, old.3, old.4);
        (xs.len() == params + fields).then(|| (c, ls, xs[..params].to_vec(), xs[params..].iter().map(|&z| { let w = self.whnf(z); if let Local(..) = self.n(w) { w } else { z } }).collect()))
        (xs.len() >= n && self.bounded(100_000, |c| c.in_mode(SOFT, |c| c.deq(xs[a], xs[b]))) == Some(true)).then(|| self.kbeta(xs[x], &xs[n..]))
        // the minor premises, read off the type at a variable for the motive
        // the variables that hang on those taken apart, and are used
        /// the structure, the places of the major and the minor premise; a matcher has none
        cs.motive = motive;
        ds.iter().enumerate().map(|(k, &d)| {
        fn go(c: &mut Cx, e: E, cases: &Map<Name, Option<(Name, usize, usize)>>, left: &mut u32, seen: &mut Map<E, E>) -> E {
        fn go(c: &mut Cx, e: E, mark: Name, seen: &mut Map<E, E>) -> E {
        for &a in args { ixs.push(self.pattern(a, true, !st.proofs, &mut vars, &mut terms)?) }
        for &c in ctors(j) {
        for &minor in minors {
        for &x in args { let Pi(_, r) = self.n(t) else { return None }; t = r; ys.push(x) }
        for &x in vars { let t = self.local_type(x); if self.mentions(t, &hang) { return None } }
        for &y in hang.iter().rev() { if users.clone().iter().any(|&u| self.mentions(u, &[y])) { used.insert(0, y); users.push(self.local_type(y)) } }
        for _ in 0..n {
        for _ in 0..p { let Pi(_, r) = self.n(t) else { return None }; t = r }
        for cases in [true, false] {
        for j in 0..n {
        for j in 0..n {
        for t in terms { if !g.from.contains(&t) { self.give_way(t, &mut g) } }
        for x in xs { let (Lam(_, b) | Pi(_, b)) = self.n(e) else { return }; if let Some(&n) = names.get(x) { self.named.entry(e).or_insert(n); } e = b }
        for y in st.ctx.clone() {
        for y in to.iter().copied().chain(todo.iter().map(|x| x.1)) { let t = self.local_type(y); if self.mentions(t, &[w]) { return None } }
        g.done.insert(e, r);
        g.from.push(e); g.to.push(y); g.done.insert(e, y);
        go(self, e, cases, &mut 0, &mut Map::default())
        if !crate::base::twins() { return e }
        if !matches!(ixs[n - 1], Ix::Var(_)) || !(0..vars.len()).all(|j| matches!(self.n(vars[j]), Local(..)) && !vars[..j].contains(&vars[j])) { return None }
        if !names(c, raw, 0, |k| casts().contains_key(&k)) || casts().contains_key(&c) || confusion(c) || show(c).ends_with(KEEP) { return v }
        if !names(c, raw, 1, |k| k == indep) || show(c).starts_with("Quot.") { return e }
        if !self.has_cast(e, st) { return e }
        if !st.cases || !decl(c).aux_rec && !sparse { return None }
        if !terms.is_empty() { return self.generalized(h, xs, terms, args[n - 1], st) }
        if !top && !wide { return None }
        if cases.contains_key(&c) || !env().names_any(raw, |k| cases.contains_key(&k)) { return e }
        if confusion(c) {
        if decl(c).levels.len() > decl(i).levels.len() { levels[0] = level }
        if eqs.len() != n || self.level(goal) >= base { return None }
        if g.to.len() >= 64 { return None }
        if let Local(..) = self.n(a) { vars.push(a); return Some(Ix::Var(a)) }
        if let Nat(i) = self.n(w) {
        if let Some(&r) = g.done.get(&e) { return r }
        if let Some(&r) = st.done.get(&e) { return r }
        if n == 1 && st.proofs || xs.len() < p + 1 + 2 * n + k || decl(c).levels.len() == decl(i).levels.len() && !st.proofs { return None }
        if r != e { CHANGED.lock().unwrap().push((c, what)) }
        if r == e && self.level(e) > 0 && self.level(e) < g.base && matches!(self.n(e), App(..) | Local(..)) {
        if st.fired { r } else { e }
        if st.proofs { self.name_binders(motive, &[args, &used].concat(), &st.names) }
        if written { return (xs.len() >= n && xs[a] == xs[b]).then(|| self.kbeta(xs[x], &xs[n..])) }
        if xs[..p].iter().any(|&x| self.mentions(x, vars)) { return None }
        k.trail.truncate(old.0);
        let &(a, b, x, n) = casts().get(&c)?;
        let (args, minors, base) = (&xs[p + 1..p + 1 + n], &xs[p + 1 + n..p + 1 + n + k], self.next_level(st));
        let (b, mut e, mut refls) = (self.replace(b, &from, &to), self.replace(e, &from, &to), vec![]);
        let (eqs, goal) = self.open_pis(b, base + n as u32, n);
        let (h, xs) = self.spine(w);
        let (i, all) = if !sparse { (find(show(c).strip_suffix(".casesOn")?)?, 0) } else {
        let (j, n) = (vals.len(), cs.own.len());
        let (mut from, mut to, n) = (vec![], vec![], at.len());
        let (mut hang, mut all) = (vec![], vars.to_vec());
        let (mut ixs, mut vars, mut terms) = (vec![], vec![], vec![]);
        let (mut own, mut b) = (vec![], xs[p]);
        let (mut used, mut users) = (vec![], minors.to_vec());
        let (p, n) = (ind.params, ind.indices + 1);
        let (xs, ys): (Vec<E>, Vec<E>) = p.into_iter().unzip();
        let a = self.kinst(a, &ys);
        let b = self.kbeta(b, &refls);
        let b = self.kinst(b, &own);
        let cases = CASES.get_or_init(|| {
        let con = self.as_con(a).filter(|x| matches!(decl(x.0).kind, Kind::Ctor { ind: j, .. } if matches!(&decl(j).kind, Kind::Ind(Ind { indices: 0, .. }))));
        let Const(c, _) = self.n(h) else { return None };
        let Const(c, ls) = self.n(h) else { return None };
        let Const(c, ls) = self.n(h) else { return None };
        let ds = self.copies(&cs.used, &mut from, &mut to, level);
        let e = self.apps(h, &ys);
        let e = self.by_fields(c, raw, e);
        let e = self.kbeta(cs.old, at);
        let fam = self.bind(Lam, &own[..n - 1], fam);
        let fam = self.local_type(own[n - 1]);
        let g = self.bind(Pi, &used, goal);
        let g = self.kbeta(g, &own[n - 1..]);
        let g = self.new_motive(&cs, &[], vec![], &[], &[], base + n as u32)?;
        let h = self.konst(c, &levels);
        let h = self.konst(find(&format!("{}.casesOn", show(j)))?, &levels);
        let Ix::Con(c, ty, ls, ps, zs) = ix else { let Ix::Var(z) = ix else { unreachable!() }; return self.new_motive(cs, vals, todo, &with(from, &[z]), &with(to, &[w]), level) };
        let k = &mut self.k;
        let k = &mut self.k;
        let k = if sparse { all - p - 1 - n } else { ind.ctors.len() };
        let Kind::Ctor { ind: j, .. } = decl(c).kind else { unreachable!() };
        let Kind::Ctor { params, fields, .. } = decl(c).kind else { return None };
        let Kind::Ind(ind) = &decl(i).kind else { return None };
        let level = self.sort_of(g);
        let Local(..) = self.n(major) else { return None };
        let m = over(self, vals, Pi, s);
        let m = self.bind(Lam, &[w], m);
        let motive = self.bind(Lam, &own, g);
        let mut cs = Cases { ixs, own: own.clone(), fam, goal, used: used.clone(), level, old: xs[p], motive: 0 };
        let mut g = Gen { from: vec![], to: vec![], base: self.next_level(st), done: Map::default() };
        let mut levels = self.ls(ls);
        let mut levels = vec![self.sort_of(result)];
        let mut out = ps.to_vec();
        let mut out = xs[..p].to_vec();
        let mut p: Vec<(E, E)> = xs.iter().copied().zip(ys.iter().copied()).collect();
        let mut r = match self.n(e) {
        let mut r = v;
        let mut st = St { cases: true, proofs: true, ctx: ctx.to_vec(), names, ..St::default() };
        let mut t = self.const_type(c, ls);
        let mut todo: Vec<(&Ix, E)> = cs.ixs.iter().zip(at.iter().copied()).rev().collect();
        let mut ys = xs[..p].to_vec();
        let n = st.ctx.len();
        let old = (k.trail.len(), std::mem::take(&mut k.eager), std::mem::take(&mut k.mode), k.proofs, std::mem::take(&mut k.minimize));
        let over = |c: &mut Cx, vals: &[E], make: fn(E, E) -> N, b: E| { let t = c.kbeta(cs.fam, &with(vals, &cs.own[j..n - 1])); c.mk(make(t, b)) };
        let Pi(a, r) = self.n(t) else { return None };
        let plain = ixs.iter().all(|x| matches!(x, Ix::Var(_)));
        let r = go(self, e, mark, &mut Map::default());
        let r = if attempt(|| self.check(e)).is_ok() { self.direct_cases(h, &ys, st) } else { None };
        let r = if self.is_proof(e) != st.proofs { e } else {
        let r = self.quiet(|c| c.dc(e, &mut st));
        let result = self.kbeta(m, &[x]);
        let s = self.mk(Sort(cs.level));
        let Some((c, ls, ps, zs)) = con else { if !wide { return None } terms.push(a); return Some(Ix::Var(a)) };
        let Some((ix, w)) = todo.pop() else {
        let Some((mark, indep)) = *MARK.get_or_init(|| find("Quot.indepCoherent").zip(find("Quot.indep"))) else { return e };
        let sparse = !st.proofs && show(c).contains("._sparseCasesOn");
        let t = self.general(t, g.base + 64, g);
        let t = self.infer(e);
        let vars = &vars[..];
        let w = self.whnf(e);
        let with = |xs: &[E], ys: &[E]| [xs, ys].concat();
        let y = self.local(g.base + g.to.len() as u32, t, 0);
        let ys: Vec<E> = xs.iter().map(|&x| self.general(x, g.base + 64, &mut g)).collect();
        let zs = zs.into_iter().map(|z| self.pattern(z, false, wide, vars, terms)).collect::<Option<_>>()?;
        levels.extend(self.ls(ls));
        match self.n(e) {
        out.extend(&used);
        out.extend(&xs[p + 1 + 2 * n + k..]);
        out.extend([m, x]);
        out.extend(args);
        out.push(motive);
        p.sort_by_key(|p| self.level(p.0));
        r
        r
        r
        r
        self.split((ty, ls, &ps), m, w, level, |cx, d, ws, v, level| {
        self.subst(e, &xs, &ys)
        Some(Ix::Con(c, j, ls, ps, zs))
        Some(self.apps(h, &out))
        Some(self.apps(h, &out))
        Some(self.bind(Lam, &ds, b))
        Some(self.replace(r?, &g.to, &g.from))
        st.ctx.extend(&g.to);
        st.ctx.truncate(n);
        st.done.insert(e, r);
        st.fired = true;
        static CASES: OnceLock<Map<Name, Option<(Name, usize, usize)>>> = OnceLock::new();
        static MARK: OnceLock<Option<(Name, Name)>> = OnceLock::new();
        t = r;
        users.push(goal);
        while let Some((ix, a)) = todo.pop() {
        ys.push(self.local(base, a, 0));
        }
        }
        }
        }
        }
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
        }).collect()
        });
        };
        };
        };
        };
    ("cast", 0, 1, 3, 4), ("Eq.mp", 0, 1, 3, 4), ("Eq.mpr", 0, 1, 3, 4)];
    /// A case analysis on a structure whose twin has no η, at a motive that does not name it, goes by the fields.
    /// A proof with its case analyses at variable indices made direct. ctx: the variables in scope, by level, with their names.
    /// An index as constructors over variables; what is neither goes to terms.
    /// Copies of the locals ds from this level on, with ys for xs in their types; both lists grow.
    /// e with ys for the locals xs, in any order.
    /// I.casesOn (fun is' x' => is = is' → x ≍ x' → G) is x minors rfl … as I.casesOn (fun is x => G) is x minors'.
    /// J.casesOn on x into the motive m, with a branch made for each constructor from its fields and its application.
    /// Lean's body of Quot.rec, where a term has it written out, as Quot.rec, which base makes primitive.
    /// The case analysis with variables for the terms among its indices, and for all whose types hang on them.
    /// The constructor, levels, parameters and fields of what e reduces to.
    /// The family of goals over the major premise, at these values of the first indices; todo: their parts that are still to be taken apart.
    /// The old minor premise b at the fields of its constructor, whose indices and application are 'at'.
    /// v is the value of the definition c, or with no ty the type of a theorem, which changes only if it repeats a changed body.
    C.get_or_init(|| CASTS.iter().filter_map(|&(s, a, b, x, n)| Some((find(s)?, (a, b, x, n)))).collect())
    fn as_con(&mut self, e: E) -> Option<(Name, Ls, Vec<E>, Vec<E>)> {
    fn by_fields(&mut self, c: Name, raw: Raw, e: E) -> E {
    fn copies(&mut self, ds: &[E], xs: &mut Vec<E>, ys: &mut Vec<E>, level: u32) -> Vec<E> {
    fn dc(&mut self, e: E, st: &mut St) -> E {
    fn direct_cases(&mut self, h: E, xs: &[E], st: &mut St) -> Option<E> {
    fn general(&mut self, e: E, level: u32, g: &mut Gen) -> E {
    fn generalized(&mut self, h: E, xs: &[E], terms: Vec<E>, major: E, st: &mut St) -> Option<E> {
    fn give_way(&mut self, e: E, g: &mut Gen) {
    fn has_cast(&self, e: E, st: &mut St) -> bool {
    fn idle(&mut self, h: E, xs: &[E], written: bool) -> Option<E> {
    fn mentions(&mut self, e: E, xs: &[E]) -> bool { if self.k.minimize { self.k.steps += 200; self.tick() } let mut s = xs.to_vec(); s.sort_by_key(|&x| self.level(x)); self.abstr(e, &s) != e }
    fn name_binders(&mut self, mut e: E, xs: &[E], names: &Map<E, Name>) {
    fn new_minor(&mut self, cs: &Cases, fields: &[E], at: &[E], b: E, level: u32) -> Option<E> {
    fn new_motive(&mut self, cs: &Cases, vals: &[E], mut todo: Vec<(Ix, E)>, from: &[E], to: &[E], level: u32) -> Option<E> {
    fn next_level(&self, st: &St) -> u32 { st.ctx.last().map_or(0, |&x| self.level(x)) + 1 }
    fn pattern(&mut self, a: E, top: bool, wide: bool, vars: &mut Vec<E>, terms: &mut Vec<E>) -> Option<Ix> {
    fn replace(&mut self, e: E, xs: &[E], ys: &[E]) -> E {
    fn split(&mut self, (j, ls, ps): (Name, Ls, &[E]), m: E, x: E, level: u32, mut f: impl FnMut(&mut Cx, Name, &[E], E, u32) -> Option<E>) -> Option<E> {
    if raw != decl(c).ty && !matches!(decl(c).kind, Kind::Def(v, _) | Kind::Thm(v) | Kind::Opaque(v) if v == raw) { return env().names_any(raw, test) }
    if x.load(Relaxed) >> at & 1 == 0 { x.fetch_or((1 | (env().names_any(raw, test) as u8) << 1) << at, Relaxed); }
    let (at, x) = (4 * which + 2 * (raw == decl(c).ty) as u8, &KNOWN[c as usize]);
    let mut v = CHANGED.lock().unwrap().clone();
    proofs: bool, names: Map<E, Name> }
    pub(crate) fn decast(&mut self, c: Name, ls: Ls, ty: Option<E>, raw: Raw, v: E) -> E {
    pub(crate) fn direct_proof(&mut self, e: E, ctx: &[E], names: Map<E, Name>) -> E {
    pub(crate) fn refold(&mut self, c: Name, raw: Raw, e: E, what: &'static str) -> E {
    static C: OnceLock<Map<Name, (usize, usize, usize, usize)>> = OnceLock::new();
    static KNOWN: std::sync::LazyLock<Vec<AtomicU8>> = std::sync::LazyLock::new(|| env().names.iter().map(|_| AtomicU8::new(0)).collect());
    use std::sync::atomic::{AtomicU8, Ordering::Relaxed};
    v.iter().map(|&(c, what)| format!("{}\t{}\t{what}\n", show(c), env().modules[decl(c).module as usize].name)).collect()
    v.sort(); v.dedup();
    x.load(Relaxed) >> at & 2 != 0
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
#[derive(Clone)]
#[derive(Default)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! on a variable of an indexed family, at indices that are variables or constructors on variables, through equations. The new body converts with the old at constructors.
//! Takes casts out of the bodies of definitions, where Lean's K makes them idle: a cast whose two ends convert, and a case analysis
/// A proof of Mathlib's repeats the body of this.
/// An index of the family at a case analysis: a variable, or a constructor (of this type, at these levels and parameters) on variables.
/// names_any on the type or the value of c, asked once for each of two tests.
/// Terms that give way to variables, and where these begin.
/// The declarations changed so far, a line each: name, module, what.
/// The places of the two ends and of what is cast, and the number of arguments.
const CASTS: [(&str, usize, usize, usize, usize); 7] = [("Eq.rec", 1, 4, 3, 6), ("Eq.ndrec", 1, 4, 3, 6), ("Eq.recOn", 1, 3, 5, 6), ("Eq.casesOn", 1, 3, 5, 6),
const KEEP: &str = "SimpleGraph.ConnectedComponent.walk_toSimpleGraph._unary";
enum Ix { Var(E), Con(Name, Name, Ls, Vec<E>, Vec<Ix>) }
fn casts() -> &'static Map<Name, (usize, usize, usize, usize)> {
fn confusion(c: Name) -> bool { decl(c).no_confusion || show(c).ends_with(".noConfusion") }
fn ctors(j: Name) -> &'static [Name] { if let Kind::Ind(i) = &decl(j).kind { &i.ctors } else { unreachable!() } }
fn names(c: Name, raw: Raw, which: u8, test: impl Fn(Name) -> bool) -> bool {
impl Cx {
pub fn changed() -> String {
static CHANGED: std::sync::Mutex<Vec<(Name, &str)>> = std::sync::Mutex::new(vec![]);
struct Cases { ixs: Vec<Ix>, own: Vec<E>, fam: E, goal: E, used: Vec<E>, level: L, old: E, motive: E }
struct Gen { from: Vec<E>, to: Vec<E>, base: u32, done: Map<E, E> }
struct St { has: Map<E, bool>, done: Map<E, E>, ctx: Vec<E>, cases: bool, fired: bool, /// prune.rs: in a proof, with the names of the variables
use crate::env::*;
use crate::kernel::*;
use crate::term::*;
use crate::term::N::*;
use crate::util::*;
use std::sync::OnceLock;
}
}
}
}
