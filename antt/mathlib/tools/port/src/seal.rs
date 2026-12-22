



                                (f, t) = self.expose(f, t, |c, w| matches!(c.n(w), Pi(..)));
                                t = self.cx.inst(t, &done); done.clear();
                            f = self.cx.app(f, y); done.push(y); t = b
                            if !matches!(self.cx.n(t), Pi(..)) {
                            let d = self.cx.inst(d, &done);
                            let Pi(d, b) = self.cx.n(t) else { crate::fail!("seal", "no function") };
                            let y = self.chk(x, d);
                            }
                        f
                        for x in xs {
                        let (mut t, mut done) = (self.cx.infer(f), vec![]);
                        let mut f = self.inf(h);
                        }
                    (v2 != v).then(|| s.cx.export(v2, &env().binders(raw), &mut vec![], false))
                    _ => {
                    Const(c, _) if self.bare && self.barer(c, &xs).is_some() => { let r = self.barer(c, &xs).unwrap(); self.casts += 1; self.inf(r) }
                    Const(k, _) if self.collapse(k, &xs).is_some() => { let ys = self.collapse(k, &xs).unwrap(); let r = self.cx.apps(h, &ys); self.casts += 1; self.inf(r) }
                    Const(k, _) if self.left_type(k, &xs).is_some() => { let t = self.left_type(k, &xs).unwrap(); let ys = [t, self.inf(xs[1]), self.chk(xs[2], t)]; self.casts += 1; self.cx.apps(h, &ys) }
                    if s.bare || s.only { s.forget() }
                    if std::mem::take(&mut s.bare) { s.forget() }
                    if std::mem::take(&mut s.only) { s.forget() }
                    Lam(a, _) if !(self.inside && self.cx.is_prop(a)) => { let r = self.cx.beta(h, if self.inside { &xs[..1] } else { &xs }); let r = self.cx.apps(r, if self.inside { &xs[1..] } else { &[] }); self.inf(r) }
                    let (p, pt) = (self.cx.mk(Proj(s, at, a)), self.cx.field_type(f, at, a));
                    let at = (n - ps.len()) as u32;
                    let f = cx.konst(c, &ls);
                    let ls: Vec<L> = levels.iter().map(|&p| cx.lmk(LN::Param(p))).collect();
                    let mut r = t2;
                    let raw = *env().before.get(&(c, true)).unwrap_or(&raw);
                    let Some(c) = names.iter().find(mine).and_then(|n| find(n)).filter(|&c| decl(c).module < at) else { return a };
                    let v = s.cx.decast(c, ls, Some(t), raw, v);
                    let v = s.cx.import(raw, &d.levels, &l);
                    let v = s.cx.refold(c, raw, v, "");
                    let v2 = s.chk(w, t2);
                    let w = if repaired { let t = s.cx.const_type(c, ls); s.cx.repair(v, Some(t)) } else { v };
                    Let(a, v, b) if !(self.inside && self.cx.is_prop(a)) => { let b = self.cx.inst(b, &[v]); let r = self.cx.beta(b, &xs); self.inf(r) }
                    return cx.apps(f, &[&xs[..], &[a]].concat());
                    s.bare = BARE.split(' ').any(|b| b == show(c)) || d.instance && s.cx.head_const(r).is_some_and(|h| matches!(show(h), "DFunLike" | "FunLike" | "EquivLike" | "SetLike"));
                    s.only = sealed(c);
                    self.cast(p, pt, d, if decl(s).class { fuel } else { fuel - 1 })
                    while let Pi(_, b) = s.cx.n(r) { r = b }
                    }
                // six digits of the hash may be another cast's
                _ => None,
                for i in 0..2 { let (p, pt, ty) = (self.cx.mk(Proj(c, i, a)), self.cx.field_type(f, i, a), self.cx.infer(u)); let Pi(d, _) = self.cx.n(ty) else { return a }; let z = self.proof_cast(p, pt, d, fuel - 1); zs.push(z); u = self.cx.app(u, z) }
                g.push((h, New { open, id, name, levels: (1..=levels.len()).map(|k| word(&format!("u_{k}"))).collect(), ty: t, val: v }));
                id
                id(self, p, r)
                if let Some(at) = self.wide {
                if let Some(n) = named { self.cx.binder.entry(r).or_insert(n); }
                if y == x { return a }
                Kind::Def(raw, _) if (!sealed(c) || boxes() && !env().casts.contains(&c)) && !s.cx.is_prop(t) => {
                let (b, b2) = (self.cx.inst(b, &[y]), self.cx.inst(b2, &[x]));
                let (b, b2, r) = (self.cx.inst(b, &[y]), self.cx.inst(b2, &[x]), self.cx.beta(a, &[y]));
                let (bt, body) = (self.cx.local_type(x), self.cx.abstr(r, &[x]));
                let (d, n) = (self.cx.inst(d, &ys), ys.len());
                let (h, xs) = self.cx.spine(e);
                let (k, u, v) = (self.cx.bind(Lam, &[x], y), self.cx.sort_of(xs[0]), self.cx.sort_of(ys[0]));
                let (l, m) = (self.cx.beta(k, &xs[1..2]), self.cx.beta(k, &xs[2..3]));
                let (mut u, mut zs) = (self.cx.call(k, &[], &ys), vec![]);
                let (ty, val) = (cx.bind(Pi, &ys, b), cx.bind(Lam, &ys, y));
                let (ty, val) = (cx.export(ty, &bs, &mut vec![], false), cx.export(val, &bs, &mut vec![], false));
                let (u, v) = (self.cx.sort_of(xs[0]), self.cx.sort_of(ys[0]));
                let a = self.along(a, &fs[1..=i]);
                let a = self.ty(a);
                let a = self.ty(a);
                let b = if lam { self.inf(b) } else { self.ty(b) };
                let b = self.chk(b, b2);
                let b = self.cx.inst(b, &[x]);
                let free = |n: &&String| find(n).is_none() && g.iter().all(|x| x.1.name != **n);
                let hx = self.fresh(px, &[a, f, t, x]);
                let id = find(&name).unwrap_or_else(|| named(&format!("{pool}{}", g.len())));
                let k = if show(c) == "And" { "And.intro" } else { "Iff.intro" };
                let lam = matches!(self.cx.n(e), Lam(..));
                let mine = |n: &&String| find(n).is_some_and(|c| cx.shape_hash(env().cells(*env().before.get(&(c, false)).unwrap_or(&decl(c).ty))) ^ open as u64 == h);
                let name = names.iter().find(|n| GIVEN.contains(n.as_str()) && (mine(n) || free(n))).or(names.iter().find(mine)).or(names.iter().find(free)).unwrap().clone();
                let named = self.cx.binder.get(&t).copied();
                let names: Vec<String> = (0..6).map(|k| format!("{}.{}_{:06x}", heads.map_or("TrSeal", |c| show(c)), if open { "via" } else { "cast" }, h >> 8 * k & 0xffffff)).collect();
                let other = !(self.inside && !self.only && self.cx.is_prop(a)) && self.needs(a2, a);
                let p = self.cx.call("Eq", &[v], &[ys[0], l, m]);
                let px = self.cx.beta(xs[1], &[x]);
                let qy = self.cx.beta(ys[1], &[y]);
                let r = self.cast(r, b, b2, fuel - 1);
                let r = self.cx.bind(Lam, &[x, hx], r);
                let r = self.cx.call("congrArg", &[u, v], &[xs[0], ys[0], xs[1], xs[2], k, a]);
                let r = self.cx.call("Exists.intro", &[v], &[ys[0], ys[1], y, z]);
                let r = self.cx.mk(Lam(bt, body));
                let r = self.declared(whole, fs[i].1, ts[j].1, true);
                let x = if self.cx.is_proof(x) { x } else { let t = self.cx.infer(x); self.expose(x, t, |c, w| c.head_const(w) == Some(s)).0 };
                let x = self.fresh(a, &[e]);
                let x = self.fresh(d2, &[a, f, t]);
                let x = self.fresh(if other { a2 } else { a }, &[e, w]);
                let x = self.fresh(xs[0], &[a, f, t]);
                let x = self.fresh(xs[0], &[a, f, t]);
                let x = self.inf(x);
                let y = cx.local(xs.len() as u32 + 1, a, 0);
                let y = if built.is_some() { self.chk(xs[n], d) } else {
                let y = if other { self.casts += 1; self.cast(x, a2, a, 5) } else { x };
                let y = if self.cx.is_prop(xs[0]) { self.proof_cast(x, xs[0], ys[0], fuel - 1) } else if self.needs(xs[0], ys[0]) { self.cast(x, xs[0], ys[0], 5) } else { x };
                let y = self.cast(x, d2, d, fuel - 1);
                let y = self.cast(x, xs[0], ys[0], 5);
                let ys = [&xs[..], &[y]].concat();
                let z = self.proof_cast(hx, px, qy, fuel - 1);
                match self.cx.n(h) {
                out.add(0, &format!("{}.{s}", show(c)), &decl(c).levels, &ty, &val, &|n| show(n).to_string());
                return if r == whole { a } else { self.back(r, &ts[1..=j]) };
                return self.back(r, &ts[1..=j]);
                return self.close(e, true, x, b);
                self.casts += 1;
                self.close(e, lam, x, b)
                self.cx.call("Exists.elim", &[u], &[xs[0], xs[1], t, a, r])
                self.cx.mk(Proj(s, i, x))
                u
                ys.push(y); u = b
                }
                }
                }
                };
            "And" | "Iff" => {
            "Eq" if self.needs(xs[0], ys[0]) => {
            "Exists" => {
            (self.cx.k.limit, self.cx.k.mode) = (limit, 0);
            (ty, val)
            // before the rounds agree, a proof may meet terms with no casts, at a high price
            // once the rounds agree (TR_NAMED), an outermost structure is named too
            _ => a,
            _ => {
            bs.push((env().ids["x"], Bi::Explicit));
            cx.begin(5_000_000);
            Err(f) => { eprintln!("seal {}: {} {}", show(c), f.kind, f.msg.chars().take(200).collect::<String>()); *s = make() }
            for (s, a, b) in [("wrap", open, shut), ("unwrap", shut, open)] {
            for _ in 0..ps.len() { let Pi(_, b) = self.cx.n(u) else { unreachable!() }; u = b }
            for s in &ch[1..=i] { f = self.cx.app(s.0, f); self.casts += 1 }
            if !boxes() { return e }
            if !env().heads.contains(&c) || show(c) != format!("{}.{}", show(ind), show(labels[i])) || zs.len() != params + 1 + n { continue }
            if !matches!(same, Ok(true)) { println!("seal: TR_REFOLD changes {}: its instance belongs in base/refold/SKIP.txt", show(c)); *cx = Cx::default() }
            if !ok(&self.cx, w) { continue }
            if (0..n).any(|j| self.cx.n(zs[params + 1 + j]) != Var((n - 1 - j) as u32)) || zs[..=params].iter().any(|&z| self.cx.loose(z) > 0) { continue }
            if (0..params).all(|j| self.same(zs[j], xs[j])) { ys[params + i] = self.cx.mk(Proj(ind, i as u32, zs[params])) }
            if cx.level(e) == 0 || !seen.insert(e) { continue }
            if let (Pi(d, b), Pi(d2, b2)) = (self.cx.n(f), self.cx.n(t)) {
            if let (Some(_), None, true) = (self.wide, built, decl(s).class && show(s) != "Decidable") {
            if let Kind::Ctor { ind, params, .. } = d.kind { t = s.uniform(t, ind, ls, params) }
            if let Kind::Ind(_) = d.kind { t = s.arity(t) }
            if let Kind::Thm(_) = d.kind { t = s.cx.decast(c, ls, None, raw, t) }
            if let Local(_, t, _) = cx.n(e) { xs.push(e); todo.push(t) } else { cx.n(e).map(|x, _| { todo.push(x); x }); }
            if let Pi(a2, b2) = self.cx.n(w) {
            if let Some((f, u)) = self.step(w, "wrap") { let r = self.chk(e, u); self.casts += 1; return self.cx.app(f, r) }
            if let Some(n) = g.iter().find(|n| n.0 == h) { n.1.id } else {
            if matches!(cx.n(t), Sort(_)) { (word("α"), Bi::Implicit) } else if cx.head_const(t).is_some_and(|c| decl(c).class) { (word("inst"), Bi::Implicit) } else { (word("a"), Bi::Implicit) }
            if named { r = self.declare(whole, fs[i].1, ts[j].1, Some((a, r))) }
            if r == e { self.casts = casts }
            if repaired { t = s.cx.repair(t, None) }
            if s != s2 { continue }
            if self.inside && !self.only && self.wide.is_none() && built.is_none() { continue }
            let ((h, _), (g, ps)) = (self.cx.spine(f), self.cx.spine(t));
            let (a, own) = (self.cx.inst(a, &xs[..i]), self.cx.local_type(xs[i]));
            let (b, b2, r) = (self.cx.inst(b, &[y]), self.cx.inst(b2, &[x]), self.cx.app(a, y));
            let (c, old) = env().unfolded[k];
            let (Const(s, _), Const(s2, ls)) = (self.cx.n(h), self.cx.n(g)) else { continue };
            let (f, t) = (self.whnf(fs[i].1), self.whnf(ts[j].1));
            let (h, zs) = self.cx.spine(b);
            let (k, xs) = self.cx.spine(a);
            let (limit, m, casts) = (self.cx.k.limit, self.cx.mark(), self.casts);
            let (mut b, mut n) = (xs[params + i], 0);
            let (mut u, mut ys) = (self.cx.const_type(k, ls), ps.clone());
            let (plain, repaired) = (t, crate::paths::repaired(c));
            let (shut, open) = (cx.apps(f, &xs), cx.beta(v, &xs));
            let (t, v) = (cx.const_type(c, ls), cx.const_value(c, ls).unwrap());
            let (xs, _) = cx.open_pis(t, 1, bs.len());
            let a = id(self, f, a);
            let a = if named { self.fresh(fs[i].1, &[fs[i].1, ts[j].1]) } else { whole };
            let built = match self.cx.n(k) { Const(k, _) if i == 0 => matches!(decl(k).kind, Kind::Ctor { ind: x, params, fields, .. } if x == s && xs.len() == params + fields && ind.indices == 0).then_some(k), _ => None };
            let Const(c, _) = self.cx.n(h) else { continue };
            let eta = ind.structure_like() && ci(s).eta && (decl(s).class || show(s) == "Subtype" || show(s) == "Prod" || self.unboxes(from, to));
            let f = cx.mk(Const(c, ls));
            let heads = [to, from].iter().find_map(|&e| cx.head_const(e).filter(|&c| !show(c).starts_with("TrSeal.")));
            let k = self.cx.mk(Const(k, ls));
            let Kind::Ind(ind) = &decl(s).kind else { continue };
            let l = s.cx.ls(ls);
            let ls = own(&mut cx, c);
            let ls = own(&mut s.cx, c);
            let mut bs: Bs = env().binders(decl(c).ty).into_iter().map(|b| (b.0, Bi::Implicit)).collect();
            let mut g = NEW.lock().unwrap();
            let mut r = self.cx.apps(k, &ys);
            let mut t = cx.local_type(x);
            let mut t = s.cx.import(raw, &d.levels, &l);
            let named = built.is_none() && (outer || decl(s).class && show(s) != "Decidable") && !self.inside;
            let naming = self.naming;
            let outer = !decl(s).class && !matches!(show(s), "Subtype" | "Prod") && !self.only && !self.naming && std::env::var_os("TR_NAMED").is_some();
            let Pi(a, b) = self.cx.n(r) else { break };
            let Pi(a, b) = self.cx.n(r) else { return t };
            let r = self.cx.bind(Lam, &[x], r);
            let r = self.proof_cast(r, b, b2, fuel - 1);
            let r = self.within(|s| attempt(|| s.chk(e, want)).unwrap_or(e));
            let raw = *env().before.get(&(c, false)).unwrap_or(&d.ty);
            let same = attempt(|| { let ls = own(cx, c); let l = cx.ls(ls); let (a, b) = (cx.import(old, &decl(c).levels, &l), cx.const_value(c, ls).unwrap()); cx.defeq(a, b) });
            let Some(k) = built.or(eta.then(|| ind.ctors[0])) else { continue };
            let t2 = s.inf(t);
            let ty = (t2 != plain).then(|| s.cx.export(t2, &env().binders(d.ty), &mut vec![], false));
            let val = match d.kind {
            let w = if let Pi(..) = self.cx.n(want) { want } else { self.whnf(want) };
            let w = self.whnf(ch[i].1);
            let whole = self.along(a, &fs[1..=i]);
            let x = self.fresh(d2, &[a, f, t]);
            let y = if self.cx.is_prop(d) { self.proof_cast(x, d2, d, fuel - 1) } else if self.needs(d2, d) { self.cast(x, d2, d, 5) } else { x };
            Let(_, v, b) => { let b = self.cx.inst(b, &[v]); self.inf(b) }
            Let(a, v, b) if self.inside && self.cx.is_prop(a) => self.have(e, a, v, b, None),
            Ok((None, None)) => {}
            Ok(r) => res.lock().unwrap().push((c, r, s.deep > deep)),
            other |= self.needs(own, a);
            Pi(a, b) | Lam(a, b) => {
            Proj(s, i, x) => {
            r = b
            r = self.cx.inst(b, &xs[xs.len() - 1..]);
            r = self.cx.quiet(|c| c.whnf(r));
            return (f, w);
            return id(self, t, r);
            return r;
            return self.back(r, &ts[1..=j]);
            self.casts += 1;
            self.cx.drop_to(m);
            self.cx.k.limit = limit.min(self.cx.k.steps + if std::env::var_os("TR_NAMED").is_some() { 40_000_000 } else { 2_000_000 });
            self.naming = naming;
            self.naming |= named;
            t = s.cx.refold(c, raw, t, "");
            while let Lam(_, r) = self.cx.n(b) { b = r; n += 1 }
            while let Pi(_, b) = cx.n(t) { t = b }
            while let Pi(d, b) = self.cx.n(u) {
            xs.push(self.cx.local(xs.len() as u32 + 1, a, 0));
            }
            }
            }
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
        (p == q && (written || left && !p) && self.needs(t, want)).then_some(t)
        (s.at, s.naming) = (c, false);
        (self.deep(f, t, w), w)
        (self.inside, self.only) = (false, only);
        (ys != xs).then_some(ys)
        // an equation of arrows moves only if the written type has boxed ends
        // the type, or the type of the ends of an arrow
        bs.push((word("x"), Bi::Explicit));
        cx.defeq(from, to);
        deep();
        for &(i, j) in &pairs[1..] { if self.same(fs[i].1, ts[j].1) { let a = self.along(a, &fs[1..=i]); return self.back(a, &ts[1..=j]) } }
        for &c in &fresh {
        for i in 0..ch.len() {
        for i in 0..fields {
        for i in 0..xs.len() {
        if !matches!(self.cx.n(e), App(..) | Lam(..) | Pi(..) | Let(..) | Proj(..)) { return e }
        if !open && (!env().casts.contains(&c) || !show(c).contains(".cast_")) || lib.contains_key(show(c)) || !have.insert(c) { continue }
        if !other { return t }
        if !self.cx.defeq(a, b) { return false }
        if !self.cx.shut_names(tr).iter().any(|&c| if self.wide.is_some() { shut_type(c) } else { sealed(c) }) || self.only && !self.cx.unboxes(tr) { return (f, w) }
        if !self.needs(t, want) { return r }
        if *deep { eprintln!("deep {}", show(*c)) }
        if a == b { return false }
        if boxes() && self.cx.is_prop(to) { return self.within(|s| s.proof_cast(a, from, to, 12)) }
        if c != c2 { return a }
        if env().binders(decl(k).ty).len() < xs.len() + 1 || env().binders(decl(c).ty).len() != xs.len() { return None }
        if fuel == 0 || !self.needs(from, to) { return a }
        if fuel > 0 { for &(i, j) in &pairs {
        if if self.only { boxed(c).is_none() } else { self.inside && self.wide.is_none() && show(c) != "Quiver.Hom" } { return None }
        if let (Pi(d, b), Pi(d2, b2)) = (self.cx.n(f), self.cx.n(t)) {
        if let Lam(a, b) = self.cx.n(e) {
        if let Let(a, v, b) = self.cx.n(e) { if self.inside && self.cx.is_prop(a) { return self.have(e, a, v, b, Some(want)) } let b = self.cx.inst(b, &[v]); return self.chk(b, want) }
        if let Some(&(r, n)) = self.chk.get(&(e, want)) { self.casts += n; return r }
        if let Some(&(r, n)) = self.inf.get(&e) { self.casts += n; return r }
        if let Some(t) = t { nt += 1; out.add(1, show(*c), &[], t, &[], &name) }
        if let Some(v) = v { nv += 1; out.add(2, show(*c), &[], &[], v, &name) }
        if logs("seal") { eprintln!("why {} {} | {} | {}", show(self.at), why.iter().map(|&c| show(c)).collect::<Vec<_>>().join(" "), cx.show(from, 3), cx.show(to, 3)) }
        if logs("seal") { for (k, x) in [("type", t), ("value", v)] { if let Some(x) = x { eprintln!("casts {k} {} {}", show(*c), named_in(x).into_iter().filter(|u| real.contains_key(u) || env().casts.contains(u)).map(name).collect::<Vec<_>>().join(" ")) } } }
        if matches!(self.cx.n(w), Pi(..) | Sort(_)) { return t }
        if ok(&self.cx, t) { return (f, t) }
        if proof && !self.inside {
        if proof && !self.only { return r }
        if proof { return self.proof_cast(r, t, want, 12) }
        if s.cx.nodes.len() > 6_000_000 { *s = make() }
        if self.inside { return f(self) }
        if self.inside { return if self.only && !self.cx.is_proof(a) { self.casts += 1; self.cx.lean_cast(a, to) } else { a } }
        if self.inside || xs.len() != 3 || !boxes() || show(k) != "Eq" || self.cx.is_proof(xs[1]) { return None }
        if self.only { return self.cx.unboxes(t) }
        if self.same(from, to) || self.cx.is_prop(to) { return a }
        if self.wide.is_some() { return if self.cx.is_proof(a) { a } else { self.declared(a, from, to, false) } }
        if self.wide.is_some() { return self.cx.shut_names(t).iter().any(|&c| shut_type(c)) && !self.same(a, b) }
        if show(id).starts_with(pool) { cx.define(f, ty, val) }
        if why.iter().all(|&c| cast(c) || !env().casts.contains(&c) && !env().heads.contains(&c) && part(c, "wrap").is_none()) { LOOSE.lock().unwrap().extend(why.iter().filter(|&&c| !cast(c)).map(|&c| (c, self.at))) }
        if xs.len() != params + fields || !decl(ind).class || !env().heads.iter().any(|&h| show(h).rsplit_once('.').unwrap().0 == show(ind)) { return None }
        let ((h, xs), (g, ys)) = (self.cx.spine(f), self.cx.spine(t));
        let (c, d) = (todo[k], decl(todo[k]));
        let (Const(c, _), Const(c2, _)) = (self.cx.n(h), self.cx.n(g)) else { return a };
        let (f, t) = (self.whnf(from), self.whnf(to));
        let (fs, ts) = (self.chain(from, "unwrap"), self.chain(to, "wrap"));
        let (h, xs) = self.cx.spine(w);
        let (mut r, mut other) = (t, false);
        let (mut xs, mut r) = self.cx.open_pis(t, 1, usize::MAX);
        let (mut xs, mut todo, mut seen) = (vec![], vec![from, to], Set::default());
        let (open, pool) = (body.is_some(), if body.is_some() { "TrSeal.open_" } else { "TrSeal.new_" });
        let (t, b) = (self.cx.local_type(x), self.cx.abstr(b, &[x]));
        let (ty, val) = (cx.bind(Pi, &all, to), cx.bind(Lam, &all, r));
        let (v, x) = (self.chk(v, a), self.fresh(a, &[e, want.unwrap_or(e)]));
        let (want, a) = (self.ty(xs[0]), self.inf(xs[1]));
        let (xs, _) = self.cx.open_pis(u, 1, params);
        let (y, r) = body.unwrap_or_else(|| { let l = cx.above(&[from, to]); let y = cx.local(l, from, 0); (y, y) });
        let [(p, x), (q, y)] = [want, t].map(|e| { let w = self.whnf(e); let (h, ys) = self.cx.spine(w); match self.cx.n(h) { Const(c, _) if show(c) == "Quiver.Hom" && !ys.is_empty() => (true, self.whnf(ys[0])), _ => (false, w) } });
        let [ty, val] = [*env().before.get(&(c, false)).unwrap_or(&d.ty), v].map(|r| env().cells(r).to_vec());
        let [written, left] = [x, y].map(|e| self.cx.head_const(e).is_some_and(|c| boxed(c).is_some_and(|b| b.ty == c) && show(c) != "Quiver.Hom"));
        let a = id(self, f, a);
        let a = self.ty(a);
        let all = [&xs[..], &[y]].concat();
        let at = match show(c) { "DFunLike.coe" => 3, "SetLike.coe" => 2, _ => return None };
        let b = match want { Some(w) => self.chk(b, w), None => self.inf(b) };
        let b = self.cx.abstr(b, &[x]);
        let b = self.cx.inst(b, &[x]);
        let cast = |c: Name| show(c).contains(".cast_") && env().casts.contains(&c) || show(c).starts_with("TrSeal.new_");
        let ch = self.chain(t, "unwrap");
        let Const(c, ls) = self.cx.n(h) else { return None };
        let cx = &mut self.cx;
        let cx = &mut self.cx;
        let d = decl(c);
        let deep = s.deep;
        let f = cx.konst(id, &ls);
        let f = self.cx.apps(f, &xs);
        let f = self.cx.apps(f, &xs);
        let f = self.cx.mk(Const(k, ls));
        let f = self.open(|c| c.reduce_proj(0, i, false))?;
        let h = cx.shape_hash(&t) ^ open as u64;
        let i = *xs.get(at).filter(|_| xs.len() > at + 1)?;
        let id = {
        let id = |s: &mut S, p: E, a: E| { let z = s.cx.lzero(); s.cx.call("id", &[z], &[p, a]) };
        let k = part(c, which)?;
        let Kind::Ctor { ind, params, fields, .. } = decl(k).kind else { return None };
        let Kind::Def(v, _) = d.kind else { continue };
        let Kind::Ind(Ind { fields: Some(labels), .. }) = &decl(ind).kind else { return None };
        let ls: Vec<L> = levels.iter().map(|&p| cx.lmk(LN::Param(p))).collect();
        let m = cx.mark();
        let m = self.cx.mark();
        let m = self.cx.mark();
        let mut bs: Bs = xs.iter().map(|&x| {
        let mut cx = Cx::default();
        let mut levels = vec![];
        let mut pairs: Vec<(usize, usize)> = (0..fs.len()).flat_map(|i| (0..ts.len()).map(move |j| (i, j))).collect();
        let mut r = vec![(0, t)];
        let mut ys = xs.to_vec();
        let only = std::mem::replace(&mut self.only, true);
        let open = env().vias.contains(&c);
        let Pi(a, b) = self.cx.n(t) else { return None };
        let proof = self.cx.is_proof(e);
        let r = attempt(|| self.declare(a, from, to, open.then_some((y, y)))).unwrap_or(a);
        let r = attempt(|| {
        let r = f(self);
        let r = if !self.inside && self.cx.is_proof(e) { e } else { match self.cx.n(e) {
        let r = if self.casts == was { e } else { r };
        let r = if self.casts == was { e } else { r };
        let r = self.chk_new(e, want);
        let r = self.cx.inst(r, &xs);
        let r = self.inf(e);
        let t = cx.export(ty, &bs, &mut levels, true);
        let t = cx.take(m);
        let t = self.cx.infer(a);
        let t = self.cx.infer(f);
        let t = self.cx.infer(r);
        let t = self.cx.take(m);
        let tr = self.cx.take(m);
        let u = self.cx.const_type(ind, ls);
        let v = cx.export(val, &bs, &mut levels, true);
        let w = self.cx.whnf(t);
        let w = self.whnf(r);
        let was = self.casts;
        let was = self.casts;
        let why: Vec<Name> = cx.shut_names(t).into_iter().filter(|&c| sealed(c)).collect();
        let word = |s: &str| env().ids[s];
        let y = self.fresh(from, &[from, to]);
        loop {
        match r {
        match show(c) {
        new.push((0, New { open, id: c, name: show(c).into(), levels: d.levels.clone(), ty, val }));
        out.write(&args[0]);
        pairs.sort_by_key(|p| p.0 + p.1);
        parallel(crate::items::threads(), env().unfolded.len(), Cx::default, |cx, k| {
        r
        r
        r
        r
        r
        return println!("seal: casts for {} types", fresh.len());
        s.cx.begin(50_000_000);
        self.cast(r, t, want, 5)
        self.casts += (r != a) as u32;
        self.casts += 1;
        self.casts += 1; self.deep += 1;
        self.chk.insert((e, want), (r, (self.casts > was) as u32));
        self.cx.app(f, a)
        self.cx.bind(Pi, &xs, r)
        self.cx.bind(Pi, &xs, r)
        self.cx.remk(e, Let(a, v, b))
        self.cx.remk(old, if lam { Lam(t, b) } else { Pi(t, b) })
        self.cx.shut_names(t).iter().any(|&c| sealed(c)) && !self.same(a, b)
        self.declare(a, from, to, None)
        self.deep(a, from, to)
        self.inf.insert(e, (r, (self.casts > was) as u32));
        self.inside = true;
        Some((f, if which == "wrap" { a } else { b }))
        Some(self.cx.beta(f, &xs[at + 1..]))
        std::mem::swap(&mut self.inf, &mut self.inf2); std::mem::swap(&mut self.chk, &mut self.chk2);
        std::mem::swap(&mut self.inf, &mut self.inf2); std::mem::swap(&mut self.chk, &mut self.chk2);
        todo.extend(named_in(&ty));
        todo.extend(named_in(&val));
        while let Some(e) = todo.pop() {
        while r.len() < 6 { let w = self.whnf(r.last().unwrap().1); let Some(s) = self.step(w, which) else { break }; r.push(s) }
        xs.sort_by_key(|&x| cx.level(x));
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        } }
        } };
        }).collect();
        });
        });
        };
    (s.cx.k.minimize, s.cx.k.mode) = (least, mode);
    (s.cx.k.minimize, s.cx.k.mode) = (least, mode);
    (s.cx.k.minimize, s.cx.k.mode) = (least, mode);
    *ON
    // a cast of the round before that a text still names
    // whole modules for each state, so that the result doesn't depend on the threads
    /// a : from, where to is wanted.
    /// A field that is given as the head of that field at another instance is that instance's field.
    /// A function from 'from' to 'to', at a: the identity, sealed; or the body over its variable, open.
    /// A proof of from, as one of to, by the connectives.
    /// f : t, cast until the head of its type is as wanted.
    /// In a proof.
    /// Lean finds them equal, and not without a sealed definition.
    /// The cast that the seal has declared, at a; else a.
    /// The function of a bundled map, or the set of a subobject, at an instance that is known.
    /// The type of a constructor, over the parameters as its type has them, where the two differ by a sealed type.
    /// The type of an equation's left side, if it or the written type is a box other than Quiver.Hom, or the written type is arrows over one, and the two are equal only through a shut definition. The equation moves there, so its left side has no cast.
    /// The type of an inductive family, with its indices written out where a sealed type hides them.
    /// w has a sealed type at its head: the cast's head at the parameters, and what w unfolds to.
    causes.sort(); causes.dedup();
    chunked(crate::items::threads(), todo.len(), |k| weight[k], 400, make, |s, k| {
    crate::base::load(&format!("{}/NAMES.tsv", args[1]));
    fn along(&mut self, mut a: E, outs: &[(E, E)]) -> E { for s in outs { a = self.cx.app(s.0, a); self.casts += 1 } a }
    fn arity(&mut self, t: E) -> E {
    fn back(&mut self, mut a: E, ins: &[(E, E)]) -> E { for s in ins.iter().rev() { a = self.cx.app(s.0, a); self.casts += 1 } a }
    fn barer(&mut self, c: Name, xs: &[E]) -> Option<E> {
    fn cast(&mut self, a: E, from: E, to: E, fuel: u32) -> E {
    fn chain(&mut self, t: E, which: &str) -> Vec<(E, E)> {
    fn chk(&mut self, e: E, want: E) -> E {
    fn chk_new(&mut self, e: E, want: E) -> E {
    fn close(&mut self, old: E, lam: bool, x: E, b: E) -> E {
    fn collapse(&mut self, k: Name, xs: &[E]) -> Option<Vec<E>> {
    fn declare(&mut self, a: E, from: E, to: E, body: Option<(E, E)>) -> E {
    fn declared(&mut self, a: E, from: E, to: E, open: bool) -> E {
    fn deep(&mut self, a: E, from: E, to: E) -> E {
    fn expose(&mut self, mut f: E, t: E, ok: impl Fn(&Cx, E) -> bool) -> (E, E) {
    fn forget(&mut self) { self.inf.clear(); self.chk.clear(); self.inf2.clear(); self.chk2.clear() }
    fn fresh(&mut self, ty: E, es: &[E]) -> E { let l = self.cx.above(es).max(self.cx.level(ty) + 1); self.cx.local(l, ty, 0) }
    fn have(&mut self, e: E, a: E, v: E, b: E, want: Option<E>) -> E {
    fn inf(&mut self, e: E) -> E {
    fn left_type(&mut self, k: Name, xs: &[E]) -> Option<E> {
    fn mode(&self) -> u8 { if self.only { SOFT } else { SOFT | LESS } }
    fn needs(&mut self, a: E, b: E) -> bool {
    fn open<R>(&mut self, f: impl FnOnce(&mut Cx) -> R) -> R { let m = self.mode(); self.cx.quiet(|c| c.in_mode(m, f)) }
    fn proof_cast(&mut self, a: E, from: E, to: E, fuel: u32) -> E {
    fn same(&mut self, a: E, b: E) -> bool { let m = self.mode(); a == b || self.cx.quiet(|c| c.bounded(2_000_000, |c| c.in_mode(m, |c| c.deq(a, b)))) == Some(true) }
    fn step(&mut self, w: E, which: &str) -> Option<(E, E)> {
    fn ty(&mut self, a: E) -> E { let a = self.inf(a); let t = self.cx.infer(a); self.expose(a, t, |c, w| matches!(c.n(w), Sort(_))).0 }
    fn unboxes(&mut self, a: E, b: E) -> bool { boxes() && { let m = self.cx.mark(); self.cx.defeq(a, b); let t = self.cx.take(m); self.cx.unboxes(t) } }
    fn uniform(&mut self, t: E, ind: Name, ls: Ls, params: usize) -> E {
    fn whnf(&mut self, t: E) -> E { self.open(|c| c.whnf(t)) }
    fn within(&mut self, f: impl FnOnce(&mut S) -> E) -> E {
    for &(c, at) in &causes { if library(c) && library(at) { count.entry(c).or_default().0 += 1 } }
    for &c in &all { if library(c) && decl(c).range.is_some() { for u in env().constants(decl(c).ty) { if let Some(n) = count.get_mut(&u) { n.1 += 1 } } } }
    for (_, n) in new.iter() { out.add(if n.open { 3 } else { 0 }, &n.name, &n.levels, &n.ty, &n.val, &name) }
    for (c, (t, v), _) in &res { rows += &format!("{} {:x} {:x}\n", show(*c), t.as_ref().map_or(0, |t| cx.shape_hash(t)), v.as_ref().map_or(0, |t| cx.shape_hash(t))) }
    for (c, (t, v), deep) in &res {
    for k in 0..todo.len() { if todo.get(k + 1).is_none_or(|&c| decl(c).module != decl(todo[k]).module) { weight[k] = k + 1 - from; from = k + 1 } }
    if !enters() || find("Quiver.Hom").is_none_or(|c| decl(c).module > at) { return e }
    if !s.only { s.cx.allow(vec![]); s.cx.deny() }
    if !s.only { s.cx.undeny(); s.cx.allow(vec![]) }
    if std::env::var_os("TR_WRAPS").is_some() {
    let (cx, mut have): (Cx, Set<Name>) = (Cx::default(), new.iter().map(|n| n.1.id).collect());
    let (m, least, mode) = (s.cx.mark(), std::mem::take(&mut s.cx.k.minimize), s.cx.k.mode);
    let (m, least, mode) = (s.cx.mark(), std::mem::take(&mut s.cx.k.minimize), std::mem::take(&mut s.cx.k.mode));
    let (m, least, mode) = (s.cx.mark(), std::mem::take(&mut s.cx.k.minimize), std::mem::take(&mut s.cx.k.mode));
    let (m, mode, from) = (s.cx.mark(), std::mem::take(&mut s.cx.k.mode), s.cx.local_type(x));
    let (mut nt, mut nv) = (0, 0);
    let (mut res, mut new) = (res.into_inner().unwrap(), NEW.lock().unwrap());
    let all = crate::items::all_constants();
    let fresh: Vec<Name> = all.iter().copied().filter(|&c| sealed(c) && env().former(decl(c).ty) == Some(true) && ["wrap", "unwrap"].iter().all(|s| find(&format!("{}.{s}", show(c))).is_none()) && crate::base::all(c).is_empty()).collect();
    let lib = crate::table::constants();
    let library = |c: Name| { let m = &env().modules[decl(c).module as usize].name; LIBRARIES.split(' ').any(|p| m.split('.').next() == Some(p)) };
    let make = || { let mut s = S::default(); s.cx.deny(); s };
    let mut causes = std::mem::take(&mut *LOOSE.lock().unwrap());
    let mut count: Map<Name, (u32, u32)> = Map::default();
    let mut from = 0;
    let mut loose: Vec<&str> = causes.iter().map(|x| x.0).filter(|&c| !library(c)).chain(env().loose.iter().copied()).map(show).collect();
    let mut out = SealFile::default();
    let mut rows = String::new();
    let mut s = S { inside: true, only: boxes(), ..Default::default() };
    let mut s = S { inside: true, only: true, ..Default::default() };
    let mut s = S { inside: true, only: true, ..Default::default() };
    let mut s = S { inside: true, wide: Some(at), ..Default::default() };
    let mut todo: Vec<Name> = res.iter().flat_map(|r| [&r.1.0, &r.1.1]).flatten().chain(new.iter().flat_map(|n| [&n.1.ty, &n.1.val])).flat_map(|t| named_in(t)).collect();
    let mut weight = vec![0; todo.len()];
    let name = |n: Name| real.get(&n).map_or(show(n).to_string(), |s| s.to_string());
    let own = |cx: &mut Cx, c: Name| { let ls: Vec<L> = decl(c).levels.iter().map(|&p| cx.lmk(LN::Param(p))).collect(); cx.levels(&ls) };
    let r = attempt(|| s.chk(e, p));
    let r = attempt(|| s.chk(e, p));
    let r = attempt(|| s.inf(t));
    let r = attempt(|| { let r = s.cast(x, from, to, 5); let t = s.cx.infer(r); s.cx.bears(t, to).then_some(r) }).ok().flatten();
    let real: Map<Name, &str> = new.iter().map(|n| (n.1.id, &n.1.name[..])).collect();
    let res = Mutex::new(vec![]);
    let t0 = std::time::Instant::now();
    let todo: Vec<Name> = all.iter().copied().filter(|&c| crate::base::all(c).is_empty() && !lib.contains_key(show(c)) && !show(c).starts_with("TrSeal.new_") && !show(c).starts_with("TrSeal.open_")).collect();
    loose.sort(); loose.dedup();
    new.sort_by(|a, b| a.1.name.cmp(&b.1.name));
    out.write(&args[0]);
    println!("seal: {nt} types, {nv} values, {} instances, {} new casts, {} declarations with deep casts ({:.1} s)", new.iter().filter(|n| n.1.open).count(), new.iter().filter(|n| !n.1.open).count(), res.iter().filter(|r| r.2).count(), t0.elapsed().as_secs_f64());
    r.unwrap_or(e)
    r.unwrap_or(e)
    r.unwrap_or(t)
    r.unwrap_or_else(|| cx.lean_cast(x, to))
    res.sort_by_key(|r| show(r.0));
    s.cx.deny_types(false);
    s.cx.deny_types(true);
    s.cx.drop_to(m);
    s.cx.drop_to(m);
    s.cx.drop_to(m);
    s.cx.drop_to(m);
    s.cx.k.mode = 0;
    s.cx.k.mode = mode;
    static ON: std::sync::LazyLock<bool> = std::sync::LazyLock::new(|| !env().casts.is_empty());
    std::fs::write(format!("{}.cand", args[0]), count.iter().map(|(&c, n)| format!("{}\t{}\t{}\n", show(c), n.0, n.1)).collect::<String>()).unwrap();
    std::fs::write(format!("{}.loose", args[0]), loose.iter().map(|s| format!("{s}\n")).collect::<String>()).unwrap();
    std::fs::write(format!("{}.rows", args[0]), rows).unwrap();
    std::mem::swap(&mut s.cx, cx);
    std::mem::swap(&mut s.cx, cx);
    std::mem::swap(&mut s.cx, cx);
    std::mem::swap(&mut s.cx, cx);
    std::mem::swap(&mut s.cx, cx);
    std::mem::swap(&mut s.cx, cx);
    std::mem::swap(&mut s.cx, cx);
    std::mem::swap(&mut s.cx, cx);
    while let Some(c) = todo.pop() {
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    });
#[derive(Default)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! each declaration anew, over what the round before made of the others, until two rounds agree.
//! The first round (TR_WRAPS) declares D.wrap and D.unwrap for each sealed type D. A later round puts them in, and D.cast_H where they do not serve:
//! tr seal DUMP OUT BASE: casts where a signature or an open body needs a sealed definition to unfold, as a file for TR_SEAL.
/// Bodies that take the function of a bundled map as its field, so that two roads to one instance meet.
/// Each with the declaration that has the cast. Only base/LOOSE.txt unseals a library's definitions; OUT.cand lists the candidates for it.
/// For a readable proof: casts at all shut types, so that its line need not open them.
/// The casts that were named before (TR_CASTS) get the same names again.
/// The definitions that alone make a deep cast needed: no head and no type among them.
/// The proof e of p, in the module at, with the casts of morphisms in its data that statements have.
/// x as a term of the type 'to', with all but the boxes open.
const BARE: &str = "GroupSeminorm.toSeminormedGroup AddGroupSeminorm.toSeminormedAddGroup AbsoluteValue.toNormedRing AbsoluteValue.toNormedField Inner.rclikeToReal";
fn part(c: Name, s: &str) -> Option<Name> { find(&format!("{}.{s}", show(c))).filter(|&k| env().casts.contains(&k)) }
impl S {
pub fn enters() -> bool {
pub fn inside(cx: &mut Cx, at: u32, e: E, p: E) -> E {
pub fn inside_all(cx: &mut Cx, at: u32, e: E, p: E) -> E {
pub fn inside_type(cx: &mut Cx, t: E) -> E {
pub fn main(args: &[String]) {
pub fn rebox(cx: &mut Cx, x: E, to: E) -> E {
static GIVEN: std::sync::LazyLock<Set<String>> = std::sync::LazyLock::new(|| std::env::var("TR_CASTS").ok().and_then(|f| std::fs::read_to_string(f).ok()).unwrap_or_default().lines().filter_map(|l| l.split('\t').next()).map(String::from).collect());
static LOOSE: Mutex<Vec<(Name, Name)>> = Mutex::new(vec![]);
static NEW: Mutex<Vec<(u64, New)>> = Mutex::new(vec![]);
struct New { open: bool, id: Name, name: String, levels: Vec<Name>, ty: Vec<[u32; 2]>, val: Vec<[u32; 2]> }
struct S { /** it enters proofs, and declares nothing */ inside: bool, /** only boxed types are cast */ only: bool, /** all shut types are cast, by what stands before this module */ wide: Option<u32>, naming: bool, inf2: Map<E, (E, u32)>, chk2: Map<(E, E), (E, u32)>, bare: bool, cx: Cx, inf: Map<E, (E, u32)>, chk: Map<(E, E), (E, u32)>, casts: u32, deep: u32, at: Name }
type Bs = Vec<(Name, Bi)>;
use crate::env::*;
use crate::kernel::*;
use crate::term::{N::*, *};
use crate::util::*;
use std::sync::Mutex;
}
}
}
}
}
}
}
