





                        bs.iter_mut().find(|b| b.name == "by").unwrap().var = x.var;
                        bs.retain(|b| b.mode != Mode::Implicit || !told.contains(&b.var));
                        crate::names::names().part(&name, c);
                        family.push(Slot { name, lean: String::new(), kind: "def", levels: s.levels.clone(), binders: bs, result, body: Body::Term(body), abbrev: true, instance: false, unfolding: vec![], mutual: 0 });
                        for (p, v, u, c) in crate::pretty::categories(self.text(g)) { if p < ys.len() && v.max(u) < ls.len() { ys[p].2 = self.category(&ls[v], &ls[u], ys[c].2, xs[p].2) } }
                        for b in &mut bs { if b.mode == Mode::Implicit && matches!(tr.l.o.n(b.ty), AN::Univ(_)) { b.mode = Mode::Explicit } }
                        if RULES.get().is_none() { let g = tr.l.o.global(&name, &s.levels.join(", ")); let rhs = tr.at_vars(g, &bs); STASH.with_borrow_mut(|r| r.push((body, rhs, bs.iter().map(|b| (b.var, b.name.clone())).collect()))) }
                        let (v, u) = l.split_once(", ").map_or(("", "-"), |x| (x.1, x.0));
                        let l = self.text(l).to_string();
                        let ls: Vec<String> = self.text(l).split(", ").map(String::from).collect();
                        let told = told(&tr.l.o, vec![x.ty]);
                        let x = bs.remove(k);
                        x = self.category(v, u, c, m.vals[*i])
                    (b, tr.at_vars(f, &bs))
                    (lhs, rhs) = (*f, *g);
                    _ => {}
                    AN::Global(g, _) => if let Some(k) = crate::names::names().constant(tr.l.o.text(g)).filter(|&k| sealed(k) || matches!(decl(k).kind, Kind::Ind(_))) { todo.extend(xs.iter().map(|x| (x.2, plain && !sealed(k)))) },
                    AN::Var(v) if xs.is_empty() => { if plain { said.insert(v); } told.insert(v); }
                    for (x, y) in xs.iter().zip(&mut ys) { if let (Mode::Explicit, AN::Proj(_, l)) = (x.0, self.tr.l.o.n(x.2)) { let rules = self.rules(l, true); if let Some(r) = self.rule(rules, x.2, &[], 2) { y.2 = r } } }
                    if !boxed.is_empty() { let l = self.text(l).to_string(); let f = self.o().global(boxed, &l); return Some(put(self.o(), f, &ys)) }
                    if !self.fits(r, p.2, x.2, m, true, false) { *m = was; if let AN::Var(v) = self.tr.l.o.n(x.2) { m.lost.push(v) } }
                    if !tr.l.vars.iter().any(|(k, v)| k.1 && free.contains(v) && !bs.iter().any(|b| b.var == *v)) {
                    if i != j || f.count(i) + g.count(i) > 0 || num == Some(i) || lit == Some(i) || row.wrap.iter().chain(&row.var).any(|n| at(n) == Some(i)) { break }
                    if let AN::App(g, c) = self.tr.l.o.n(t) { if let AN::Global(_, l) = self.tr.l.o.n(g) {
                    if let AN::Global(g, _) = hn { let g = self.text(g).to_string(); if let Some(x) = self.literal(&g, &ys) { self.o().alts.insert(r, x); } }
                    if let AN::Global(g, l) = hn {
                    if let Some(k) = row.late.as_ref().and_then(|n| bs.iter().position(|b| b.name == *n)) {
                    if let Some(rules) = self.rs.lams.get(self.text(g)) { if let Some(r) = self.rule(rules, a, &[], 0) { self.done.insert(a, r); return r } }
                    if let Some(x) = self.literal(&g, &ys) { self.o().alts.insert(r, x); }
                    if let Some(z) = self.rule(rules, h, &ys, 3) { if alt.is_some() { self.o().alts.insert(r, z); } else { r = z } }
                    if m.bound.clone().iter().any(|b| !vs.contains(&b.1) && self.free(a, b.1)) { return false }
                    if m.vals[i] != NONE { let xs: Vec<A> = vs.iter().map(|&v| self.o().var(v)).collect(); return soft || m.vals[i] == f || self.o().apps(m.vals[i], &xs) == a }
                    if p.0 == Mode::Explicit { continue }
                    if root && !r.lenient && !(r.soft && p.0 == Mode::Implicit) || matches!(p.2, Pat::Var(_)) || matches!(p.2.spine().0, Pat::Global(g, _) if *g == r.must) { if !self.fits(r, p.2, x.2, m, true, false) { return false } continue }
                    item: Some(c), pos: rs.pos[c as usize], lenient, var: None, novar: None, strict: false, soft: false, kinds: vec![], must: crate::base::item_name(c, "main"), at, cast: cast(c).map(|x| x.1), wrap: vec![] });
                    item: Some(c), pos: rs.pos[c as usize], lenient: false, var: None, novar: None, strict: false, soft: false, kinds: vec![], must: name, at: String::new(), cast: None, wrap: vec![] });
                    let (&Pat::Var(i), &Pat::Var(j)) = (&**x, &**y) else { break };
                    let (f, mut bs) = (tr.l.o.global(&s.name, &if row.late.is_some() { String::new() } else { s.levels.join(", ") }), s.binders.clone());
                    let (g, ys) = (self.text(g).to_string(), xs.iter().map(|x| (x.0, x.1, self.go(x.2))).collect::<Vec<_>>());
                    let (k, l) = (self.text(k).replace('ᵖ', ""), self.text(l).to_string());
                    let (mut k, mut b) = (vs.len(), a);
                    let (Pat::App(f, _), Pat::App(g, _)) = (lhs, rhs) else { unreachable!() };
                    let (Pat::App(f, x), Pat::App(g, y)) = (&lhs, &rhs) else { break };
                    let (result, body, mut bs) = (tr.ty(t), tr.val(e), tr.binders(&xs, &sig, &sig.takes, false));
                    let alt = self.tr.l.o.alts.get(&y).copied();
                    let boxed = match self.text(k) { "◌≡ᵖ◌" => "◌≐◌", "◌≢ᵖ◌" => "◌≭◌", "◌↔ᵖ◌" => "◌⟺◌", _ => "" };
                    let e = tr.cx.apps(e, &[&ys[..], &[i]].concat());
                    let e = tr.cx.konst(k, &at);
                    let f = if self.tr.l.o.inferable(f) { f } else { h };
                    let f = match hn { AN::Global(..) => h, AN::Proj(x, l) => { let x = self.go(x); self.o().mk(AN::Proj(x, l)) } _ => self.go(h) };
                    let f = self.o().global(&k, &l);
                    let f = self.o().lams(&vs[..k], b);
                    let free = tr.l.o.variables(&[result, body]);
                    let mut ys: Vec<_> = xs.iter().map(|x| (x.0, x.1, self.go(x.2))).collect();
                    let r = put(self.o(), f, &ys);
                    let Some(t) = self.build(r, t, m) else { let x = self.category("", "-", NONE, m.vals[*i]); return Some(self.o().app(f, x)) };
                    let t = tr.cx.infer(e);
                    let vs: Vec<V> = ps.iter().filter_map(|x| { let Pat::Bound(k) = x.2 else { return None }; m.bound.iter().rev().find(|b| b.0 == *k).map(|b| b.1) }).collect();
                    let was = m.clone();
                    let y = self.go(x);
                    let ys = [&xs[..xs.len() - 1], &[(Mode::Explicit, 0, alt.unwrap_or(y))]].concat();
                    m.vals[i] = f;
                    None => s += w,
                    r
                    return Some(put(self.o(), f, &ys));
                    return true;
                    Some(i) => { let Some(v) = &m.lv[i] else { return String::new() }; if v.contains(' ') && x != l { s += &format!("({v})") } else { s += v } s += &w[x.len()..] }
                    while k > 0 { match self.tr.l.o.n(b) { AN::App(g, x) if self.tr.l.o.n(x) == AN::Var(vs[k - 1]) && !self.free(g, vs[k - 1]) => { b = g; k -= 1 } _ => break } }
                    wrap: row.wrap.iter().map(|n| { let k = at(n).unwrap(); (k, pat(&tr.l.o, &vars, s.binders[k].ty)) }).collect() });
                    }
                    }
                    }
                    } }
                (tr.cx.bind(Pi, &[x], ys[2]), tr.cx.call("DFunLike.coe", &kl, &[ys[0], ys[1], b, i]))
                *t = if plain { let ys: Vec<_> = xs.iter().map(|x| (x.0, x.1, n.go(x.2))).collect(); put(n.o(), h, &ys) } else { n.go(*t) }
                // $g is a bare name; what an unfold names unfolds below it
                // a code that is left to the look-up must be in scope
                // The type unfolds: no look-up finds the instance, and the cast is idle.
                // two records may have one label
                AN::Lam(v, self.go(x))
                AN::Raw(s, self.o().list(&ys))
                bs.push(Binder { mode: Mode::Implicit, name, var: tr.v(x, false), ty: tr.local_ty(x, false) });
                crate::names::names().part(&name, c);
                family.push(Slot { name, lean: String::new(), kind: "def", levels: s.levels.clone(), binders: bs, result, body: Body::Term(body), abbrev: true, instance: false, unfolding: vec![], mutual: 0 });
                fn globals<'a>(p: &'a Pat, r: &mut Vec<&'a str>) { let (h, xs) = p.spine(); if let Pat::Global(g, _) = h { r.push(g) } for x in xs { globals(x.2, r) } }
                for &l in &kl { let Pi(a, b) = tr.cx.n(t) else { return out }; let Sort(u) = tr.cx.n(a) else { return out }; let LN::Param(u) = tr.cx.ln(u) else { return out }; ls[ps.iter().position(|&p| p == u).unwrap()] = l; t = b }
                for (p, x) in ps.iter().zip(&xs) { if p.0 == Mode::Explicit && !self.fits(r, p.2, x.2, m, false, false) { return false } }
                for (p, x) in ps.iter().zip(&xs).rev() {
                for _ in 0..d.params + i { let Pi(_, b) = self.tr.cx.n(t) else { return None }; t = b }
                for b in &mut bs { if b.mode == Mode::Explicit { b.mode = Mode::Implicit } }
                globals(&rhs, &mut heads);
                if !matches!(self.tr.l.o.n(h), AN::Global(k, _) if self.text(k) == "Membership-memᵖ") || ys.len() != 5 || self.tr.l.o.n(ys[4].2) != AN::Var(v) || self.free(ys[3].2, v) { return None }
                if !row.rule && !row.also && row.home[0].is_empty() { crate::pretty::register(&tr.l.o, &s) }
                if !s.unfolding.is_empty() { n.line = s.unfolding.clone(); n.done.clear() }
                if !self.fits(r, t, u, m, false, false) { return false }
                if at.len() == decl(k).levels.len() && crate::names::names().constant(&name).is_none_or(|o| o == c) {
                if form == self.me || k == self.me { return None }
                if l != self.text(k) { return false }
                if let &Pat::Var(i) = &**x { if let Some(&Some(s)) = r.kinds.get(i) { if self.kind(y).map_or(show(s) == "CategoryTheory.Bicategory", |t| t != s) { return false } } }
                if let (&Pat::Var(i), true) = (h, ps.iter().all(|x| matches!(x.2, Pat::Bound(_)))) {
                if let (AN::Global(..), Some(x)) = (hn, self.rule(rules, h, &xs, 2)) { if x != r { self.o().written.insert(r, x); } }
                if let (Mode::Inst, Some(t)) = (k, r.vars.iter().position(|v| r.vars[i].strip_prefix('c') == Some(v))) { if matches!(self.tr.l.o.n(m.vals[t].min(self.tr.l.o.nodes.len() as A - 1)), AN::Var(v) if !self.coded.contains(&v)) { return None } }
                if let (None, AN::Global(g, l)) = (r, hn) { let (g, l) = (self.text(g).to_string(), self.text(l).to_string()); r = self.special(&g, &l, &xs) }
                if let (Some((i, t)), false) = (r.wrap.iter().find(|w| matches!(**p, Pat::Var(i) if i == w.0)), m.raw) {
                if let (true, Some(&(Mode::Explicit, _, x))) = (rules.iter().any(|r| r.checked == 3), xs.last()) {
                if let AN::Global(g, _) = hn { if !self.tr.l.o.alts.contains_key(&r) && (self.text(g) == self.rs.funlike[3] || self.mk.contains_key(self.text(g))) {
                if let AN::Global(g, _) = self.tr.l.o.n(spine(&self.tr.l.o, b).0) {
                if let AN::Global(k, l) = self.tr.l.o.n(h) { 
                if let AN::Global(k, l) = self.tr.l.o.n(h) { if matches!(self.text(k), "◌≤ᵖ◌" | "◌<ᵖ◌" | "◌≥ᵖ◌" | "◌>ᵖ◌" | "◌∣ᵖ◌" | "◌∈ᵖ◌" | "◌⊆ₗᵖ◌" | "◌⊂ₗᵖ◌") {
                if let Some(d) = self.twin(i, "coe") { return Some(self.through("⟦◌⟧", first, xs[0].2, d, &ex)) }
                if let Some(d) = was { self.done = d; self.line.truncate(mark) }
                if let Some(r) = self.rule(rules, h, &[(Mode::Explicit, 0, xs[i].2), (Mode::Explicit, 0, xs[k].2)], 0) { self.done.insert(r, r); xs[k].2 = r }
                if let Some(x) = self.rule(rules, h, &xs, 1).filter(|&x| x != r && !matches!(self.tr.l.o.n(r), AN::Ann(..))) { self.o().alts.insert(r, x); }
                if let Some(x) = self.rule(rules, h, &xs, 4).filter(|&x| x != r) { self.o().shown.insert(r, x); }
                if let Some(x) = x { let y = tr.var(x, false); rhs = tr.l.o.app(rhs, y); vars.push((tr.v(x, false), "x".into())) }
                if m.bound.clone().iter().any(|b| self.free(a, b.1)) { return false }
                if m.vals[i] != NONE { if let (true, AN::Var(v)) = (m.vals[i] != a, n) { m.lost.push(v) } return soft || m.vals[i] == a }
                if RULES.get().is_none() { let g = tr.l.o.global(&name, &s.levels.join(", ")); let rhs = tr.at_vars(g, &bs); FAMILY.with_borrow_mut(|r| r.push((body, rhs, bs.iter().map(|b| (b.var, b.name.clone())).collect()))) }
                if self.unfolds(xs[0].2) { return None }
                if self.unfolds(ys[1].2) { return None }
                if show(crate::names::names().constant(self.text(k))?) != "SetLike.instMembership" { return None }
                if spine(self.o(), y).0 != h { return None }
                if tr.l.vars.iter().any(|(k, v)| k.1 && free.contains(v) && !bs.iter().any(|b| b.var == *v)) { continue }
                if unfold { for (&x, _) in xs.iter().zip(&bare).filter(|x| *x.1) { if let AN::Global(g, _) = self.tr.l.o.n(x) { let g = self.text(g).to_string(); self.line.push(g) } } }
                if unwrap && self.tr.l.o.inferable(x) { return Some(put(self.o(), x, &ys[n + 1..])) }
                if v == 0 { return None }
                if xs.len() != ps.len() || ps.iter().zip(&xs).any(|(p, x)| p.0 != x.0) || !self.fits(r, h, g, m, false, false) { return false }
                if xs.len() == n + 1 { self.o().alts.insert(f, x); }
                if xs.len() > 5 { self.families(&mut xs) }
                item: Some(c), pos: rs.pos[c as usize], lenient: false, var: None, novar: None, strict: false, soft: false, kinds: vec![], must: String::new(), at: "-".into(), cast: None, wrap: vec![] })
                let (a, b, f) = (self.go(a), self.go(b), self.o().global("∃", ""));
                let (a, d) = (self.go(xs[0].2), self.o().global(&format!("{g}-sort"), l));
                let (bare, unfold): (Vec<bool>, bool) = (t.match_indices('$').map(|(i, _)| t[i + 1..].starts_with('g')).collect(), t.starts_with("cunfold "));
                let (d, op) = (tr.at_vars(g, &bs), tr.l.o.named(op, Mode::Implicit, "F", ty));
                let (d, t) = (self.o().named(d, Mode::Implicit, &label, a), self.o().call("Set", l, &[xs[0].2]));
                let (f, p) = (self.o().named(f, Mode::Implicit, "α", a), self.o().lam(v, b));
                let (f, ys) = (self.o().global(&form, &l), ys.iter().map(|x| (x.0, x.1, self.go(x.2))).collect::<Vec<_>>());
                let (g, bs) = (tr.own_global(c, "main"), d.slots.iter().find(|s| s.name == name)?.binders.clone());
                let (g, op) = (tr.l.o.global(&name, &s.levels.join(", ")), tr.l.o.global(op, &l));
                let (g, xs) = spine(self.o(), a);
                let (h, mut xs) = spine(self.o(), a);
                let (h, ps) = p.spine();
                let (h, xs) = spine(&tr.l.o, a);
                let (h, xs) = spine(n.o(), *t);
                let (h, ys) = spine(self.o(), b);
                let (h, ys) = spine(self.o(), ex[0]);
                let (h, ys) = spine(self.o(), y);
                let (i, b) = (tr.cx.call("EquivLike.toFunLike", &ls, &[ys[0], ys[1], ys[2], i]), tr.cx.bind(Lam, &[x], ys[2]));
                let (i, Kind::Ind(d)) = (crate::base::labels(s).iter().position(|f| f == self.text(l))?, &decl(s).kind) else { return None };
                let (k, l) = (self.text(k).to_string(), self.text(l).to_string());
                let (k, zs) = spine(self.o(), ys[2].2);
                let (l, r) = if row.rule { (s.result, b) } else { 
                let (lhs, rhs) = (pat(&tr.l.o, &vs, lhs), pat(&tr.l.o, &vs, rhs));
                let (lhs, rhs, vs) = (crate::inst::calls(&mut tr, lhs), crate::inst::calls(&mut tr, rhs), vars.iter().map(|v| v.0).collect::<Vec<V>>());
                let (me, lhs) = (tr.at_vars(g, &bs), crate::inst::calls(&mut tr, lhs));
                let (mut lhs, mut rhs) = (pat(&tr.l.o, &vars, l), pat(&tr.l.o, &vars, r));
                let (name, result, body) = (format!("{stem}-{end}"), vs.iter().rev().fold(ty, |t, &v| tr.l.o.mk(AN::Pi(Mode::Explicit, v, obj, t))), tr.l.o.lams(vs, body));
                let (name, vs) = (crate::base::item_name(c, "main"), vars.iter().map(|v| v.0).collect::<Vec<V>>());
                let (num, lit) = (row.num.as_ref().and_then(|n| at(n)), row.lit.as_ref().and_then(|n| at(n)));
                let (ps, mut t) = (decl(to).levels.clone(), tr.cx.import(decl(to).ty, &[], &[]));
                let (xs, mark) = (self.tr.l.o.lists[xs as usize].clone(), self.line.len());
                let AN::Global(k, _) = self.tr.l.o.n(k) else { return None };
                let AN::Global(k, l) = self.tr.l.o.n(h) else { return None };
                let AN::Lam(v, b) = self.tr.l.o.n(ex[0]) else { return None };
                let AN::Sigma(v, a, b) = self.tr.l.o.n(ex[0]) else { return None };
                let at = rhs.spine().1.first().filter(|_| class).and_then(|x| key(x.2)).unwrap_or_default();
                let at = |n: &str| s.binders.iter().position(|b| b.name.trim_end_matches('\'') == n);
                let at: Vec<_> = decl(k).levels.iter().filter_map(|u| FORGET.iter().position(|p| p == u).map(|j| ls[j])).collect();
                let Body::Term(b) = s.body else { unreachable!() };
                let both = tr.l.o.call("", "", &[me, lhs]);
                let class = matches!(rhs.spine().0, Pat::Global(g, _) if matches!(&g[..], "⇓" | "⇑" | "↥₁◌" | "⟦◌⟧"));
                let d = self.twin(zs.last()?.2, "sort")?;
                let f = put(self.o(), h, &ys);
                let f = self.build(r, f, m)?;
                let f = self.build(r, f, m)?;
                let form = crate::base::item_name(item, "form");
                let free = tr.l.o.variables(&[result, body]);
                let head = row.head.first().map(|v| (at(v).unwrap(), row.head[1..].iter().filter_map(|n| find(n)).map(|c| crate::base::item_name(c, "main")).collect()));
                let hn = self.tr.l.o.n(h);
                let holes = s.name.matches('◌').count();
                let i = xs.iter().rfind(|x| x.0 == Mode::Inst)?.2;
                let item = heads.iter().filter_map(|g| own.get(g).copied()).max_by_key(|&c| rs.pos[c as usize]);
                let item = self.tr.l.used.iter().find(|u| u.1 == "code" && light(level::item_mask(u.0).0) && crate::base::item_name(u.0, "code") == k)?.0;
                let kinds = vars.iter().map(|&v| { let x = tr.l.vars.iter().find(|(k, w)| **w == v && !k.1)?.0.0; let t = tr.cx.local_type(x); structure(&mut tr, t) }).collect();
                let label = self.text(xs[0].1).to_string();
                let left = rhs.spine().1.iter().filter(|x| x.0 == Mode::Explicit).count();
                let lenient = !row.soft && lhs.spine().1.iter().any(|x| x.0 == Mode::Explicit && !matches!(x.2, Pat::Var(_) | Pat::Nat(_)));
                let lenient = matches!(rhs, Pat::App(..)) || !class;
                let ls = tr.cx.ls(kl);
                let mut b = x;
                let mut bs = tr.binders(&xs, &sig, &sig.takes, true);
                let mut heads = vec![];
                let mut ls = kl.clone();
                let mut name = crate::names::names().param(name);
                let mut r = self.join(r).or_else(|| self.natural(r)).unwrap_or(r);
                let mut r = self.rule(rules, h, &xs, 0);
                let mut rhs = tr.l.o.named(op, Mode::Inst, "d", d);
                let mut t = self.tr.cx.import(decl(d.ctors[0]).ty, &[], &[]);
                let mut vars: Vec<(V, String)> = bs.iter().map(|b| (b.var, b.name.clone())).collect();
                let mut x = if plain { m.raw = true; let x = self.build(r, p, m); m.raw = false; self.go(x?) } else { self.build(r, p, m)? };
                let need = if row.home[0].is_empty() && (holes > 2 || left > 0 || row.fix[0].is_none()) { holes.saturating_sub(left) } else { 0 };
                let op = pattern(self.tr, g).filter(|op| op.matches('◌').count() == ex.len())?;
                let Pat::Var(i) = **x else { unreachable!() };
                let Pi(t, _) = self.tr.cx.n(t) else { return None };
                let plain = !m.raw && matches!(p.spine().0, Pat::Global(g, _) if crate::names::names().constant(g).and_then(row).is_none());
                let plain = row(c).is_some() && matches!(n.tr.l.o.n(h), AN::Global(g, _) if crate::names::names().constant(n.text(g)).is_some_and(|k| crate::base::all(k).is_empty() && decl(k).proj.is_none_or(|_| crate::inst::has_slot(k))));
                let r = r.unwrap_or_else(|| {
                let rules = match hn { AN::Global(g, _) => self.rules(g, false), AN::Proj(_, l) => self.rules(l, true), _ => &[] };
                let s = crate::inst::slot(&mut tr, s);
                let s = self.kind(x)?;
                let Some(unwrap) = r.cast else { continue };
                let t = self.text(s);
                let to = named("EquivLike.toFunLike");
                let vars: Vec<V> = s.binders.iter().map(|b| b.var).collect();
                let was = unfold.then(|| std::mem::take(&mut self.done));
                let x = self.go(x?);
                let x = self.go(xs[n].2);
                let x = w.trim_end_matches([' ', '(', ')']);
                let y = self.go(ex[0]);
                let y = self.go(ex[0]);
                let ys: Vec<_> = xs.iter().map(|x| (x.0, x.1, self.go(x.2))).collect();
                let ys: Vec<A> = ex.iter().map(|&x| self.go(x)).collect();
                let ys: Vec<A> = xs.into_iter().zip(bare).map(|(x, b)| if b { x } else { self.go(x) }).collect();
                loop {
                m.bound.push((*k, v)); let ok = self.fits(r, b, x, m, false, false); m.bound.pop(); ok
                m.raw = true; let x = self.build(r, x, m); m.raw = false;
                m.vals[i] = a;
                match r.levels.iter().position(|p| p == x) {
                match tr.l.o.n(h) {
                None
                out.push(Rule { lhs, rhs, vars: s.binders.iter().map(|b| b.name.clone()).collect(), levels: s.levels.clone(), need, num, lit, checked: row.checked, head, item, pos: item.map_or(0, |c| rs.pos[c as usize]), lenient, var: row.var.as_ref().and_then(|n| at(n)), novar: row.novar.as_ref().and_then(|n| at(n)), strict: row.levels, soft: row.soft, kinds, must: String::new(), at: String::new(), cast: None,
                out.push(Rule { lhs, rhs, vars: vars.into_iter().map(|v| v.1).collect(), levels: level::level_params(c), need: !lenient as usize, num: None, lit: None, checked: 0, head: None,
                return r;
                return Some(f);
                rs.family.entry(name.clone()).or_default().push(Rule { lhs: pat(&tr.l.o, &vs, both), rhs: pat(&tr.l.o, &vs, rhs), vars: vars.into_iter().map(|v| v.1).collect(), levels: level::level_params(c), need: 0, num: None, lit: None, checked: 0, head: None,
                self.build(r, f, m)?
                self.done.insert(a, r);
                self.fits(r, x, y, m, false, false)
                self.o().app(f, x)
                self.o().named(f, Mode::Implicit, l, x)
                self.tr.l.used.insert((item, "form"));
                Some(put(self.o(), f, &ys))
                Some(self.o().app(f, p))
                Some(self.o().call(op, "", &ys))
                Some(self.through("↥◌", l, t, d, &ex))
                Some(self.through("↥◌", l, ys[1].2, d, &[ys[3].2]))
                STASH.with_borrow_mut(|r| r.push((lhs, rhs, vars)));
                t
                true
                true
                vars.extend(tr.l.vars.iter().filter(|(k, v)| k.1 && !bs.iter().any(|b| b.var == **v)).map(|(_, v)| (*v, "c".to_string())));
                while bs.iter().any(|b| b.name == name) { name.push('\'') }
                while let AN::Lam(_, c) = self.tr.l.o.n(b) { b = c }
                }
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
                } }
                });
                };
            "DFunLike" => { let b = tr.cx.beta(ys[2], &[x]); (tr.cx.bind(Pi, &[x], b), tr.cx.call("DFunLike.coe", &kl, &[ys[0], ys[1], ys[2], i])) }
            "FunLike" => { let b = tr.cx.bind(Lam, &[x], ys[2]); (tr.cx.bind(Pi, &[x], ys[2]), tr.cx.call("DFunLike.coe", &kl, &[ys[0], ys[1], b, i])) }
            "SetLike" => (tr.cx.call("Set", &kl[1..], &[ys[1]]), tr.cx.call("SetLike.coe", &kl, &[ys[0], ys[1], i])),
            &Pat::Var(i) => { if m.vals[i] == NONE { return None } if m.raw { m.vals[i] } else { self.go(m.vals[i]) } }
            ("El", 1) => {
            ("PProd" | "MProd", 2) if self.rs.pairs => { let (a, b, v) = (self.go(ex[0]), self.go(ex[1]), self.o().blank()); Some(self.o().mk(AN::Sigma(v, a, b))) }
            ("Prod", 2) => { let (a, b, v) = (self.go(ex[0]), self.go(ex[1]), self.o().blank()); Some(self.o().mk(AN::Sigma(v, a, b))) }
            ("U-mk", 2) => { let (a, c) = (self.go(ex[0]), self.go(ex[1])); let f = self.o().call("⟨◌⟩", l, &[a]); Some(self.o().named(f, Mode::Inst, "c", c)) }
            ("∥◌∥₁", 1) => {
            (&Pat::Var(i), _) => {
            (_, 0) if g == self.rs.unit[0] => Some(self.o().global("Unit", "0")),
            (_, 0) if g == self.rs.unit[1] => Some(self.o().global("tt", "0")),
            (_, AN::Ann(_, e)) => self.fits(r, p, e, m, soft, root),
            (Pat::App(..) | Pat::Named(..), _) => {
            (Pat::Bound(k), AN::Var(v)) => m.bound.iter().rev().find(|b| b.0 == *k).is_some_and(|b| b.1 == v),
            (Pat::Global(..) | Pat::Named(..) | Pat::Proj(..), AN::Lam(v, b)) => match self.tr.l.o.n(b) { AN::App(f, x) if self.tr.l.o.n(x) == AN::Var(v) && !self.free(f, v) => self.fits(r, p, f, m, soft, false), _ => false },
            (Pat::Global(g, ls), AN::Global(h, l)) => { if g != self.text(h) { return false } for (p, l) in ls.iter().zip(self.text(l).split(", ")) { Self::level(r, p, l, m) } true }
            (Pat::Lam(k, _, b), AN::Lam(v, x) | AN::TLam(v, _, x)) => { m.bound.push((*k, v)); let ok = self.fits(r, b, x, m, false, false); m.bound.pop(); ok }
            (Pat::Nat(x), AN::Nat(k)) => *x == self.tr.l.o.nats[k as usize],
            (Pat::Pi(k, _, t, b), AN::Pi(_, v, u, x)) | (Pat::Sigma(k, _, t, b), AN::Sigma(v, u, x)) => {
            (Pat::Proj(x, l), AN::Proj(y, k)) => {
            (Pat::Univ(l), AN::Univ(k)) => { Self::level(r, l, self.text(k), m); true }
            (r.main, r.form, r.fix) = (w[0].into(), if w[1] == "-" { "" } else { w[1] }.into(), [f(a), f(b)]);
            // an implicit binder of the signature may be told by such a place alone
            // C, its category, FC, CC, and the FunLike of FC X Y
            // the families of codes and of FunLike that go with the instance
            // what the type tells is not looked up
            _ => false,
            _ => false,
            _ => None,
            _ => return None,
            _ => {
            _ => { let AN::App(f, p) = self.tr.l.o.n(b) else { return None }; let AN::Global(h, _) = self.tr.l.o.n(f) else { return None }; (names[1..].iter().position(|x| *x == self.text(h))? + 1, p) }
            _ => {}
            _ => {}
            _ => {}
            _ if g == self.rs.funlike[0] || g == self.rs.funlike[1] => {
            _ if g == self.rs.funlike[4] && ex.len() == 1 && !self.line.iter().any(|x| x == "Set") && self.me != format!("{g}-sort") && COE.read().unwrap().contains_key(&format!("{g}-sort")) => {
            _ if g == self.rs.funlike[5] && ex.len() == 1 => {
            _ if l.is_empty() && ex.len() == xs.len() && self.rs.cons.contains_key(g) => {
            add(tr, "cast", if unwrap { "Unwrap" } else { "Wrap" }, k, outer, &[("Inner", a), ("fn", b)], &[], Some((if unwrap { "⇓" } else { "⇑" }, b, None)));
            add(tr, "coe", "CoeFun", xs.len(), dom, &[("Arrow", a), ("fn", lam)], &[(x, "X"), (y, "Y")], Some(("⟦◌⟧", b, Some(f))));
            add(tr, "sort", "CoeSort", 1, f, &[("sort", b)], &[], None);
            add(tr, "sort", "CoeSort", n, ys[0], &[("sort", b)], &[], None);
            add(tr, "type", "CoeType", k, f, &[("sort", lam)], &[], Some(("↥₁◌", lhs, None)));
            AN::Ann(t, x) => { let t = self.go(t); AN::Ann(t, self.go(x)) }
            AN::Case(c, s, x) => AN::Case(c, s, self.go(x)),
            AN::Coe(v, xs) => AN::Coe(v, self.list(xs)),
            AN::Elim(x, ms, cs) => { let x = self.go(x); let ms = self.list(ms); AN::Elim(x, ms, self.list(cs)) }
            AN::Global(..) | AN::App(..) | AN::Named(..) | AN::Proj(..) => {
            AN::Global(g, _) => self.rs.ops.contains(self.text(g)) && xs.iter().any(|x| x.0 == Mode::Explicit) && xs.iter().all(|x| x.0 != Mode::Explicit || self.numeric(x.2)),
            AN::Global(g, _) => { let c = crate::names::names().constant(self.text(g))?; self.tr.cx.import(decl(c).ty, &[], &[]) }
            AN::Global(g, _) if crate::names::names().constant(o.text(g)).is_some_and(|k| sealed(k) || matches!(decl(k).kind, Kind::Ind(_))) => todo.extend(xs.iter().map(|x| x.2)),
            AN::Lam(v, x) => {
            AN::Lam(w, _) if w == v => return false,
            AN::Let(v, t, e, x) => { let (t, e) = (self.go(t), self.go(e)); AN::Let(v, t, e, self.go(x)) }
            AN::Mark(k, x) => AN::Mark(k, self.go(x)),
            AN::Nat(_) => true,
            AN::Pi(_, w, t, _) | AN::Sigma(w, t, _) | AN::TLam(w, t, _) if w == v => return self.free(t, v),
            AN::Pi(k, v, t, x) => { let t = self.go(t); AN::Pi(k, v, t, self.go(x)) }
            AN::Proj(x, l) => {
            AN::Raw(s, xs) => {
            AN::Record(l, xs) => AN::Record(l, self.list(xs)),
            AN::Sigma(v, t, x) => { let t = self.go(t); AN::Sigma(v, t, self.go(x)) }
            AN::TLam(v, t, x) => { let t = self.go(t); AN::TLam(v, t, self.go(x)) }
            AN::Tuple(xs) => AN::Tuple(self.list(xs)),
            AN::Unfold(k, x) => AN::Unfold(k, self.go(x)),
            AN::Var(v) => self.tr.cx.local_type(*self.locals.get(&v)?),
            AN::Var(v) if xs.is_empty() => { r.insert(v); }
            AN::Var(w) => return w == v,
            Body::Data { ctors, .. } => for c in ctors { c.1 = n.go(c.1) },
            Body::Record(fs) => for f in fs { f.2 = n.go(f.2) },
            Body::Term(t) => {
            crate::names::names().part(&name, c);
            else if *x == "also" { r.also = true } else if *x == "checked" { r.checked = 1 } else if *x == "cat" { r.checked = 2 } else if *x == "after" { r.checked = 3 } else if *x == "shown" { r.checked = 4 }
            else if *x == "el" { r.el = true }
            else if *x == "first" { r.first = true }
            else if *x == "levels" { r.levels = true }
            else if *x == "never" { r.never = true }
            else if *x == "pattern" { r.pattern = true }
            else if *x == "soft" { r.soft = true }
            else if let Some(v) = x.strip_prefix("head=") { r.head = v.split(',').map(String::from).collect() }
            else if let Some(v) = x.strip_prefix("late=") { r.late = Some(v.into()) }
            else if let Some(v) = x.strip_prefix("lit=") { r.lit = Some(v.into()) }
            else if let Some(v) = x.strip_prefix("novar=") { r.novar = Some(v.into()) }
            else if let Some(v) = x.strip_prefix("num=") { r.num = Some(v.into()) }
            else if let Some(v) = x.strip_prefix("var=") { r.var = Some(v.into()) }
            else if let Some(v) = x.strip_prefix("wrap=") { r.wrap = v.split(',').map(String::from).collect() }
            Err(f) => eprintln!("note {}: {} {}", row.lean, f.kind, f.msg),
            for &(x, name) in more {
            for (end, vs, (ty, body)) in [("hom_coded", &[vx, vy][..], coded(tr, fc)), ("carrier_coded", &[vx][..], coded(tr, a)), ("hom_fun_like", &[vx, vy][..], (tr.ty(flt), tr.val(fl)))] {
            for (lhs, rhs, vars) in FAMILY.take() {
            for (lhs, rhs, vars) in STASH.take() {
            for (n, x) in [(&r.main, r.fix[0]), (&r.form, r.fix[1])] { if let Some(x) = x { fix.insert(n.clone(), x); } }
            for b in &mut bs { if b.mode == Mode::Explicit { b.mode = Mode::Implicit } }
            for b in &mut bs { if told.contains(&b.var) && !said.contains(&b.var) { b.mode = Mode::Implicit } }
            for k in (i.saturating_sub(5)..i).filter(|&k| xs[k].0 == Mode::Inst).collect::<Vec<_>>() {
            for s in &d.slots {
            for s in &d.slots { if s.lean.is_empty() { crate::pretty::register(&tr.l.o, s) } }
            for w in l.split_inclusive([' ', '(', ')']) {
            for x in &xs[n..] { let y = self.go(x.2); f = self.o().app(f, y) }
            if !self.fits(r, &r.lhs, a, &mut m, false, true) { continue }
            if class == "CoeType" { l = if l == "1" { "0".into() } else { let Some(l) = l.strip_suffix(" + 1").filter(|l| !l.contains(' ')) else { return }; l.into() } }
            if let (Some((op, lhs, x)), None) = (rule, RULES.get()) {
            if let (Some(k), name) = (find("CategoryTheory.forget").filter(|&k| decl(k).module < decl(c).module), format!("{stem}-forget")) {
            if let (true, Pat::Global(_, ls), AN::Global(_, l)) = (r.strict, r.lhs.spine().0, self.tr.l.o.n(h)) { if Self::levels(r, &m, ls) != self.text(l) { continue } }
            if let AN::Nat(_) = self.tr.l.o.n(f) { let t = self.o().global("ℕ", ""); f = self.o().mk(AN::Ann(t, f)) }
            if let Some((i, names)) = &r.head { let t = spine(&self.tr.l.o, at(*i)).0; if !matches!(self.tr.l.o.n(t), AN::Global(g, _) if names.iter().any(|x| x == self.text(g))) { continue } }
            if let Some(c) = r.item { self.tr.l.used.insert((c, "main")); }
            if let Some(f) = d.fail { std::panic::panic_any(f) }
            if let Some(h) = x.strip_prefix('@') { let (a, b) = h.split_once('/').unwrap_or((h, h)); r.home = [a.into(), b.into()] }
            if m.lost.iter().any(|&v| self.implicit.contains(&v) && !m.vals.iter().any(|&x| self.free(x, v))) { continue }
            if r.cast.is_some() { let ys: Vec<_> = xs.iter().map(|x| (x.0, x.1, self.go(x.2))).collect(); let p = put(self.o(), h, &ys); self.o().shown.insert(f, p); }
            if r.checked != checked || r.pos >= self.pos { continue }
            if r.novar.is_some_and(|i| matches!(self.tr.l.o.n(at(i)), AN::Var(_))) { continue }
            if r.num.is_some_and(|i| !self.numeric(at(i))) || r.lit.is_some_and(|i| !matches!(self.tr.l.o.n(at(i)), AN::Nat(_))) { continue }
            if r.var.is_some_and(|i| !matches!(self.tr.l.o.n(spine(&self.tr.l.o, at(i)).0), AN::Var(_))) { continue }
            if self.line.contains(&r.at) {
            if tr.alev(arrow) != tr.alev(dom) { return out }
            if tr.l.vars.iter().any(|(k, v)| k.1 && free.contains(v) && !bs.iter().any(|b| b.var == *v)) { return }
            if xs.len() < n + r.need || xs[n..].iter().any(|x| x.0 != Mode::Explicit) { continue }
            if xs.len() > n && !self.tr.l.o.inferable(f) { continue }
            let (a, b) = (tr.l.o.list(&labels), tr.l.o.list(&fields.iter().map(|x| x.1).collect::<Vec<_>>()));
            let (a, b) = (tr.ty(inner), tr.val(f));
            let (a, b) = w[2].split_once('/').unwrap_or((w[2], w[2]));
            let (a, b, v) = (tr.ty(arrow), tr.val(e), tr.v(f, false));
            let (arrow, fam, g) = (tr.cx.bind(Pi, &[z], b), tr.cx.bind(Lam, &[z], b), tr.cx.app(hom, f));
            let (b, v) = (tr.ty(e), tr.v(xs[1], false));
            let (b, v) = (tr.ty(t), tr.v(s, false));
            let (Body::Term(b), g) = (&s.body, tr.l.o.global(&s.name, &s.levels.join(", "))) else { return None };
            let (f, b, v) = (tr.cx.local_type(xs[k]), tr.ty(e), tr.v(xs[k], false));
            let (f, e) = (tr.cx.local_type(xs[1]), tr.cx.apps(me, &xs));
            let (f, x) = (tr.cx.apps(me, &xs[..k]), tr.cx.apps(me, &xs[..=k]));
            let (fc, a, b, fl) = (tr.cx.beta(ys[2], &[x, y]), tr.cx.beta(ys[3], &[x]), tr.cx.beta(ys[3], &[y]), tr.cx.beta(ys[4], &[x, y]));
            let (from, to) = (tr.cx.local_type(xs[k]), tr.cx.infer(x));
            let (g, lam) = (tr.own_global(item, "main"), tr.l.o.lam(v, b));
            let (i, lv) = (tr.cx.apps(me, &xs), tr.cx.above(&[r, *xs.last().unwrap_or(&r)]));
            let (k, e) = (xs.len() - 1, tr.cx.apps(me, &xs));
            let (mut l, ty) = (tr.alev(f), tr.ty(f));
            let (mut told, mut said, mut todo) = (Set::default(), Set::default(), vec![(ty, true)]);
            let (outer, inner) = if unwrap { (from, to) } else { (to, from) };
            let (p, up) = (tr.cx.bind(Lam, &[x], p), tr.cx.lsucc(kl[1]));
            let (result, body) = (tr.l.o.call(class, &l, &[ty]), tr.l.o.mk(AN::Record(a, b)));
            let (vx, vy, obj, flt) = (tr.v(x, false), tr.v(y, false), tr.ty(ys[0]), tr.cx.infer(fl));
            let (x, y) = (tr.cx.local(lv, ys[0], 0), tr.cx.local(lv + 1, ys[0], 0));
            let a = put(self.o(), h, &xs[..n]);
            let AN::Global(g, _) = self.tr.l.o.n(spine(&self.tr.l.o, xs[i].2).0) else { continue };
            let at = |i: usize| if m.vals[i] != NONE { m.vals[i] } else { a };
            let b = tr.l.o.lam(v, b);
            let b = tr.l.o.lam(v, b);
            let coded = |tr: &mut Tr, t: E| { let (l, u) = (tr.alev(t), tr.ty(t)); (tr.l.o.call("Coded", &l, &[u]), tr.code(t)) };
            let d = tr.translate(c, false);
            let d = tr.translate(c, false);
            let d = tr.translate(c, false);
            let e = tr.cx.call("DFunLike.coe", &ls, &[fc, a, fam, fl, g]);
            let f = tr.cx.local(lv + 2, dom, 0);
            let f = |s: &str| if s == "-" { None } else { Some((s.chars().next().unwrap(), s[1..].parse::<u16>().unwrap())) };
            let free = tr.l.o.variables(&[result, body]);
            let h = self.o().global("", "");
            let hom = tr.cx.apps(hom, &[&ys[..], &[i, x, y]].concat());
            let hom = tr.cx.mk(Const(named("CategoryTheory.ConcreteCategory.hom"), kl));
            let labels: Vec<Sym> = fields.iter().map(|x| tr.l.o.sym(x.0)).collect();
            let lam = tr.l.o.lam(v, b);
            let lhs = tr.at_vars(g, &s.binders[..s.binders.len() - 1]);
            let ls = [tr.cx.sort_of(fc), tr.cx.sort_of(a), tr.cx.sort_of(b)];
            let m = tr.cx.call("SetLike.instMembership", &kl, &[ys[0], ys[1], i]);
            let mut bs = tr.binders(&xs[..n], &sig, &if elem { vec![false; n] } else { sig.takes.clone() }, true);
            let mut m = M { vals: vec![NONE; r.vars.len()], lv: vec![None; r.levels.len()], bound: vec![], raw: false, lost: vec![] };
            let mut out = vec![];
            let mut out = vec![];
            let mut s = String::new();
            let n = r.lhs.spine().1.len();
            let name = format!("{}-{end}", crate::base::item_name(item, "main"));
            let p = tr.cx.call("Membership.mem", &[kl[1], kl[0]], &[ys[1], ys[0], m, s, x]);
            let Pi(dom, _) = tr.cx.n(t) else { return out };
            let s = d.slots.iter().find(|s| s.name.ends_with("-coded"))?;
            let s = tr.cx.local(lv, ys[0], 0);
            let Some(mut f) = self.build(r, &r.rhs, &mut m) else { continue };
            let Some(rules) = self.rs.family.get(self.text(g)).filter(|_| xs[i].0 != Mode::Explicit) else { continue };
            let stem = tr.cx.head_const(ys[0]).map(|k| crate::base::item_name(k, "main")).filter(|k| crate::names::names().constant(&format!("{k}-hom_coded")).is_none_or(|o| o == c)).unwrap_or(s.name.clone());
            let t = tr.cx.call("Subtype", &[up], &[ys[1], p]);
            let t = tr.cx.infer(hom);
            let z = tr.cx.local(lv + 3, a, 0);
            n => n,
            Ok(v) => for r in v { match key(&r.lhs) { Some(k) => match k.strip_prefix(".λ") { Some(k) => rs.lams.entry(k.into()).or_default().push(r), None => { let v = rs.by.entry(k).or_default(); v.insert(if row.first { 0 } else { v.len() }, r) } }, None => {} } },
            out
            out.push(s)
            out.push(Slot { name, lean: String::new(), kind: "def", levels: s.levels.clone(), binders: bs, result, body: Body::Term(body), abbrev: true, instance: true, unfolding: vec![], mutual: 0 });
            Pat::App(f, p) => {
            Pat::Bound(k) => { let v = m.bound.iter().rev().find(|b| b.0 == *k)?.1; self.o().var(v) }
            Pat::Global(g, ls) => { let l = Self::levels(r, m, ls); if let Some(c) = crate::names::names().constant(g) { self.tr.l.used.insert((c, "main")); } self.o().global(g, &l) }
            Pat::Lam(k, h, b) => { let v = bind(self, m, *k, h); let b = self.build(r, b, m)?; m.bound.pop(); self.o().lam(v, b) }
            Pat::Named(f, k, _, x) if matches!(**x, Pat::Var(i) if m.vals[i] == NONE && (r.lhs.count(i) == 0 || r.vars[i].starts_with('c') && r.vars.iter().any(|v| *v == r.vars[i][1..]))) => {
            Pat::Named(f, k, l, x) => { let (f, x) = (self.build(r, f, m)?, self.build(r, x, m)?); self.o().named(f, *k, l, x) }
            Pat::Named(f, Mode::Implicit, l, x) if !m.raw && !matches!(**x, Pat::Var(_)) => {
            Pat::Nat(k) => self.o().nat(k.clone()),
            Pat::Pi(k, h, t, b) => { let t = self.build(r, t, m)?; let v = bind(self, m, *k, h); let b = self.build(r, b, m)?; m.bound.pop(); self.o().mk(AN::Pi(Mode::Explicit, v, t, b)) }
            Pat::Proj(x, l) => { let x = self.build(r, x, m)?; self.o().proj(x, l) }
            Pat::Sigma(k, h, t, b) => { let t = self.build(r, t, m)?; let v = bind(self, m, *k, h); let b = self.build(r, b, m)?; m.bound.pop(); self.o().mk(AN::Sigma(v, t, b)) }
            Pat::Univ(l) => { let l = Self::levels(r, m, std::slice::from_ref(l)); if l.is_empty() { return None } self.o().univ(&l) }
            return out;
            return out;
            return out;
            return out;
            return Some(f);
            Some((h, w, u, c)) if h == g => (0, self.o().mk(AN::TLam(w, u, c))),
            Some(out)
            Some(Rule { lhs: pat(&tr.l.o, &[], *b), rhs: pat(&tr.l.o, &[], g), vars: vec![], levels: s.levels.clone(), need: 0, num: None, lit: None, checked: 0, head: None,
            while let Some((a, plain)) = todo.pop() {
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
        ("∃", None, false, "ml.Base.Logic"), ("↥₁◌", None, false, "ml.Base.Notation"), ("CoeType", None, false, "ml.Base.Notation"), ("⇓", None, false, "ml.Base.Notation"), ("⇑", None, false, "ml.Base.Notation"), ("Unwrap", None, false, "ml.Base.Notation"), ("Wrap", None, false, "ml.Base.Notation")];
        (h, xs)
        .map(|u| (crate::base::item_name(u.0, "main"), u.0)).collect();
        // more: further binders; rule: the operator, and the term that it is written for
        add(tr, "coe", "CoeFun", n, ys[0], &[("Arrow", a), ("fn", b)], &[], None);
        AN::Ann(_, e) => pat(o, vars, e),
        AN::App(f, x) => Pat::App(go(f), go(x)),
        AN::Global(g, l) => Pat::Global(o.text(g).into(), o.text(l).split(", ").filter(|x| !x.is_empty()).map(String::from).collect()),
        AN::Lam(v, b) => match *go(b) { Pat::App(f, x) if matches!(*x, Pat::Bound(w) if w == v) && !f.has(v) => *f, b => Pat::Lam(v, hint(v), Box::new(b)) },
        AN::Named(f, m, l, x) => Pat::Named(go(f), m, o.text(l).into(), go(x)),
        AN::Nat(k) => Pat::Nat(o.nats[k as usize].clone()),
        AN::Pi(_, v, t, b) => Pat::Pi(v, hint(v), go(t), go(b)),
        AN::Proj(x, l) => Pat::Proj(go(x), o.text(l).into()),
        AN::Sigma(v, t, b) => Pat::Sigma(v, hint(v), go(t), go(b)),
        AN::Univ(l) => Pat::Univ(o.text(l).into()),
        AN::Var(v) => vars.iter().position(|&w| w == v).map_or(Pat::Bound(v), Pat::Var),
        binders.insert(at, Binder { mode: Mode::Explicit, name: "by".into(), var, ty });
        binders[k].mode = Mode::Implicit;
        deep();
        else if let (Some((x, "1")), "1") = (p.split_once(" + "), l) { Self::level(r, x, "0", m) }
        else if let (Some((x, k)), Some((y, j))) = (p.split_once(" + "), l.split_once(" + ")) { if k == j && !l.contains('⊔') { Self::level(r, x, y, m) } }
        f
        for &x in rest { let y = self.go(x); f = self.o().app(f, y) }
        for (b, p) in r.binders.iter_mut().zip(&plain.binders) { if !lost.is_empty() && b.mode == Mode::Explicit && { let f = tr.l.o.variables(&[p.ty]); lost.iter().any(|v| f.contains(v)) } { b.ty = p.ty } }
        for (x, b) in xs.iter().zip(bs.iter()) { let y = self.go(x.2); f = self.o().named(f, b.0, &b.1, y) }
        for b in &mut binders { if b.mode == Mode::Inst && told.contains(&b.var) { b.mode = Mode::Implicit } }
        for b in &mut r.binders { b.ty = n.go(b.ty) }
        for i in 0..xs.len() {
        for l in ls {
        for r in r { if let Some(k) = key(&r.lhs) { let v = rs.by.entry(k).or_default(); v.insert(if carrier(c) { v.len() } else { 0 }, r) } }
        for r in rules {
        for x in &w[if rule { 0 } else { 3 }..] {
        if !decl(ind).class && (fields < 2 || matches!(show(ind), "Subtype" | "Fin" | "Sigma" | "PSigma" | "PProd" | "Prod" | "Complex" | "Rat")) { return None }
        if !env().binders(decl(c).ty).is_empty() || env().size(v) > 12 || !env().constants(v).iter().any(|&k| show(k) == "CategoryTheory.Bundled") { continue }
        if !lost.is_empty() { let after = named(&tr.l.o, &r); if lost.iter().any(|v| !after.contains(v)) { r.result = plain.result } }
        if !matches!(class, "DFunLike" | "FunLike" | "EquivLike" | "SetLike") || tr.cx.head_const(ys[0]).is_none() { return out }
        if !rule && !l.starts_with("note ") { continue }
        if !rule {
        if a == NONE { return a }
        if a == NONE || o.depth(a) < o.vars[v as usize].depth { return false }
        if carrier {
        if cast(c).is_none() && !carrier(c) && !(decl(c).instance && concrete.is_some_and(|k| env().constants(decl(c).ty).contains(&k))) { continue }
        if class == "CategoryTheory.ConcreteCategory" && !matches!(tr.cx.n(tr.cx.head(ys[0])), Local(..)) {
        if class == "SetLike" {
        if crate::base::made(ty).is_some() { return None }
        if elem {
        if fields == 2 && crate::base::field_label(level::item(ind, z), 0) == "0" && crate::base::made(level::item(ind, z)).is_none() { return Some(self.o().tuple(&[xs[xs.len() - 2].2, xs[xs.len() - 1].2])) }
        if g == self.rs.funlike[3] && xs.len() == 4 { return Some(self.o().tuple(&[xs[2].2, xs[3].2])) }
        if let AN::Global(g, _) = self.tr.l.o.n(h) { let rules = self.rules(g, false); if let Some(r) = self.rule(rules, h, &xs, 2) { return r } }
        if let Kind::Ind(_) = decl(c).kind { return Some(c) }
        if let Some(&r) = self.done.get(&a) { return r }
        if let Some(&r) = self.free.get(&(a, v)) { return r }
        if let Some(&r) = self.numeric.get(&a) { return r }
        if let Some((k, unwrap)) = cast {
        if let Some(i) = r.levels.iter().position(|x| x == p) { m.lv[i].get_or_insert(l.into()); }
        if let Some(k) = key(&r.lhs) { rs.by.entry(k).or_default().push(r) }
        if let Some(r) = self.by.get(&k) { return r }
        if name == self.me { return None }
        if self.locals.is_empty() { self.locals = self.tr.l.vars.iter().filter(|(k, _)| !k.1).map(|(k, &v)| (v, k.0)).collect() }
        if self.text(g) == self.rs.funlike[2] { return self.twin(xs.last()?.2, end) }
        if self.text(t) != "ℕ" || xs.len() < 2 || self.tr.l.o.depth(xs[1].2) > 0 { return None }
        if sig.res != Res::Data || xs.len() != sig.params.len() + sig.takes.iter().filter(|x| **x).count() { return None }
        if tr.alev(arrow) != tr.alev(ys[0]) || tr.cx.is_prop(arrow) { return out }
        if w.iter().any(|x| x.strip_prefix("twin=").is_some_and(|c| !twin(c)) || x.strip_prefix("alone=").is_some_and(twin)) { continue }
        let (a, b) = (self.o().list(&labels), self.o().list(&vals));
        let (a, b) = (tr.ty(arrow), tr.val(f));
        let (a, b) = if let Sort(_) = tr.cx.n(ys[0]) { (tr.ty(ys[1]), tr.ty(ys[2])) } else { (tr.val(ys[1]), tr.val(ys[2])) };
        let (AN::Global(g, _), AN::Global(t, _)) = (self.tr.l.o.n(h), self.tr.l.o.n(xs.first()?.2)) else { return None };
        let (arrow, f) = match class {
        let (before, after) = (named(&tr.l.o, &plain), named(&tr.l.o, &r));
        let (c, ls) = tr.own(item);
        let (c, z) = level::item_mask(item);
        let (g, v, t, b) = one(self, a)?;
        let (h, xs) = spine(o, a);
        let (h, xs) = spine(self.o(), a);
        let (h, xs) = spine(self.o(), a);
        let (h, xs) = spine(self.o(), exact);
        let (h, xs) = spine(self.o(), i);
        let (h, ys) = tr.cx.spine(r);
        let (i, kl, lv) = (tr.cx.apps(me, &xs), tr.cx.ls(kl), tr.cx.above(&[r, *xs.last().unwrap_or(&r)]));
        let (k, rest) = match one(self, b) {
        let (l, f) = (tr.form_lev(s, b), tr.form_ty(s, b));
        let (mut h, mut xs) = (self, vec![]);
        let (sig, t) = (tr.sig(item), tr.cx.const_type(c, ls));
        let (ty, f) = (self.go(ty), self.o().global(op, l));
        let (ty, var) = (tr.l.o.raw("i$, [ 1 = 1 ↦ $ ]", &[binders[k].ty, x]), tr.l.o.new_var("by", 999));
        let (x, at) = (tr.l.o.var(binders[k].var), binders.iter().position(|b| b.mode == Mode::Explicit).unwrap() + 1);
        let (xs, r) = tr.open_sig(t, &sig);
        let AN::Global(g, l) = self.tr.l.o.n(h) else { return None };
        let bind = |s: &mut Self, m: &mut M, k: V, h: &str| { let d = m.vals.iter().map(|&x| if x == NONE { 0 } else { s.tr.l.o.depth(x) }).max().unwrap_or(0) + 2 + m.bound.len() as u32; let v = s.o().new_var(h, d); m.bound.push((k, v)); v };
        let bs = COE.read().unwrap().get(&name).cloned().filter(|bs| bs.len() == xs.len())?;
        let class = show(k);
        let Const(c, ls) = tr.cx.n(tr.cx.head(t)) else { return None };
        let Const(k, kl) = tr.cx.n(h) else { return out };
        let ex: Vec<A> = xs.iter().filter(|x| x.0 == Mode::Explicit).map(|x| x.2).collect();
        let f = self.o().named(f, Mode::Implicit, "F", ty);
        let first = l.split(", ").next().unwrap();
        let g = self.o().call(name, v, &[c]);
        let item = *self.mk.get(g)?;
        let k = s * 2 + dot as u32;
        let k = tr.name(tr.cx.head_const(b).unwrap(), "con");
        let Kind::Ctor { ind, fields, .. } = decl(c).kind else { return None };
        let Kind::Def(v, _) = decl(c).kind else { continue };
        let labels: Vec<Sym> = (0..fields).map(|i| { let l = crate::base::field_label(ty, i); self.o().sym(&l) }).collect();
        let lost: Vec<V> = s.binders.iter().filter(|b| b.mode == Mode::Implicit && before.contains(&b.var) && !after.contains(&b.var)).map(|b| b.var).collect();
        let me = tr.cx.mk(Const(c, ls));
        let mut add = |tr: &mut Tr, end: &str, class: &str, n: usize, f: E, fields: &[(&str, A)], more: &[(E, &str)], rule: Option<(&str, A, Option<E>)>| {
        let mut f = self.o().mk(AN::Global(s, l));
        let mut f = self.o().named(f, Mode::Inst, "d", d);
        let mut n = Note { tr, rs, pos, me: s.name.clone(), done: Map::default(), by: Map::default(), mk, free: Map::default(), numeric: Map::default(), line: vec![], coded, locals: Map::default(), implicit: s.binders.iter().filter(|b| b.mode == Mode::Implicit).map(|b| b.var).collect() };
        let mut out = vec![];
        let mut out = vec![];
        let mut r = Row { lean: format!("{}.{}", if rule { "TrRw" } else { "TrNote" }, q[0][5..].trim()), rule, ..Default::default() };
        let mut r = s.clone();
        let mut xs = vec![];
        let n = match (self.text(g), xs.len()) { ("𝟘", 2) => self.o().nat(Big::of(0)), ("𝟙", 2) => self.o().nat(Big::of(1)), ("#◌" | "#⟨◌⟩", 3) if matches!(self.tr.l.o.n(xs[2].2), AN::Nat(_)) => xs[2].2, _ => return None };
        let n = match self.tr.l.o.n(a) {
        let n = o.n(a);
        let n = self.tr.l.o.n(a);
        let n = xs.len();
        let name = format!("{}-{end}", self.text(g));
        let name = if u == v { "⌜◌⌝ₛ" } else if u == format!("{v} + 1") && !v.contains(' ') || (v, u) == ("0", "1") { "⌜◌⌝" } else { return x };
        let names: &[&str] = match self.text(g) { "∀ᵖ" => &["∀ᵖ", "∀₂ᵖ", "∀₃ᵖ", "∀₄ᵖ", "∀₅ᵖ", "∀₆ᵖ"], "∃ᵖ" => &["∃ᵖ", "∃₂ᵖ", "∃₃ᵖ", "∃₄ᵖ"], "∃" => &["∃", "∃₂", "∃₃", "∃₄"], _ => return None };
        let o = &self.tr.l.o;
        let Ok(Some(r)) = attempt(|| {
        let Ok(Some(r)) = attempt(|| {
        let one = |s: &Self, a: A| { let o = &s.tr.l.o; let AN::App(f, p) = o.n(a) else { return None }; let (AN::Named(g, _, _, t), AN::Lam(v, b)) = (o.n(f), o.n(p)) else { return None }; let AN::Global(g, _) = o.n(g) else { return None }; Some((g, v, t, b)) };
        let p = self.o().mk(AN::TLam(v, t, rest));
        let q: Vec<&str> = l.splitn(3, '"').collect();
        let r = attempt(|| {
        let r = if dot { self.rs.by.get(&format!(".{}", self.text(s))) } else { self.rs.by.get(self.text(s)) }.map_or(&[][..], |v| &v[..]);
        let r = match self.tr.l.o.n(h) {
        let r = self.o().mk(n);
        let r = xs.into_iter().any(|x| self.free(x, v));
        let rule = l.starts_with("rule ");
        let s = self.o().sym(&name);
        let s = tr.shape_of(b, Style::Native, false);
        let sig = self.tr.sig(item);
        let Some(at) = crate::names::names().constant(name).filter(|&at| self.rs.pos[at as usize] < self.pos && !matches!(self.tr.l.o.n(x), AN::Var(_))) else { return x };
        let Some(c) = find(&row.lean).filter(|_| !row.never && (!row.pattern || row.home[0].is_empty())) else { continue };
        let t = match self.tr.l.o.n(spine(&self.tr.l.o, a).0) {
        let told = told(&tr.l.o, binders.iter().filter(|b| b.mode == Mode::Explicit).map(|b| b.ty).collect());
        let twin = |c: &str| table.lines().any(|l| l.strip_prefix(c).is_some_and(|l| l.starts_with("\tgeneric\ttwin")));
        let ty = level::item(ind, z);
        let u = tr.l.o.univ(&l);
        let vals: Vec<A> = xs[xs.len() - fields..].iter().map(|x| x.2).collect();
        let vs: Vec<A> = binders.iter().filter(|x| x.mode == Mode::Explicit).map(|x| tr.l.o.var(x.var)).collect();
        let w: Vec<&str> = q[1].split(' ').collect();
        let x = self.go(exact);
        let x = tr.cx.local(lv + 1, ys[1], 0);
        let ys = tr.cx.spine(r).1;
        loop { match h { Pat::App(f, x) => { xs.push((Mode::Explicit, "", &**x)); h = f } Pat::Named(f, m, l, x) => { xs.push((*m, &l[..], &**x)); h = f } _ => break } }
        match &mut r.body {
        match (g, xs.len()) {
        match (p, n) {
        match n {
        match o.n(h) {
        match r {
        match self { Pat::Bound(w) => *w == v, Pat::App(a, b) | Pat::Named(a, _, _, b) | Pat::Pi(_, _, a, b) | Pat::Sigma(_, _, a, b) => a.has(v) || b.has(v), Pat::Lam(_, _, a) | Pat::Proj(a, _) => a.has(v), _ => false }
        match self { Pat::Var(j) => (*j == i) as usize, Pat::App(a, b) | Pat::Named(a, _, _, b) | Pat::Pi(_, _, a, b) | Pat::Sigma(_, _, a, b) => a.count(i) + b.count(i), Pat::Lam(_, _, a) | Pat::Proj(a, _) => a.count(i), _ => 0 }
        n => crate::fail!("note", "no pattern of {n:?}"),
        None
        o.parts(n, |x| xs.push(x));
        out
        out.join(", ")
        out.push(slot(&row.form, u, f))
        r
        r
        r
        r
        r
        r.result = n.go(r.result);
        return vec![slot("", a, b)];
        rs.push(r);
        self.by.insert(k, r);
        self.done.insert(a, r);
        self.free.insert((a, v), r);
        self.numeric.insert(a, r);
        self.o().named(g, Mode::Inst, "i", x)
        self.tr.l.used.insert((at, "main"));
        Some(f)
        Some(match p {
        Some(self.o().call(names.get(k + 1)?, "", &[p]))
        Some(self.o().mk(AN::Ann(xs[0].2, n)))
        Some(self.o().mk(AN::Record(a, b)))
        STASH.take(); FAMILY.take();
        structure(self.tr, t)
        t = tr.cx.const_value(c, ls)?;
        tr.l.o.call(&k, "", &vs)
        while let Lam(_, b) = tr.cx.n(t) { t = b }
        while let Pi(_, b) = tr.cx.n(t) { t = b }
        xs.reverse();
        }
        }
        }
        }
        }
        }
        }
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
        }) else { continue };
        }).inspect_err(|f| eprintln!("note {}: {} {}", show(c), f.kind, f.msg)) else { continue };
        });
        };
        };
        };
        };
        };
        };
    (a, xs)
    /** the constant with the slot, and its place */ item: Option<ItemId>, pos: u32, lenient: bool, var: Option<usize>, novar: Option<usize>, strict: bool, soft: bool, /** the structure of each variable */ kinds: Vec<Option<Name>>, /** an instance that must stand as it is */ must: String, /** the type at which the instance is looked up, and the cast */ at: String, cast: Option<bool>, /** a variable and its type */ wrap: Vec<(usize, Pat)> }
    // A notation must not drop the last place that tells an implicit binder.
    // A statement that says what a step computes to must not lose the step.
    // the row's own type knows nothing of seal.rs
    // the signatures that the rows need, on all threads
    /// soft: the place is implicit, so that the types make it right.
    /// The first row that fits the head of a, applied.
    /// The instance i with this ending, at the same arguments.
    /// The literal that may stand for a constructor's call where the type is known.
    /// The structure of which a is a value, if that is plain to see.
    /// ∀ᵖ λ x. ∀ᵖ λ y. p as ∀₂ᵖ λ x y. p
    /// ⌜ c ⌝ for the category x on c, if its levels allow that.
    /// 𝟘, 𝟙 and # n at ℕ, by an instance that computes
    attempt(|| {
    carrier(c) || ROWS.contains(&c)
    crate::dec_elim::shorten(tr, &mut r);
    crate::pretty::reduce(&mut tr.l.o, &mut r);
    crate::rec::tidy(tr, &mut r);
    env.join_notes(&format!("{base}/TrNote.dump"), &want);
    fn build(&mut self, r: &Rule, p: &Pat, m: &mut M) -> Option<A> {
    fn category(&mut self, v: &str, u: &str, c: A, exact: A) -> A {
    fn count(&self, i: usize) -> usize {
    fn families(&mut self, xs: &mut [(Mode, Sym, A)]) {
    fn fits(&mut self, r: &Rule, p: &Pat, a: A, m: &mut M, soft: bool, root: bool) -> bool {
    fn free(&mut self, a: A, v: V) -> bool {
    fn go(&mut self, a: A) -> A {
    fn has(&self, v: V) -> bool {
    fn join(&mut self, a: A) -> Option<A> {
    fn kind(&mut self, a: A) -> Option<Name> {
    fn level(r: &Rule, p: &str, l: &str, m: &mut M) {
    fn levels(r: &Rule, m: &M, ls: &[String]) -> String {
    fn list(&mut self, l: List) -> List { let xs: Vec<A> = self.tr.l.o.lists[l as usize].clone().into_iter().map(|x| self.go(x)).collect(); self.o().list(&xs) }
    fn literal(&mut self, g: &str, xs: &[(Mode, Sym, A)]) -> Option<A> {
    fn natural(&mut self, a: A) -> Option<A> {
    fn numeric(&mut self, a: A) -> bool {
    fn o(&mut self) -> &mut Out { &mut self.tr.l.o }
    fn rule(&mut self, rules: &'static [Rule], h: A, xs: &[(Mode, Sym, A)], checked: u8) -> Option<A> {
    fn rules(&mut self, s: Sym, dot: bool) -> &'static [Rule] {
    fn special(&mut self, g: &str, l: &str, xs: &[(Mode, Sym, A)]) -> Option<A> {
    fn spine(&self) -> (&Pat, Vec<(Mode, &str, &Pat)>) {
    fn text(&self, s: Sym) -> &str { self.tr.l.o.text(s) }
    fn through(&mut self, op: &str, l: &str, ty: A, d: A, rest: &[A]) -> A {
    fn twin(&mut self, i: A, end: &str) -> Option<A> {
    fn unfolds(&self, t: A) -> bool { matches!(self.tr.l.o.n(spine(&self.tr.l.o, t).0), AN::Global(g, _) if self.line.iter().any(|x| x == self.text(g))) }
    for (k, c) in crate::items::all_constants().into_iter().enumerate() { rs.pos[c as usize] = k as u32 }
    for (n, x) in [("◌≐◌", ('n', 4)), ("◌≭◌", ('n', 4)), ("◌⟺◌", ('n', 0)), ("◌≡◌", ('n', 4)), ("◌≢◌", ('n', 4)), ("¬◌", ('n', 3)), ("◌∨₁◌", ('r', 1)), ("◌⊎◌", ('r', 1)), ("◌↔◌", ('n', 0)), ("◌∙◌", ('r', 30))] { fix.insert(n.into(), x); }
    for _ in 0..8 {
    for c in crate::items::all_constants() {
    for c in crate::items::all_constants() {
    for l in own.lines() { if let Some((k, rest)) = l.split_once(' ').filter(|x| x.0.starts_with("infix")) { let mut w = rest.split(' '); let p = w.next().unwrap().parse().unwrap(); for x in w { fix.insert(x.into(), (k.chars().nth(5).unwrap_or('n'), p)); } } }
    for l in text.lines().skip_while(|l| !l.starts_with("end TrMeta")) {
    for o in ["≤", "<", "≥", ">", "∣", "⊆ₗ", "⊂ₗ"] { fix.insert(format!("◌{o}◌"), ('n', 50)); fix.insert(format!("◌{o}ᵖ◌"), ('n', 50)); }
    for r in rows() { if let (true, Some(c)) = (r.pattern, find(&r.lean)) { if let Kind::Def(v, _) = decl(c).kind { for k in env().constants(v) { if let Kind::Ctor { .. } = decl(k).kind { rs.cons.insert(crate::base::item_name(k, "con"), c); } } } } }
    for r in rows() { if r.rule { continue } let c = find(&r.lean).filter(|_| !r.also); v.push((&r.main, c, true, &r.home[0])); if !r.form.is_empty() { v.push((&r.form, c, false, &r.home[1])) } }
    for row in rows() {
    for s in ["HAdd.hAdd", "HMul.hMul", "HSub.hSub", "HDiv.hDiv", "Neg.neg", "Inv.inv", "OfNat.ofNat", "OfScientific.ofScientific"] { rs.ops.insert(name(s)); }
    for s in more { if !COE.read().unwrap().contains_key(&s.name) { COE.write().unwrap().insert(s.name.clone(), Arc::new(s.binders.iter().map(|b| (b.mode, b.name.clone())).collect())); } slots.push(s) }
    for x in "∀₂ᵖ ∀₃ᵖ ∀₄ᵖ ∀₅ᵖ ∀₆ᵖ ∃₂ᵖ ∃₃ᵖ ∃₄ᵖ ∃₂ ∃₃ ∃₄".split(' ') { v.push((x, None, false, "ml.Base.Logic")) }
    if !decl(item).instance && !elem && !carrier && cast.is_none() { return }
    if !env().casts.contains(&c) { return None }
    if find("PUnit").is_some_and(|c| crate::base::twin(c).is_some()) { rs.unit = [name("Unit"), name("Unit.unit")] }
    if let Some(k) = row.late.as_ref().and_then(|n| binders.iter().position(|b| b.name == *n)) {
    if let Some(x) = own(con) { return Some(x) }
    if row.home[0].is_empty() && !row.rule {
    if row.rule {
    if rows().is_empty() { return vec![] }
    if rows().is_empty() || level::is_copy(item) || tr.open.is_none() { return }
    if rs.pos[c as usize] >= rs.pos[level::item_mask(tr.l.item).0 as usize] { return None }
    if RULES.get().is_some() { return }
    if s.binders.iter().any(|b| b.mode == Mode::Implicit) {
    if sig.res == Res::Pred && !row.form.is_empty() {
    if written && trivial(&tr.l.o, r.result) && !trivial(&tr.l.o, plain.result) { r.result = plain.result }
    if written && trivial(&tr.l.o, r.result) && !trivial(&tr.l.o, whole) { r.result = whole }
    let &c = rs.cons.get(con)?;
    let (c, ls) = tr.own(item);
    let (d, w) = show(c).rsplit_once('.')?;
    let (h, xs) = spine(o, a);
    let (mut cx, k) = (crate::term::Cx::default(), named("CategoryTheory.ConcreteCategory"));
    let (mut rs, mut fix) = (vec![], Map::default());
    let (mut todo, mut seen, mut r) = (vec![t], Set::default(), r);
    let (xs, r) = tr.open_sig(t, &sig);
    let _ = BY.set(rs.iter().enumerate().filter_map(|(k, r)| Some((env.ids.get(&r.lean).copied().filter(|&c| env.decls[c as usize].is_some())?, k))).collect());
    let _ = FIX.set(fix);
    let _ = ROWS.set(rs);
    let _ = RULES.set(rs);
    let b = tr.cx.beta(v, &xs);
    let body = if row.pattern && RULES.get().is_some() {
    let body = if sig.res == Res::Former { tr.ty(b) } else { tr.data_arg(b, r) };
    let c = level::item_mask(tr.l.item).0;
    let carrier = carrier(item);
    let cast = cast(item);
    let coded: Set<V> = s.binders.iter().filter_map(|b| { let AN::App(g, x) = tr.l.o.n(b.ty) else { return None }; let (AN::Global(g, _), AN::Var(v)) = (tr.l.o.n(g), tr.l.o.n(x)) else { return None }; (b.mode == Mode::Inst && tr.l.o.text(g) == "Coded").then_some(v) }).collect();
    let concrete = find("CategoryTheory.ConcreteCategory");
    let cs: Vec<Name> = rows().iter().filter_map(|r| find(&r.lean)).collect();
    let elem = show(item) == "Set.Elem";
    let go = |a| Box::new(pat(o, vars, a));
    let hint = |v: V| o.text(o.vars[v as usize].hint).to_string();
    let mk: Map<String, ItemId> = tr.l.used.iter().filter(|u| u.1 == "main" && matches!(decl(level::item_mask(u.0).0).kind, Kind::Ctor { ind, .. } if matches!(&decl(ind).kind, Kind::Ind(i) if i.structure_like() && i.fields.is_some())))
    let mut binders = tr.binders(&xs, &sig, &sig.takes, false);
    let mut family = vec![];
    let mut out = vec![slot(&row.main, result, body)];
    let mut r = crate::inst::slot(tr, s);
    let mut r = Set::default();
    let mut r = slot(tr, &plain);
    let mut rs = Rules { pos: vec![u32::MAX; env().names.len()], ..Default::default() };
    let mut t = cx.import(decl(named("CategoryTheory.forget")).ty, &[], &[]);
    let mut tr = Tr::new();
    let mut v = vec![("◌≐◌", None, false, "ml.Base.Logic"), ("◌≭◌", None, false, "ml.Base.Logic"), ("◌⟺◌", None, false, "ml.Base.Logic"), ("ℕ#", None, false, "ml.Base.Notation"), ("⟨◌⟩", None, false, "ml.Base.Codes"), ("⟦◌⟧", None, false, "ml.Base.Notation"), ("CoeFun", None, false, "ml.Base.Notation"), ("↥◌", None, false, "ml.Base.Notation"), ("CoeSort", None, false, "ml.Base.Notation"),
    let mut xs = vec![];
    let name = |s: &str| find(s).map_or(String::new(), |c| crate::base::item_name(c, "main"));
    let named = |o: &Out, s: &Slot| o.variables(&s.binders.iter().map(|b| b.ty).chain([s.result]).collect::<Vec<_>>());
    let Ok(more) = attempt(|| {
    let own = std::fs::read_to_string(format!("{base}/../src/Base/Notation.antt")).unwrap_or_default();
    let own: Map<&str, Name> = names().into_iter().filter_map(|x| Some((x.0, x.1.filter(|_| x.3.is_empty())?))).collect();
    let plain = r;
    let pos = env().block(c).iter().map(|&x| rs.pos[x as usize]).min().unwrap();
    let r = row(item)?;
    let result = tr.result(r, sig.res);
    let rs = RULES.get()?;
    let sig = tr.sig(item);
    let slot = |name: &str, result, body| Slot { name: name.into(), lean: show(c).into(), kind: "def", levels: level::level_params(item), binders: binders.clone(), result, body: Body::Term(body), abbrev: true, instance: false, unfolding: vec![], mutual: 0 };
    let Some(rs) = RULES.get() else { return s.clone() };
    let Some(s) = if carrier || cast.is_some() { slots.first() } else { slots.last() }.filter(|s| s.abbrev || elem || carrier).cloned() else { return };
    let t = tr.cx.const_type(c, ls);
    let t = tr.cx.infer(b);
    let table = std::fs::read_to_string(format!("{base}/../NAMES.tsv")).unwrap_or_default();
    let text = std::fs::read_to_string(format!("{base}/TrNote.lean")).unwrap();
    let v = tr.cx.const_value(c, ls).unwrap();
    let want: Vec<(&str, bool)> = rs.iter().map(|r| (&r.lean[..], !r.rule && !r.also && r.home[0].is_empty())).collect();
    let whole = r.result;
    let written = s.kind == "thm" && !s.lean.is_empty() && decl(level::item_mask(tr.l.item).0).range.is_some();
    loop { match o.n(a) { AN::App(f, x) => { xs.push((Mode::Explicit, 0, x)); a = f } AN::Named(f, m, l, x) => { xs.push((m, l, x)); a = f } _ => break } }
    match o.n(a) {
    match part { "main" | "code" => Some(r.main.clone()), "form" => Some(r.form.clone()), _ => None }
    matches!(o.n(h), AN::Global(g, _) if matches!(o.text(g), "Path" | "◌≡◌" | "◌↔◌" | "◌≐◌")) && matches!(xs[..], [.., x, y] if x.2 == y.2)
    matches!(w, "wrap" | "unwrap").then(|| Some((env().binders(decl(find(d)?).ty).len(), w == "unwrap")))?
    None
    out
    parallel(crate::items::threads(), cs.len(), || { let mut t = Tr::new(); t.open = Some(open); t }, |t, k| { let _ = attempt(|| t.translate(cs[k], false)); });
    Proj(Box<Pat>, String), Univ(String), Nat(Big) }
    r
    r
    rs.funlike = [name("DFunLike.coe"), name("SetLike.coe"), name("EquivLike.toFunLike"), name("Prod.mk"), name("Set.Elem"), name("Subtype")];
    rs.pairs = find("PProd").is_some_and(|c| crate::base::twin(c).is_some());
    slots.extend(family);
    Some(&row(c)?.main)
    static ROWS: LazyLock<Set<Name>> = LazyLock::new(|| rows().iter().filter(|r| r.main.starts_with('↥')).filter_map(|r| find(&r.lean)).flat_map(|c| match decl(c).kind { Kind::Def(v, _) => env().constants(v), _ => vec![] }).filter(|&k| decl(k).proj.is_some() && env().former(decl(k).ty) == Some(true)).collect());
    tr.l.used.insert((c, "main"));
    tr.open = Some(open);
    v
    vec![]
    while let AN::Pi(.., b) | AN::Let(.., b) = o.n(a) { a = b }
    while let Pi(a, b) = cx.n(t) { if let Const(c, ls) = cx.n(cx.head(a)) { if c == k { return cx.ls(ls).iter().filter_map(|&l| if let LN::Param(u) = cx.ln(l) { Some(u) } else { None }).collect() } } t = b }
    while let Some(a) = todo.pop() {
    while let Some(e) = todo.pop() { if seen.insert(e) { if matches!(tr.cx.n(e), Const(k, _) if env().casts.contains(&k)) { r = t } tr.cx.n(e).map(|x, _| { todo.push(x); x }); } }
    xs.reverse();
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    } else { body };
    }) else { return };
    }).unwrap_or_else(|f| { eprintln!("note {}: {} {}", s.name, f.kind, f.msg); s.clone() })
#[derive(Clone)]
#[derive(Default)]
#[derive(Default)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! Notation: terms of out.rs are written by the rows of base/notation/TrNote.lean. A row is a Lean abbrev, whose translated body is the pattern.
/// After an instance of FunLike, EquivLike or SetLike at a named type: the instances of CoeFun and CoeSort.
/// antt's own name for a constructor.
/// D.wrap or D.unwrap of seal.rs: the number of D's parameters, and which.
/// For names.rs: each name of the table, its constant, whether it is the constant's own, and its module if the base has it.
/// forget's level parameters, in the order of ConcreteCategory's
/// It ends in a ≡ a.
/// Makes the rules, and registers the slots.
/// Reads the rows, and joins their constants to the dump where it has all that they name.
/// The line that stands before the declaration of s.
/// The names of the instances behind ⟦ ⟧ and ↥.
/// The notation for a constructor, where the item that is being written may use it.
/// The projection to the type of a bundled object.
/// The slot in notation. It comes after inst::slot.
/// The slot with calls and notation.
/// The slots of a row's constant.
/// The structure at the end of the type t.
/// The variables that a comparison with these types tells.
enum Pat { Var(usize), Bound(V), Global(String, Vec<String>), App(Box<Pat>, Box<Pat>), Named(Box<Pat>, Mode, String, Box<Pat>), Lam(V, String, Box<Pat>), Pi(V, String, Box<Pat>, Box<Pat>), Sigma(V, String, Box<Pat>, Box<Pat>),
fn cast(c: Name) -> Option<(usize, bool)> {
fn key(p: &Pat) -> Option<String> { match p.spine().0 { Pat::Global(g, _) => Some(g.clone()), Pat::Proj(_, l) => Some(format!(".{l}")), Pat::Lam(_, _, b) => Some(format!(".λ{}", key(b)?.trim_start_matches(".λ"))), _ => None } }
fn pat(o: &Out, vars: &[V], a: A) -> Pat {
fn put(o: &mut Out, f: A, xs: &[(Mode, Sym, A)]) -> A { xs.iter().fold(f, |f, x| o.mk(if x.0 == Mode::Explicit { AN::App(f, x.2) } else { AN::Named(f, x.0, x.1, x.2) })) }
fn rows() -> &'static [Row] { ROWS.get().map_or(&[], |r| &r[..]) }
fn spine(o: &Out, mut a: A) -> (A, Vec<(Mode, Sym, A)>) {
fn structure(tr: &mut Tr, mut t: E) -> Option<Name> {
fn told(o: &Out, mut todo: Vec<A>) -> Set<V> {
fn trivial(o: &Out, mut a: A) -> bool {
impl Note<'_> {
impl Pat {
pub fn carrier(c: Name) -> bool { (decl(c).proj.is_some_and(|p| !p.class && p.params == 0) || env().bundled.contains(&c)) && env().binders(decl(c).ty).len() == 1 && decl(c).levels.len() == 1 && (show(c).ends_with(".carrier") || show(c).ends_with(".X")) && env().former(decl(c).ty) == Some(true) }
pub fn extra(tr: &mut Tr, item: ItemId, slots: &mut Vec<Slot>) {
pub fn fixity(s: &str) -> Fix { FIX.get()?.get(s).copied() }
pub fn fixity_line(s: &str) -> Option<String> { let (a, p) = fixity(s)?; Some(format!("{} {p} {s}\n", match a { 'l' => "infixl", 'r' => "infixr", _ => "infix" })) }
pub fn init(open: &'static Set<ItemId>) {
pub fn is_pattern(name: &str) -> bool { crate::names::names().constant(name).and_then(row).is_some_and(|r| r.pattern) }
pub fn join(env: &mut Env, base: &str) {
pub fn name(item: ItemId, part: &str) -> Option<String> {
pub fn names() -> Vec<(&'static str, Option<Name>, bool, &'static str)> {
pub fn own(con: &str) -> Option<&'static str> { row(*RULES.get()?.cons.get(con)?).filter(|r| !r.home[0].is_empty()).map(|r| &r.main[..]) }
pub fn pattern(tr: &mut Tr, con: &str) -> Option<&'static str> {
pub fn readable(tr: &mut Tr, s: &Slot) -> Slot {
pub fn row(c: Name) -> Option<&'static Row> { BY.get()?.get(&c).map(|&k| &rows()[k]) }
pub fn slot(tr: &mut Tr, s: &Slot) -> Slot {
pub fn slots(tr: &mut Tr, item: ItemId, row: &Row) -> Vec<Slot> {
pub fn typed(c: Name) -> bool {
pub struct Row { lean: String, rule: bool, main: String, form: String, fix: [Fix; 2], home: [String; 2], also: bool, /** 1 to 4: the flags checked, cat, after and shown */ checked: u8, num: Option<String>, lit: Option<String>, head: Vec<String>, late: Option<String>, var: Option<String>, levels: bool, wrap: Vec<String>, pattern: bool, soft: bool, el: bool, pub never: bool, first: bool, novar: Option<String> }
static BY: OnceLock<Map<Name, usize>> = OnceLock::new();
static COE: LazyLock<RwLock<Map<String, Arc<Vec<(Mode, String)>>>>> = LazyLock::new(Default::default);
static FIX: OnceLock<Map<String, (char, u16)>> = OnceLock::new();
static FORGET: LazyLock<Vec<Name>> = LazyLock::new(|| {
static ROWS: OnceLock<Vec<Row>> = OnceLock::new();
static RULES: OnceLock<Rules> = OnceLock::new();
struct M { vals: Vec<A>, lv: Vec<Option<String>>, bound: Vec<(V, V)>, raw: bool, /** variables in places that are passed over */ lost: Vec<V> }
struct Note<'a> { tr: &'a mut Tr, rs: &'static Rules, pos: u32, me: String, done: Map<A, A>, by: Map<Sym, &'static [Rule]>, mk: Map<String, ItemId>, free: Map<(A, V), bool>, numeric: Map<A, bool>, /** what unfolds here */ line: Vec<String>, /** the types whose codes the signature binds */ coded: Set<V>, implicit: Set<V>, locals: Map<V, E> }
struct Rule { lhs: Pat, rhs: Pat, vars: Vec<String>, levels: Vec<String>, need: usize, num: Option<usize>, lit: Option<usize>, checked: u8, head: Option<(usize, Vec<String>)>,
struct Rules { by: Map<String, Vec<Rule>>, /** for λs, by the head of the body */ lams: Map<String, Vec<Rule>>, /** for the λs beside an instance of ConcreteCategory */ family: Map<String, Vec<Rule>>, pos: Vec<u32>, ops: Set<String>, funlike: [String; 6], cons: Map<String, Name>, /** PProd is × */ pairs: bool, /** Lean's names for Prim's */ unit: [String; 2] }
thread_local! { static FAMILY: std::cell::RefCell<Vec<(A, A, Vec<(V, String)>)>> = Default::default(); }
thread_local! { static STASH: std::cell::RefCell<Vec<(A, A, Vec<(V, String)>)>> = Default::default(); }
type Fix = Option<(char, u16)>;
use crate::big::Big;
use crate::env::*;
use crate::level::{self, ItemId};
use crate::out::*;
use crate::sig::*;
use crate::term::{N::*, E, LN};
use crate::tr::*;
use crate::util::*;
use std::sync::{Arc, LazyLock, OnceLock, RwLock};
}
}
}
}
}
}
}
}
}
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
