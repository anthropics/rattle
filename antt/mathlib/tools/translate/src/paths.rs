









                            (f, t) = self.expose(f, t, |c, t| matches!(c.n(t), Pi(..)), memo);
                            (y, self.sym(ev, y, a))
                            f = self.app(f, a);
                            let a = self.fit(a, d);
                            let a = self.repair_term(a, memo);
                            let ev = self.k_het(y);
                            let Pi(d, b) = self.n(t) else { fail!("function", "not a function type: {}", self.show(t, 3)) };
                            let y = self.cx.lean_cast(a, d1);
                            t = self.inst(b, &[a]);
                        f
                        for a in xs {
                        if self.cx.level(d) <= mo.base || self.soft(u, d1) { (a, Ev::Refl) } else {
                        let (u, d1) = (self.cx.infer(a), self.end(mo, d, true));
                        let mut f = self.repair_term(h, memo);
                        let mut t = self.infer(f);
                        }
                        }
                    (None, Some(_)) => if let Some(r) = self.proj_step(t) { if r.1 != Ev::Refl { return self.left(t, r, s) } t = r.0; moved = true; break },
                    (Some((_, x)), Some((_, y))) => if x.n > y.n { b = None } else if x.n < y.n { a = None },
                    (Some(_), None) => if let Some(r) = self.proj_step(s) { if r.1 != Ev::Refl { return self.right(t, r, s) } s = r.0; moved = true; break },
                    _ => {
                    _ => {}
                    c.app(s, x)
                    ev = self.trans(x, ev, u, ev2, w2);
                    if n == 0 && self.oracle(|c| c.deq(x, y)) { let ev = self.eq(x, y); let (b, ev) = self.proj_line(c, i, x, y, ev); return (t, b, ev) }
                    if n > 0 && self.oracle(|c| c.deq(f, g)) && self.args_eq(t, s, true) { return (t, s, self.congr(t, s)) }
                    if rec.ind != known().acc { fail!("hard-proof", "{} computes on a proof", show(c)) }
                    if w == y { return (t, s, if l { ev } else { self.sym(ev, x, w) }) }
                    Lam(a, b) if !self.is_prop(a) => { let b = self.inst(b, &xs[..1]); let r = self.apps(b, &xs[1..]); self.repair_term(r, memo) }
                    let (t, s, n) = (c.infer(e), c.konst(known().succ, &[]), c.nats[i as usize].sub(&crate::big::Big::of(2)));
                    let (w, ev) = self.whnf_ev(x);
                    let (w2, ev2) = self.whnf_ev(u);
                    let (x, n) = (c.local(base + ns.len() as u32, t, DATA), c.nat(n));
                    let u = self.cx.str_ctor(k);
                    let x = c.app(s, x);
                    Let(a, v, b) if !self.is_prop(a) => { let b = self.inst(b, &[v]); let r = self.apps(b, &xs); self.repair_term(r, memo) }
                    ns.push((n, x));
                    return Some(self.acc_step(h, c, rec, &xs));
                    To::At(y) => (y, self.eq(a, y)),
                    To::By(y, ev) => (y, ev),
                    To::Follow => {
                    w = w2
                    }
                    }
                (back, self.l.o.call("H-back", &l, &[va, va2, p, fam, f, vb, k]))
                (f, t) = self.moving_fun(mo, g, h, ev);
                (Lam(..), Lam(..)) => return (t, s, self.lam_congr(t, s)),
                (Pi(..), Pi(..)) => { let mut mo = self.motion(&[t, s]); let p = self.moving_pi(&mut mo, t, s); return (t, s, self.finish(&mo, p).2) }
                (self.l.in_proof, self.l.paths.depth, self.cx.k.mode) = (true, 0, 0);
                _ => fail!("paths", "the translation isn't an application of a constant: {}", self.cx.show(e, 2)),
                _ => None,
                _ => {}
                AN::App(f, x) | AN::Named(f, _, _, x) => { r.push(x); a = f }
                AN::Global(_, l) => { r.reverse(); return (self.l.o.text(l).to_string(), r) }
                App(f, _) if matches!(c.n(f), Const(k, _) if k == kn.succ) => Some(e),
                Ev::Het(self.l.o.call("H-funext", &l, &[va, fb, fc, f, g, h]))
                Ev::Het(self.l.o.call("H-trans", &l, &[u, x, v, y, w, z, p, q]))
                Ev::Path(self.l.o.call("P-funext", &l, &[ta, fam, f, g, p]))
                Ev::Path(self.l.o.call("P-trans", &l, &[u, x, y, z, p, q]))
                for i in 0..rec.indices { ys[first + i] = To::At(goal[i]) }
                if !matches!(k.kind, CK::Rec | CK::Quot) { return None }
                if c == d && n == n2 && self.cx.levels_eq(x, y) && self.args_eq(t, s, l.is_none_or(|k| k.1.n != u32::MAX && k.1.op == Op::None)) { return (t, s, self.congr(t, s)) }
                if f != t { let ev = self.eq(f, g); xs.reverse(); ys.reverse(); let (b, ev) = self.along(f, g, ev, &xs, &ys); self.one_type(b, s); return ev }
                if i == j && n == n2 {
                if k.kind == CK::Quot { return self.major_step(h, &xs, k.n as usize, 2, 0) }
                if let Some(&r) = self.l.paths.wide.get(&e) { return r }
                if let Some((h, k)) = a { match self.delta_ev(t, h, k) { Some((u, Ev::Refl)) => { t = u; moved = true } Some(r) => return self.left(t, r, s), None => l = None } }
                if let Some((h, k)) = b { match self.delta_ev(s, h, k) { Some((u, Ev::Refl)) => { s = u; moved = true } Some(r) => return self.right(t, r, s), None => r = None } }
                if let Some((h, k)) = l.filter(|_| self.oracle(|c| c.reduce_nat(t)).is_some()) { let r = self.delta_ev(t, h, k).unwrap(); return self.left(t, r, s) }
                if let Some((h, k)) = r.filter(|_| self.oracle(|c| c.reduce_nat(s)).is_some()) { let r = self.delta_ev(s, h, k).unwrap(); return self.right(t, r, s) }
                if let Str(k) = self.cx.n(w) {
                if rec.k { return self.k_step(h, rec, &xs) }
                if self.cx.is_proof(xs[rec.major()]) {
                if self.cx.is_true(y) && (self.cx.level(x) == 0 || self.cx.k.eager) {
                if self.l.aux.len() > aux { self.l.forget_proofs() }
                if twins && n == n2 && x == y && self.args_eq(t, s, true) { return (t, s, self.congr(t, s)) }
                let ((l, u, x), (_, v, y), (_, w, z)) = (self.point(a), self.point(b), self.point(c));
                let (a, v) = (self.repair_type(a, memo), self.repair_term(v, memo));
                let (fam, p) = (self.l.o.lam(v, fam), self.l.o.lam(v, p));
                let (fb, fc) = (self.val(tb), self.val(tc));
                let (fb, fc, h) = (self.l.o.lam(v, fb), self.l.o.lam(v, fc), self.l.o.lam(v, h));
                let (g, h, ev) = self.finish(mo, f);
                let (h, xs) = self.spine(e);
                let (k, vb, l) = (self.l.o.lam(w, k), self.l.o.lam(w, vb), format!("{}, {lb}", self.alev(a)));
                let (k, vb, w) = (self.as_het(ev, back, y), self.val(back), self.v(y, false));
                let (l, u, x) = (self.alev(t), self.ty(t), self.val(a));
                let (l, u, x, y, z) = (self.alev(t), self.ty(t), self.val(a), self.val(b), self.val(c));
                let (mut a, mut b) = (l, r);
                let (mut w, mut ev) = self.whnf_ev(x);
                let (p, ev) = self.proj_line(s, i, x, w, ev);
                let (p, q) = (self.as_het(p, a, b), self.as_het(q, b, c));
                let (r2, ev) = self.along(f, f, Ev::Refl, &xs[..=mi], &ys);
                let (ta, fam) = (self.ty(a), self.ty(tb));
                let (y, ev) = match y {
                let [a, b] = [t, s].map(|e| { let (f, xs) = self.cx.spine(e); let f = self.cx.zeta(f); self.cx.beta(f, &xs) });
                let a = self.repair_type(a, memo);
                let b = if lam { self.repair_term(b, memo) } else { self.repair_type(b, memo) };
                let b = self.abstr(b, &[x]);
                let b = self.abstr(b, &[x]);
                let b = self.inst(b, &[x]);
                let b = self.inst(b, &[x]);
                let b = self.repair_term(b, memo);
                let back = self.cx.lean_cast(y, a);
                let e = self.cx.repair(e, None);
                let ev = self.eq(w, s);
                let ev = self.k_het(back);
                let ev = self.sym(ev, t, s);
                let f = self.l.o.global("Eq-refl", &l);
                let f = self.l.o.named(f, Mode::Implicit, "α", u);
                let k = ci(c);
                let k = plain(self, r2);
                let Kind::Rec(rec) = &decl(c).kind else { unreachable!() };
                let lam = matches!(self.n(e), Lam(..));
                let mut r = false;
                let mut ys = vec![To::Follow; mi + 1];
                let t = self.cx.infer(a);
                let t = self.cx.infer(a);
                let t = self.infer(x);
                let tc = self.cx.infer(cx);
                let twins = env().twinned.get(&c) == Some(&d) || env().twinned.get(&d) == Some(&c);
                let va = if tag == DATA { self.val(a) } else { let p = self.val(a); self.l.o.call("El-U", "", &[p]) };
                let w = self.untwinned(s);
                let x = self.expose(x, t, |c, t| c.head_const(t).is_some_and(|k| ci(k).kind == CK::Ind), memo).0;
                let x = self.local(self.above(&[e, a]), a, 0);
                let x = self.local(self.above(&[e, a]), a, 0);
                let x = self.repair_term(x, memo);
                match (l, r) {
                match self.n(h) {
                mo.mv.clear();
                n => { let n = n.map(|x, _| go(c, x, base, ns, seen)); c.remk(e, n) }
                n.map(|x, _| { r = r || self.wide(x); x });
                Nat(i) => c.nats[i as usize].pred().map(|p| { let (f, p) = (c.konst(kn.succ, &[]), c.nat(p)); c.app(f, p) }),
                Nat(i) if c.nats[i as usize].approx() > 255.0 => {
                r
                return self.sym(ev, s, t);
                self.check(e, p, s)
                self.cx.drop_to(m);
                self.cx.field_of(w, i)?;
                self.eq(a, b)
                self.l.aux.truncate(aux);
                self.l.o.app(f, x)
                self.l.paths.wide.insert(e, r);
                self.major_step(h, &xs, rec.major(), rec.params, rec.indices)
                self.mk(Proj(s, i, x))
                self.moving(mo, d, a, y, ev)
                self.must_soft(t, w);
                self.oracle(|cx| cx.reduce_rec(e, c))?;
                self.oracle(|c| c.reduce_proj(i, x, cheap))?;
                self.remk(e, if lam { Lam(a, b) } else { Pi(a, b) })
                self.remk(e, Let(a, v, b))
                self.trans(r, ev, r2, k, m)
                Some(self.follow(h, p, ev, &xs))
                }
                }
                }
                }
                }
                }
                }
                };
            (Const(..), _) => self.twin_path(t, s),
            (Ev::Path(p), Ev::Path(q)) => {
            (Ev::Refl, r) | (r, Ev::Refl) => r,
            (Lam(..), _) => self.lam_congr(t, s),
            (Let(..), _) => { let (a, b) = (self.cx.zeta(t), self.cx.zeta(s)); self.eq(a, b) }
            (Pi(..), _) => { let mut mo = self.motion(&[t, s]); let p = self.moving_pi(&mut mo, t, s); self.finish(&mo, p).2 }
            (Proj(c, i, x), Proj(_, _, y)) => if self.cx.is_proof(x) { Ev::Refl } else { let ev = self.eq(x, y); self.proj_line(c, i, x, y, ev).1 },
            (t, s) = (self.softly(|c| c.whc(t, cheap)), self.softly(|c| c.whc(s, cheap)));
            (x, y) = (self.cx.spine(u), self.cx.spine(v));
            // The lemma doesn't take the indices: b for Eq.rec, and β, its code (if α has one) and b for HEq.rec.
            _ => false,
            _ => if matches!(self.cx.n(self.cx.head(t)), Lam(..) | Let(..)) {
            _ => None,
            _ => {
            _ => {
            _ => { self.cx.drop_to(m); (self.l.paths.depth, self.cx.k.mode, self.l.in_proof) = (depth, mode, true); None }
            a.push(t);
            a.truncate(if rec.indices == 1 || a.len() == 8 { 5 } else { 4 });
            acc = self.trans(e, acc, cur, ev, u);
            Const(c, _) => {
            cur = u;
            d = self.moving_args(&mut mo, f, &ps, &qs);
            else if self.is_image(s, t) { let ev = self.eq(s, t); self.sym(ev, s, t) }
            else if self.soft(a, b) && self.soft(t, s) { Ev::Refl }
            else { self.cx.drop_to(m); self.or_none(50_000_000, |tr| tr.by_twins(t, s)).unwrap_or_else(|| self.walk(t, s)) };
            Err(f) => std::panic::resume_unwind(Box::new(f)),
            Err(f) if f.kind == "hard-data" => {
            Err(f) if f.kind == "steps" && !(own && f.msg.is_empty()) || f.kind == "deep" => std::panic::resume_unwind(Box::new(f)),
            Ev::Het(h) => h,
            Ev::Het(h) => {
            Ev::Het(h) => { let ((l, u, x), (_, v, y)) = (self.point(a), self.point(b)); Ev::Het(self.l.o.call("H-sym", &l, &[u, x, v, y, h])) }
            Ev::Het(h) => { self.one_type(a, b); let ((l, u, x), y) = (self.point(a), self.val(b)); self.l.o.call("H-path", &l, &[u, x, y, h]) }
            Ev::Path(p) => p,
            Ev::Path(p) => {
            Ev::Path(p) => { let ((l, u, x), y) = (self.point(a), self.val(b)); self.l.o.call("H-of", &l, &[u, x, y, p]) }
            Ev::Path(p) => { let t = self.cx.infer(a); let (l, u, x, y) = (self.alev(t), self.ty(t), self.val(a), self.val(b)); Ev::Path(self.l.o.call("P-sym", &l, &[u, x, y, p])) }
            Ev::Path(tr.l.o.call(&lemma, &l, &a))
            Ev::Refl => ev,
            Ev::Refl => ev,
            Ev::Refl => {
            Ev::Refl => { let (l, u, x) = self.point(a); self.l.o.call("H-refl", &l, &[u, x]) }
            f = self.cx.app(f, z);
            fail!("hard-proof", "stuck: {} ≟ {}", self.cx.show(t, 3), self.cx.show(s, 3))
            for (x, y, l) in [(t, s, true), (s, t, false)] {
            for i in 0..indices { ys[mi - indices + i] = To::At(ps[params + i]) }
            for i in 0..params { ys[i] = To::At(ps[i]) }
            i
            if !matches!(self.cx.n(t), Pi(..)) {
            if !matches!(self.cx.n(t), Pi(..)) { t = self.softly(|c| c.whnf(t)) }
            if !rest.is_empty() { let t = self.type_whnf(m); if !matches!(self.cx.n(t), Pi(..)) { self.cx.drop_to(mark); return None } }
            if !seen.contains(&m.x) { continue }
            if cheap { cheap = false; continue }
            if e == from { return to }
            if let (Const(c, x), Const(d, y)) = (self.cx.n(f), self.cx.n(g)) {
            if let (Proj(c, i, x), Proj(_, j, y)) = (self.cx.n(f), self.cx.n(g)) {
            if let (Some(a), Some(b)) = (succ(&mut self.cx, t), succ(&mut self.cx, s)) { return (a, b, self.congr(a, b)) }
            if let (Some(a), Some(b), true) = (a, b, (a, b) != (Some(t), Some(s))) { return (a, b, self.congr(a, b)) }
            if let (Some(k), true) = (self.cx.bearable(k), self.soft(tt, ts)) { self.cx.push(k); return Some(Ev::Refl) }
            if let Lam(..) = self.cx.n(s) { t = self.eta_soft(t); continue }
            if let Lam(..) = self.cx.n(t) { s = self.eta_soft(s); continue }
            if let Local(_, t, _) = self.cx.n(e) { todo.push(t) } else { self.cx.n(e).map(|x, _| { todo.push(x); x }); }
            if let Some(&r) = seen.get(&e) { return r }
            if let Some(&r) = seen.get(&e) { return r }
            if let Some(r) = self.quot_body(s, t) { return self.right(t, r, s) }
            if let Some(r) = self.quot_body(t, s) { return self.left(t, r, s) }
            if let Some(r) = self.step(s, cheap) { return self.right(t, r, s) }
            if let Some(r) = self.step(t, cheap) { return self.left(t, r, s) }
            if let Str(i) = self.cx.n(s) { s = self.cx.str_ctor(i); cheap = true; continue }
            if let Str(i) = self.cx.n(t) { t = self.cx.str_ctor(i); cheap = true; continue }
            if moved { cheap = true; continue }
            if n > 0 && n == n2 && !matches!(self.cx.n(f), Proj(..) | Const(..)) && self.oracle(|c| c.deq(f, g)) && self.args_eq(t, s, true) { return (t, s, self.congr(t, s)) }
            if ps.len() != params + indices { fail!("paths", "the type of a major premise has other arguments than expected: {}", self.cx.show(u, 3)) }
            if rec.indices == 1 { self.k_het(r) } else {
            if self.cx.k.twins.heads.contains(&(f, g)) && self.untwinned(g) != f {
            if self.cx.level(e) <= mo.base || !seen.insert(e) { continue }
            if self.cx.level(t) == 0 && self.cx.level(s) == 0 || self.cx.k.eager {
            if self.is_image(u, v) { return self.eq(u, v) }
            if self.softly(|c| c.delta(u, h, k)).is_some() { return Some((r, ev)) }
            if t == s { return (t, s, Ev::Refl) }
            if tr.cx.bounded(100_000, |c| c.in_mode(SOFT, |c| c.deq(a, b) && c.deq(u, v))) != Some(true) { return None }
            Lam(a, b) | Pi(a, b) => {
            let ((f, n), (g, n2)) = (self.cx.head_n(t), self.cx.head_n(s));
            let ((f, ps), (_, qs)) = (self.cx.spine(d), self.cx.spine(u));
            let (a, b) = (self.eta_fields(t), self.eta_fields(s));
            let (a, b) = (self.nat_ev(xs[0]), self.nat_ev(xs[1]));
            let (a, b) = (tr.cx.infer(u), tr.cx.infer(v));
            let (App(a, x), App(b, y)) = (self.cx.n(f), self.cx.n(g)) else { break };
            let (back, h) = if tag != DATA { (y, self.l.o.call("H-back⁰", &lb, &[va, va2, p, fam, f])) } else {
            let (d0, d1, l) = self.plain_line(mo, d, s);
            let (fam, f, lb) = (self.val(tb), self.val(t), self.alev(tb));
            let (l, mut a) = tr.text_args(r);
            let (l, xs) = (tr.alev(ty), [tr.ty(ty), tr.val(f), tr.val(g), tr.as_path(Ev::Refl, f, f)]);
            let (mut l, mut r) = (self.cx.height(t), self.cx.height(s));
            let (p, ty) = (self.l.o.call(&lemma, "", &[x, y]), self.path_ty(t, u, r));
            let (p, y) = (self.as_path(ev, a, a2), self.fresh(s, a2, tag, &[t, s]));
            let (tu, tw) = (self.cx.infer(u), self.cx.subst(tb, &[x], &[back]));
            let (u, ev) = self.along(h, h, Ev::Refl, &xs, &[To::By(a.0, a.1), To::By(b.0, b.1)]);
            let (u, v) = (self.cx.reduce(a), self.cx.reduce(b));
            let (u, v) = (self.cx.unfold(c, c), self.cx.unfold(twin, twin));
            let (v, ev) = (self.cx.sort_of(b), self.eq(b, b2));
            let (v, t, x) = (self.v(m.x, false), self.local_ty(m.x, false), self.l.o.app(m.path, iv));
            let (va, va2) = (self.val(a), self.val(a2));
            let (x, y, t) = (self.val(a.0), self.val(b.0), self.cx.infer(r));
            let (ys, _) = self.cx.open_pis(p, self.cx.above(xs), 2);
            let ev = self.eq(h, o);
            let fam = self.l.o.lam(v, fam);
            let h = self.cx.call("Acc.inv", &ls[1..], &[xs[0], xs[1], a, ys[0], t, ys[1]]);
            let i = self.l.o.new_var("i", mo.base * 2);
            let kn = known();
            let lemma = self.lemma(h, "native");
            let lev = self.alev(d0);
            let mut moved = false;
            let n = c.n(e).map(|x, _| go(c, x, from, to, seen));
            let next = match self.cx.height(w) { Some((h, k)) => self.delta_ev(w, h, k), None => self.step(w, false) };
            let p = Ev::Path(self.l.o.mk(AN::Ann(ty, p)));
            let p = Ev::Path(tr.l.o.call("P-same", &l, &xs));
            let Pi(d, b) = self.cx.n(t) else { fail!("paths", "not a function type: {}", self.cx.show(t, 4)) };
            let ps = self.cx.spine(u).1;
            let qs: Vec<To> = qs.iter().map(|&y| To::At(y)).collect();
            let r = c.remk(e, n);
            let r = match c.n(e) {
            let r = self.lam_congr(u, s);
            let s = self.cx.infer(d);
            let s = self.softly(|c| c.whnf(s));
            let Some((u, ev)) = next else { break w };
            let succ = |c: &mut Cx, e: E| match c.n(e) {
            let sv = self.cx.mk(Sort(v));
            let t = a.pop().unwrap();
            let ty = tr.cx.infer(f);
            let u = if ev == Ev::Refl { self.cx.apps(h, &[a.0, b.0]) } else { u };
            let u = self.cx.bind(Lam, &[y], u);
            let u = self.cx.inst(b, &[back]);
            let u = self.softly(|c| c.whnf(u));
            let u = self.type_whnf(y);
            let w = self.softly(|c| c.whnf(cur));
            let w = self.untwinned(v);
            let xs = [self.val(d0), self.val(a), self.val(d1), self.val(b), l, self.as_het(ev, a, b)];
            let y = self.moving(mo, sv, b, b2, ev);
            let z = if self.cx.is_prop(d) { self.moving_proof(mo, d, a, match y { To::Follow => a, To::At(y) | To::By(y, _) => y }) } else {
            Let(a, v, b) => if !self.is_prop(a) { let b = self.inst(b, &[v]); self.repair_term(b, memo) } else {
            match (self.cx.n(t), self.cx.n(s)) {
            match self.l.o.n(a) {
            n @ (App(..) | Lam(..) | Pi(..) | Let(..) | Proj(..)) => {
            Nat(i) => self.cx.nats[i as usize].approx() > WIDE,
            Ok(a) => a,
            Ok(Some(ev)) => Some(ev),
            Proj(s, i, x) => {
            Proj(s, i, x) => {
            r
            r
            r = self.l.o.mk(AN::Let(v, t, x, r));
            return self.cx.remk(p, Pi(x, y));
            return self.eq(w, v);
            return self.trans(t, Ev::Het(h), u, r, s);
            return Some((r, self.trans(e, ev, u, p, r)));
            return Some(self.follow(h, o, ev, &xs));
            seen.insert(e, r);
            seen.insert(e, r);
            self.cx.bind(Lam, &ys, h)
            self.cx.drop_to(m);
            self.cx.drop_to(mark);
            self.cx.squash(m);
            self.cx.squash(m);
            self.has_type(a, d0); self.has_type(b, d1);
            self.l.o.call("H-over", &lev, &xs)
            self.l.paths.dims.insert(mo.base, i);
            self.must_soft(tu, tw);
            self.must_soft(u, w);
            self.one_type(w, cur);
            Some(tr.follow(f, g, p, &lits).1)
            t = self.cx.inst(b, &[z]);
            tr.one_type(r, m);
            while !moved && (l.is_some() || r.is_some()) {
            xs.push(x); ys.push(To::At(y)); (f, g) = (a, b)
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            } else { self.congr(t, s) },
            },
            };
            };
            };
            };
        (a, b, Ev::Het(self.l.o.mk(AN::Ann(h, r))))
        (a, b, self.l.o.mk(AN::Ann(u, l)))
        (b, ev)
        (b, ev)
        (if self.is_proof(a) { a } else { self.lean_cast(a, w) }, w)
        (n, self.trans(a, ev, w, ev2, n))
        (self.moving(mo, d, f, g, ev), d)
        (w, acc)
        // An open head may stand against its function over twins. Two syms write out the ends there, so that antt meets t's own text.
        // Where the twins don't serve, antt computes in unary if it can bear that.
        all.extend(xs);
        all.extend(ys.iter().filter_map(|y| match *y { To::Follow => None, To::At(y) | To::By(y, _) => Some(y) }));
        ev
        ev
        ev
        Ev::Het(self.l.o.call("Eq-rec-H", &l, &[a[0], a[1], a[2], m, a[4], a[5], a[6]]))
        Ev::Path(self.check(h, p, path))
        f
        fail!("hard-data", "{:?}: {} ≟ {}", n.hard, tr.cx.show(from, 3), tr.cx.show(to, 3))
        fn go(c: &mut Cx, e: E, base: u32, ns: &mut Vec<(E, E)>, seen: &mut Map<E, E>) -> E {
        fn go(c: &mut Cx, e: E, from: E, to: E, seen: &mut Map<E, E>) -> E {
        for (&a, &y) in xs.iter().zip(ys) {
        for i in 0..ci(ind.ctors[0]).n & 0xffff { xs.push(self.cx.mk(Proj(s, i, e))) }
        for m in mo.mv.iter().rev() {
        if !(self.cx.twin_image(t, x) && self.cx.twin_image(s, y) && self.soft(u, v) && self.soft(x, y)) {
        if !(self.soft(u, v) && self.soft(x, y) && self.soft(t, a) && self.soft(s, b)) { self.cx.drop_to(m); return None }
        if !match self.cx.n(self.cx.head(other)) { Proj(..) => true, Const(d, _) => ci(d).kind == CK::Rec, _ => false } { return None }
        if !matches!(self.cx.n(self.cx.head(ty)), Const(..)) { return None }
        if !matches!(self.n(e), App(..) | Lam(..) | Pi(..) | Let(..) | Proj(..)) { return e }
        if !self.defeq(a, b) { return false }
        if !self.soft(t, u) {
        if (self.untwinned(x), self.untwinned(y)) == (x, y) { return None }
        if a == b { return true }
        if a == b || !self.wide(a) && !self.wide(b) || !seen.insert((a, b)) { return true }
        if a.1 == Ev::Refl && b.1 == Ev::Refl { fail!("hard-proof", "antt can't unfold {}", self.cx.show(h, 1)) }
        if acc != Ev::Refl { self.one_type(w, cur) }
        if ci(c).kind != CK::Quot || !ci(c).eta || xs.len() < 6 { return None }
        if ci(s).kind != CK::Ind || !ci(s).eta { return None }
        if crate::level::item_mask(self.l.item).0 == name {
        if ev != Ev::Refl {
        if ev == Ev::Refl { return (self.cx.mk(Proj(s, i, y)), ev) }
        if ev == Ev::Refl { return None }
        if ev == Ev::Refl { return term }
        if let (Lam(t, x), Lam(u, y)) | (Pi(t, x), Pi(u, y)) = (self.cx.n(a), self.cx.n(b)) { return self.respelled(t, u, seen) && self.respelled(x, y, seen) }
        if let Const(k, ls) = self.cx.n(e) { return match env().twinned.get(&k) { Some(&o) if ci(k).kind == CK::Def => self.cx.mk(Const(o, ls)), _ => e } }
        if let Ev::Het(_) = ev {
        if let Some(&(ev, tr)) = self.l.paths.eq.get(&(t, s)) { self.cx.push(tr); return ev }
        if let Some(&(w, ev, t)) = self.l.paths.whnf.get(&e) { self.cx.push(t); return (w, ev) }
        if let Some(&r) = memo.get(&e) { return r }
        if let Some(&r) = self.l.paths.untwin.get(&e) { return r }
        if let Some(ev) = self.or_none(20_000_000, |tr| tr.by_instance(t, s)) { return Some(ev) }
        if let Some(n) = self.softly(|c| c.nat_val(a)) { return (self.cx.nat(n), Ev::Refl) }
        if let Some(r) = self.oracle(|c| c.nat_op(e, k.op)) {
        if let Some(u) = self.softly(|c| c.delta(e, h, k)) { return Some((u, Ev::Refl)) }
        if ns.is_empty() { return Ev::Refl }
        if o != h && (xs.len() != 2 || self.oracle(|c| c.nat_op(e, k.op)).is_none()) {
        if own { self.cx.k.limit = mine }
        if plain(&self.cx, t) && plain(&self.cx, s) { return None }
        if self.cx.hard_kinds(k) != 1 << Hard::BigNat as u8 { return None }
        if self.cx.is_ctor_app(e) { return Some(e) }
        if self.cx.is_hard(k) || !self.soft(x, s) { return None }
        if self.cx.level(d) <= mo.base { return a }
        if self.cx.level(e) <= mo.base { return (e, e, Ev::Refl) }
        if self.cx.level(e) <= mo.base { return e }
        if self.cx.loose(b) == 0 && self.cx.loose(b2) == 0 {
        if self.is_hard(t) { return false }
        if self.is_proof(a) { return a }
        if self.l.paths.depth > 5000 { fail!("paths", "nested too deeply: {} ≟ {}", self.cx.show(t, 4), self.cx.show(s, 4)) }
        if self.soft(t, d) { a } else { self.lean_cast(a, d) }
        if shape(self, t) { return (a, t) }
        if shape(self, w) { return (a, w) }
        if still && ev == Ev::Refl { return a }
        if sure { self.oracle(|c| c.eq_args(t, s)) } else { self.oracle(|c| c.bounded(20_000, |c| c.eq_args(t, s))) == Some(true) }
        if t == s { return Ev::Refl }
        if t == s { return Ev::Refl }
        if t == t0 || self.cx.bounded(3000, |c| c.in_mode(SOFT, |c| c.deq(t, t0))) == Some(true) { let (a, b, p) = self.plain_line(mo, e, t0); return (a, b, Ev::Path(p)) }
        if u == t { return None }
        if x.0 != y.0 || self.cx.head_const(a).is_some_and(|c| decl(c).proj.is_some()) {
        if xs.is_empty() { return (g, ev) }
        if xs.len() != 2 { fail!("hard-proof", "antt can't unfold {}", self.cx.show(h, 1)) }
        if y == f { return p }
        let ((f, xs), (g, ys)) = (self.cx.spine(t), self.cx.spine(s));
        let (_, b, ev) = self.finish(&mo, e);
        let (a, b) = (self.cx.infer(t), self.cx.infer(s));
        let (a, b) = (self.cx.konst(c, &[]), self.cx.konst(env().twin.get(&c)?.0, &[]));
        let (a, b) = (self.val(from), self.val(to));
        let (a, b) = (self.whnf_ev(xs[0]), self.whnf_ev(xs[1]));
        let (a, b, ev) = self.finish(&mo, e);
        let (a, b, t1) = (self.end(mo, e, false), self.end(mo, e, true), self.end(mo, t, true));
        let (a, b, v) = (self.end(mo, e, false), self.end(mo, e, true), self.val(e));
        let (b, ev) = self.along(f, g, ev, &xs, &ys);
        let (base, mut ns, mut seen) = (self.cx.above(&[t, s]), vec![], Map::default());
        let (d, ev) = (self.cx.mk(Pi(x, sv)), self.eq(f, g));
        let (d, ty, l) = (self.cx.infer(a), self.cx.infer(t), self.cx.above(&[t, s]));
        let (d0, d1, l) = self.plain_line(mo, d, s);
        let (f, g) = (self.cx.bind(Lam, &xs, u), self.cx.bind(Lam, &xs, v));
        let (f, g) = (self.cx.remk(p, Lam(a, b)), self.cx.remk(q, Lam(a2, b2)));
        let (f, g) = (self.val(t), self.val(s));
        let (f, mut xs) = self.cx.spine(t);
        let (f, x) = (self.cx.bind(Lam, &[y], u), self.cx.subst(u, &[y], &[b]));
        let (h, body) = (self.l.o.call("H", &l, &xs), self.l.o.tuple(&[u, x]));
        let (h, path) = (self.cx.mk(Const(name, ls)), self.sh(Shape::Path));
        let (h, xs) = self.cx.spine(e);
        let (h, xs) = self.cx.spine(e);
        let (intro, fs) = (self.cx.konst(rec.rules[0].ctor, &ls[1..]), self.cx.spine(t).1);
        let (iv, mut r) = (self.l.o.var(i), body);
        let (l, a) = self.text_args(r);
        let (l, mut v) = self.text_args(r);
        let (l, u, x) = self.point(e);
        let (Lam(a, b), Lam(a2, b2)) = (self.cx.n(t), self.cx.n(s)) else { unreachable!() };
        let (lits, xs): (Vec<E>, Vec<E>) = ns.into_iter().unzip();
        let (ls, v, l) = (self.cx.ls(ls), self.cx.value(h).0, self.cx.above(&xs));
        let (m, aux) = (self.cx.mark(), self.l.aux.len());
        let (m, depth, mode, limit) = (self.cx.mark(), self.l.paths.depth, self.cx.k.mode, self.cx.k.limit);
        let (m, h) = (self.mk(Lam(su, m)), self.call("Eq.refl", &[u1], &[su, t]));
        let (mi, first) = (rec.major(), rec.params + rec.motives + rec.minors);
        let (motive, fa) = (self.cx.bind(Lam, &[q], p), self.cx.beta(xs[3], &[a]));
        let (mut a, mut r) = (self.val(e), vec![]);
        let (mut cur, mut acc) = (e, Ev::Refl);
        let (mut f, mut g, mut xs, mut ys) = (t, s, vec![], vec![]);
        let (mut todo, mut seen) = (es.to_vec(), Set::default());
        let (mut x, mut y) = (self.cx.spine(a), self.cx.spine(b));
        let (Pi(a, b), Pi(a2, b2)) = (self.cx.n(p), self.cx.n(q)) else { fail!("paths", "not function types: {} and {}", self.cx.show(p, 3), self.cx.show(q, 3)) };
        let (q, a) = (self.cx.local(l, quot, DATA), self.cx.local(l, xs[0], DATA));
        let (r, a, t) = (self.cx.apps(f, &xs[..6]), xs[4], xs[5]);
        let (r, m, rest) = (self.cx.apps(f, &xs[..=mi]), xs[first - 1], &xs[mi + 1..]);
        let (r, u, t) = (self.cx.apps(h, &ys), self.cx.beta(v, &ys), self.cx.beta(xs[2], &[q]));
        let (t, s, ev) = self.walk_on(t0, s0);
        let (t, u) = (self.cx.infer(xs[mi]), self.cx.infer(w));
        let (tb, v) = (self.cx.infer(bx), self.v(x, false));
        let (tt, ts) = (self.cx.infer(t), self.cx.infer(s));
        let (u, ev) = (self.cx.sort_of(a), self.eq(a, a2));
        let (u, ev2) = self.along(f, f, Ev::Refl, &[x], &[To::By(y, ev2)]);
        let (u, l) = (self.path_ty(t, a, b), self.dim_line(mo, &[e], v));
        let (u, v) = (go(&mut self.cx, t, base, &mut ns, &mut seen), go(&mut self.cx, s, base, &mut ns, &mut seen));
        let (u, v) = (self.cx.infer(x), self.cx.infer(y));
        let (u1, su) = (self.lsucc(u), self.mk(Sort(u)));
        let (v0, v1) = (self.mk(Var(0)), self.mk(Var(1)));
        let (w, ev) = self.whnf_ev(a);
        let (w, ev) = self.whnf_ev(xs[mi]);
        let (x, y) = (self.cx.twin_term(t, k), self.cx.twin_term(s, k));
        let (xs, ys): (Vec<E>, Vec<E>) = mo.mv.iter().map(|m| (m.x, if to { m.to } else { m.from })).unzip();
        let (y, ev2) = self.nat_ev(x);
        let [a, b] = [(t, x), (s, y)].map(|(t, x)| if self.cx.twin_image(t, x) { t } else { self.untwinned(x) });
        let [p, q] = [(t, a, x), (s, b, y)].map(|(t, a, x)| { let (p, q) = (self.at_variables(t, a), self.eq(a, x)); self.trans(t, p, a, q, x) });
        let [p, r, u] = [p, r, u].map(|x| self.cx.subst(x, &[q], &xs[5..6]));
        let a = self.repair_term(a, memo);
        let App(f, x) = self.cx.n(w) else { return (w, ev) };
        let b = self.cx.app(e, v);
        let bx = self.cx.inst(b, &[x]);
        let by = self.cx.inst(b, &[y]);
        let c = find(TWINNED_INSTANCE)?;
        let c = self.cx.mk(Const(ind.ctors[0], ls));
        let Const(_, ls) = self.cx.n(f) else { unreachable!() };
        let Const(_, ls) = self.cx.n(self.cx.head(r)) else { unreachable!() };
        let Const(c, ls) = self.cx.n(f) else { unreachable!() };
        let Const(c, ls) = self.cx.n(h) else { return None };
        let Const(k, ls) = self.cx.n(c) else { unreachable!() };
        let Const(s, ls) = self.cx.n(f) else { return None };
        let cx = self.cx.inst(b2, &[x]);
        let d = if let Ev::Het(_) = ev { let q = self.type_whnf(g); self.moving_pi(mo, p, q) } else { p };
        let e = self.call("Eq", &[u1], &[su, t, v0]);
        let e = self.cx.mk(Proj(s, i, z));
        let e = self.moving_args(&mut mo, h, xs, ys);
        let ev = Ev::Path(self.check(proof, p, path));
        let ev = Ev::Path(self.l.o.call(&lemma, &l, &v));
        let ev = if (0..rec.indices).all(|i| self.soft(xs[first + i], goal[i])) { plain(self, r) } else {
        let ev = if self.is_image(t, s) { self.to_image(t, s) }
        let ev = match (self.cx.n(f), self.cx.n(g)) { (Const(c, _), Const(d, _)) if c == d => Ev::Refl, _ => self.eq(f, g) };
        let ev = self.eq(a, a2);
        let ev = self.eq(bx, cx);
        let ev = self.twin_path(a, b);
        let from = self.cx.apps(f, xs);
        let g = self.cx.apps(intro, &[xs[0], xs[1], a]);
        let g = self.cx.infer(g);
        let goal: Vec<E> = xs[..rec.params].iter().rev().take(rec.indices).rev().copied().collect();
        let h = if ev == Ev::Refl { g } else { self.moving_fun(&mut mo, f, g, ev).0 };
        let h = if self.cx.head(t) == intro { fs[3] } else {
        let h = self.check(h, p, EL);
        let h = self.cx.call("Eq.refl", &[u], &[xs[0], xs[1]]);
        let i = match self.l.paths.dims.get(&mo.base) { Some(&i) => i, None => {
        let k = self.cx.take(m);
        let k = self.cx.take(m);
        let Kind::Ind(ind) = &decl(s).kind else { unreachable!() };
        let l = format!("{}, {}", self.alev(a), self.alev(tb));
        let lemma = self.lemma(f, "iota");
        let lemma = self.lemma(f, "K");
        let ls = self.cx.ls(ls);
        let m = self.cx.mark();
        let m = self.cx.mark();
        let m = self.cx.mark();
        let m = self.cx.mark();
        let m = self.cx.mark();
        let m = self.mark();
        let m = self.mark();
        let m = self.mark();
        let m = self.mk(Lam(e, v1));
        let m = self.val(xs[2]);
        let mark = self.cx.mark();
        let mine = self.cx.k.steps + steps;
        let mk = self.cx.bind(Lam, &[a], mk);
        let mk = self.cx.call("Eq.refl", &ls[1..], &[ta, fa]);
        let mut all = vec![f, g];
        let mut cheap = true;
        let mut d = self.type_whnf(x);
        let mut mo = self.motion(&[x, y]);
        let mut mo = self.motion(&all);
        let mut t = self.cx.infer(f);
        let mut ys = vec![To::Follow; xs.len()];
        let n = self.cx.n(e).map(|x, _| self.untwinned(x));
        let n = self.cx.nat(n);
        let n = self.softly(|c| c.nat_val(u)).unwrap();
        let n = tr.cx.needs(t);
        let name = env().twin[&k].1;
        let o = self.untwinned(h);
        let own = limit == 0 || mine < limit;
        let p = self.as_path(ev, from, to);
        let p = self.cx.call("Eq", &ls[1..], &[t, r, u]);
        let p = self.cx.infer(h);
        let p = self.type_whnf(f);
        let path = if still { self.has_type(a, d); self.as_path(ev, a, b) } else {
        let path = self.l.o.call("El-over", "", &xs);
        let path = self.sh(Shape::Path);
        let Pi(d, _) = self.cx.n(t) else { fail!("paths", "not a function type: {}", self.cx.show(t, 3)) };
        let Pi(p, _) = self.cx.n(g) else { unreachable!() };
        let plain = |c: &Cx, e: E| { let (f, xs) = c.spine(e); matches!(c.n(f), Nat(_)) || c.head_const(f).is_some_and(|k| !matches!(ci(k).op, Op::None | Op::Mod)) && xs.len() == 2 && xs.iter().all(|&x| matches!(c.n(x), Nat(_))) };
        let plain = |tr: &mut Tr, r: E| {
        let proof = self.cx.call("Quot.ind", &ls[..1], &[xs[0], xs[1], motive, mk, xs[5]]);
        let q = self.sym(q, s, y);
        let quot = self.cx.call("Quot", &ls[..1], &xs[..2]);
        let r = attempt(|| f(self));
        let r = match self.n(e) {
        let r = self.cx.app(y, v0);
        let r = self.cx.remk(e, n);
        let r = self.dim_line(mo, &[e, t], body);
        let r = self.in_mode(0, |c| { let r = c.repair_term(e, &mut Map::default()); match ty { Some(d) => c.fit(r, d), None => r } });
        let rhs = self.cx.import(rec.rules[0].rhs, &decl(c).levels, &ls);
        let s = self.cx.mk(Sort(z));
        let still = match self.cx.n(x.0) { Const(c, _) => ci(c).kind != CK::Def || !is_open(c) || self.cx.is_prop_head(c), Local(..) | Var(_) => true, _ => false };
        let still = self.cx.level(d) <= mo.base;
        let su = self.cx.mk(Sort(u));
        let sv = self.cx.mk(Sort(v));
        let t = self.cx.infer(e);
        let t = self.cx.infer(xs[3]);
        let t = self.cx.squash(m);
        let t = self.infer(a);
        let t = self.infer(a);
        let t = self.infer(a);
        let t = self.take(m);
        let t = self.type_whnf(e);
        let t = self.type_whnf(e);
        let t0 = self.end(mo, t, false);
        let ta = self.cx.infer(fa);
        let tag = self.first_tag(a);
        let tr = self.cx.squash(m);
        let ty = self.type_whnf(t);
        let u = go(&mut self.cx, t, a, y, &mut Map::default());
        let u = self.cx.beta(rhs, &[xs[0], xs[1], xs[2], xs[3], a, h]);
        let u = self.cx.ls(ls)[1];
        let u = self.sort_of(t);
        let u = self.use_sig(c, ls).0;
        let v = self.cx.mk(Var(0));
        let v = self.cx.sort_of(by);
        let v0 = self.cx.mk(Var(0));
        let w = loop {
        let w = self.in_mode(SOFT, |c| c.whnf(t));
        let w = self.repair_term(w, memo);
        let w = self.whnf(t);
        let want = self.cx.beta(xs[2], &[xs[1], h]);
        let x = self.cx.local(mo.base + 1 + mo.mv.len() as u32, d, DATA);
        let x = self.cx.local(mo.base + 1 + mo.mv.len() as u32, d, proof_tag(EL));
        let x = self.fresh(t, a, tag, &[t, s]);
        let x = self.moving(mo, su, a, a2, ev);
        let xs = [self.val(d0), self.val(d1), l, self.check(a, d0, EL)];
        let xs = [self.val(t0), self.val(a), self.val(t1), self.val(b)];
        let xs = self.cx.spine(e).1;
        let xs = self.cx.spine(r).1;
        let y = self.cx.local(l, d, DATA);
        let y = self.cx.local(mo.base, a, 0);
        let y = self.moving(mo, d, f, g, ev);
        let ys = [&xs[..5], &[q]].concat();
        let ys: Vec<To> = ys.iter().map(|&y| To::At(y)).collect();
        let z = self.cx.lzero();
        let z = self.moving(&mut mo, d, x, y, ev);
        loop {
        loop {
        loop {
        match (p, q) {
        match (self.cx.n(t), self.cx.n(s)) {
        match attempt(|| self.check(e, p, s)) {
        match base::row(u.item, part) { Some(r) => r.antt.clone(), None => fail!("hard-proof", "the base has no {part} lemma for {}", show(c)) }
        match ev {
        match ev {
        match ev {
        match ev {
        match r {
        match self.cx.n(e) {
        match self.cx.n(h) {
        memo.insert(e, r);
        mo.mv.push(Move { x, from: a, to: b, path });
        mo.mv.push(Move { x, from: a, to: b, path });
        r
        r
        r
        self.call("Eq.rec", &[u, u1], &[su, t, m, a, d, h])
        self.cx.check_against(u, ty);
        self.cx.drop_to(m);
        self.cx.in_mode(0, |c| c.deq(t, s));
        self.cx.k.limit = limit;
        self.cx.remk(p, Pi(x, r))
        self.cx.remk(t, Lam(d, b))
        self.cx.subst(e, &xs, &ys)
        self.cx.tick();
        self.deeper(e, e);
        self.deeper(t, s);
        self.drop_to(m);
        self.drop_to(m);
        self.expose(a, t, |c, t| matches!(c.n(t), Sort(_)), memo).0
        self.follow(r, u, ev, &xs[6..])
        self.has_type(a, t); self.has_type(b, t);
        self.has_type(a, t0); self.has_type(b, t1);
        self.l.o.call("El-cast", "", &[a, b, p, term])
        self.l.o.lam(i, r)
        self.l.paths.depth += 1;
        self.l.paths.depth -= 1;
        self.l.paths.depth -= 1;
        self.l.paths.eq.insert((t, s), (ev, tr));
        self.l.paths.untwin.insert(e, r);
        self.l.paths.whnf.insert(e, (w, acc, t));
        self.must_soft(t, want);
        self.one_type(a, from);
        self.one_type(b, s);
        self.one_type(r, u);
        self.one_type(t, a); self.one_type(s, b);
        self.one_type(t0, t); self.one_type(s0, s);
        self.or_none(300_000, |tr| {
        self.oracle(|c| c.delta(e, h, k))?;
        self.push(t);
        Some(self.along(f, f, Ev::Refl, &[a], &[To::By(b, ev)]).1)
        Some(self.along(f, f, Ev::Refl, xs, &ys))
        Some(self.along(h, h, Ev::Refl, &xs, &[To::By(a.0, a.1), To::By(b.0, b.1)]))
        Some(self.cx.apps(c, &xs))
        Some(self.follow(r, m, ev, rest))
        Some(self.follow(r, u, ev, &xs[6..]))
        Some(self.trans(t, p, x, q, s))
        still && x.0 == y.0 && x.1.len() == y.1.len() && x.1.iter().zip(&y.1).all(|(&p, &q)| self.respelled(p, q, seen))
        true
        v.insert(5, h);
        while let Some(e) = todo.pop() {
        x
        x
        ys[mi] = To::By(w, ev);
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        } };
        }).unwrap_or(Ev::Refl)
        };
        };
        };
        };
        };
        };
    (ev != Ev::Refl).then(|| tr.carry(term, from, to, ev))
    (tr.carry(term, t, w, ev), w)
    /// a : t, cast if need be so that soft steps bring its type into the shape, and the type in that shape.
    /// a as a term of the type d, which Lean finds equal to a's own, by Eq.rec along Eq.refl.
    /// A function that goes from f to g, and its type as a Π.
    /// A local of the type d that goes from a to b, or a itself if nothing moves.
    /// A term of a structure as its constructor at its fields.
    /// A Π-type over moving locals that goes from p to q.
    /// Acc.rec unfolds once on any proof.
    /// Adds to the trace what antt needs to see that a has the type t.
    /// Around their large numerals, a and b differ only in how they spell operations that are shut, so antt computes nothing.
    /// As by_twins, where t has an instance with a twin. The twin takes its place in types too, so t must be a term for any such instance.
    /// As Tr::soft.
    /// Asks what Lean does, hard steps included, and drops the trace.
    /// Cx::delta, with evidence.
    /// Does e have a numeral above WIDE?
    /// e at the start or the end of the motion.
    /// e with Lean's casts put in, so that its data are typed by soft steps, and have the type ty if it is given.
    /// e with the originals for its twins (twin.rs).
    /// f, a term over moving locals, at arguments that go from xs to ys.
    /// f, or None with no trace if it fails or takes more than so many steps.
    /// Follows the kernel's comparison. Gives the terms that t and s have become by soft steps, and why these are equal.
    /// From c to its twin.
    /// From t to s, which is t over twins, by a congruence at each node. Nothing is computed.
    /// If they are equal with a variable x + 2 for each such numeral, gives that path at the numerals. Else Refl.
    /// Is s the term t over twins?
    /// Lean's rule K: Eq.rec or HEq.rec on any proof of a = a gives its minor premise.
    /// Quot.rec, a primitive of the base, goes to Lean's body for it where it meets that body. The two agree at each Quot.mk.
    /// r is Eq.rec α a motive m b t. Gives why it is equal to m.
    /// Reduces the projection or recursor at the head of e, if Lean can.
    /// t and s are equal by soft steps, but antt may start to compute on their large numerals.
    /// t has gone to u by ev, and u is compared with s.
    /// The base's lemma for a hard step of the constant f, by its part in NAMES.tsv.
    /// The level of e's type, that type as a value, and e.
    /// The levels and the arguments of the translation of e, a use of a constant of the base.
    /// The major premise xs[mi] of f xs goes to its normal form.
    /// The numeral that a reduces to.
    /// The two ends of e and its line, where e's type t doesn't move.
    /// The two ends of e, and why they are equal.
    /// Tr::check, and again on the repaired term if data met a hard step.
    /// Where f xs goes and why, if f goes to g by ev and xs go to ys.
    /// Where Lean finds t and s equal by computing on large numbers, and their images over twins are equal by soft steps.
    /// Why t and s are equal. They are data, and Lean finds them equal.
    /// λ i. body, with lets for the moving locals in es.
    fn acc_step(&mut self, f: E, c: Name, rec: &Rec, xs: &[E]) -> (E, Ev) {
    fn along(&mut self, f: E, g: E, ev: Ev, xs: &[E], ys: &[To]) -> (E, Ev) {
    fn args_eq(&mut self, t: E, s: E, sure: bool) -> bool {
    fn as_het(&mut self, ev: Ev, a: E, b: E) -> A {
    fn as_path(&mut self, ev: Ev, a: E, b: E) -> A {
    fn at_variables(&mut self, t: E, s: E) -> Ev {
    fn by_instance(&mut self, t: E, s: E) -> Option<Ev> {
    fn by_twins(&mut self, t: E, s: E) -> Option<Ev> {
    fn carry(&mut self, term: A, from: E, to: E, ev: Ev) -> A {
    fn congr(&mut self, t: E, s: E) -> Ev {
    fn deeper(&mut self, t: E, s: E) {
    fn delta_ev(&mut self, e: E, h: E, k: CI) -> Option<(E, Ev)> {
    fn dim_line(&mut self, mo: &Motion, es: &[E], body: A) -> A {
    fn end(&mut self, mo: &Motion, e: E, to: bool) -> E {
    fn eq(&mut self, t: E, s: E) -> Ev {
    fn eta_fields(&mut self, e: E) -> Option<E> {
    fn eta_soft(&mut self, e: E) -> E {
    fn expose(&mut self, a: E, t: E, shape: fn(&Cx, E) -> bool, memo: &mut Map<E, E>) -> (E, E) {
    fn finish(&mut self, mo: &Motion, e: E) -> (E, E, Ev) {
    fn fit(&mut self, a: E, d: E) -> E {
    fn follow(&mut self, f: E, g: E, ev: Ev, xs: &[E]) -> (E, Ev) { self.along(f, g, ev, xs, &vec![To::Follow; xs.len()]) }
    fn has_type(&mut self, a: E, t: E) { let u = self.cx.infer(a); self.must_soft(u, t) }
    fn is_image(&mut self, t: E, s: E) -> bool { let u = self.untwinned(s); u != s && (u == t || self.cx.twin_image(t, s)) }
    fn k_het(&mut self, r: E) -> Ev {
    fn k_step(&mut self, f: E, rec: &Rec, xs: &[E]) -> Option<(E, Ev)> {
    fn lam_congr(&mut self, t: E, s: E) -> Ev {
    fn lean_cast(&mut self, a: E, d: E) -> E {
    fn left(&mut self, t: E, (u, ev): (E, Ev), s: E) -> (E, E, Ev) { let r = self.eq(u, s); (t, s, self.trans(t, ev, u, r, s)) }
    fn lemma(&mut self, f: E, part: &str) -> String {
    fn major_step(&mut self, f: E, xs: &[E], mi: usize, params: usize, indices: usize) -> Option<(E, Ev)> {
    fn motion(&mut self, es: &[E]) -> Motion { Motion { base: self.cx.above(es), mv: vec![] } }
    fn moving(&mut self, mo: &mut Motion, d: E, a: E, b: E, ev: Ev) -> E {
    fn moving_args(&mut self, mo: &mut Motion, mut f: E, xs: &[E], ys: &[To]) -> E {
    fn moving_fun(&mut self, mo: &mut Motion, f: E, g: E, ev: Ev) -> (E, E) {
    fn moving_pi(&mut self, mo: &mut Motion, p: E, q: E) -> E {
    fn moving_proof(&mut self, mo: &mut Motion, d: E, a: E, b: E) -> E {
    fn must_soft(&mut self, a: E, b: E) { if !self.soft(a, b) { fail!("paths", "not equal by soft steps: {} ≟ {}", self.cx.show(a, 4), self.cx.show(b, 4)) } }
    fn nat_ev(&mut self, a: E) -> (E, Ev) {
    fn one_type(&mut self, a: E, b: E) { if a != b { let u = self.cx.infer(b); self.has_type(a, u) } }
    fn or_none(&mut self, steps: u64, f: impl FnOnce(&mut Tr) -> Option<Ev>) -> Option<Ev> {
    fn oracle<R>(&mut self, f: impl FnOnce(&mut Cx) -> R) -> R { self.cx.quiet(|c| c.in_mode(0, f)) }
    fn path_ty(&mut self, t: E, a: E, b: E) -> A { let (l, u, a, b) = (self.alev(t), self.ty(t), self.val(a), self.val(b)); self.l.o.path(&l, u, a, b) }
    fn plain_line(&mut self, mo: &Motion, e: E, t: E) -> (E, E, A) {
    fn point(&mut self, e: E) -> (String, A, A) { let t = self.cx.infer(e); (self.alev(t), self.val(t), self.val(e)) }
    fn proj_line(&mut self, s: Name, i: u32, x: E, y: E, ev: Ev) -> (E, Ev) {
    fn proj_step(&mut self, e: E) -> Option<(E, Ev)> { if let Proj(..) = self.cx.n(self.cx.head(e)) { self.step(e, false) } else { None } }
    fn quot_body(&mut self, e: E, other: E) -> Option<(E, Ev)> {
    fn repair_term(&mut self, e: E, memo: &mut Map<E, E>) -> E {
    fn repair_type(&mut self, a: E, memo: &mut Map<E, E>) -> E {
    fn respelled(&mut self, a: E, b: E, seen: &mut Set<(E, E)>) -> bool {
    fn right(&mut self, t: E, (u, ev): (E, Ev), s: E) -> (E, E, Ev) { let r = self.eq(t, u); let ev = self.sym(ev, s, u); (t, s, self.trans(t, r, u, ev, s)) }
    fn soft(&mut self, a: E, b: E) -> bool {
    fn softly<R>(&mut self, f: impl FnOnce(&mut Cx) -> R) -> R { self.cx.in_mode(SOFT, f) }
    fn step(&mut self, e: E, cheap: bool) -> Option<(E, Ev)> {
    fn sym(&mut self, ev: Ev, a: E, b: E) -> Ev {
    fn text_args(&mut self, e: E) -> (String, Vec<A>) {
    fn to_image(&mut self, t: E, s: E) -> Ev {
    fn trans(&mut self, a: E, p: Ev, b: E, q: Ev, c: E) -> Ev {
    fn twin_path(&mut self, c: E, twin: E) -> Ev {
    fn type_whnf(&mut self, e: E) -> E { let t = self.cx.infer(e); self.softly(|c| c.whnf(t)) }
    fn untwinned(&mut self, e: E) -> E {
    fn walk(&mut self, t0: E, s0: E) -> Ev {
    fn walk_on(&mut self, mut t: E, mut s: E) -> (E, E, Ev) {
    fn whnf_ev(&mut self, e: E) -> (E, Ev) {
    if !proof {
    if !proof { fail!("hard-data", "the normal form of {}", tr.cx.show(t, 3)) }
    if !tr.wide(from) && !tr.wide(to) { return None }
    if !yes || !tr.cx.is_hard(t) { return None }
    if tr.cx.head_const(f) != Some(tr.known.eq) || xs.len() != 3 || xs[1] == xs[2] || tr.cx.is_prop(xs[0]) { return None }
    if tr.respelled(from, to, &mut Set::default()) { return None }
    let (f, xs) = tr.cx.spine(p);
    let (h, path) = (tr.as_path(ev, xs[1], xs[2]), tr.sh(Shape::Path));
    let (w, ev) = tr.whnf_ev(t);
    let ev = tr.at_variables(from, to);
    let ev = tr.eq(from, to);
    let ev = tr.eq(xs[1], xs[2]);
    let m = tr.cx.mark();
    let t = tr.cx.take(m);
    let yes = tr.cx.defeq(xs[1], xs[2]);
    LIST.contains(&c)
    pub fn check_repaired(&mut self, e: E, p: E, s: Sh) -> A {
    pub fn repair(&mut self, e: E, ty: Option<E>) -> E {
    pub fn wide(&mut self, e: E) -> bool {
    Some(if s == EL { tr.to_el(h, path, p) } else { h })
    static LIST: std::sync::LazyLock<Set<Name>> = std::sync::LazyLock::new(|| include_str!("../base/REPAIR.txt").lines().filter_map(find).collect());
    tr.carry(term, from, to, ev)
    tr.has_type(xs[1], xs[0]);
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
#[derive(Clone, Copy)]
#[derive(Clone, Copy, PartialEq, Eq)]
#[derive(Default)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! Builds a path where Lean finds two terms equal by a hard step, one that antt doesn't take (kernel.rs), and casts the proof along it.
//! in which some locals of t move along paths. Only proofs are cast so. Data that need a cast get Lean's own, by `repair`, before they are translated.
//! The comparison is replayed: soft steps are left to antt, a hard step is a lemma of the base, and a congruence is a line λ i. t,
/// A proof of the equation p in the shape s, if its sides are equal by a hard step.
/// antt would take too long to count down from a larger numeral.
/// As cast, where `from` and `to` are equal by soft steps but have large numerals in them. None if no cast is needed.
/// Evidence that the translations of two terms are equal: antt converts them, or there is a path in their common type,
/// Is c in base/REPAIR.txt? Then its type and body are repaired wherever they are used.
/// or a path between the pairs of type and term (H in Base.Paths).
/// term is a proof of `from`, which Lean finds equal to `to` with the hard trace t. Gives a proof of `to`, and fails for data.
/// term, a proof of t, as a proof of the weak head normal form of t. It fails for data.
/// The local x goes from one term to another. Its value is `path` at the line's variable.
/// The locals that move have levels above base.
/// Where an argument goes: it stays as far as its type allows, or it goes to a term that Lean finds equal, or to a term by the given evidence.
const WIDE: f64 = 20_000.0;
enum Ev { Refl, Path(A), Het(A) }
enum To { Follow, At(E), By(E, Ev) }
impl Cx {
impl Tr {
pub fn cast(tr: &mut Tr, term: A, from: E, to: E, proof: bool, t: T) -> A {
pub fn cast_whnf(tr: &mut Tr, term: A, t: E, proof: bool) -> (A, E) {
pub fn over_numerals(tr: &mut Tr, term: A, from: E, to: E) -> Option<A> {
pub fn refl(tr: &mut Tr, p: E, s: Sh) -> Option<A> {
pub fn repaired(c: Name) -> bool {
pub struct Memo { eq: Map<(E, E), (Ev, T)>, whnf: Map<E, (E, Ev, T)>, dims: Map<u32, V>, untwin: Map<E, E>, wide: Map<E, bool>, depth: u32 }
struct Motion { base: u32, mv: Vec<Move> }
struct Move { x: E, from: E, to: E, path: A }
use crate::base;
use crate::env::*;
use crate::fail;
use crate::kernel::*;
use crate::out::*;
use crate::sig::{Sh, Shape, EL};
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
