









                            (f, t) = self.expose(f, t, |c, t| matches!(c.n(t), Pi(..)), memo);
                            (y, self.sym(ev, y, a))
                            f = self.app(f, a);
                            let a = self.fit(a, d);
                            let a = self.rep(a, memo);
                            let ev = self.k_het(y);
                            let Pi(d, b) = self.n(t) else { fail!("function", "{}", self.show(t, 3)) };
                            let y = self.lean_cast(a, d1);
                            t = self.inst(b, &[a]);
                        d = if i == k { self.cx.quiet(|c| c.whnf(a)) } else { self.cx.inst(b, &zs[i..]) };
                        f
                        for a in xs {
                        if let Some(j) = zs.iter().position(|&z| z == a) { ys[j] = To::At(b); continue }
                        if self.cx.head_const(f).is_some() && self.cx.head_const(f) == self.cx.head_const(g) && xs.len() == ws.len() { todo.extend(xs.into_iter().zip(ws)) }
                        if self.cx.level(d) <= mo.base || self.cx.bears(u, d1) { (a, Ev::Refl) } else {
                        let ((f, xs), (g, ws)) = (self.cx.spine(a), self.cx.spine(b));
                        let (a, b) = self.cx.quiet(|c| c.ensure_pi(d));
                        let (u, d1) = (self.cx.infer(a), self.end(mo, d, true));
                        let mut f = self.rep(h, memo);
                        let mut t = self.infer(f);
                        zs.push(self.cx.local(i as u32 + 1, a, 0));
                        }
                        }
                    (None, Some(_)) => if let Some(r) = self.proj_step(t) { if r.1 != Ev::Refl { return self.left(t, r, s) } t = r.0; moved = true; break },
                    (Some((_, x)), Some((_, y))) => if x.n > y.n { b = None } else if x.n < y.n { a = None },
                    (Some(_), None) => if let Some(r) = self.proj_step(s) { if r.1 != Ev::Refl { return self.right(t, r, s) } s = r.0; moved = true; break },
                    // the arguments that stand in its written type go with it
                    // two calls of a function that is given by clauses
                    _ => {
                    _ => {}
                    c.app(s, x)
                    ev = self.trans(x, ev, u, ev2, w2);
                    for i in 0..=k {
                    if let (Some(a), Some(b)) = (crate::clauses::fold(self, t), crate::clauses::fold(self, s)) { if self.cx.head(a) == self.cx.head(b) && self.args_eq(a, b, true) { return (t, s, self.congr(a, b)) } }
                    if n == 0 && self.oracle(|c| c.deq(x, y)) { let ev = self.eq(x, y); let (b, ev) = self.proj_line(c, i, x, y, ev); return (t, b, ev) }
                    if n > 0 && self.oracle(|c| c.deq(f, g)) && self.args_eq(t, s, true) { return (t, s, self.congr(t, s)) }
                    if rec.ind != known().acc { fail!("hard-proof", "ι of {}", show(c)) }
                    if w == y { return (t, s, if l { ev } else { self.sym(ev, x, w) }) }
                    Lam(a, b) if !self.is_prop(a) => { let b = self.inst(b, &xs[..1]); let r = self.apps(b, &xs[1..]); self.rep(r, memo) }
                    let (mut d, u, mut zs) = (self.cx.infer(f), self.type_whnf(w), vec![]);
                    let (p, ev) = (self.eq(t, w), self.eq(w, s));
                    let (p, q, r) = (Ev::Het(self.box_path(k, ls, &ps, Some(t)).1), self.congr(a, b), Ev::Het(self.box_path(k2, ls2, &qs, Some(s)).1));
                    let (p, r) = (self.trans(t, p, u, q, v), self.sym(r, s, v));
                    let (t, s, n) = (c.infer(e), c.konst(known().succ, &[]), c.nats[i as usize].sub(&crate::big::Big::of(2)));
                    let (w, ev) = self.whnf_ev(x);
                    let (w2, ev2) = self.whnf_ev(u);
                    let (x, n) = (c.local(base + ns.len() as u32, t, DATA), c.nat(n));
                    let mut todo = vec![(d, u)];
                    let tr = self.cx.unfold_trace(self.cx.head(t));
                    let u = self.cx.str_ctor(k);
                    let w = self.untwinned(s);
                    let x = c.app(s, x);
                    Let(a, v, b) if !self.is_prop(a) => { let b = self.inst(b, &[v]); let r = self.apps(b, &xs); self.rep(r, memo) }
                    ns.push((n, x));
                    return (t, s, self.trans(t, p, v, r, s));
                    return Some(self.acc_step(h, c, rec, &xs));
                    self.cx.push(tr);
                    self.eq(u, s)
                    self.trans(t, p, w, ev, s)
                    To::At(y) => (y, self.eq(a, y)),
                    To::By(y, ev) => (y, ev),
                    To::Follow => {
                    w = w2
                    while let Some((a, b)) = todo.pop() {
                    }
                    }
                    }
                    }
                (back, self.l.o.call("H-back", &l, &[va, va2, p, fam, f, vb, k]))
                (cur, ev) = self.along(h, h, Ev::Refl, &xs, &to);
                (f, t) = self.moving_fun(mo, g, h, ev);
                (Lam(..), Lam(..)) => return (t, s, self.lam_congr(t, s)),
                (Pi(..), Pi(..)) => { let mut mo = self.motion(&[t, s]); let p = self.moving_pi(&mut mo, t, s); return (t, s, self.finish(&mo, p).2) }
                (self.l.in_proof, self.l.paths.depth, self.cx.k.mode) = (true, 0, 0);
                (to[p], moves) = (To::By(w, k), moves || k != Ev::Refl);
                _ => fail!("paths", "text of {}", self.cx.show(e, 2)),
                _ => None,
                _ => {}
                AN::App(f, x) | AN::Named(f, _, _, x) => { r.push(x); a = f }
                AN::Global(_, l) => { r.reverse(); return (self.l.o.text(l).to_string(), r) }
                App(f, _) if matches!(c.n(f), Const(k, _) if k == kn.succ) => Some(e),
                Ev::Het(self.l.o.call("H-funext", &l, &[va, fb, fc, f, g, h]))
                Ev::Het(self.l.o.call("L-then", &l, &[u, p, q]))
                Ev::Path(self.l.o.call("P-funext", &l, &[ta, fam, f, g, p]))
                Ev::Path(self.l.o.call("P-trans", &l, &[u, x, y, z, p, q]))
                for i in 0..rec.indices { ys[first + i] = To::At(goal[i]) }
                if !at.iter().any(|a| a.0 == p) { ys.push(xs[p]); continue }
                if !matches!(k.kind, CK::Rec | CK::Quot) { return None }
                if !self.args_eq(x, y, true) { continue }
                if !self.numeric(&[a, b, c]) && !self.long(&[p, q]) { let (l, xs) = (self.alev(t), [self.ty(t), self.as_line(p), self.as_line(q)]); return Ev::Path(self.l.o.call("L-then", &l, &xs)) }
                if c == d && n == n2 && self.cx.levels_eq(x, y) && self.args_eq(t, s, l.is_none_or(|k| k.1.n != u32::MAX && k.1.op == Op::None)) { return (t, s, self.congr(t, s)) }
                if f != t { let ev = self.eq(f, g); xs.reverse(); ys.reverse(); let (b, ev) = self.along(f, g, ev, &xs, &ys); self.one_type(b, s); return ev }
                if i == j && n == n2 {
                if k.kind == CK::Quot { return self.major_step(h, &xs, k.n as usize, 2, 0) }
                if let (Some(a), Some(b)) = (self.eta_fields(u), self.eta_fields(v)) {
                if let Ev::Het(_) = ev {
                if let Some(&r) = self.l.paths.wide.get(&e) { return r }
                if let Some((h, k)) = a { match self.delta_ev(t, h, k) { Some((u, Ev::Refl)) => { t = u; moved = true } Some(r) => return self.left(t, r, s), None => l = None } }
                if let Some((h, k)) = b { match self.delta_ev(s, h, k) { Some((u, Ev::Refl)) => { s = u; moved = true } Some(r) => return self.right(t, r, s), None => r = None } }
                if let Some((h, k)) = l.filter(|_| self.oracle(|c| c.reduce_nat(t)).is_some()) { let r = self.delta_ev(t, h, k).unwrap(); return self.left(t, r, s) }
                if let Some((h, k)) = r.filter(|_| self.oracle(|c| c.reduce_nat(s)).is_some()) { let r = self.delta_ev(s, h, k).unwrap(); return self.right(t, r, s) }
                if let Str(k) = self.cx.n(w) {
                if rec.k { return self.k_step(h, rec, &xs) }
                if self.cx.eta_box(x, y).is_none() { continue }
                if self.cx.is_proof(xs[rec.major()]) {
                if self.cx.is_true(y) && (self.cx.level(x) == 0 || self.cx.k.eager) {
                if self.cx.made(rec.ind, h) { return Some(self.made_step(h, rec, &xs)) }
                if self.idle_cast(w, h).is_some() { self.cx.drop_to(m); break }
                if self.long(&[p, q]) { let ((l, u, x), (_, v, y), (_, w, z)) = (self.point(a), self.point(b), self.point(c)); return Ev::Het(self.l.o.call("H-trans", &l, &[u, x, v, y, w, z, p, q])) }
                if twins && n == n2 && x == y && self.args_eq(t, s, true) { return (t, s, self.congr(t, s)) }
                let ((l, u), p, q) = (self.points(a), self.as_line(p), self.as_line(q));
                let (a, v) = (self.rep_type(a, memo), self.rep(v, memo));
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
                let (u, v) = (self.box_call(k.unwrap, ls, &ps, t), self.box_call(k2.unwrap, ls2, &qs, s));
                let (w, k) = self.whnf_ev(xs[p]);
                let (y, ev) = match y {
                let [a, b] = [t, s].map(|e| { let (f, xs) = self.cx.spine(e); let f = self.cx.zeta(f); self.cx.beta(f, &xs) });
                let a = self.rep_type(a, memo);
                let b = if lam { self.rep(b, memo) } else { self.rep_type(b, memo) };
                let b = self.abstr(b, &[x]);
                let b = self.abstr(b, &[x]);
                let b = self.inst(b, &[x]);
                let b = self.inst(b, &[x]);
                let b = self.rep(b, memo);
                let back = self.lean_cast(y, a);
                let e = self.cx.repair(e, None);
                let ev = if let Some(&u) = self.cx.k.twins.names.get(&t) {
                let ev = self.k_het(back);
                let ev = self.sym(ev, t, s);
                let f = self.l.o.global("Eq-refl", &l);
                let f = self.l.o.named(f, Mode::Implicit, "α", u);
                let k = ci(c);
                let k = plain(self, r2);
                let Kind::Rec(rec) = &decl(c).kind else { unreachable!() };
                let lam = matches!(self.n(e), Lam(..));
                let m = self.cx.mark();
                let mut r = false;
                let mut to = vec![To::Follow; xs.len()];
                let mut ys = vec![To::Follow; mi + 1];
                let mut ys = vec![To::Follow; xs.len()];
                let Some((b, ls, ps)) = self.box_of(y).filter(|b| self.cx.head_const(x) == Some(b.0.wrap)) else { continue };
                let Some((h, k)) = self.cx.height(w) else { break };
                let t = self.cx.infer(a);
                let t = self.cx.infer(a);
                let t = self.infer(x);
                let tc = self.cx.infer(cx);
                let twins = env().twinned.get(&c) == Some(&d) || env().twinned.get(&d) == Some(&c);
                let va = if tag == DATA { self.val(a) } else { let p = self.val(a); self.l.o.call("El-U", "", &[p]) };
                let x = self.expose(x, t, |c, t| c.head_const(t).is_some_and(|k| ci(k).kind == CK::Ind), memo).0;
                let x = self.local(self.above(&[e, a]), a, 0);
                let x = self.local(self.above(&[e, a]), a, 0);
                let x = self.rep(x, memo);
                let y = self.box_call(b.unwrap, ls, &ps, y);
                let y = self.box_call(b.wrap, ls, &ps, y);
                match (l, r) {
                match self.n(h) {
                match self.softly(|c| c.delta(w, h, k)) { Some(u) => w = u, None => break }
                match x.height(u) { Some((g, k)) if k.marked && k.op == Op::None => u = x.delta(u, g, k)?, _ => return Some(u) }
                mo.mv.clear();
                n => { let n = n.map(|x, _| go(c, x, base, ns, seen)); c.remk(e, n) }
                n.map(|x, _| { r = r || self.wide(x); x });
                Nat(i) => c.nats[i as usize].pred().map(|p| { let (f, p) = (c.konst(kn.succ, &[]), c.nat(p)); c.app(f, p) }),
                Nat(i) if c.nats[i as usize].approx() > 255.0 => {
                r
                return if left { (x, y, self.congr(x, y)) } else { (y, x, self.congr(y, x)) };
                return self.sym(ev, s, t);
                return Some(self.along(f, f, Ev::Refl, &xs, &ys));
                self.check(e, p, s)
                self.cx.drop_to(m);
                self.cx.field_of(w, i)?;
                self.eq(a, b)
                self.l.give_up(aux);
                self.l.o.app(f, x)
                self.l.paths.wide.insert(e, r);
                self.major_step(h, &xs, rec.major(), rec.params, rec.indices)
                self.mk(Proj(s, i, x))
                self.moving(mo, d, a, y, ev)
                self.oracle(|cx| cx.reduce_rec(e, c))?;
                self.oracle(|c| c.reduce_proj(i, x, cheap))?;
                self.remk(e, if lam { Lam(a, b) } else { Pi(a, b) })
                self.remk(e, Let(a, v, b))
                self.trans(r, ev, r2, k, m)
                Some(self.follow(h, p, ev, &xs))
                to[p] = To::By(w, k);
                u = x.whc(u, false);
                w = self.softly(|c| c.whc(w, false));
                xs = self.cx.spine(cur).1;
                ys.extend(self.cx.spine(w).1);
                ys[k] = To::By(w, ev);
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
                };
                };
            (Const(..), _) => self.twin_path(t, s),
            (Ev::Path(p), Ev::Path(q)) => {
            (Ev::Refl, r) | (r, Ev::Refl) => r,
            (Lam(..), _) => self.lam_congr(t, s),
            (Let(..), _) => { let (a, b) = (self.cx.zeta(t), self.cx.zeta(s)); self.eq(a, b) }
            (p, w) = (self.trans(f, p, w, q, u), u)
            (Pi(..), _) => { let mut mo = self.motion(&[t, s]); let p = self.moving_pi(&mut mo, t, s); self.finish(&mo, p).2 }
            (Proj(c, i, x), Proj(_, _, y)) => if self.cx.is_proof(x) { Ev::Refl } else { let ev = self.eq(x, y); self.proj_line(c, i, x, y, ev).1 },
            (t, s) = (self.softly(|c| c.whc(t, cheap)), self.softly(|c| c.whc(s, cheap)));
            // a call of a function by clauses that takes no step waits for the other side
            // in a readable proof step by step, so that idle_cast sees each call
            // the lemma takes no index: b, or β and b with β's code if α has one
            _ => false,
            _ => if matches!(self.cx.n(self.cx.head(t)), Lam(..) | Let(..)) {
            _ => None,
            _ => {
            _ => {
            a.push(t);
            a.truncate(if rec.indices == 1 || a.len() == 8 { 5 } else { 4 });
            acc = self.trans(e, acc, cur, ev, u);
            Const(c, _) => {
            cur = u;
            d = self.moving_args(&mut mo, f, &ps, &qs);
            else if self.cx.bears(a, b) && self.easy(t, s) { Ev::Refl } else { self.cx.drop_to(m); self.hard_eq(t, s) };
            Equiv.piCongrLeft_refl Equiv.piCongrLeft'_refl HomologicalComplex.XIsoOfEq_rfl";
            Err(f) => std::panic::resume_unwind(Box::new(f)),
            Err(f) if f.kind == "hard-data" => {
            Err(f) if f.kind == "steps" && !(own && f.msg.is_empty()) || f.kind == "deep" => std::panic::resume_unwind(Box::new(f)),
            Ev::Het(h) => h,
            Ev::Het(h) => {
            Ev::Het(h) => { let ((l, u), h) = (self.points(a), self.as_line(h)); Ev::Het(self.l.o.call("L-back", &l, &[u, h])) }
            Ev::Het(h) => { self.one_type(a, b); let t = self.cx.infer(a); let (l, u, h, o) = (self.alev(t), self.val(t), self.as_line(h), self.l.o.blank()); let u = self.l.o.lam(o, u); self.l.o.call("L-on", &l, &[h, u]) }
            Ev::Het(h) if self.long(&[h]) => { let ((l, u, x), (_, v, y)) = (self.point(a), self.point(b)); Ev::Het(self.l.o.call("H-sym", &l, &[u, x, v, y, h])) }
            Ev::Het(h) if self.long(&[h]) => { self.one_type(a, b); let ((l, u, x), y) = (self.point(a), self.val(b)); self.l.o.call("H-path", &l, &[u, x, y, h]) }
            Ev::Path(p) => p,
            Ev::Path(p) => {
            Ev::Path(p) => { let t = self.cx.infer(a); let (l, u, p) = (self.alev(t), self.val(t), self.as_line(p)); self.l.o.call("L-in", &l, &[u, p]) }
            Ev::Path(p) => { let t = self.cx.infer(a); let (l, u, x, y) = (self.alev(t), self.ty(t), self.val(a), self.val(b)); Ev::Path(self.l.o.call("P-sym", &l, &[u, x, y, p])) }
            Ev::Path(p) if !self.numeric(&[a, b]) && !self.long(&[p]) => { let t = self.cx.infer(a); let (l, u, p) = (self.alev(t), self.ty(t), self.as_line(p)); Ev::Path(self.l.o.call("L-back", &l, &[u, p])) }
            Ev::Path(p) if self.long(&[p]) => { let ((l, u, x), y) = (self.point(a), self.val(b)); self.l.o.call("H-of", &l, &[u, x, y, p]) }
            Ev::Path(tr.l.o.call(&lemma, &l, &a))
            Ev::Refl => ev,
            Ev::Refl => ev,
            Ev::Refl => {
            Ev::Refl => { let (l, u, x) = self.point(a); self.l.o.call("H-refl", &l, &[u, x]) }
            f = self.cx.app(f, z);
            fail!("hard-proof", "stuck: {} ≟ {}", self.cx.show(t, 3), self.cx.show(s, 3))
            for (x, y, l) in [(t, s, true), (s, t, false)] {
            for (x, y, left) in [(t, s, true), (s, t, false)] {
            for i in 0..indices { ys[mi - indices + i] = To::At(ps[params + i]) }
            for i in 0..params { ys[i] = To::At(ps[i]) }
            for p in 0..law.args {
            if !at.iter().all(|&(p, k)| self.oracle(|c| { let w = c.whnf(xs[p]); c.head_const(w) == Some(k) })) { continue }
            if !matches!(self.cx.n(t), Pi(..)) {
            if !matches!(self.cx.n(t), Pi(..)) { t = self.softly(|c| c.whnf(t)) }
            if !rest.is_empty() { let t = self.type_whnf(m); if !matches!(self.cx.n(t), Pi(..)) { self.cx.drop_to(mark); return None } }
            if !seen.contains(&m.x) { continue }
            if !seen.insert(x) { continue }
            if !seen.insert(x) { continue }
            if !self.l.dec.on { w = self.softly(|c| c.whnf(cur)) }
            if !tr.easy(head, sides[1]) { return None }
            if cheap { cheap = false; continue }
            if e == from { return to }
            if ev != Ev::Refl {
            if held { if cheap { cheap = false } else { patient = false } continue }
            if k != Ev::Refl {
            if let (Const(c, x), Const(d, y)) = (self.cx.n(f), self.cx.n(g)) {
            if let (Proj(c, i, x), Proj(_, j, y)) = (self.cx.n(f), self.cx.n(g)) {
            if let (Some(a), Some(b)) = (succ(&mut self.cx, t), succ(&mut self.cx, s)) { return (a, b, self.congr(a, b)) }
            if let (Some(a), Some(b), true) = (a, b, (a, b) != (Some(t), Some(s))) { return (a, b, self.congr(a, b)) }
            if let (true, Some((k, ls, ps)), Some((k2, ls2, qs))) = (self.l.paths.full, self.box_of(t), self.box_of(s)) {
            if let Lam(..) = self.cx.n(s) { t = self.eta_soft(t); continue }
            if let Lam(..) = self.cx.n(t) { s = self.eta_soft(s); continue }
            if let Local(_, t, _) = self.cx.n(e) { todo.push(t) } else { self.cx.n(e).map(|x, _| { todo.push(x); x }); }
            if let Some(&r) = seen.get(&e) { return r }
            if let Some(&r) = seen.get(&e) { return r }
            if let Some((a, b)) = self.cx.meet(t, s).filter(|&(a, b)| self.args_eq(a, b, true)) { return (a, b, self.congr(a, b)) }
            if let Some(ev) = self.unfield(s, t) { return (t, s, self.sym(ev, s, t)) }
            if let Some(ev) = self.unfield(t, s) { return (t, s, ev) }
            if let Some(r) = self.quot_body(s, t) { return self.right(t, r, s) }
            if let Some(r) = self.quot_body(t, s) { return self.left(t, r, s) }
            if let Some(r) = self.step(s, cheap) { return self.right(t, r, s) }
            if let Some(r) = self.step(t, cheap) { return self.left(t, r, s) }
            if let Some(r) = self.unbox_step(s, t) { return self.right(t, r, s) }
            if let Some(r) = self.unbox_step(t, s) { return self.left(t, r, s) }
            if let Some(r) = self.view_step(s, t) { return self.right(t, r, s) }
            if let Some(r) = self.view_step(t, s) { return self.left(t, r, s) }
            if let Some(v) = self.l.o.parts(n, |y| todo.push(y)).filter(|_| !matches!(n, AN::Var(_))) { bound.insert(v); }
            if let Str(i) = self.cx.n(s) { s = self.cx.str_ctor(i); cheap = true; continue }
            if let Str(i) = self.cx.n(t) { t = self.cx.str_ctor(i); cheap = true; continue }
            if moved { cheap = true; continue }
            if moves { (cur, ev) = self.along(h, h, Ev::Refl, &xs, &to) }
            if n > 0 && n == n2 && !matches!(self.cx.n(f), Proj(..) | Const(..)) && self.oracle(|c| c.deq(f, g)) && self.args_eq(t, s, true) { return (t, s, self.congr(t, s)) }
            if patient { for (e, k) in [(t, &mut l), (s, &mut r)] { if k.is_some_and(|(h, k)| self.stalls(e, h, k)) { *k = None; held = true } } }
            if ps.len() != params + indices { fail!("paths", "a major's type moves: {}", self.cx.show(u, 3)) }
            if rec.indices == 1 { self.k_het(r) } else {
            if self.cx.bears(a, b) { self.cx.push(k); return Ev::Refl }
            if self.cx.is_ctor_app(s) { if let Some(r) = self.eta_step(t) { return self.left(t, r, s) } }
            if self.cx.is_ctor_app(t) { if let Some(r) = self.eta_step(s) { return self.right(t, r, s) } }
            if self.cx.k.twins.heads.contains(&(f, g)) && self.untwinned(g) != f {
            if self.cx.level(e) <= mo.base || !seen.insert(e) { continue }
            if self.cx.level(t) == 0 && self.cx.level(s) == 0 || self.cx.k.eager {
            if self.imaged(u, v) { return self.eq(u, v) }
            if self.l.o.parts(n, |y| todo.push(y)).is_some_and(|v| matches!(n, AN::Var(_)) && bound.contains(&v)) { return None }
            if self.l.paths.laws.contains(&x) { laws.push((x, false)); continue }
            if self.long(&[l, h]) { let xs = [self.val(d0), self.val(a), self.val(d1), self.val(b), l, h]; self.l.o.call("H-over", &lev, &xs) } else { let xs = [self.as_line(h), self.bare_line(l)]; self.l.o.call("L-on", &lev, &xs) }
            if self.softly(|c| c.delta(u, h, k)).is_some() { return Some((r, ev)) }
            if t == s { return (t, s, Ev::Refl) }
            if tr.cx.bounded(100_000, |c| c.in_mode(SOFT, |c| c.deq(a, b) && c.deq(u, v))) != Some(true) { return None }
            Lam(a, b) | Pi(a, b) => {
            LEMMAS.split_whitespace().filter_map(find).filter_map(|t| { let mut r = cx.import(decl(t).ty, &[], &[]); while let Pi(_, b) = cx.n(r) { r = b } Some((cx.head_const(*cx.spine(r).1.get(1)?)?, t)) }).collect()
            let ((f, n), (g, n2)) = (self.cx.head_n(t), self.cx.head_n(s));
            let ((f, ps), (_, qs)) = (self.cx.spine(d), self.cx.spine(u));
            let (a, b) = (self.cx.infer(t), self.cx.infer(s));
            let (a, b) = (self.eta_fields(t), self.eta_fields(s));
            let (a, b) = (self.nat_ev(xs[0]), self.nat_ev(xs[1]));
            let (a, b) = (tr.cx.infer(u), tr.cx.infer(v));
            let (App(a, x), App(b, y)) = (self.cx.n(f), self.cx.n(g)) else { break };
            let (back, h) = if tag != DATA { (y, self.l.o.call("H-back⁰", &lb, &[va, va2, p, fam, f])) } else {
            let (d0, d1, l) = self.plain_line(mo, d, s);
            let (f, xs) = self.cx.spine(t);
            let (fam, f, lb) = (self.val(tb), self.val(t), self.alev(tb));
            let (l, mut a) = tr.text_args(r);
            let (l, r, k) = self.law_path(*thm, &ys);
            let (l, xs) = (tr.alev(ty), [tr.ty(ty), tr.val(f), tr.val(g), tr.as_path(Ev::Refl, f, f)]);
            let (mut l, mut r) = (self.cx.height(t), self.cx.height(s));
            let (mut to, mut ys, mut moves) = (vec![To::Follow; xs.len()], vec![], false);
            let (p, q) = (self.eq(u, w), self.eq(w, v));
            let (p, q) = (self.sym(p, xs[b.n], x), self.eq(xs[b.n], y));
            let (p, y) = (self.as_path(ev, a, a2), self.fresh(s, a2, tag, &[t, s]));
            let (tu, tw) = (self.cx.infer(u), self.cx.subst(tb, &[x], &[back]));
            let (u, ev) = self.along(h, h, Ev::Refl, &xs, &[To::By(a.0, a.1), To::By(b.0, b.1)]);
            let (u, k) = self.follow(l, r, k, &xs[law.args..]);
            let (u, q) = (self.box_call(k.unwrap, ls, &qs, w), Ev::Het(self.box_path(k, ls, &qs, Some(w)).1));
            let (u, v) = (self.cx.unfold(c, c), self.cx.unfold(twin, twin));
            let (v, ev) = (self.cx.sort_of(b), self.eq(b, b2));
            let (v, t, x) = (self.v(m.x, false), self.local_ty(m.x, false), self.l.o.app(m.path, iv));
            let (va, va2) = (self.val(a), self.val(a2));
            let (w, ev) = self.whnf_ev(xs[k]);
            let (w, k) = self.whnf_ev(xs[p]);
            let (x, y) = (self.val(a.0), self.val(b.0));
            let (xs, l) = ([t0, a, t1, b].map(|x| self.val(x)), self.alev(t0));
            let (ys, _) = self.cx.open_pis(p, self.cx.above(xs), 2);
            let a = tr.check(proof, p, path);
            let ev = self.eq(h, o);
            let ev = self.trans(cur, to, w, ev, u);
            let fam = self.l.o.lam(v, fam);
            let h = self.as_het(ev, a, b);
            let h = self.cx.call("Acc.inv", &ls[1..], &[xs[0], xs[1], a, ys[0], t, ys[1]]);
            let h = self.l.o.call("H", &l, &xs);
            let kn = known();
            let lemma = self.lemma(h, "native");
            let lev = self.alev(d0);
            let mut cx = Cx::default();
            let mut held = false;
            let mut moved = false;
            let mut u = x.delta(e, h, k)?;
            let mut w = cur;
            let n = c.n(e).map(|x, _| go(c, x, from, to, seen));
            let n = self.l.o.n(x);
            let n = self.l.o.n(x);
            let next = match self.cx.height(w) { Some((h, k)) => self.delta_ev(w, h, k), None => self.step(w, false) };
            let p = Ev::Het(self.box_path(b, ls, &xs[..b.n], Some(xs[b.n])).1);
            let p = Ev::Path(self.l.o.call(&lemma, "", &[x, y]));
            let p = Ev::Path(tr.l.o.call("P-same", &l, &xs));
            let Pi(d, b) = self.cx.n(t) else { fail!("paths", "no function: {}", self.cx.show(t, 4)) };
            let ps = self.cx.spine(u).1;
            let qs: Vec<To> = qs.iter().map(|&y| To::At(y)).collect();
            let r = c.remk(e, n);
            let r = match c.n(e) {
            let r = self.lam_congr(u, s);
            let r = tr.follow(sides[1], sides[2], Ev::Path(a), &xs[ps.len()..]);
            let s = self.cx.infer(d);
            let s = self.softly(|c| c.whnf(s));
            let Some((u, ev)) = next else { break w };
            let succ = |c: &mut Cx, e: E| match c.n(e) {
            let sv = self.cx.mk(Sort(v));
            let t = a.pop().unwrap();
            let to = self.to_operation(cur, w);
            let ty = tr.cx.infer(f);
            let u = if ev == Ev::Refl { self.cx.apps(h, &[a.0, b.0]) } else { u };
            let u = self.cx.bind(Lam, &[y], u);
            let u = self.cx.inst(b, &[back]);
            let u = self.softly(|c| c.whnf(u));
            let u = self.type_whnf(y);
            let w = self.untwinned(v);
            let y = self.moving(mo, sv, b, b2, ev);
            let z = if self.cx.is_prop(d) { self.moving_proof(mo, d, a, match y { To::Follow => a, To::At(y) | To::By(y, _) => y }) } else {
            Let(a, v, b) => if !self.is_prop(a) { let b = self.inst(b, &[v]); self.rep(b, memo) } else {
            loop {
            match (self.cx.n(t), self.cx.n(s)) {
            match self.l.o.n(a) {
            n @ (App(..) | Lam(..) | Pi(..) | Let(..) | Proj(..)) => {
            Nat(i) => self.cx.nats[i as usize].approx() > 20_000.0,
            None => fail!("hard-proof", "no clause of {}", self.cx.show(h, 1)),
            Ok(a) => a,
            Ok(Some(ev)) => Some(ev),
            out = Some(r);
            Proj(s, i, x) => {
            Proj(s, i, x) => {
            Quiver.Hom.cast_rfl_rfl uniqueElim_default Function.update_self Pi.single_eq_same Pi.mulSingle_eq_same Fin.snoc_last Fin.insertNth_apply_same SSet.S.cast_eq_self \
            r
            r
            r = self.l.o.mk(AN::Let(v, t, x, r));
            r => { if let (Err(f), true) = (&r, logs("paths")) { eprintln!("none: {} {}", f.kind, f.msg) } self.cx.drop_to(m); (self.l.paths.depth, self.cx.k.mode, self.l.in_proof) = (depth, mode, true); None }
            return (a, b, Ev::Het(self.l.o.mk(AN::Ann(h, r))));
            return (u, self.trans(e, ev, cur, k, u));
            return self.cx.remk(p, Pi(x, y));
            return self.trans(t, Ev::Het(h), u, r, s);
            return self.trans(u, p, w, q, v);
            return Some((r, self.trans(e, ev, u, p, r)));
            return Some(self.follow(h, o, ev, &xs));
            return Some(self.trans(x, p, xs[b.n], q, y));
            seen.insert(e, r);
            seen.insert(e, r);
            self.cx.bind(Lam, &ys, h)
            self.cx.drop_to(mark);
            self.cx.squash(m);
            self.cx.squash(m);
            self.has_type(a, d0); self.has_type(b, d1);
            self.must(tu, tw, "type");
            self.one_type(w, cur);
            Some((NO, _)) => ("at_zero", vec![xs[0]]),
            Some((q, _)) => ("at_suc", vec![xs[0], q]),
            Some(r.1)
            Some(tr.follow(f, g, p, &lits).1)
            t = self.cx.inst(b, &[z]);
            tr.l.paths.laws.insert(a);
            tr.one_type(r, m);
            while !moved && (l.is_some() || r.is_some()) {
            while self.l.dec.on {
            xs.push(x); ys.push(To::At(y)); (f, g) = (a, b)
            ys = [&xs[..p], &self.cx.spine(w).1, &xs[p + 1..law.args]].concat();
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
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
        (a, b, Ev::Het(self.l.o.call("P-line", &l, &[h, r])))
        (a, b, self.l.o.mk(AN::Ann(u, l)))
        (a, self.l.o.app(g, x))
        (b, ev)
        (b, ev)
        (if self.is_proof(a) { a } else { self.lean_cast(a, w) }, w)
        (l, r, Ev::Path(a))
        (n, self.trans(a, ev, w, ev2, n))
        (r, Ev::Path(p))
        (self.moving(mo, d, f, g, ev), d)
        (u, self.trans(e, ev, cur, k, u))
        (w, acc)
        (w, ev) = tr.whnf_ev(t);
        *numbers = Some(k);
        // a function that is given by clauses moves with the argument that it recurses on
        // an open head against its function over twins: the ends are written, so that antt meets t's own text
        // ends that are written already cost a name, and spare antt the writing of them
        // the fields are compared as they compute: one type of fields says nothing of the parameters
        // the lemma's levels and variables, read off its left side
        all.extend(xs);
        all.extend(ys.iter().filter_map(|y| match *y { To::Follow => None, To::At(y) | To::By(y, _) => Some(y) }));
        boxed(c).map(|b| (b, ls, xs))
        const LEMMAS: &str = "CategoryTheory.eqToHom_refl CategoryTheory.eqToIso_refl cast_eq SimpleGraph.Walk.copy_rfl_rfl Equiv.cast_refl Quiver.homOfEq_rfl Quiver.Path.cast_rfl_rfl \
        eprintln!("cast in {name}: {} ≟ {}", self.cx.show(a, 3), self.cx.show(b, 3));
        eprintln!("done in {name}: {} ms, {} steps, {} nodes", t0.elapsed().as_millis(), self.cx.k.steps - s0, self.l.o.nodes.len() - n0);
        ev
        ev
        Ev::Het(self.l.o.call("Eq-rec-H", &l, &[a[0], a[1], a[2], m, a[4], a[5], a[6]]))
        Ev::Path(self.check(h, p, path))
        f
        fail!("hard-data", "{:?}: {} ≟ {}", n.hard, tr.cx.show(from, 3), tr.cx.show(to, 3))
        false
        fn go(c: &mut Cx, e: E, base: u32, ns: &mut Vec<(E, E)>, seen: &mut Map<E, E>) -> E {
        fn go(c: &mut Cx, e: E, from: E, to: E, seen: &mut Map<E, E>) -> E {
        for (&a, &y) in xs.iter().zip(ys) {
        for (thm, at) in env().cases.get(&self.cx.head_const(h).unwrap()).into_iter().flatten() {
        for (x, t) in [(xs[1], xs[0]), (xs[3], xs[2]), (ys[1], ys[0]), (ys[3], ys[2])] { self.has_type(x, t) }
        for f in std::env::var("TR_REPAIR").unwrap_or_default().split(':').filter(|f| !f.is_empty()) { text += &std::fs::read_to_string(f).unwrap() }
        for i in 0..ci(ind.ctors[0]).n & 0xffff { xs.push(self.cx.mk(Proj(s, i, e))) }
        for m in mo.mv.iter().rev() {
        i
        if !(self.cx.twin_image(t, x) && self.cx.twin_image(s, y)) && self.cx.bearable(k).is_some() { return None }
        if !(self.easy(u, v) && self.easy(x, y) && self.easy(t, a) && self.easy(s, b)) { self.cx.drop_to(m); return None }
        if !*LOG { return f(self) }
        if !boxes() { return None }
        if !boxes() { return None }
        if !crate::clauses::done(c) { return false }
        if !full || still && other.is_none() { return None }
        if !match self.cx.n(self.cx.head(other)) { Proj(..) => true, Const(d, _) => ci(d).kind == CK::Rec, _ => false } { return None }
        if !matches!(self.cx.n(self.cx.head(ty)), Const(..)) { return None }
        if !matches!(self.n(e), App(..) | Lam(..) | Pi(..) | Let(..) | Proj(..)) { return e }
        if !mine.iter().any(|&e| { let c = self.cx.head_const(e).unwrap(); show(c).starts_with("Quiver.Hom") || self.l.dec.wide && shut_type(c) }) { return None }
        if !same { self.cx.drop_to(m); return None }
        if !self.cx.bears(t, u) {
        if !self.cx.is(f, "HEq") || f != g || xs.len() != 4 || ys.len() != 4 || self.cx.is_prop(xs[0]) || !self.cx.quiet(|c| (0..4).all(|i| c.defeq(xs[i], ys[i]))) { return None }
        if !self.defeq(a, b) { return false }
        if !self.defeq(a, b) { return false }
        if !self.l.dec.on { return None }
        if !self.l.paths.full || !self.canonical(y) || self.layers(x) <= self.layers(y) { return None }
        if !self.numeric(&[a, b]) && !self.long(&[l]) && !(self.has_val(a) && self.has_val(b)) { let (k, u) = (self.alev(t), self.ty(t)); return (a, b, self.l.o.call("P-line", &k, &[u, l])) }
        if !self.numeric(&[from, to]) && !self.long(&[p]) && self.l.o.inferable(p) { let line = matches!(self.l.o.n(p), AN::App(f, _) if matches!(self.l.o.n(f), AN::App(g, _) if matches!(self.l.o.n(g), AN::Global(s, _) if self.l.o.text(s) == "P-line"))) || matches!(self.l.o.n(p), AN::Ann(..)); let p = if line { self.bare_line(p) } else { self.as_line(p) }; return self.l.o.call("L-move", "", &[p, term]) }
        if !self.oracle(|c| c.deq(f, g) && rest.iter().zip(&ys[k..]).all(|(&a, &b)| c.deq(a, b))) { return None }
        if (self.untwinned(x), self.untwinned(y)) == (x, y) { return None }
        if a == b { return true }
        if a == b { return true }
        if a.1 == Ev::Refl && b.1 == Ev::Refl { fail!("hard-proof", "the body of {}", self.cx.show(h, 1)) }
        if acc != Ev::Refl { self.one_type(w, cur) }
        if c == b.ty { return full.then(|| { let (a, p) = self.box_path(b, ls, ps, None); (a, Ev::Path(p)) }) }
        if c == b.wrap { return full.then(|| (xs[b.n], Ev::Het(self.box_path(b, ls, ps, Some(e)).1))) }
        if ci(c).kind != CK::Quot || !ci(c).eta || xs.len() < 6 { return None }
        if ci(s).kind != CK::Ind || !ci(s).eta { return None }
        if crate::level::item_mask(self.l.item).0 == name {
        if crate::table::on() { if let Some(ev) = self.or_none(20_000_000, |tr| tr.by_instance(t, s)) { return Some(ev) } }
        if e != w && self.cx.head_const(w).is_some_and(|c| ci(c).op != Op::None) && self.wide(w) { self.at_variables(e, w) } else { Ev::Refl }
        if env().twin.is_empty() { return e }
        if env().twin.is_empty() { return false }
        if env().twin.is_empty() { return None }
        if ev != Ev::Refl {
        if ev != Ev::Refl { let mut ys = vec![To::Follow; xs.len()]; ys[mi] = To::By(w, ev); return self.along(f, f, Ev::Refl, xs, &ys) }
        if ev == Ev::Refl { return (self.cx.mk(Proj(s, i, y)), ev) }
        if ev == Ev::Refl { return None }
        if ev == Ev::Refl { return term }
        if k.kind == CK::Law { return Some(self.law_step(e, h)) }
        if laws.is_empty() { return None }
        if let Const(k, ls) = self.cx.n(e) { return match env().twinned.get(&k) { Some(&o) if ci(k).kind == CK::Def => self.cx.mk(Const(o, ls)), _ => e } }
        if let Ev::Het(_) = ev {
        if let Some(&(ev, tr)) = self.l.paths.eq.get(&(t, s)) { self.cx.push(tr); return ev }
        if let Some(&(w, ev, t)) = self.l.paths.whnf.get(&(e, self.l.paths.full)) { self.cx.push(t); return (w, ev) }
        if let Some(&i) = self.l.paths.dims.get(&base) { return i }
        if let Some(&r) = memo.get(&e) { return r }
        if let Some(&r) = self.l.paths.untwin.get(&e) { return r }
        if let Some((k, ls, qs)) = other {
        if let Some((p, _)) = law.major {
        if let Some((t, k)) = crate::clauses::fold_at(self, e) {
        if let Some(b) = self.cx.head_const(h).and_then(boxed) { return self.box_step(e, h, b) }
        if let Some(ev) = self.or_none(50_000_000, |tr| tr.by_twins(t, s, &mut numbers)) { return ev }
        if let Some(ev) = self.through(t, s) { return ev }
        if let Some(k) = numbers.and_then(|k| self.cx.bearable(k)) {
        if let Some(n) = self.softly(|c| c.nat_val(a)) { return (self.cx.nat(n), Ev::Refl) }
        if let Some(r) = self.by_laws(p, from, to).and_then(|r| self.by_enc2("via", EL, to, EL, from, &[term, r])) { return r }
        if let Some(r) = self.idle_cast(e, h) { return Some(r) }
        if let Some(r) = self.oracle(|c| c.nat_op(e, k.op)) {
        if let Some(t) = tr.cx.bearable(t) { tr.cx.push(t); return term }
        if let Some(u) = self.softly(|c| c.delta(e, h, k)) { return Some((u, Ev::Refl)) }
        if names.is_empty() { return None }
        if native(k.op) && b.1 == Ev::Refl { return Some(self.clause(e, h, k, &xs)) }
        if ns.is_empty() { return Ev::Refl }
        if o != h && (xs.len() != 2 || self.oracle(|c| c.nat_op(e, k.op)).is_none()) {
        if other.as_ref().is_some_and(|o| o.0.ty == b.ty && self.cx.quiet(|c| c.in_mode(0, |c| ps.iter().zip(&o.2).all(|(&p, &q)| c.deq(p, q))))) { return self.major_step(h, &xs, b.n, b.n, 0) }
        if own { self.cx.k.limit = mine }
        if plain(&self.cx, t) && plain(&self.cx, s) { return None }
        if rest.is_empty() {
        if self.bears(t, d) { a } else { self.lean_cast(a, d) }
        if self.cx.hard_kinds(k) != 1 << Hard::BigNat as u8 { return None }
        if self.cx.hard_kinds(t) & 1 == 0 || !self.earlier(thm) || self.site(e, "idle").is_none() { return None }
        if self.cx.is_ctor_app(e) { return None }
        if self.cx.is_ctor_app(e) { return Some(e) }
        if self.cx.is_hard(k) || !self.easy(x, s) { return None }
        if self.cx.level(d) <= mo.base { return a }
        if self.cx.level(e) <= mo.base { return (e, e, Ev::Refl) }
        if self.cx.level(e) <= mo.base { return e }
        if self.cx.loose(b) == 0 && self.cx.loose(b2) == 0 {
        if self.is_hard(t) { return false }
        if self.is_proof(a) { return a }
        if self.l.paths.depth > 5000 { fail!("paths", "deep: {} ≟ {}", self.cx.show(t, 4), self.cx.show(s, 4)) }
        if self.long(&[r]) || [t0, a, t1, b].iter().all(|&x| self.has_val(x)) {
        if shape(self, t) { return (a, t) }
        if shape(self, w) { return (a, w) }
        if still && ev == Ev::Refl { return a }
        if sure { self.oracle(|c| c.eq_args(t, s)) } else { self.oracle(|c| c.bounded(20_000, |c| c.eq_args(t, s))) == Some(true) }
        if t == 0 || !self.l.dec.on || !self.l.dec.rw.local || !self.l.paths.theorem || self.l.paths.opened >= 12 || self.open.is_none() { return None }
        if t == s { return Ev::Refl }
        if t == s { return Ev::Refl }
        if t == t0 || self.cx.bounded(3000, |c| c.in_mode(SOFT, |c| c.deq(t, t0))) == Some(true) { let (a, b, p) = self.plain_line(mo, e, t0); return (a, b, Ev::Path(p)) }
        if u == t { return None }
        if xs.is_empty() { return (g, ev) }
        if xs.len() != 2 { fail!("hard-proof", "the body of {}", self.cx.show(h, 1)) }
        if xs.len() < b.n + (c != b.ty) as usize { return None }
        if xs.len() < ps.len() { return None }
        if y == f { return p }
        laws.reverse();
        let &thm = BY.get(&c).filter(|_| self.l.dec.on)?;
        let ((_, u, x), (l, h)) = (self.point(e), self.points(a));
        let ((f, xs), (g, ys)) = (self.cx.spine(from), self.cx.spine(to));
        let ((f, xs), (g, ys)) = (self.cx.spine(t), self.cx.spine(s));
        let ((l, r), h, path) = (self.cx.sides(thm, ys), self.cx.call(show(thm), &[], ys), self.sh(crate::sig::Shape::Path));
        let ((u, sig), t) = (self.use_sig(b.ty, ls), self.cx.const_type(b.ty, ls));
        let (_, b, ev) = self.finish(&mo, e);
        let (a, b) = (if native(k.op) { (xs[0], Ev::Refl) } else { self.whnf_ev(xs[0]) }, self.whnf_ev(xs[1]));
        let (a, b) = (self.cx.infer(t), self.cx.infer(s));
        let (a, b) = (self.cx.konst(c, &[]), self.cx.konst(twin, &[]));
        let (a, b) = (self.val(from), self.val(to));
        let (a, b, ev) = self.finish(&mo, e);
        let (a, b, t1) = (self.end(mo, e, false), self.end(mo, e, true), self.end(mo, t, true));
        let (a, b, v) = (self.end(mo, e, false), self.end(mo, e, true), self.val(e));
        let (a, x) = (self.eta_fields(e)?, self.val(e));
        let (b, ev) = self.along(f, g, ev, &xs, &ys);
        let (b, ls, ps) = self.box_of(x)?;
        let (base, mut ns, mut seen) = (self.cx.above(&[t, s]), vec![], Map::default());
        let (Const(_, us), xs) = (self.cx.n(f), self.cx.spine(e).1) else { return None };
        let (Const(c, ls), xs) = (self.cx.n(h), self.cx.spine(e).1) else { unreachable!() };
        let (d, ev) = (self.cx.mk(Pi(x, sv)), self.eq(f, g));
        let (d, ty, l) = (self.cx.infer(a), self.cx.infer(t), self.cx.above(&[t, s]));
        let (d0, d1, l) = self.plain_line(mo, d, s);
        let (ev, q) = (self.trans(t0, p, t, ev, s), self.sym(q, s0, s));
        let (ev, to) = (self.eq(f, g), ys[k..].iter().map(|&y| To::At(y)).collect::<Vec<To>>());
        let (f, g) = (self.cx.bind(Lam, &xs, u), self.cx.bind(Lam, &xs, v));
        let (f, g) = (self.cx.remk(p, Lam(a, b)), self.cx.remk(q, Lam(a2, b2)));
        let (f, g) = (self.val(t), self.val(s));
        let (f, mut xs) = self.cx.spine(t);
        let (f, ps) = self.cx.spine(self.cx.spine(t).1[1]);
        let (f, rest) = (self.cx.apps(h, &xs[..=b.n]), &xs[b.n + 1..]);
        let (f, x) = (self.cx.bind(Lam, &[y], u), self.cx.subst(u, &[y], &[b]));
        let (f, xs) = self.cx.spine(t);
        let (g, ys) = self.cx.spine(y);
        let (h, path) = (self.cx.mk(Const(name, ls)), self.sh(crate::sig::Shape::Path));
        let (h, xs) = self.cx.spine(e);
        let (h, xs) = self.cx.spine(e);
        let (h, xs) = self.cx.spine(x);
        let (intro, fs) = (self.cx.konst(rec.rules[0].ctor, &ls[1..]), self.cx.spine(t).1);
        let (iota, eta) = (crate::ind::made(self, t, "iota", true, &l).unwrap(), crate::ind::made(self, t, "eta", true, "").unwrap());
        let (iv, mut r) = (self.l.o.var(i), body);
        let (l, _, ev) = self.law_path(eta, &[e]);
        let (l, a) = self.text_args(r);
        let (l, mut v) = self.text_args(r);
        let (l, r, k) = self.law_path(law.thm, &ys);
        let (Lam(a, b), Lam(a2, b2)) = (self.cx.n(t), self.cx.n(s)) else { unreachable!() };
        let (lemma, ys): (_, Vec<A>) = (self.lemma(h, part), ys.into_iter().map(|y| self.val(y)).collect());
        let (lits, xs): (Vec<E>, Vec<E>) = ns.into_iter().unzip();
        let (ls, v, l) = (self.cx.ls(ls), self.cx.value(h).0, self.cx.above(&xs));
        let (m, aux) = (self.cx.mark(), self.l.aux.len());
        let (m, depth, mode, limit) = (self.cx.mark(), self.l.paths.depth, self.cx.k.mode, self.cx.k.limit);
        let (m, eta) = (self.l.o.lam(v, m), self.l.o.app(eta, e));
        let (m, h) = (self.mk(Lam(su, m)), self.call("Eq.refl", &[u1], &[su, t]));
        let (m, v, e, x) = (self.ty(m), self.v(y, false), self.val(w), self.val(u));
        let (mi, first) = (rec.major(), rec.params + rec.motives + rec.minors);
        let (mine, rest): (Vec<E>, Vec<E>) = self.cx.needs(t).unfold.into_iter().partition(|&e| here(self.cx.head_const(e).unwrap()));
        let (motive, fa) = (self.cx.bind(Lam, &[q], p), self.cx.beta(xs[3], &[a]));
        let (mut a, mut r) = (self.val(e), vec![]);
        let (mut cheap, mut patient) = (true, true);
        let (mut cur, mut acc) = (e, Ev::Refl);
        let (mut cur, mut ev, mut xs) = (e, Ev::Refl, self.cx.spine(e).1);
        let (mut f, mut g, mut xs, mut ys) = (t, s, vec![], vec![]);
        let (mut p, mut w) = (self.trans(f, p, x, ev, w), w);
        let (mut t, mut n) = (self.cx.const_type(thm, own), 0);
        let (mut t, mut n) = (self.type_whnf(e), 0);
        let (mut todo, mut n) = (ps.to_vec(), 0);
        let (mut todo, mut seen) = (es.to_vec(), Set::default());
        let (mut todo, mut seen, mut laws, mut bound) = (vec![path], Set::default(), vec![], Set::default());
        let (name, t0, s0, n0) = (crate::level::show_item(self.l.item), std::time::Instant::now(), self.cx.k.steps, self.l.o.nodes.len());
        let (of, [Some(x), Some(y)]) = (match types { [Some(_), Some(_)] => (false, types), _ => (true, [self.box_of(t), self.box_of(s)]) }) else { self.cx.drop_to(m); return None };
        let (p, q) = (self.box_path(x.0, x.1, &x.2, of.then_some(t)).1, self.box_path(y.0, y.1, &y.2, of.then_some(s)).1);
        let (p, q) = (self.to_operation(t0, t), self.to_operation(s0, s));
        let (p, q, u, v) = if of { (Ev::Het(p), Ev::Het(q), u, v) } else { (Ev::Path(p), Ev::Path(q), a, b) };
        let (part, ys) = match self.softly(|c| c.nat_shape(xs[1])) {
        let (Pi(a, b), Pi(a2, b2)) = (self.cx.n(p), self.cx.n(q)) else { fail!("paths", "no function: {} and {}", self.cx.show(p, 3), self.cx.show(q, 3)) };
        let (proof, path) = (self.cx.call(show(thm), &levels, &ys), self.sh(crate::sig::Shape::Path));
        let (ps, full) = (&xs[..b.n], self.l.paths.full);
        let (q, a) = (self.cx.local(l, quot, DATA), self.cx.local(l, xs[0], DATA));
        let (r, a, t) = (self.cx.apps(f, &xs[..6]), xs[4], xs[5]);
        let (r, fs) = (self.cx.apps(f, &xs[..=mi]), self.cx.spine(w).1);
        let (r, m, rest) = (self.cx.apps(f, &xs[..=mi]), xs[first - 1], &xs[mi + 1..]);
        let (r, u, t) = (self.cx.apps(h, &ys), self.cx.beta(v, &ys), self.cx.beta(xs[2], &[q]));
        let (sides, head) = (self.cx.spine(p).1, self.cx.apps(h, &xs[..ps.len()]));
        let (t, s, ev) = self.walk_on(t0, s0);
        let (t, ty) = (self.type_whnf(w), self.cx.infer(r));
        let (t, u) = (self.cx.infer(xs[mi]), self.cx.infer(w));
        let (tb, v) = (self.cx.infer(bx), self.v(x, false));
        let (u, ev) = (self.cx.sort_of(a), self.eq(a, a2));
        let (u, ev2) = self.along(f, f, Ev::Refl, &[x], &[To::By(y, ev2)]);
        let (u, k) = self.follow(l, r, k, &xs[law.args..]);
        let (u, v) = (go(&mut self.cx, t, base, &mut ns, &mut seen), go(&mut self.cx, s, base, &mut ns, &mut seen));
        let (u, v) = (self.box_call(x.0.unwrap, x.1, &x.2, t), self.box_call(y.0.unwrap, y.1, &y.2, s));
        let (u, v) = (self.cx.infer(x), self.cx.infer(y));
        let (u1, su) = (self.lsucc(u), self.mk(Sort(u)));
        let (us, given) = (self.cx.ls(us), self.cx.ls(ls));
        let (v0, v1) = (self.mk(Var(0)), self.mk(Var(1)));
        let (w, ev) = match self.eta_step(w) { Some((a, p)) => (a, self.trans(xs[mi], ev, w, p, a)), None => (w, ev) };
        let (w, ev) = self.whnf_ev(a);
        let (w, ev) = self.whnf_ev(xs[b.n]);
        let (w, ev) = self.whnf_ev(xs[mi]);
        let (w, ev) = self.whnf_ev(xs[mi]);
        let (x, f) = (xs[b.n], self.cx.apps(h, &xs[..=b.n]));
        let (x, y) = (self.cx.twin_term(t, k), self.cx.twin_term(s, k));
        let (xs, ys): (Vec<E>, Vec<E>) = mo.mv.iter().map(|m| (m.x, if to { m.to } else { m.from })).unzip();
        let (y, ev2) = self.nat_ev(x);
        let (z, ev) = self.along(f, g, ev, rest, &to);
        let [a, b] = [&x, &y].map(|z| { let f = self.cx.mk(Const(z.0.ty, z.1)); let w = self.cx.apps(f, &z.2); self.cx.quiet(|k| k.unfold(w, f)) });
        let [a, b] = [(t, x), (s, y)].map(|(t, x)| if self.cx.twin_image(t, x) { t } else { self.untwinned(x) });
        let [mine, rest] = [mine, rest].map(|v| v.into_iter().fold(0, |r, e| { let k = self.cx.unfold_trace(e); self.cx.union(r, k) }));
        let [p, q] = [(t, a, x), (s, b, y)].map(|(t, a, x)| { let (p, q) = (self.at_variables(t, a), self.eq(a, x)); self.trans(t, p, a, q, x) });
        let [p, q] = [1, 3].map(|i| { let ev = self.eq(xs[i], ys[i]); let h = self.as_het(ev, xs[i], ys[i]); self.as_line(h) });
        let [p, r, u] = [p, r, u].map(|x| self.cx.subst(x, &[q], &xs[5..6]));
        let a = self.check(h, p, path);
        let a = self.cx.quiet(|k| k.unfold(w, f));
        let a = self.rep(a, memo);
        let all = &mut self.l.split.unfolds;
        let App(f, x) = self.cx.n(w) else { return (w, ev) };
        let b = boxed(c).filter(|b| b.unwrap == c && xs.len() > b.n && self.l.paths.full && !self.canonical(y))?;
        let b = self.cx.app(e, v);
        let body = self.l.o.tuple(&[u, x]);
        let both = self.cx.app(a, b);
        let bx = self.cx.inst(b, &[x]);
        let by = self.cx.inst(b, &[y]);
        let c = find(TWINNED_INSTANCE)?;
        let c = self.cx.mk(Const(ind.ctors[0], ls));
        let Const(_, ls) = self.cx.n(f) else { unreachable!() };
        let Const(_, ls) = self.cx.n(self.cx.head(r)) else { unreachable!() };
        let Const(c, _) = self.cx.n(h) else { return false };
        let Const(c, ls) = self.cx.n(f) else { return None };
        let Const(c, ls) = self.cx.n(f) else { unreachable!() };
        let Const(c, ls) = self.cx.n(h) else { return None };
        let Const(c, ls) = self.cx.n(h) else { return None };
        let Const(c, ls) = self.cx.n(h) else { return None };
        let Const(k, ls) = self.cx.n(c) else { unreachable!() };
        let Const(s, ls) = self.cx.n(f) else { return None };
        let cx = self.cx.inst(b2, &[x]);
        let d = if let Ev::Het(_) = ev { let q = self.type_whnf(g); self.moving_pi(mo, p, q) } else { p };
        let e = self.call("Eq", &[u1], &[su, t, v0]);
        let e = self.cx.mk(Proj(s, i, z));
        let e = self.moving_args(&mut mo, h, xs, ys);
        let eta = *env().views.get(&mk).filter(|_| self.cx.head_const(e) != Some(mk))?;
        let ev = Ev::Path(self.check(proof, p, path));
        let ev = Ev::Path(self.l.o.apps(iota, &[e, m, eta, x]));
        let ev = Ev::Path(self.l.o.call(&lemma, &l, &v));
        let ev = if (0..rec.indices).all(|i| self.cx.bears(xs[first + i], goal[i])) { plain(self, r) } else {
        let ev = if self.imaged(t, s) { self.parallel(t, s) } else if self.imaged(s, t) { let ev = self.eq(s, t); self.sym(ev, s, t) }
        let ev = match (self.cx.n(f), self.cx.n(g)) { (Const(c, _), Const(d, _)) if c == d => Ev::Refl, _ => self.eq(f, g) };
        let ev = self.eq(a, a2);
        let ev = self.eq(bx, cx);
        let ev = self.twin_path(a, b);
        let ev = |e: &Ev| match *e { Ev::Refl => true, Ev::Path(a) | Ev::Het(a) => keep(a) };
        let f = crate::ind::made(self, w, "eta", true, "")?;
        let f = self.cx.mk(Const(b.ty, ls));
        let from = self.cx.apps(f, xs);
        let full = boxes() && { self.cx.defeq(t0, s0); let k = self.cx.take(m); let (a, b) = (self.cx.infer(t0), self.cx.infer(s0)); self.cx.unboxes(k) || { self.cx.defeq(a, b); let k = self.cx.take(m); self.cx.unboxes(k) } };
        let g = self.cx.apps(g, &ys[..k]);
        let g = self.cx.apps(intro, &[xs[0], xs[1], a]);
        let g = self.cx.infer(g);
        let g = self.global(&u, if of.is_some() { "point" } else { "path" });
        let g = self.telescope(g, t, &sig, &sig.coded_takes, ps, true).0;
        let goal: Vec<E> = xs[..rec.params].iter().rev().take(rec.indices).rev().copied().collect();
        let h = if ev == Ev::Refl { g } else { self.moving_fun(&mut mo, f, g, ev).0 };
        let h = if self.cx.head(t) == intro { fs[3] } else {
        let h = self.check(a, d0, EL);
        let h = self.check(h, p, EL);
        let h = self.cx.call("Eq.refl", &[u], &[xs[0], xs[1]]);
        let here = |c: Name| sealed(c) && (env().heads.contains(&c) || env().casts.contains(&c) || env().former(decl(c).ty) == Some(true));
        let i = self.dim(mo.base);
        let i = self.dim(self.l.o.depth(p) / 2 + 1);
        let i = self.l.o.new_var("i", base * 2);
        let items = self.items_of(mine);
        let k = self.cx.take(m);
        let k = self.cx.take(m);
        let k = self.local(t)?;
        let k = self.site(both, "step")?;
        let k = ys.len().checked_sub(rest.len())?;
        let Kind::Ind(ind) = &decl(s).kind else { unreachable!() };
        let l = format!("{}, {}", self.alev(a), self.alev(tb));
        let l = self.alev(ty);
        let l = self.alev(xs[0]);
        let l = self.dim_line(mo, &[e], v);
        let last = self.l.paths.opens.map(|_| { let x = self.l.o.global("refl", ""); self.l.o.mk(AN::Unfold(INT, x)) });
        let law = env().laws[&self.cx.head_const(h).unwrap()];
        let lemma = self.lemma(f, "iota");
        let lemma = self.lemma(f, "K");
        let level = |c: &Cx, u: Name| us.iter().zip(&given).find_map(|(&a, &b)| match (c.ln(a), c.ln(b)) { (LN::Param(p), _) if p == u => Some(b), (LN::Succ(a), LN::Succ(b)) if c.ln(a) == LN::Param(u) => Some(b), _ => None });
        let levels: Vec<L> = decl(thm).levels.iter().map(|&u| level(&self.cx, u)).collect::<Option<_>>()?;
        let ls = self.cx.ls(ls);
        let m = self.cx.beta(xs[rec.params], &[y]);
        let m = self.cx.mark();
        let m = self.cx.mark();
        let m = self.cx.mark();
        let m = self.cx.mark();
        let m = self.cx.mark();
        let m = self.cx.mark();
        let m = self.cx.mark();
        let m = self.cx.mark();
        let m = self.cx.mark();
        let m = self.mark();
        let m = self.mark();
        let m = self.mark();
        let m = self.mark();
        let m = self.mk(Lam(e, v1));
        let m = self.val(xs[2]);
        let mark = self.cx.mark();
        let mi = rec.major();
        let mine = self.cx.k.steps + steps;
        let mk = self.cx.bind(Lam, &[a], mk);
        let mk = self.cx.call("Eq.refl", &ls[1..], &[ta, fa]);
        let mk = self.cx.head_const(other)?;
        let mut all = vec![f, g];
        let mut d = self.type_whnf(x);
        let mut mo = self.motion(&[x, y]);
        let mut mo = self.motion(&all);
        let mut names = crate::pretty::short_line(&self.line(&items));
        let mut numbers = None;
        let mut out = None;
        let mut t = self.cx.infer(f);
        let mut text = include_str!("../base/REPAIR.txt").to_string();
        let mut xs: Vec<A> = self.l.split.unfolds[k as usize].clone().iter().map(|n| self.l.o.global(n, "")).collect();
        let mut ys = vec![To::Follow; xs.len()];
        let mut ys = xs[..law.args].to_vec();
        let n = self.cx.n(e).map(|x, _| self.untwinned(x));
        let n = self.cx.nat(n);
        let n = self.softly(|c| c.nat_val(u)).unwrap();
        let n = tr.cx.needs(t);
        let name = env().twin[&k].1;
        let o = self.untwinned(h);
        let other = if still && ev != Ev::Refl { self.box_of(w) } else { None };
        let own = limit == 0 || mine < limit;
        let own = self.cx.generic(thm);
        let p = Ev::Het(self.box_path(b, ls, ps, Some(x)).1);
        let p = Ev::Path(self.l.o.app(f, x));
        let p = self.as_path(ev, from, to);
        let p = self.cx.call("Eq", &ls[1..], &[t, r, u]);
        let p = self.cx.infer(h);
        let p = self.cx.infer(h);
        let p = self.cx.infer(proof);
        let p = self.l.o.call(&lemma, "", &ys);
        let p = self.sym(p, x, f);
        let p = self.type_whnf(f);
        let path = if self.long(&[l]) { let xs = [self.val(d0), self.val(d1), l, h]; self.l.o.call("El-over", "", &xs) } else { let l = self.bare_line(l); self.l.o.call("L-over", "", &[l, h]) };
        let path = if still { self.has_type(a, d); self.as_path(ev, a, b) } else {
        let path = self.sh(crate::sig::Shape::Path);
        let Pi(d, _) = self.cx.n(t) else { fail!("paths", "η: {}", self.cx.show(t, 3)) };
        let Pi(p, _) = self.cx.n(g) else { unreachable!() };
        let plain = |c: &Cx, e: E| { let (f, xs) = c.spine(e); matches!(c.n(f), Nat(_)) || c.head_const(f).is_some_and(|k| ci(k).op != Op::None) && xs.len() == 2 && xs.iter().all(|&x| matches!(c.n(x), Nat(_))) };
        let plain = |tr: &mut Tr, r: E| {
        let proof = self.cx.call("Quot.ind", &ls[..1], &[xs[0], xs[1], motive, mk, xs[5]]);
        let q = self.sym(q, s, v);
        let q = self.sym(q, s, y);
        let quot = self.cx.call("Quot", &ls[..1], &xs[..2]);
        let r = attempt(|| f(self));
        let r = f(self);
        let r = f(self);
        let r = match self.n(e) {
        let r = self.cx.app(y, v0);
        let r = self.cx.remk(e, n);
        let r = self.dim_line(mo, &[e, t], body);
        let r = self.in_mode(0, |c| { let r = c.rep(e, &mut Map::default()); match ty { Some(d) => c.fit(r, d), None => r } });
        let r = self.oracle(|c| c.nat_rule(e, h, k.op)).unwrap();
        let r = self.tactic("simp", &laws, last, false);
        let rest = if self.l.dec.on && !self.l.sites.frozen && !self.int_on_line() { self.cx.without_int(t) } else { None };
        let rhs = self.cx.import(rec.rules[0].rhs, &decl(c).levels, &ls);
        let s = self.cx.mk(Sort(z));
        let same = soft(self, a, b) && (!of || { let (u, v) = (self.softly(|c| c.whnf(u)), self.softly(|c| c.whnf(v))); !(self.cx.head_const(u) == Some(x.0.unwrap) && self.cx.head_const(v) == Some(y.0.unwrap)) && soft(self, u, v) });
        let soft = |tr: &mut Tr, a: E, b: E| tr.cx.bounded(100_000, |c| c.in_mode(SOFT, |c| c.deq(a, b))) == Some(true);
        let Some(t) = (if self.is_hard(t) { self.bearable(t) } else { Some(t) }) else { return false };
        let Some(w) = self.oracle(|x| {
        let Some(x) = of else { return (a, g) };
        let still = self.cx.level(d) <= mo.base;
        let still = self.layers(w) >= self.layers(xs[b.n]);
        let su = self.cx.mk(Sort(u));
        let sv = self.cx.mk(Sort(v));
        let t = if self.l.paths.opens.take() == Some(true) { rest.unwrap() } else { t };
        let t = self.cx.infer(e);
        let t = self.cx.infer(xs[3]);
        let t = self.cx.squash(m);
        let t = self.cx.take(m);
        let t = self.cx.take(m);
        let t = self.infer(a);
        let t = self.infer(a);
        let t = self.infer(a);
        let t = self.take(m);
        let t = self.take(m);
        let t = self.type_whnf(e);
        let t = self.type_whnf(e);
        let t = self.type_whnf(e);
        let t0 = self.end(mo, t, false);
        let ta = self.cx.infer(fa);
        let tag = self.first_tag(a);
        let text = format!("cunfold {} in $:", vec!["$g"; xs.len()].join(" "));
        let tr = self.cx.squash(m);
        let twin = env().twin.get(&c)?.0;
        let ty = self.type_whnf(t);
        let types = [t, s].map(|e| { let w = self.softly(|c| c.whnf(e)); let (f, xs) = self.cx.spine(w); match self.cx.n(f) { Const(c, ls) => boxed(c).filter(|b| b.ty == c && b.n == xs.len()).map(|b| (b, ls, xs)), _ => None } });
        let u = go(&mut self.cx, t, a, y, &mut Map::default());
        let u = self.cx.beta(rhs, &[xs[0], xs[1], xs[2], xs[3], a, h]);
        let u = self.cx.beta(xs[mi - 1], &fs[rec.params..]);
        let u = self.cx.ls(ls)[1];
        let u = self.path_ty(t, a, b);
        let u = self.sort_of(t);
        let u = self.use_sig(c, ls).0;
        let v = self.cx.mk(Var(0));
        let v = self.cx.sort_of(by);
        let v0 = self.cx.mk(Var(0));
        let w = loop {
        let w = self.cx.apps(f, ps);
        let w = self.in_mode(SOFT, |c| c.whnf(t));
        let w = self.rep(w, memo);
        let w = self.type_whnf(e);
        let w = self.whnf(t);
        let want = self.cx.beta(xs[2], &[xs[1], h]);
        let was = std::mem::replace(&mut self.l.paths.full, full);
        let was = std::mem::replace(&mut tr.l.paths.full, true);
        let x = self.cx.local(mo.base + 1 + mo.mv.len() as u32, d, DATA);
        let x = self.cx.local(mo.base + 1 + mo.mv.len() as u32, d, proof_tag(EL));
        let x = self.fresh(t, a, tag, &[t, s]);
        let x = self.l.o.app(p, x);
        let x = self.l.o.var(i);
        let x = self.moving(mo, su, a, a2, ev);
        let x = self.val(x);
        let xs = self.cx.spine(e).1;
        let xs = self.cx.spine(r).1;
        let y = self.cx.local(l, d, DATA);
        let y = self.cx.local(mo.base, a, 0);
        let y = self.fresh(t, t, DATA, xs);
        let y = self.moving(mo, d, f, g, ev);
        let ys = [&xs[..5], &[q]].concat();
        let ys: Vec<E> = (0..n).map(|i| ps.iter().position(|&p| self.cx.n(p) == Var(n - 1 - i)).and_then(|k| xs.get(k).copied())).collect::<Option<_>>()?;
        let ys: Vec<To> = ys.iter().map(|&y| To::At(y)).collect();
        let z = self.cx.lzero();
        let z = self.moving(&mut mo, d, x, y, ev);
        loop {
        loop {
        loop {
        match (p, q) {
        match (self.cx.n(t), self.cx.n(s)) {
        match attempt(|| self.check(e, p, s)) {
        match base::row(u.item, part) { Some(r) => r.antt.clone(), None => fail!("hard-proof", "no {part} lemma for {}", show(c)) }
        match ev {
        match ev {
        match ev {
        match ev {
        match r {
        match self.cx.n(e) {
        match self.cx.n(h) {
        match self.cx.n(self.cx.head(w)) { Proj(..) => true, Const(d, _) => ci(d).kind == CK::Rec, _ => false }
        match self.l.o.n(p) { AN::App(_, l) | AN::Ann(_, l) if matches!(self.l.o.n(l), AN::Lam(v, _) if self.l.paths.dims.values().any(|&i| i == v)) => l, _ => self.as_line(p) }
        match self.local(t) { Some(k) => (self.unfold_in(k, a), self.cx.take(m)), None => (a, t) }
        memo.insert(e, r);
        mo.mv.push(Move { x, from: a, to: b, path });
        mo.mv.push(Move { x, from: a, to: b, path });
        n
        names.retain(|n| crate::dec::has_slot(n));
        out
        r
        r
        r
        r
        r
        seen.clear();
        self.call("Eq.rec", &[u, u1], &[su, t, m, a, d, h])
        self.cx.check_against(u, ty);
        self.cx.in_mode(0, |c| c.deq(t, s));
        self.cx.in_mode(0, |c| c.whnf(e));
        self.cx.k.limit = limit;
        self.cx.push(rest);
        self.cx.push(t);
        self.cx.remk(p, Pi(x, r))
        self.cx.remk(t, Lam(d, b))
        self.cx.subst(e, &xs, &ys)
        self.cx.tick();
        self.deeper(e, e);
        self.deeper(t, s);
        self.drop_to(m);
        self.drop_to(m);
        self.eq.retain(|_, x| ev(&x.0)); self.whnf.retain(|_, x| ev(&x.1));
        self.expose(a, t, |c, t| matches!(c.n(t), Sort(_)), memo).0
        self.follow(r, u, ev, &xs[6..])
        self.follow(r, u, ev, &xs[mi + 1..])
        self.has_type(a, t); self.has_type(b, t);
        self.has_type(a, t0); self.has_type(b, t1);
        self.has_type(x, w);
        self.l.o.call("El-cast", "", &[a, b, p, term])
        self.l.o.lam(i, r)
        self.l.o.lam(i, x)
        self.l.o.raw(&text, &xs)
        self.l.o.vars[i as usize].ty = self.l.o.global("𝕀", "");
        self.l.paths.depth += 1;
        self.l.paths.depth -= 1;
        self.l.paths.depth -= 1;
        self.l.paths.dims.insert(base, i);
        self.l.paths.eq.insert((t, s), (ev, tr));
        self.l.paths.full = was;
        self.l.paths.laws.insert(a);
        self.l.paths.laws.insert(p);
        self.l.paths.opened += 1;
        self.l.paths.opens = last.map(|_| true);
        self.l.paths.opens = rest.map(|_| false);
        self.l.paths.theorem = true;
        self.l.paths.untwin.insert(e, r);
        self.l.paths.whnf.insert((e, self.l.paths.full), (w, acc, t));
        self.must(t, want, "type");
        self.one_type(a, from);
        self.one_type(b, s);
        self.one_type(r, u);
        self.one_type(r, u);
        self.one_type(t, a); self.one_type(s, b);
        self.one_type(t0, t); self.one_type(s0, s);
        self.one_type(z, y);
        self.or_none(200_000, |tr| {
        self.or_none(300_000, |tr| {
        self.oracle(|c| c.delta(e, h, k))?;
        self.push(t);
        self.push(t);
        self.trans(t0, ev, s, q, s0)
        self.walk(t, s)
        Some((a, self.sym(p, a, e)))
        Some((l, self.sym(ev, l, e)))
        Some((self.box_call(b.unwrap, ls, &ps, x), Ev::Het(self.box_path(b, ls, &ps, Some(x)).1)))
        Some(all.iter().position(|u| *u == names).unwrap_or_else(|| { all.push(names); all.len() - 1 }) as u32)
        Some(ev)
        Some(self.along(f, f, Ev::Refl, &[a], &[To::By(b, ev)]).1)
        Some(self.along(f, f, Ev::Refl, xs, &ys))
        Some(self.along(h, h, Ev::Refl, &xs, &[To::By(a.0, a.1), To::By(b.0, b.1)]))
        Some(self.cx.apps(c, &xs))
        Some(self.follow(f, w, p, &xs[b.n + 1..]))
        Some(self.follow(r, m, ev, rest))
        Some(self.follow(r, u, ev, &xs[6..]))
        Some(self.l.o.call("L-heq", &l, &[p, q, term]))
        Some(self.mark(k, r))
        Some(self.trans(t, p, u, q, s))
        Some(self.trans(t, p, x, q, s))
        Some(self.unfold_in(k, h))
        static BY: std::sync::LazyLock<Map<Name, Name>> = std::sync::LazyLock::new(|| {
        static LOG: std::sync::LazyLock<bool> = std::sync::LazyLock::new(|| logs("paths"));
        t != 0 && (self.wide(a) || self.wide(b)) && self.cx.needs(t).unfold.iter().any(|&c| self.cx.head_const(c).is_some_and(|c| env().twin.contains_key(&c)))
        text.lines().filter_map(find).collect()
        todo.extend(laws.iter().map(|l| l.0));
        tr.l.paths.full = was;
        true
        true
        v.insert(5, h);
        while let Pi(_, b) = self.cx.n(t) { t = b; n += 1 }
        while let Some(a) = todo.pop() { n += 1; if n > 1500 { return true } if a != NONE { self.l.o.parts(self.l.o.n(a), |x| todo.push(x)); } }
        while let Some(e) = todo.pop() {
        while let Some(x) = todo.pop() {
        while let Some(x) = todo.pop() {
        while self.cx.head_const(t).is_some_and(|c| boxed(c).is_some()) { let h = self.cx.head(t); t = self.cx.quiet(|k| { let u = k.unfold(t, h); k.in_mode(SOFT, |k| k.whnf(u)) }); n += 1 }
        x
        x
        xs.push(h);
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
        }
        }
        }
        }
        }
        }
        }
        }) else { return false };
        }).unwrap_or(Ev::Refl)
        });
        })?;
        };
        };
        };
        };
        };
        };
        };
    (ev != Ev::Refl).then(|| tr.carry(term, from, to, ev))
    (tr.carry(term, t, w, ev), w)
    // Conversion
    // Evidence
    // Hard steps
    // Lines
    /// A boxed type goes to the type of its field, and a cast to what it casts.
    /// A clause of Lean's for a native operation.
    /// A function that goes from f to g, and its type as a Π.
    /// A local of the type d that goes from a to b; a itself if nothing moves.
    /// A path as a function of the dimension.
    /// A step of whnf_core that is not soft, or that unfolds under a projection.
    /// A term of a structure as its constructor at its fields.
    /// a, as a term of the type d, which Lean finds equal to its own.
    /// a, with a type whose soft normal form has the shape, and that form.
    /// antt writes out the ends that it reads off a path, with nothing shared: a long path has them written.
    /// As by_twins, where t has an instance with a twin. The twin takes its place in types too, so t must be a term for any such instance.
    /// as the index of an Unfold. The rest is pushed. After a dozen such steps the names go on the line.
    /// check, and where data meet a hard step, check of the repaired term.
    /// Closed values that Lean finds equal by computing on large numbers: their twins are equal by soft steps.
    /// e as the constructor that makes other at its fields, by the law of η.
    /// e unfolds to w.
    /// e with Lean's casts put in, so that its data are typed by soft steps; against the type ty if given.
    /// Equal by soft steps and by operations that antt bears in unary: enough for the types of data.
    /// f xs goes to g ys.
    /// f, a term over the motion, at arguments that go from xs to ys.
    /// f, or None and no trace if it fails or takes more than so many steps.
    /// f, where what was traced since m is the need of a path. If simp stands for the path, ℤ opens for what it leaves.
    /// For terms of one type.
    /// From a ≍ b to a' ≍ b', by each side.
    /// From c to its twin.
    /// From the boxed type to the type of its field, or from x to its field.
    /// In a readable proof, a definition that casts goes by Mathlib's lemma on it where Lean takes K.
    /// In a readable proof, simp with the laws that the path from a to b goes along, if these name nothing that it binds.
    /// In a readable proof, where t has the type of morphisms, which stops the look-up of codes: the shut types, heads and casts of t,
    /// In a theorem's body.
    /// It has a numeral that is too large for antt to count down from.
    /// Lean finds the data t and s equal.
    /// level, val of the type, val
    /// Numbers are at hand: the ends are written, so that antt meets their own text.
    /// Quot.rec, a primitive of base, goes to Lean's body where it meets that body: the two agree at each Quot.mk.
    /// r is Eq.rec α a motive m b t, and is m.
    /// t and s are equal by soft steps. antt may compute an operation that it meets under an instance, so where they are equal
    /// t is s with each twin's original for it: a congruence at each node, and nothing is computed.
    /// The arguments of the text of a base constant's use.
    /// The boxed type that e has: its levels and parameters.
    /// The family λ x : X. B over the motion, for the Π-types p and q: the Π-type over moving locals.
    /// The line of e, whose type t does not move.
    /// The major of f xs goes to its normal form.
    /// The paths that are laws at their arguments.
    /// The proof h, for a place whose type is its own by the soft trace t.
    /// The rule of its recursor.
    /// The same, for a line of types or propositions, which serves once.
    /// The sides of a law at ys, and the path between them.
    /// The soft path t from a to b unfolds a definition that computes on ℕ, and a large numeral is at hand.
    /// The terms that t and s have become by soft steps, and why these are equal.
    /// The type of the points at the level of e's type, and its level.
    /// Two boxes over one type, or two terms with one field.
    /// What a checked proof still needs of these for its own data and lines.
    /// with x + 2 for each large numeral, the path is rfl there.
    /// x is the field of a term, at arguments perhaps, and y is stuck too: y is compared with that term.
    /// x lies in more boxes than y: the field of x.
    /// η for a structure whose twin has it as a path.
    /// λ i. body, under the moving locals that es name.
    fn acc_step(&mut self, f: E, c: Name, rec: &Rec, xs: &[E]) -> (E, Ev) {
    fn along(&mut self, f: E, g: E, ev: Ev, xs: &[E], ys: &[To]) -> (E, Ev) {
    fn args_eq(&mut self, t: E, s: E, sure: bool) -> bool {
    fn as_het(&mut self, ev: Ev, a: E, b: E) -> A {
    fn as_line(&mut self, p: A) -> A {
    fn as_path(&mut self, ev: Ev, a: E, b: E) -> A {
    fn at_variables(&mut self, t: E, s: E) -> Ev {
    fn bare_line(&mut self, p: A) -> A {
    fn box_call(&mut self, c: Name, ls: Ls, ps: &[E], x: E) -> E { let g = self.cx.mk(Const(c, ls)); let g = self.cx.apps(g, ps); self.cx.app(g, x) }
    fn box_of(&mut self, e: E) -> Option<(Boxed, Ls, Vec<E>)> {
    fn box_path(&mut self, b: Boxed, ls: Ls, ps: &[E], of: Option<E>) -> (E, A) {
    fn box_step(&mut self, e: E, h: E, b: Boxed) -> Option<(E, Ev)> {
    fn by_instance(&mut self, t: E, s: E) -> Option<Ev> {
    fn by_laws(&mut self, path: A, a: E, b: E) -> Option<A> {
    fn by_twins(&mut self, t: E, s: E, numbers: &mut Option<T>) -> Option<Ev> {
    fn canonical(&mut self, e: E) -> bool { matches!(self.cx.n(e), Lam(..) | Nat(_)) || self.cx.is_ctor_app(e) }
    fn carry(&mut self, term: A, from: E, to: E, ev: Ev) -> A {
    fn clause(&mut self, e: E, h: E, k: CI, xs: &[E]) -> (E, Ev) {
    fn closing(&mut self, m: usize, f: impl FnOnce(&mut Tr) -> A) -> A {
    fn congr(&mut self, t: E, s: E) -> Ev {
    fn deeper(&mut self, t: E, s: E) {
    fn delta_ev(&mut self, e: E, h: E, k: CI) -> Option<(E, Ev)> {
    fn dim(&mut self, base: u32) -> V {
    fn dim_line(&mut self, mo: &Motion, es: &[E], body: A) -> A {
    fn easy(&mut self, a: E, b: E) -> bool {
    fn easy(&mut self, a: E, b: E) -> bool { self.cx.easy(a, b) }
    fn end(&mut self, mo: &Motion, e: E, to: bool) -> E {
    fn eta_fields(&mut self, e: E) -> Option<E> {
    fn eta_soft(&mut self, e: E) -> E {
    fn eta_step(&mut self, e: E) -> Option<(E, Ev)> {
    fn expose(&mut self, a: E, t: E, shape: fn(&Cx, E) -> bool, memo: &mut Map<E, E>) -> (E, E) {
    fn finish(&mut self, mo: &Motion, e: E) -> (E, E, Ev) {
    fn fit(&mut self, a: E, d: E) -> E {
    fn follow(&mut self, f: E, g: E, ev: Ev, xs: &[E]) -> (E, Ev) { self.along(f, g, ev, xs, &vec![To::Follow; xs.len()]) }
    fn hard_eq(&mut self, t: E, s: E) -> Ev {
    fn has_type(&mut self, a: E, t: E) { let u = self.cx.infer(a); self.must(u, t, "type") }
    fn heq_move(&mut self, term: A, from: E, to: E) -> Option<A> {
    fn idle_cast(&mut self, e: E, h: E) -> Option<(E, Ev)> {
    fn imaged(&mut self, t: E, s: E) -> bool { let u = self.untwinned(s); u != s && (u == t || self.cx.twin_image(t, s)) }
    fn k_het(&mut self, r: E) -> Ev {
    fn k_step(&mut self, f: E, rec: &Rec, xs: &[E]) -> Option<(E, Ev)> {
    fn lam_congr(&mut self, t: E, s: E) -> Ev {
    fn law_path(&mut self, thm: Name, ys: &[E]) -> (E, E, Ev) {
    fn law_step(&mut self, e: E, h: E) -> (E, Ev) {
    fn layers(&mut self, e: E) -> u32 {
    fn lean_cast(&mut self, a: E, d: E) -> E { self.cx.lean_cast(a, d) }
    fn left(&mut self, t: E, (u, ev): (E, Ev), s: E) -> (E, E, Ev) { let r = self.eq(u, s); (t, s, self.trans(t, ev, u, r, s)) }
    fn lemma(&mut self, f: E, part: &str) -> String {
    fn local(&mut self, t: T) -> Option<u32> {
    fn long(&self, ps: &[A]) -> bool {
    fn made_step(&mut self, f: E, rec: &Rec, xs: &[E]) -> (E, Ev) {
    fn major_step(&mut self, f: E, xs: &[E], mi: usize, params: usize, indices: usize) -> Option<(E, Ev)> {
    fn motion(&mut self, es: &[E]) -> Motion { Motion { base: self.cx.above(es), mv: vec![] } }
    fn moving(&mut self, mo: &mut Motion, d: E, a: E, b: E, ev: Ev) -> E {
    fn moving_args(&mut self, mo: &mut Motion, mut f: E, xs: &[E], ys: &[To]) -> E {
    fn moving_fun(&mut self, mo: &mut Motion, f: E, g: E, ev: Ev) -> (E, E) {
    fn moving_pi(&mut self, mo: &mut Motion, p: E, q: E) -> E {
    fn moving_proof(&mut self, mo: &mut Motion, d: E, a: E, b: E) -> E {
    fn must(&mut self, a: E, b: E, why: &str) { if !self.cx.bears(a, b) { fail!("paths", "{why}: {} ≟ {}", self.cx.show(a, 4), self.cx.show(b, 4)) } }
    fn nat_ev(&mut self, a: E) -> (E, Ev) {
    fn numeric(&mut self, es: &[E]) -> bool { es.iter().any(|&e| self.wide(e) || self.untwinned(e) != e) }
    fn one_type(&mut self, a: E, b: E) { if a != b { let u = self.cx.infer(b); self.has_type(a, u) } }
    fn or_none(&mut self, steps: u64, f: impl FnOnce(&mut Tr) -> Option<Ev>) -> Option<Ev> {
    fn oracle<R>(&mut self, f: impl FnOnce(&mut Cx) -> R) -> R { let m = if boxes() && !self.l.paths.full { SHUT } else { 0 }; self.cx.quiet(|c| c.in_mode(m, f)) }
    fn parallel(&mut self, t: E, s: E) -> Ev {
    fn plain_line(&mut self, mo: &Motion, e: E, t: E) -> (E, E, A) {
    fn point(&mut self, e: E) -> (String, A, A) { let t = self.cx.infer(e); (self.alev(t), self.val(t), self.val(e)) }
    fn points(&mut self, e: E) -> (String, A) { let t = self.cx.infer(e); let (s, l) = (self.cx.infer(t), self.alev(t)); (self.alev(s), self.l.o.global("Point", &l)) }
    fn proj_line(&mut self, s: Name, i: u32, x: E, y: E, ev: Ev) -> (E, Ev) {
    fn proj_step(&mut self, e: E) -> Option<(E, Ev)> { if let Proj(..) = self.cx.n(self.cx.head(e)) { self.step(e, false) } else { None } }
    fn quot_body(&mut self, e: E, other: E) -> Option<(E, Ev)> {
    fn rep(&mut self, e: E, memo: &mut Map<E, E>) -> E {
    fn rep_type(&mut self, a: E, memo: &mut Map<E, E>) -> E {
    fn right(&mut self, t: E, (u, ev): (E, Ev), s: E) -> (E, E, Ev) { let r = self.eq(t, u); let ev = self.sym(ev, s, u); (t, s, self.trans(t, r, u, ev, s)) }
    fn softly<R>(&mut self, f: impl FnOnce(&mut Cx) -> R) -> R { self.cx.in_mode(SOFT, f) }
    fn stalls(&mut self, e: E, h: E, k: CI) -> bool {
    fn step(&mut self, e: E, cheap: bool) -> Option<(E, Ev)> {
    fn sym(&mut self, ev: Ev, a: E, b: E) -> Ev {
    fn text_args(&mut self, e: E) -> (String, Vec<A>) {
    fn through(&mut self, t: E, s: E) -> Option<Ev> {
    fn to_operation(&mut self, e: E, w: E) -> Ev {
    fn trans(&mut self, a: E, p: Ev, b: E, q: Ev, c: E) -> Ev {
    fn twin_path(&mut self, c: E, twin: E) -> Ev {
    fn type_whnf(&mut self, e: E) -> E { let t = self.cx.infer(e); self.softly(|c| c.whnf(t)) }
    fn unbox_step(&mut self, x: E, y: E) -> Option<(E, Ev)> {
    fn unfield(&mut self, x: E, y: E) -> Option<Ev> {
    fn unfold_in(&mut self, k: u32, h: A) -> A {
    fn untwinned(&mut self, e: E) -> E {
    fn view_step(&mut self, e: E, other: E) -> Option<(E, Ev)> {
    fn walk(&mut self, t0: E, s0: E) -> Ev {
    fn walk_on(&mut self, mut t: E, mut s: E) -> (E, E, Ev) {
    fn watched<R>(&mut self, a: E, b: E, f: impl FnOnce(&mut Tr) -> R) -> R {
    if !proof {
    if !proof { fail!("hard-data", "whnf {}", tr.cx.show(t, 3)) }
    if !yes || !tr.cx.is_hard(t) { return None }
    if boxes() && !matches!(tr.cx.n(w), Pi(..)) && !tr.cx.head_const(w).is_some_and(|c| ci(c).kind == CK::Ind) {
    if ev == Ev::Refl { return tr.opened(term, t).unwrap_or_else(|| { tr.cx.push(t); term }) }
    if let Some(r) = tr.heq_move(term, from, to) { return r }
    if tr.cx.head_const(f) != Some(tr.known.eq) || xs.len() != 3 || xs[1] == xs[2] || tr.cx.is_prop(xs[0]) { return None }
    laws: Set<A>,
    let (f, xs) = tr.cx.spine(p);
    let (h, path) = (tr.as_path(ev, xs[1], xs[2]), tr.sh(crate::sig::Shape::Path));
    let (mut w, mut ev) = tr.watched(t, t, |tr| tr.whnf_ev(t));
    let ev = tr.at_variables(from, to);
    let ev = tr.watched(from, to, |tr| tr.eq(from, to));
    let ev = tr.watched(xs[1], xs[2], |tr| tr.eq(xs[1], xs[2]));
    let h = tr.closing(m, |tr| tr.by_laws(h, xs[1], xs[2]).unwrap_or(h));
    let m = tr.cx.mark();
    let m = tr.cx.mark();
    let p = tr.as_path(ev, from, to);
    let p = tr.unfold_in(k, p);
    let Some(k) = tr.local(t) else { tr.cx.push(t); return tr.closing(m, |tr| tr.carry(term, from, to, ev)) };
    let t = tr.cx.take(m);
    let t = tr.cx.take(m);
    let yes = tr.cx.defeq(xs[1], xs[2]);
    LIST.contains(&c) || FOUND.read().unwrap().contains(&c)
    pub fn bears(&mut self, a: E, b: E) -> bool {
    pub fn check_repaired(&mut self, e: E, p: E, s: crate::sig::Sh) -> A {
    pub fn counts(&mut self, t: T, a: E, b: E) -> bool {
    pub fn eq(&mut self, t: E, s: E) -> Ev {
    pub fn forget(&mut self) { *self = Memo { theorem: self.theorem, ..Memo::default() } }
    pub fn lean_cast(&mut self, a: E, d: E) -> E {
    pub fn opened(&mut self, h: A, t: T) -> Option<A> {
    pub fn opened_whole(&mut self, a: A, t: T) -> (A, T) {
    pub fn path_ty(&mut self, t: E, a: E, b: E) -> A { let (l, u, a, b) = (self.alev(t), self.ty(t), self.val(a), self.val(b)); self.base("Path", &l, &[u, a, b]) }
    pub fn repair(&mut self, e: E, ty: Option<E>) -> E {
    pub fn retain(&mut self, keep: impl Fn(A) -> bool) {
    pub fn whnf_ev(&mut self, e: E) -> (E, Ev) {
    pub fn wide(&mut self, e: E) -> bool {
    pub theorem: bool, /** the walk may open boxed types */ full: bool, opened: u32 }
    Some(if s == EL { tr.to_el(h, path, p) } else { h })
    static LIST: std::sync::LazyLock<Set<Name>> = std::sync::LazyLock::new(|| {
    tr.carry(term, from, to, Ev::Path(p))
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
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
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
#[derive(Clone, Copy)]
#[derive(Clone, Copy, PartialEq, Eq)]
#[derive(Default)]
// Copyright 2026 Anthropic PBC
// Repair
// SPDX-License-Identifier: Apache-2.0
//! Casts along the steps that antt does not take by itself. A conversion of Lean's is replayed: what is soft is left to antt, a hard step
//! is a lemma of base, and a congruence is a line, the term over locals that move. All terms here are typed by soft steps, but for proofs.
/// A proof of 'from', which is 'to' by soft steps over large numerals.
/// An equation that holds by rfl through a hard step: the path between its sides.
/// And those whose data met a hard step in the first pass of a run (repaired.txt).
/// term has the type 'from' (El of it, for a proof), and Lean finds from and to equal with the hard trace t.
/// The constants whose types and bodies get casts: those that the files in TR_REPAIR list (paths, with : between), and those in base/REPAIR.txt.
/// The local x goes from one term to another; path at a dimension is its value.
/// The locals that move have levels above base.
/// The proof term of t, as a proof of the weak head normal form of t.
/// Where an argument goes.
/// Why val t and val s are equal: by conversion, by a path in their type, by a path between the points (type, term).
enum To { Follow, At(E), By(E, Ev) }
impl Cx {
impl Memo {
impl Tr {
pub enum Ev { Refl, Path(A), Het(A) }
pub fn cast(tr: &mut Tr, term: A, from: E, to: E, proof: bool, t: T) -> A {
pub fn cast_whnf(tr: &mut Tr, term: A, t: E, proof: bool) -> (A, E) {
pub fn over_numerals(tr: &mut Tr, term: A, from: E, to: E) -> Option<A> {
pub fn refl(tr: &mut Tr, p: E, s: crate::sig::Sh) -> Option<A> {
pub fn repaired(c: Name) -> bool {
pub static FOUND: std::sync::LazyLock<std::sync::RwLock<Set<Name>>> = std::sync::LazyLock::new(Default::default);
pub struct Memo { opens: Option<bool>, eq: Map<(E, E), (Ev, T)>, whnf: Map<(E, bool), (E, Ev, T)>, dims: Map<u32, V>, untwin: Map<E, E>, wide: Map<E, bool>, depth: u32,
struct Motion { base: u32, mv: Vec<Move> }
struct Move { x: E, from: E, to: E, path: A }
use crate::base;
use crate::env::*;
use crate::fail;
use crate::kernel::*;
use crate::out::*;
use crate::sig::EL;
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
