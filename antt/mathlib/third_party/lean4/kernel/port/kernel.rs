














                                if mode & LESS != 0 { self.k.less.args_no.insert(key); } else { self.k.args_no.insert((mode, key.0, key.1)); }
                                if self.levels_eq(x, y) && self.eq_args(*t, *s) { return if later && self.dear(*t) { Step::No } else { Step::Yes } }
                            if !(self.k.args_no.contains(&(mode & !LESS, key.0, key.1)) || mode & LESS != 0 && self.k.less.args_no.contains(&key)) {
                            let (mode, key) = (self.k.mode, ((*t).min(*s), (*t).max(*s)));
                            }
                        if c == d && (a.n != u32::MAX || f == *t && g == *s) {
                        let a = self.kinst(a, &xs);
                        let x = self.local(base + xs.len() as u32, a, 0);
                        xs.push(x); b = r
                        }
                    _ => h,
                    _ => { let n = self.nat(Big::of(2)); two(self, kn.div, r, n) }
                    Const(c, _) if !matches!(ci(c).kind, CK::Rec | CK::Quot) => return e,
                    for &u in us.iter().rev() { l = self.ijoin(u, l) }
                    for v in vs { let w = self.kinst(v, &ws); ws.push(w) }
                    if a.n > b.n { r = None } else if a.n < b.n { l = None } else if let (Const(c, x), Const(d, y)) = (self.n(f), self.n(g)) {
                    if let Pi(_, b) = self.n(t) { t = b } else { t = self.kinst(t, &xs[j..i]); t = self.ensure_pi(t).1; j = i }
                    if r.major() < xs.len() && !self.is_proof(xs[r.major()]) { params = r.params; indices = r.major() - r.indices..r.major() }
                    if ys.iter().any(|&y| self.loose(y) > 0) { self.beta(g, &ys) } else { self.kbeta(g, &ys) }
                    let (a, w) = (self.kinst(a, &xs), self.kinst(v, &xs));
                    let (base, mut xs, mut b) = (self.level(h) + 1, Args::new(), h);
                    let (d, b) = if let Pi(d, b) = self.n(t) { (d, b) } else { t = self.kinst(t, &xs[j..i]); j = i; self.ensure_pi(t) };
                    let a = self.kinst(a, &xs);
                    let a = self.kinst(a, &xs);
                    let a = self.kinst(a, &xs);
                    let b = self.kinst(b, &xs);
                    let b = self.zeta(h);
                    let d = self.kinst(d, &xs[j..i]);
                    let mut l = self.ensure_sort(t);
                    let mut ws = Args::new();
                    let Nat(i) = self.n(r) else { return None };
                    let s = self.check(a);
                    let s = self.check(a);
                    let t = self.kabstr(t, base, xs.len() as u32);
                    let u = self.sort_of(a);
                    let x = self.let_local(base + xs.len() as u32, a, w, 0);
                    let x = self.local(base + xs.len() as u32, a, 0);
                    let x = self.local(base + xs.len() as u32, a, 0);
                    let x = self.local(base + xs.len() as u32, a, 0);
                    Local(..) => return e,
                    match self.delta(*e, h, k) { Some(u) => { *e = self.whc(u, true); moved = true } None => *dh = None }
                    None => self.const0(kn.zero),
                    Op::Add => one(self, kn.succ, r), Op::Sub => one(self, kn.pred, r), Op::Mul => two(self, kn.add, r, a), Op::Pow => two(self, kn.mul, r, a),
                    out.extend(t.iter().map(|&(p, j)| (p, j + k)));
                    return Some(self.nats[i as usize].clone());
                    self.check_against(w, a);
                    self.check_against(xs[i], d);
                    self.ensure_sort(s);
                    self.is_proof(b)
                    self.is_proof(b)
                    self.kinst(t, &ws)
                    self.level_terms(a, k, cases, out)?
                    self.mk(Sort(l))
                    self.push(t);
                    Some(p) => { let (s, p) = (self.const0(kn.succ), self.nat(p)); self.app(s, p) }
                    t = b
                    us.push(self.ensure_sort(s));
                    while let App(f, _) = self.n(b) { b = f }
                    while let Lam(a, r) = self.n(b) {
                    xs.push(x); bs.push(b); b = r
                    xs.push(x); lams.push(b); b = r
                    xs.push(x); us.push(u); b = r
                    xs.push(x); vs.push(v); b = r
                    }
                    }
                (None, None) => return Step::Stuck,
                (None, Some(_)) => if let Some(u) = self.unfold_proj_app(*t) { *t = u; break },
                (Some((f, a)), Some((g, b))) => {
                (Some(_), None) => if let Some(u) = self.unfold_proj_app(*s) { *s = u; break },
                _ => Some(self.zeta(e)),
                _ => {}
                _ => {}
                allow.remove(i);
                CK::Ctor => params = (ci(c).n >> 16) as usize,
                CK::Def => if let Some(b) = boxed(c).filter(|b| b.ty != c) { params = b.n },
                CK::Rec => if let Kind::Rec(r) = &decl(c).kind {
                Const(c, _) if matches!(ci(c).kind, CK::Ind | CK::Ctor | CK::Other) => return e,
                dom = self.kinst(c, &xs);
                for &u in us.iter().rev() { l = self.ijoin(u, l) }
                for i in 0..rule.fields { let p = self.mk(Proj(rec.ind, i as u32, major)); ys.push(p) }
                for i in 0..xs.len() {
                for i in 0..xs.len() {
                for i in 0..ys.len() { ys[i] = self.ki(ys[i], xs, d, lams, m) }
                if !if let Lam(..) = self.n(t) { self.implied(x, dom) } else { self.deq(x, dom) } { return false }
                if (if n == 0 { self.eq_proj(f, x, g, y) } else { self.deq(f, g) }) && self.eq_args(tn, sn) { return true }
                if dom == NO { dom = self.kinst(c, &xs) }
                if f == h { None } else { let (_, xs) = self.args(e); Some(self.kbeta(f, &xs)) }
                if g != h && matches!(self.n(h), Var(_)) && matches!(self.n(g), Lam(..)) {
                if i >= ind.params { let a = self.kinst(a, &xs[..i]); if !self.ground(xs[i], a, fuel) { return false } }
                if lam { self.close_pis(t, base, &bs) } else {
                if let Some(&(r, t)) = self.side().get(&key) {
                if let Some((h, k)) = d {
                if let Some(u) = self.reduce_nat(sn) { return self.deq(tn, u) }
                if let Some(u) = self.reduce_nat(tn) { return self.deq(u, sn) }
                if matches!(self.n(h), Const(c, _) if c == known().of_list) { let u = self.str_ctor(i); return self.deq(u, y) }
                if mode & SOFT != 0 { return None }
                if mode & SOFT != 0 || mode & OPEN == 0 && !k.large { return None }
                if r != 3 { return r == 2 }
                if self.bounded(budget, |c| c.in_mode(SOFT | LESS, |c| c.deq(a, b))) == Some(true) { t = self.take(m) }
                if self.level(t) < base { t } else {
                if self.loose(b) == 0 { self.is_proof(b) } else if let Sort(_) | Pi(..) = self.n(b) { false } else if let Let(..) = self.n(h) {
                if t.iter().any(|&(p, j)| j > 0 || cases.contains(&(p, true))) {
                if ys.len() == b.n + 1 && self.head_const(g) == Some(b.wrap) { return Some(self.kbeta(ys[b.n], &xs[b.n + 1..])) }
                l.allow = allow; l.fits.clear(); l.side.clear(); l.no.clear(); l.args_no.clear();
                let (_, zs) = self.args(w);
                let (a, b) = (a.unwrap_or_else(|| self.mk(Proj(s, i, x))), b.unwrap_or_else(|| self.mk(Proj(s2, i, y))));
                let (base, mut xs, mut bs, mut us, mut b) = (self.level(e) + 1, Args::new(), Args::new(), Args::new(), e);
                let (base, mut xs, mut lams, mut b) = (self.level(e) + 1, Args::new(), Args::new(), e);
                let (base, mut xs, mut us, mut b) = (self.level(e) + 1, Args::new(), Args::new(), e);
                let (base, mut xs, mut vs, mut b) = (self.level(e) + 1, Args::new(), vec![], e);
                let (f, xs) = self.args(e);
                let (f, xs) = self.args(e);
                let (g, ys) = self.args(w);
                let (mut t, mut j) = (self.check(f), 0);
                let (mut t, mut j) = (self.infer(f), 0);
                let (mut ys, mut h) = (Args::new(), e);
                let (u, inner) = (self.mk(Const(b.unwrap, ls)), self.quiet(|k| k.unfold(w, h)));
                let (x, t) = (x.add(&Big::of(1)), self.squash(m));
                let b = self.kinst(b, &xs);
                let b = self.kinst(b, &xs);
                let b = self.kinst(b, &xs);
                let b = self.kinst(b, &xs);
                let Const(_, ls) = self.n(f) else { unreachable!() };
                let f = self.whc(h, cheap);
                let g = self.ki(h, xs, d, lams, m);
                let h = self.head(f);
                let key = (12 | self.k.mode & 3, w);
                let l = &mut self.k.less;
                let lam = matches!(self.n(e), Lam(..));
                let ls = self.ls(ls);
                let m = self.mark();
                let m = self.mark();
                let m = self.mark();
                let m = self.mark();
                let mut allow = self.shut_names(t);
                let mut b = h;
                let mut l = self.sort_of(b);
                let mut t = vec![];
                let Ok(i) = allow.binary_search(&c) else { continue };
                let Pi(a, b) = self.n(t) else { return false };
                let r = self.app(g, p);
                let r = self.import(rule.rhs, &d.levels, &ls);
                let r = self.nat(x.clone());
                let r = self.proof_class(c);
                let Some(x) = self.nat_val(a) else { self.side().insert(key, (w, 0)); return None };
                let t = self.check(b);
                let t = self.check(b);
                let t = self.infer(b);
                let u = a.bits | b.bits;
                let u = self.app(u, e);
                let u = self.apps(u, &xs);
                let w = self.in_mode(if mode & SHUT != 0 { mode & !OPEN } else { mode & !OPEN | SOFT }, |k| k.whnf(xs[b.n]));
                let x = self.kinst(a, &xs);
                Local(..) => return e,
                loop { match self.n(b) { Lam(_, r) | Let(_, _, r) | App(r, _) => b = r, _ => break } }
                match op {
                match self.n(h) {
                Proj(_, i, x) => self.reduce_proj(i, x, cheap),
                r
                return if u == a.bits { s } else if u == b.bits { t } else { self.leaf(a.prefix, u) };
                return self.ground(u, inner, fuel);
                self.close_pis(t, base, &lams)
                self.deq(a, b)
                self.drop_to(m)
                self.drop_to(m)
                self.drop_to(m);
                self.drop_to(m);
                self.drop_to(m);
                self.hard(Hard::K)
                self.hard(if rec.ind == kn.acc { Hard::Acc } else { Hard::K })
                self.k.const_proof.insert(c, r);
                self.k.rules.insert((f, rule.ctor), r);
                self.kinst(t, &xs[j..])
                self.kinst(t, &xs[j..])
                self.level_terms(b, 0, cases, &mut t)?;
                self.local(base + xs.len() as u32, dom, 0)
                self.mk(Sort(l))
                self.side().insert(key, (r, t));
                Some(x)
                t = b
                w = match self.nats[i as usize].pred() {
                w = self.in_mode(OPEN, |c| c.whnf(major));
                while let (App(f, a), true) = (self.n(h), self.loose(h) > d) { ys.push(a); h = f }
                while let (Lam(a, r), true) | (Pi(a, r), false) = (self.n(b), lam) {
                while let Lam(a, r) = self.n(b) {
                while let Let(a, v, r) = self.n(b) {
                while let Pi(a, r) = self.n(b) {
                ys.extend(&zs[zs.len() - rule.fields..])
                ys.reverse();
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                } else if let Some(&(p, _)) = t.iter().find(|x| x.0 != u32::MAX) { return Err(p) } else { out.push((u32::MAX, k)) }
                } else {
                } else { self.apps(g, &ys) }
                },
            (a, b) => {
            (Const(a, l), Const(b, k)) if n == 0 && n2 == 0 => if a == b && self.levels_eq(l, k) { return true },
            (Lam(..), Lam(..)) | (Pi(..), Pi(..)) => Some(self.eq_binders(t, s)),
            (Nat(a), Nat(b)) | (Str(a), Str(b)) => Some(a == b),
            (None, None) => self.deq(x, y),
            (Proj(_, i, x), Proj(_, j, y)) if i == j && n == n2 => {
            (Sort(a), Sort(b)) => Some(self.level_eq(a, b)),
            _ => (self.k.mode & SOFT != 0 && (self.k.soft_no.contains(&key) || self.k.mode & LESS != 0 && self.k.less.no.contains(&key)) || self.k.mode & SHUT != 0 && self.k.shut.no.contains(&key)).then_some(false),
            _ => 0,
            _ => None,
            _ => None,
            _ => None,
            _ => return e,
            _ => return e,
            _ => t,
            _ => unreachable!(),
            _ => unreachable!(),
            _ => {
            _ => {
            _ => { let t = self.infer(h); self.is_prop(t) }
            _ => {}
            _ => {}
            _ => {}
            _ => {}
            _ if h == e => match self.n(e) {
            _ if p == NO => a,
            App(..) => match self.n(self.head(e)) {
            App(..) => {
            App(..) => {
            App(..) => {
            App(f, _) => {
            App(f, _) if matches!(c.n(f), Const(k, _) if k == kn.succ) => 2,
            App(f, a) if !lams => { let f = self.ki(f, xs, d, lams, m); let a = self.ki(a, xs, d, lams, m); self.mk(App(f, a)) }
            App(f, a) if matches!(self.n(f), Const(c, _) if c == known().succ) => Some((a, false)),
            App(f, a) if matches!(self.n(f), Const(c, _) if c == known().succ) => {
            App(f, x) if ["Exists", "And", "Or", "Iff", "Not"].iter().any(|c| self.is(t, c)) => { let (f, x) = (self.without_lets(f), self.without_lets(x)); self.app(f, x) }
            c = k
            Const(c, _) => if !matches!(ci(c).kind, CK::Def | CK::Thm) { return e },
            Const(c, _) => match self.k.const_proof.get(&c).copied().unwrap_or(0) { 1 => return false, 2 => return true, 3 => {} _ => {
            Const(c, _) => self.reduce_rec(e, c),
            Const(c, _) if c == known().zero => Some((NO, false)),
            Const(c, _) if c == known().zero => Some(Big::of(0)),
            Const(c, ls) => self.const_type(c, ls),
            Const(k, _) if k == kn.zero => 1,
            Err(p) => std::panic::resume_unwind(p),
            Err(p) if p.downcast_ref::<Fail>().is_some_and(|f| f.kind == "steps") => { self.k.mode = mode; self.k.eager = eager; self.drop_to(mark); None }
            f = self.kinst(b, &xs[..k]);
            for (e, d, dh) in [(&mut *t, l, &mut lh), (&mut *s, r, &mut rh)] {
            for _ in 0..rec.params { let Pi(_, b) = self.n(t) else { unreachable!() }; t = b }
            for c in names {
            for i in 0..rec.indices { if !self.in_mode(mode & !OPEN, |c| c.deq(xs[first + i], zs[rec.params + i])) { return None } }
            for i in 0..xs.len() {
            if !(ci(c).kind == CK::Quot && ci(c).eta || ci(c).op != Op::None && ci(c).op <= Op::Ble) { continue }
            if !(rec.ind == kn.eq && mode & OPEN == 0 && self.ground(xs[1], xs[0], &mut fuel) && self.ground(xs[first], xs[0], &mut fuel)) {
            if !closed { if let Some(r) = self.nat_op(e, op) { return (r != NO).then_some(r) } }
            if !match self.n(self.head(y)) { Proj(..) => true, Const(d, _) => ci(d).kind == CK::Rec, _ => false } { continue }
            if !matches!(self.n(h), Const(q, _) if q == kn.quot_mk) { return None }
            if !self.ground(x, a, fuel) { return false }
            if !self.quiet(|k| k.in_mode(0, |k| k.bears(k.local_type(x), to))) { let r = crate::seal::rebox(self, x, to); w = self.bind(Lam, &xs, r) }
            if a != c {
            if a.bit == 0 {
            if b == d { return true }
            if c != d && (twin(c, d) || twin(d, c)) && self.levels_eq(x, y) && self.eq_args(*t, *s) { self.hard(Hard::Other); return Step::Yes }
            if c == b.unwrap && xs.len() > b.n {
            if c == kn.int_rec && !self.opens_int() { return None }
            if ci(ctor).kind != CK::Ctor { return None }
            if clean == 2 { let w = self.whnf_part(*xs.first()?); if !matches!(self.n(w), Nat(_)) && !self.is_ctor_app(w) { return None } }
            if if cs { self.eta_struct(tn, sn) } else { self.eta_struct(sn, tn) } { return true }
            if k == 0 { return self.apps(f, xs) }
            if k.op <= Op::Ble { return self.nat_rule(e, h, k.op) }
            if k.op <= Op::ModCore { if self.k.mode & SOFT != 0 { return None } self.hard(Hard::Other) }
            if let (Str(i), App(h, _)) = (self.n(x), self.n(y)) {
            if let Const(c, ls) = self.n(h) { if let Some(b) = boxed(c) {
            if let Lam(..) = self.n(x) { return self.eta(x, y) }
            if let Local(l, ..) | LetLocal(l, ..) = node.n { return c.mk(Var(d + n - 1 - (l - base))) }
            if let Nat(i) = self.n(w) {
            if let Some(&r) = self.k.carried.get(&f) { return Some(r) }
            if let Some(r) = m.get(key) { return r }
            if let Some(r) = self.eq_offset(tn, sn) { return r }
            if let Some(r) = self.known_eq(tn, sn).or_else(|| self.quick(tn, sn)) { return r }
            if let Some(r) = self.nat_op(e, op).filter(|&r| r != NO) { return Some(r) }
            if mode & (SOFT | SHUT) != 0 { return None }
            if mode & SOFT != 0 && rec.ind != kn.eq { return None }
            if moved { break }
            if nat_cost(op, &x, &y) > 1e6 { let a = self.k.sets.atom(6); self.push(a) }
            if node.level < base { return e }
            if p == u32::MAX { i <= j + cases.contains(&(q, true)) as u32 } else { p == q && i <= j }));
            if p >= n { return None }
            if r.is_none() { self.drop_to(m) }
            if r.is_some() || k.clean == 1 { return r }
            if rule.fields > 0 && self.is_ctor_app(w) {
            if rule.fields > zs.len() { return None }
            if self.bounded(budget, |c| c.in_mode(SHUT, |c| c.deq(a, b))) == Some(true) { t = self.take(m) } else { self.k.shut.no.insert(key); }
            if self.bounded(budget, |c| c.in_mode(SOFT, |c| c.deq(a, b))) == Some(true) { t = self.take(m) } else { self.k.soft_no.insert(key); }
            if self.deq(f, g) && self.eq_args(tn, sn) { return true }
            if self.head_const(w) != Some(mk) { self.drop_to(m); return None }
            if self.is_proof(major) {
            if self.is_true(y) && (self.level(x) == 0 || self.k.eager) { let w = self.whnf(x); return self.is_true(w) }
            if self.k.mode & LESS != 0 { self.k.less.no.insert(key); } else if self.k.mode & SOFT != 0 { self.k.soft_no.insert(key); } else if self.k.mode & SHUT != 0 { self.k.shut.no.insert(key); } else { self.k.eq.insert(key, NO); }
            if self.k.mode & SOFT != 0 { return None }
            if self.k.mode & SOFT != 0 { self.drop_to(m); return Some(NO) }
            if self.level(tn) == 0 && self.level(sn) == 0 || self.k.eager {
            if self.made(rec.ind, f) { if mode & SOFT != 0 { return None } self.hard(Hard::Other) }
            if self.mark() > m + 8 { self.squash(m); }
            if self.mark() > m + 8 { self.squash(m); }
            if self.meet(*t, *s).is_some_and(|(a, b)| self.eq_args(a, b)) { return Step::Yes }
            if self.nats[i as usize].approx() > 1e6 { if self.k.mode & SOFT != 0 { return false } self.hard(Hard::BigNat); let a = self.k.sets.atom(6); self.push(a) }
            if self.nats[k as usize].approx() > 32.0 && matches!(self.n(f), Const(c, _) if c == known().add) && self.quiet(|c| c.nat_val(x)).is_none() { return None }
            if tn == sn { return !self.dear(tn) }
            Lam(..) => {
            Lam(..) => { let (_, xs) = self.args(e); Some(self.kbeta(h, &xs)) }
            Lam(..) | Let(..) => {
            Lam(..) | Pi(..) => {
            Lam(a, b) => { let r = self.without_lets(b); self.remk(t, Lam(a, r)) }
            let ((l, r), (l2, r2)) = (sides(a), sides(b));
            let (_, xs) = self.args(e);
            let (_, zs) = self.args(t);
            let (a, x) = (self.kinst(a, &xs), if written { ys[ind.params + i] } else { self.mk(Proj(s, i as u32, w)) });
            let (Const(c, x), Const(d, y)) = (self.n(f), self.n(g)) else { unreachable!() };
            let (h, 3) = self.head_n(w) else { return None };
            let (h, xs) = self.args(w);
            let (h, zs) = self.args(w);
            let (l, r) = sides(a);
            let (m, mut fuel) = (self.mark(), 2000);
            let (mut b, mut k) = (f, 0);
            let (mut l, mut r, mut moved) = (lh, rh, false);
            let (t, least) = (self.const_type(c, ls), std::mem::take(&mut self.k.minimize));
            let (v, t) = (self.value(f).0, self.const_type(c, ls));
            let (x, y) = (self.union(l, l2), self.union(r, r2));
            let (x, y) = if b.prefix & a.bit == 0 { (self.union(l, t), r) } else { (l, self.union(r, t)) };
            let (x, y, m) = (self.nat(Big::of([0, 3, 1][case])), self.nat(Big::of(2)), self.mark());
            let (xs, mode) = (self.args(e).1, self.k.mode);
            let (xs, to) = self.open_pis(t, 1, env().binders(v).len());
            let a = self.local_type(x);
            let App(_, a) = self.n(w) else { return None };
            let c = self.app(of_nat, n);
            let Const(_, ls) = self.n(f) else { unreachable!() };
            let Const(c, _) = self.n(h) else { continue };
            let Const(ctor, _) = self.n(h) else { return None };
            let e = self.apps(f, &[x, y]);
            let e = self.unfold(e, f);
            let h = self.head(ty);
            let h = self.head(x);
            let inner = self.quiet(|k| { let u = k.unfold(ty, h); k.whnf(u) });
            let k = (k - d) as usize;
            let key = (e as u64) << 32 | d as u64;
            let l = self.sort_of(a);
            let ls = self.levels(&ls[ls.len() - decl(rec.ind).levels.len()..]);
            let ls = self.ls(ls);
            let m = self.mark();
            let m = self.mark();
            let m = self.mark();
            let m = self.mark();
            let mut b = n.bits & self.shut[n.prefix as usize];
            let mut b = n.bits;
            let mut dom = NO;
            let mut names = self.shut_names(t);
            let mut t = self.const_type(rule.ctor, ls);
            let mut t = self.const_type(s, ls);
            let mut w;
            let mut ys = Args::new();
            let n = self.nat(Big::of(c as u32));
            let n = self.nat(n);
            let n = self.nat_val(a)?;
            let node = c.nodes[e as usize];
            let p = k.n as usize;
            let Pi(a, b) = self.n(t) else { return false };
            let r = (w, self.unfold_trace(f));
            let r = c.remk(e, x);
            let r = crate::seal::inside(self, decl(c).module, v, t);
            let r = self.level_class(l);
            let r = self.on_int(e, h, k.clean);
            let Some((h, k)) = self.height(t) else { break };
            let Some(k) = self.head_const(inner) else { return false };
            let Some(u) = self.delta(t, h, k) else { break };
            let Some(x) = self.nat_shape(b) else { self.drop_to(m); return None };
            let t = if let Kind::Thm(_) = d.kind { self.twin_eq(o, ls, true) } else { self.const_type(o, ls) };
            let t = self.kinst(t, &xs[..rec.params]);
            let twin = |c: Name, d: Name| env().twinned.get(&d) == Some(&c);
            let u = self.unfold(x, h);
            let v = self.value(h).0;
            let w = if let Kind::Thm(_) = d.kind { self.twin_eq(o, ls, false) } else { self.twin_value(o, ls) };
            let w = if rule.fields == 0 || self.is_ctor_app(major) || self.is_proof(major) { major } else { self.in_mode(mode & !OPEN, |c| c.whc(major, true)) };
            let w = self.in_mode(self.k.mode | SOFT, |c| c.whnf(ty));
            let w = self.whnf_part(xs[p]);
            let w = self.whnf_part(xs[p]);
            let x = *xs.last().unwrap();
            let x = if self.loose(b) == 0 && self.loose(d) == 0 { 0 } else {
            let x = node.n.map(|x, k| go(c, x, base, n, d + k, m));
            Let(..) => {
            Let(..) => { let b = self.zeta(e); self.infer(b) }
            Let(..) | Proj(..) => e,
            Let(_, v, b) => { let b = self.inst(b, &[v]); self.without_lets(b) }
            LetLocal(..) | Let(..) | Proj(..) => {}
            LetLocal(_, _, i) => return self.whc(self.lets[i as usize].0, cheap),
            LN::IMax(a, b) => {
            LN::Max(a, b) => { self.level_terms(a, k, cases, out)?; self.level_terms(b, k, cases, out)? }
            LN::Param(p) => out.push(if cases.contains(&(p, false)) { (u32::MAX, k) } else { (p, k) }),
            LN::Succ(a) => self.level_terms(a, k + 1, cases, out)?,
            LN::Zero => out.push((u32::MAX, k)),
            Local(_, t, _) | LetLocal(_, t, _) => return t,
            m.set(key, r);
            match (l, r) {
            match ci(c).kind {
            match self.lazy_step(&mut tn, &mut sn) { Step::Yes => return true, Step::No => return false, Step::Stuck => break, Step::Go => {} }
            match self.nat_op(e, k.op) { Some(NO) => return None, Some(r) => return Some(r), None => {} }
            n => { let n = n.map(|x, k| self.ki(x, xs, d + k, lams, m)); self.remk(e, n) }
            names.sort_by_key(|&c| (decl(c).red != Red::Irreducible, u32::MAX - ci(c).n));
            Nat(_) => self.const0(known().nat),
            Nat(i) => if c.nats[i as usize].is_zero() { 1 } else { 2 },
            Nat(i) => Some(match self.nats[i as usize].pred() { None => (NO, false), Some(p) => { let long = p.small().is_none_or(|n| n > 32); (self.nat(p), long) } }),
            Nat(i) => Some(self.nats[i as usize].clone()),
            None => r.kind = CK::None,
            None => {
            Ok(r) => Some(r),
            Op::Add | Op::AddN => x.add(&y), Op::Sub | Op::SubN => x.sub(&y), Op::Mul | Op::MulN => x.mul(&y), Op::Div => x.divmod(&y).0, Op::Mod | Op::ModCore => x.divmod(&y).1,
            Op::Beq => self.const0(if p == q { kn.tt } else { kn.ff }),
            Op::Beq | Op::BeqN => return Some(self.const0(if x == y { kn.tt } else { kn.ff })),
            Op::Beq | Op::Ble if p != NO && q != NO => self.apps(h, &[p, q]),
            Op::Ble => self.const0(if p == NO { kn.tt } else { kn.ff }),
            Op::Ble | Op::BleN => return Some(self.const0(if x.le(&y) { kn.tt } else { kn.ff })),
            Op::Gcd => x.gcd(&y), Op::Land => x.zip(&y, |a, b| a & b), Op::Lor => x.zip(&y, |a, b| a | b), Op::Xor => x.zip(&y, |a, b| a ^ b),
            Op::Mul if p == NO => self.nat(Big::of(0)),
            Op::None => unreachable!(),
            Op::Pow if p == NO => self.nat(Big::of(1)),
            Op::Shl => { let n = self.nat(Big::of(2)); let n = two(self, kn.mul, n, a); self.apps(h, &[n, p]) }
            Op::Shl | Op::ShlN => x.shl(y.small().unwrap()), Op::Shr | Op::ShrN => y.small().map_or(Big::of(0), |n| x.shr(n)), Op::Pow | Op::PowN => x.pow(y.small().unwrap()),
            Pi(..) => {
            Pi(a, b) => { let r = self.without_lets(b); self.remk(t, Pi(a, r)) }
            Proj(_, i, x) => { let t = self.check(x); let t = self.whnf(t); self.field_type(t, i, x) }
            Proj(_, i, x) => { let t = self.infer(x); let t = self.whnf(t); self.field_type(t, i, x) }
            Proj(s, i, x) => match self.field_class(s, i) { 1 => false, 2 => true, _ => self.is_proof(x) || { let t = self.infer(h); self.is_prop(t) } },
            q = x.0; long |= x.1
            r
            r = self.apps(cons, &[c, r])
            return [false, true].iter().all(|&v| { cases.push((p, v)); let r = self.level_eq_at(a, b, cases); cases.pop(); r });
            return if (x, y) == (l, r) { s } else if (x, y) == (l2, r2) { t } else { self.branch(a.prefix, a.bit, x, y) };
            return if (x, y) == (l, r) { s } else { self.branch(a.prefix, a.bit, x, y) };
            return if k < xs.len() { xs[xs.len() - 1 - k] } else { self.mk(Var(k as u32 + d - xs.len() as u32)) };
            return None;
            return r;
            return self.deq(u, y);
            return Some(r);
            return Some(self.app(f, n));
            return Some(self.kbeta(v, &xs));
            return Some(self.kbeta(xs[3], &ys));
            return t;
            return true;
            return true;
            rule = &rec.rules[0];
            rule = &rec.rules[0];
            rule = rec.rules.iter().find(|r| r.ctor == ctor)?;
            self.drop_to(m)
            self.drop_to(m)
            self.drop_to(m)
            self.drop_to(m);
            self.drop_to(m);
            self.hard(Hard::BigNat);
            self.hard(Hard::Other)
            self.hard(Hard::Other)
            self.hard(Hard::Other);
            self.in_mode(0, |c| c.nat_val(e)).unwrap();
            self.k.carried.insert(f, r);
            self.k.field_proof.insert((s, k as u32), r);
            self.k.later = (tn, sn) != (t, s);
            self.k.minimize = least
            self.k.mod_trace[case] = self.take(m)
            self.k.types.insert((c, ls), t);
            self.k.values.insert(f, r);
            self.tick();
            Some(&r) => r,
            Some((_, &Kind::Ctor { ind, params, fields, .. })) => { of(ind); r.kind = CK::Ctor; r.n = (params << 16 | fields) as u32 }
            Some((_, Kind::Thm(_))) => r.kind = CK::Thm,
            Some((c, Kind::Def(_, h))) => { r.kind = CK::Def; r.marked = open_by_mark(c); r.n = match h { Hint::Opaque => 0, Hint::Regular(n) => n + 1, Hint::Abbrev => u32::MAX } }
            Some((c, Kind::Ind(_))) => { of(c); r.kind = CK::Ind }
            Some((c, Kind::Rec(x))) => { of(x.ind); r.large = decl(c).levels.len() > decl(x.all[0]).levels.len(); r.kind = CK::Rec }
            Some(NO) => Some(false),
            Some(t) if self.fits(t) => { self.push(t); Some(true) }
            Sort(_) | Pi(..) | Nat(_) | Str(_) => return false,
            Sort(l) => { let l = self.lsucc(l); self.mk(Sort(l)) }
            Str(_) => self.const0(known().string),
            t = self.whc(t, false);
            t = u;
            Var(_) => crate::fail!("loose", "a loose variable"),
            while b != 0 { f(n.prefix << 6 | b.trailing_zeros()); b &= b - 1 }
            while b != 0 { f(self.atoms[(n.prefix << 6 | b.trailing_zeros()) as usize]); b &= b - 1 }
            while let (Lam(_, r), true) = (self.n(b), k < xs.len()) { b = r; k += 1 }
            xs = &xs[k..];
            xs.push(x); t = b
            xs.push(x); t = b; s = d
            ys.extend(&zs[zs.len() - rule.fields..])
            ys.push(a); ys.extend(&xs[p + 1..]);
            ys.splice(p..=p, self.args(w).1.iter().copied());
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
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
            } else { w = self.in_mode(mode & !OPEN, |c| c.whnf(major)) }
            } }
            } },
            },
            },
            };
        !ls[ls.len() - decl(s).levels.len()..].iter().any(|&l| self.is_zero(l))
        ("land", Op::Land), ("lor", Op::Lor), ("xor", Op::Xor), ("shiftLeft", Op::Shl), ("shiftRight", Op::Shr), ("pow", Op::Pow)] {
        (ci[c as usize].clean, ci[c as usize].marked) = (k, true);
        (h, xs)
        (matches!(k.kind, CK::Def | CK::Law) || k.kind == CK::Thm && self.k.mode & OPEN != 0).then_some((h, k))
        (params..xs.len()).all(|i| { let p = self.mk(Proj(ind, (i - params) as u32, t)); self.deq(p, xs[i]) })
        (r != e).then_some(r)
        (xs[1], xs[2])
        *fuel -= 1;
        .flat_map(|b| [(b.ty, b), (b.wrap, b), (b.unwrap, b)]).collect()
        // 'tr seal' gives up on a proof inside this statement, so its casts are put in here
        // A box around a type with one element has one element. Quiver.Hom is left out, because names/casts.tsv lists the casts that are found without this rule for it.
        // a cast between types that only a hard step makes equal goes by the boxes, else it is a transport
        _ => x,
        _ if op >= Op::Div && op <= Op::ModCore => 0.0,
        add: f("Nat.add"), mul: f("Nat.mul"), div: f("Nat.div"), pred: f("Nat.pred"), eq: f("Eq"), big: std::env::var("TR_BIG").map_or(3e3, |v| v.parse().unwrap()) }
        false
        false
        fn go(c: &mut Cx, e: E, base: u32, n: u32, d: u32, m: &mut Memo) -> E {
        for &l in lams.iter().rev() { let Lam(a, _) = self.n(l) else { unreachable!() }; t = self.remk(l, Pi(a, t)) }
        for (k, &x) in xs[ind.params..].iter().enumerate() {
        for (x, y) in [(t, s), (s, t)] {
        for (x, y) in [(t, s), (s, t)] {
        for (x, y) in [(tn, sn), (sn, tn)] {
        for (x, y) in [(tn, sn), (sn, tn)] {
        for (x, y) in [(tn, sn), (sn, tn)] { if let Some((a, b)) = self.eta_box(x, y) { return self.deq(a, b) } }
        for _ in 0..ind.params + i as usize { let Pi(_, b) = self.n(r) else { crate::fail!("proj", "{}", show(s)) }; r = b }
        for _ in 0..ind.params { let Pi(_, b) = self.n(t) else { return false }; t = b }
        for _ in 0..n - 1 - at { let App(f, _) = self.n(w) else { unreachable!() }; w = f }
        for _ in ys { let Pi(_, b) = self.n(t) else { unreachable!() }; t = b }
        for a in atoms { let x = self.k.sets.atom(a); if x != h { rest = self.union(rest, x) } }
        for c in self.strs[s as usize].clone().chars().rev() {
        for i in 0..fields {
        for k in 0..i { let p = self.mk(Proj(s, k, x)); xs.push(p) }
        for s in old { let i = self.slot(s.0); self.slots[i] = (s.0, self.gen, s.2) }
        if !boxes() || !self.is_hard(t) { return false }
        if !env().views.is_empty() {
        if !env().views.is_empty() { if let Some(r) = self.eq_view(tn, sn) { return r } }
        if !k.eta || xs.len() != params + (k.n & 0xffff) as usize { return false }
        if !l.allow.is_empty() { l.allow.clear(); l.fits.clear(); l.side.clear(); l.no.clear(); l.args_no.clear() }
        if !matches!(self.n(e), App(..) | Lam(..) | Pi(..) | Let(..) | Proj(..)) { return self.infer(e) }
        if !self.defeq_arg(d, t, x) { crate::fail!("mismatch", "{}  =/=  {}", self.show(d, 6), self.show(t, 6)) }
        if !self.deq(a, b) { return false }
        if !self.fits(t) { self.drop_to(m); return Some(NO) }
        if !self.implied(a, b) { return false }
        if !self.implied(a, d) { return false }
        if !self.opens_int() { return None }
        if (t2, s2) != (tn, sn) { return self.deq(t2, s2) }
        if (tn, sn) != (t, s) {
        if *fuel == 0 { return false }
        if *t == *s { return if self.dear(*t) { Step::No } else { Step::Yes } }
        if a != b || a == 1 { return Some(a == b) }
        if a & 63 == 0 { self.shut.push(0) }
        if a == 0 || b == 0 { return None }
        if a == b { return true }
        if a == b { return true }
        if a == b { return true }
        if a == b { return true }
        if a == b { return true }
        if a.bit == b.bit && a.prefix == b.prefix {
        if a.bit > b.bit && mask(b.prefix, a.bit) == a.prefix {
        if a.prefix & m == 0 { self.branch(mask(a.prefix, m), m, s, t) } else { self.branch(mask(a.prefix, m), m, t, s) }
        if atoms.contains(&6) { return None }
        if big_nat(op, &x, &y) {
        if boxed(c).is_some_and(|b| b.ty == c) && show(c) != "Quiver.Hom" {
        if boxes() && env().casts.contains(&c) && show(c).contains(".cast_") {
        if boxes() && show(c).ends_with("exists_π_app_comp_eq_of_locallyOfFinitePresentation._simp_1_4") { t = crate::seal::inside_type(self, t) }
        if boxes() {
        if c == d || !alias(c) && !alias(d) { return None }
        if c == u32::MAX { return true }
        if c == u32::MAX || self.k.sets.hard[t as usize] & 16 == 0 { return None }
        if ci(c).kind != CK::Ind || !ci(c).eta { return false }
        if ci(ind.ctors[0]).n & 0xffff != 0 { return false }
        if clean < 3 {
        if closed { if let Some(r) = self.nat_op(e, op) { return (r != NO).then_some(r) } }
        if cmp && (op == Op::Beq || p != NO) {
        if crate::base::made(s).is_none() || crate::base::view(s) { return false }
        if crate::paths::repaired(c) { t = self.repair(t, None) }
        if ct && cs { return false }
        if ct || cs {
        if d.levels.len() != l.len() { crate::fail!("levels", "{}", show(c)) }
        if dom == t { return true }
        if e == h { return v }
        if e as usize >= self.0.len() { self.0.resize(e as usize * 5 / 4 + 1024, X::default()) }
        if f != h { return None }
        if h & 15 != 0 && mode & (SOFT | SHUT) == SHUT { return !self.unboxes(t) }
        if h & 15 != 0 { return false }
        if h == 0 || mode & SOFT == 0 { return true }
        if ind.indices > 0 {
        if ind.reflexive || xs.len() != ind.params + ind.indices { return false }
        if k.clean != 0 {
        if k.eta {
        if k.kind != CK::Ctor || at >= n { return None }
        if k.kind == CK::Law { return self.by_law(e) }
        if k.kind == CK::Quot {
        if k.op != Op::None {
        if let (Kind::Def(..), true) = (&d.kind, crate::paths::repaired(c)) { let t = self.const_type(c, ls); w = self.repair(w, Some(t)) }
        if let (Kind::Def(_, Hint::Regular(n)), false) = (&decl(c).kind, env.cases.is_empty()) { ci[c as usize].n = n + 1 }
        if let (Kind::Thm(_), Some(_)) = (&d.kind, d.range) { t = self.without_lets(t) }
        if let (Pi(..), Pi(..)) | (Sort(_), Sort(_)) = (self.n(t), self.n(s)) { return self.quick(t, s).unwrap() }
        if let (Some((f, _)), Some((g, _)), 0) = (lh, rh, self.k.mode & SOFT) {
        if let (true, Kind::Thm(_)) = (boxes(), &decl(c).kind) {
        if let App(f, a) = self.n(w) { if let Const(c, _) = self.n(f) { if matches!(decl(c).kind, Kind::Ctor { ind, .. } if ind == known().int) {
        if let App(g, k) = self.n(e) { if let (App(f, x), Nat(k)) = (self.n(g), self.n(k)) {
        if let Const(c, _) = self.n(f) {
        if let Err(p) = self.level_terms(a, 0, cases, &mut x).and_then(|_| self.level_terms(b, 0, cases, &mut y)) {
        if let Kind::Def(..) = d.kind { let t = self.const_type(c, ls); w = self.decast(c, ls, Some(t), v, w); w = self.read_direct(c, w) }
        if let Kind::Thm(_) = d.kind { t = self.decast(c, ls, None, d.ty, t) }
        if let Nat(i) = self.n(w) {
        if let Pi(a, b) = self.n(t) { return (a, b) }
        if let Pi(a, b) = self.n(w) { (a, b) } else { crate::fail!("function", "{}", self.show(w, 4)) }
        if let Some(&(t, _)) = find(s).and_then(|c| env.twin.get(&c)) { (ci[t as usize].op, ci[t as usize].marked) = (op, true) }
        if let Some(&o) = env().twinned.get(&c) {
        if let Some(&o) = env().twinned.get(&c) {
        if let Some(&r) = self.k.field_proof.get(&(s, i)) { return r }
        if let Some(&r) = self.k.leq.get(&key) { return r }
        if let Some(&r) = self.k.less.fits.get(&t) { return r }
        if let Some(&r) = self.k.shut.fits.get(&t) { return r }
        if let Some(&r) = self.k.values.get(&f) { return r }
        if let Some(&t) = self.atom_of.get(&c) { return t }
        if let Some(&t) = self.k.types.get(&(c, ls)) { return t }
        if let Some((c, b)) = self.head_const(h).and_then(|c| Some((c, boxed(c)?))) {
        if let Some((p, mk)) = law.major {
        if let Some(c) = find(&format!("Nat.{s}")) { ci[c as usize].op = op; ci[c as usize].marked |= op <= Op::ModCore && !shut(c) }
        if let Some(c) = find(s) { ci[c as usize] = CI { kind: CK::Quot, op: Op::None, eta, large: false, marked: true, clean: 0, n } }
        if let Some(Kind::Ctor { ind: _, .. }) = self.head_const(w).map(|c| &decl(c).kind) {
        if let Some(r) = m.get(key) { return r }
        if let Some(r) = self.cached(2, e) { return r }
        if let Some(r) = self.cached(which, e) { return r }
        if let Some(r) = self.known_eq(a, b) { return r }
        if let Some(r) = self.quick(t, s) { return r }
        if let Some(r) = self.rat_step(e, c) { return Some(r) }
        if let Sort(_) = self.n(b) { return 1 }
        if let Sort(l) = self.n(s) { return l }
        if let Sort(l) = self.n(s) { return l }
        if let Sort(l) = self.n(w) { l } else { crate::fail!("sort", "{}", self.show(w, 4)) }
        if let Str(s) = self.n(w) { w = self.str_ctor(s); w = self.whnf_part(w) }
        if let Var(k) = node.n {
        if let Var(k) = self.n(e) { if (k as usize) < xs.len() { return xs[xs.len() - 1 - k as usize] } }
        if limit != 0 && limit <= mine { return Some(f(self)) }
        if long && !closed { if let Some(r) = self.nat_op(e, op) { if r == NO { self.drop_to(m) } return (r != NO).then_some(r) } }
        if long && !cmp && op != Op::Add && matches!(self.n(p), Nat(i) if self.nats[i as usize].approx() > 100_000.0) { self.drop_to(m); return None }
        if long && self.k.mode & SOFT != 0 && self.quiet(|c| c.in_mode(0, |c| c.nat_op(e, op))).is_some() {
        if m.0 == s && m.1 == t { return m.2 }
        if matches!(op, Op::Pow | Op::Shl | Op::PowN | Op::ShlN) && y.small().is_none_or(|n| n > 1 << 24) { self.drop_to(m); return None }
        if matches!(self.n(t), Sort(_) | Pi(..) | Nat(_)) || matches!(self.n(s), Sort(_) | Pi(..) | Nat(_)) { return false }
        if mi >= n { return None }
        if mode != 0 && (r.0 == 0 || !self.fits(r.1)) { r = self.side().get(&(which << 2 | mode & 3, e)).copied().unwrap_or((0, 0)) }
        if mode & LESS == 0 { return true }
        if mode == 0 { self.k.whnf[which as usize].set(e, (r + 1, t)) } else { self.side().insert((which << 2 | mode & 3, e), (r + 1, t)); }
        if n != 2 || !matches!(self.n(h), Const(c, _) if c == known().eager) { return self.defeq(dom, t) }
        if n > 0 && n == n2 && !matches!(self.n(f), Proj(..)) {
        if n >= self.n { return }
        if n.bit == 0 {
        if n.bit == 0 {
        if native(op) {
        if node.loose <= d { return e }
        if r != 0 { return r - 1 }
        if r != 0 { return r == 2 }
        if r != 0 { self.push(t); self.k.proofs = self.union(self.k.proofs, p); return r - 1 }
        if r { let t = self.squash(m); self.k.eq.insert(key, t); } else {
        if r.0 == 0 { return None }
        if s == 0 { return t }
        if s == known().int && !self.opens_int() { return false }
        if s == t || t == 0 { return s }
        if self.hard[t as usize] & 16 == 0 { return }
        if self.hard_kinds(t) != 1 << Hard::BigNat as u8 { return None }
        if self.head_n(a) == self.head_n(b) { Some((a, b)) } else { self.drop_to(m); None }
        if self.is_hard(t) && self.k.mode == 0 && !self.k.soft_no.contains(&key) {
        if self.is_proof(e) { return true }
        if self.is_proof(t) {
        if self.k.infer.get(e) == 0 { self.k.infer.set(e, r + 1) }
        if self.k.minimize && self.k.sets.hard[t as usize] == 16 && self.k.mode == 0 && self.k.least.insert(key) {
        if self.k.mod_trace[case] == 0 {
        if self.k.mode & LESS != 0 && !free(c) && !self.allowed(c) && boxed(c).is_none_or(|b| b.unwrap != c) { return None }
        if self.k.mode & LESS != 0 && !free(c) && !self.allowed(c) { return false }
        if self.k.mode & OPEN != 0 && !self.is_proof(x) { self.in_mode(0, |c| c.whnf(x)) } else { self.whnf(x) }
        if self.k.mode & SOFT != 0 { return false }
        if self.k.mode & SOFT != 0 || matches!(self.n(x), Const(..)) { return None }
        if self.k.mode & SOFT != 0 || xs.len() < law.args { return None }
        if self.k.mode & SOFT == 0 || self.level(e) > 0 || !self.head_const(e).is_some_and(|c| ci(c).op != Op::None && ci(c).op <= Op::Ble) { return false }
        if self.k.mode == 0 && self.unboxes(t) && !self.k.shut.no.contains(&key) {
        if self.k.steps & 63 == 0 { deep() }
        if self.k.steps > self.k.limit && self.k.limit != 0 { std::panic::resume_unwind(Box::new(Fail { kind: "steps", msg: String::new() })) }
        if self.level(e) < base { return e }
        if self.loose(a) == 0 { return a }
        if self.made(ind, h) { if self.k.mode & SOFT != 0 { return false } self.hard(Hard::Other) }
        if self.mark() > m && self.is_proof(x) { let p = self.take(m); self.k.proofs = self.union(self.k.proofs, p) }
        if self.mark() > m2 { self.squash(m2); }
        if self.memo.len() < (1 << 15).min(self.nodes.len() * 2) { self.memo = vec![(0, 0, 0); (self.memo.len() * 8).max(512)] }
        if self.n < 16 { self.a[self.n] = x } else { if self.n == 16 { self.v.extend_from_slice(&self.a) } self.v.push(x) }
        if self.n > 16 { if n <= 16 { self.a.copy_from_slice(&self.v[..16]); self.v.clear() } else { self.v.truncate(n) } }
        if self.slots.is_empty() || self.gen > u32::MAX - 64 { self.slots = vec![(0, 0, 0); 256]; self.gen = 0 }
        if self.slots.len() <= self.mask { self.slots.resize(self.mask + 1, (0, 0, 0)) }
        if self.union(t, h) != t { return None }
        if self.used * 2 > self.mask { self.grow() }
        if t == 0 { return }
        if t == k { self.nodes.push(n); self.hard.push(hard) }
        if x == y { return true }
        if xs.is_empty() || self.loose(e) == 0 { return e }
        if xs.len() != env().binders(decl(c).ty).len() { return None }
        if xs.len() != ind.params + ind.indices || ind.ctors.len() != 1 { crate::fail!("proj", "{}", self.show(t, 4)) }
        if xs.len() < ind.params || written && ys.len() != ind.params + fields { return false }
        if xs.len() == ys.len() && (0..xs.len()).all(|i| if i < params || indices.contains(&i) { self.implied(xs[i], ys[i]) } else { self.deq(xs[i], ys[i]) }) { return true }
        k.trail.clear(); k.steps = 0; k.limit = limit; k.mode = 0; k.eager = false; k.proofs = 0
        l
        le(&x, &y) && le(&y, &x)
        let ((f, n), (g, n2)) = (self.head_n(tn), self.head_n(sn));
        let ((f, xs), (_, ys), m) = (self.args(t), self.args(s), self.mark());
        let (_, b) = self.open_pis(t, 1, usize::MAX);
        let (_, xs) = self.args(e);
        let (a, b) = (kind(self, t), kind(self, s));
        let (a, b) = (self.infer(t), self.infer(s));
        let (a, b) = (self.nodes[s as usize], self.nodes[t as usize]);
        let (b, s) = (self.kinst(b, &[x]), self.app(s, x));
        let (base, mut xs) = (self.level(t).max(self.level(s)) + 1, Args::new());
        let (c, d) = (self.head_const(t)?, self.head_const(s)?);
        let (cons, of_nat) = (self.call("List.cons", &[z], &[ch]), self.call("Char.ofNat", &[], &[]));
        let (ct, cs) = (self.is_ctor_app(tn), self.is_ctor_app(sn));
        let (ctor, written) = match self.n(g) { Const(c, _) if ci(c).kind == CK::Ctor => (c, true), _ if ci(s).eta && !self.made(s, h) => (ind.ctors[0], false), _ => return false };
        let (d, l) = (decl(c), self.ls(ls));
        let (d, l) = (decl(c), self.ls(ls));
        let (f, xs) = self.args(e);
        let (g, xs) = self.args(x);
        let (g, ys) = self.args(w);
        let (h, mode) = (self.k.sets.hard[t as usize], self.k.mode);
        let (h, mut rest, mut atoms) = (self.take(m), 0, vec![]);
        let (h, mut xs) = self.args(t);
        let (h, mut xs) = self.args(ty);
        let (h, n) = self.head_n(w);
        let (h, n) = self.head_n(x);
        let (h, xs) = self.args(e);
        let (h, xs) = self.args(s);
        let (k, kn, mode) = (ci(c), known(), self.k.mode);
        let (Kind::Def(..) | Kind::Thm(_) | Kind::Opaque(_)) = decl(c).kind else { return None };
        let (Kind::Def(v, _) | Kind::Thm(v) | Kind::Opaque(v)) = d.kind else { unreachable!() };
        let (kn, m, closed) = (known(), self.mark(), self.level(e) == 0 || self.k.eager);
        let (limit, mode, eager, mark) = (self.k.limit, self.k.mode, self.k.eager, self.mark());
        let (m, mut t) = (self.mark(), e);
        let (m, outer) = (self.mark(), std::mem::take(&mut self.k.proofs));
        let (m, s0) = (self.mark(), self.k.steps);
        let (mut lh, mut rh) = (self.height(*t), self.height(*s));
        let (mut n, mut h) = (0, e);
        let (mut params, mut indices) = (0, 0..0);
        let (mut t, key, budget) = (self.take(m), (a.min(b), a.max(b)), (self.k.steps - s0) * 2 + 20_000);
        let (mut tn, mut sn) = (self.whc(t, true), self.whc(s, true));
        let (mut x, mut y) = (vec![], vec![]);
        let (Pi(d, _), Lam(a, b)) = (self.n(ty), self.n(lam)) else { return false };
        let (Proj(s, i, _), Proj(s2, ..)) = (self.n(p), self.n(q)) else { unreachable!() };
        let (r, t, p) = self.k.checked.get(e);
        let (s, mut h) = (&mut *xs, e);
        let (s, t) = if s < t { (s, t) } else { (t, s) };
        let (s, t, a, b) = if a.bit >= b.bit { (s, t, a, b) } else { (t, s, b, a) };
        let (t, mode) = (self.squash(mark), self.k.mode);
        let (t, s) = (self.kinst(t, &xs), self.kinst(s, &xs));
        let (t2, s2) = (self.whc(tn, false), self.whc(sn, false));
        let (v, t) = self.value(h);
        let (x, y) = (pred(t), pred(s));
        let (x, y, eta) = match (view(self, t), view(self, s)) { (Some(k), None) => (t, s, k), (None, Some(k)) => (s, t, k), _ => return None };
        let (xs, _) = self.open_pis(t, 1, usize::MAX);
        let [a, b] = [(t, c), (s, d)].map(|(e, k)| if alias(k) { self.unfold(e, self.head(e)) } else { e });
        let a = self.atoms.len();
        let alias = |c: Name| ci(c).eta && matches!(ci(c).kind, CK::Other | CK::Law);
        let App(_, a) = self.n(w) else { unreachable!() };
        let App(f, _) = self.n(e) else { return None };
        let App(f, a) = self.n(g) else { return None };
        let App(f, a) = self.n(g) else { return None };
        let App(g, _) = self.n(f) else { return None };
        let App(g, b) = self.n(e) else { return None };
        let App(g, b) = self.n(e) else { return None };
        let at = ((k.n >> 16) + i) as usize;
        let b = boxed(c).filter(|b| b.wrap == c && xs.len() == b.n + 1 && self.head_const(y) != Some(c))?;
        let b = self.infer(s);
        let c = known().int_rec;
        let c = known().int_rec;
        let c = self.head_const(h)?;
        let ch = self.call("Char", &[], &[]);
        let cmp = matches!(op, Op::Beq | Op::Ble);
        let Const(..) = self.n(f) else { return None };
        let Const(_, ls) = self.n(h) else { return false };
        let Const(c, _) = self.n(h) else { return false };
        let Const(c, _) = self.n(h) else { return None };
        let Const(c, _) = self.n(h) else { return None };
        let Const(c, _) = self.n(h) else { unreachable!() };
        let Const(c, ls) = self.n(f) else { unreachable!() };
        let Const(c, ls) = self.n(f) else { unreachable!() };
        let Const(c, ls) = self.n(g) else { return None };
        let Const(s, ls) = self.n(h) else { crate::fail!("proj", "{}", self.show(t, 4)) };
        let Const(s, ls) = self.n(h) else { return false };
        let d = decl(c);
        let f = self.const0(known().of_list);
        let f = self.konst(c, &[one]);
        let f = self.mk(Const(c, ls));
        let fields = (ci(ctor).n & 0xffff) as usize;
        let first = rec.params + rec.motives + rec.minors;
        let h = ((s as u64 * 0x9e37_79b9 + t as u64).wrapping_mul(0xf135_7aea_2e62_a9c5) >> 49) as usize & (self.memo.len() - 1);
        let h = h & (self.memo.len() - 1);
        let h = if prefix == 0 { (bits & 15) as u8 } else { 0 } | ((bits & self.shut[prefix as usize] != 0) as u8) << 4;
        let h = match self.n(e) {
        let h = self.const0(thm);
        let h = self.hard[l as usize] | self.hard[r as usize];
        let h = self.head(e);
        let h = self.head(e);
        let i = self.slot(k);
        let k = &mut self.k;
        let k = &mut self.k;
        let k = ci(c);
        let k = ci(c);
        let k = ci(c);
        let k = self.nodes.len() as T;
        let key = (a.min(b), a.max(b));
        let key = (a.min(b), a.max(b));
        let key = (a.min(b), a.max(b));
        let key = (e as u64) << 32 | d as u64;
        let kind = |c: &Cx, e: E| match c.n(e) {
        let Kind::Ctor { ind, .. } = decl(c).kind else { unreachable!() };
        let Kind::Ind(ind) = &decl(c).kind else { unreachable!() };
        let Kind::Ind(ind) = &decl(s).kind else { crate::fail!("proj", "{}", self.show(t, 4)) };
        let Kind::Ind(ind) = &decl(s).kind else { crate::fail!("proj", "{}", show(s)) };
        let Kind::Ind(ind) = &decl(s).kind else { return false };
        let Kind::Rec(rec) = &d.kind else { unreachable!() };
        let kn = known();
        let kn = known();
        let l = &mut self.k.less;
        let l = self.in_mode(0, |c| c.ensure_sort(s));
        let l = self.sides(eta, &[y]).0;
        let l = self.sort_of(b);
        let lams = xs.iter().any(|&x| matches!(self.n(x), Lam(..)));
        let later = std::mem::take(&mut self.k.later);
        let law = env().laws[&c];
        let le = |x: &[(Name, u32)], y: &[(Name, u32)]| x.iter().all(|&(p, i)| y.iter().any(|&(q, j)|
        let ls = self.generic(c);
        let ls = self.generic(s);
        let ls = self.ls(ls);
        let m = 1 << (31 - (a.prefix ^ b.prefix).leading_zeros());
        let m = self.mark();
        let m = self.mark();
        let m = self.mark();
        let m = self.mark();
        let m = self.mark();
        let m = self.mark();
        let m = self.mark();
        let m = self.mark();
        let m = self.mark();
        let m = self.mark();
        let m = self.mark();
        let m = self.mark();
        let m = self.memo[h];
        let m2 = self.mark();
        let major = xs[mi];
        let mask = |k: u32, m: u32| (k | (m - 1)) & !m;
        let mi = rec.major();
        let mine = self.k.steps + steps;
        let mode = self.k.mode & !OPEN;
        let mode = self.k.mode;
        let mut atoms = vec![];
        let mut b = t;
        let mut i = (k.wrapping_mul(0xf135_7aea_2e62_a9c5) >> 32) as usize & self.mask;
        let mut m = self.memo();
        let mut m = self.memo();
        let mut of = |i: Name| { r.large = large(i); r.eta = r.large && ind(i).is_some_and(|i| i.structure_like()) };
        let mut pred = |e: E| match self.n(e) { App(_, x) => x, Nat(i) => { let p = self.nats[i as usize].pred().unwrap(); self.nat(p) } _ => unreachable!() };
        let mut q = NO;
        let mut r = CI { kind: CK::Other, op: Op::None, eta: false, large: false, marked: false, clean: 0, n: 0 };
        let mut r = if mode & OPEN == 0 { self.k.whnf[which as usize].get(e) } else { (0, 0) };
        let mut r = Needs::default();
        let mut r = self.call("List.nil", &[z], &[ch]);
        let mut r = self.const_type(ind.ctors[0], ls);
        let mut r = vec![];
        let mut t = 0;
        let mut t = self.const_type(ctor, ls);
        let mut t = self.import(d.ty, &d.levels, &l);
        let mut t = self.infer(h);
        let mut t = self.kabstr(t, base, lams.len() as u32);
        let mut w = if cheap { self.whc(x, true) } else { self.whnf_part(x) };
        let mut w = self.import(v, &d.levels, &l);
        let mut w = w;
        let mut xs = Args::new();
        let mut xs = Args::zeros(n);
        let mut ys = Args::new();
        let mut ys = xs[..law.args].to_vec();
        let n = self.head_n(e).1;
        let n = self.lss[a as usize].len();
        let n = self.nat_val(w)?;
        let n = self.nodes[t as usize];
        let n = self.nodes[t as usize];
        let next = match self.n(h) {
        let node = self.nodes[e as usize];
        let old = std::mem::replace(&mut self.k.eager, true);
        let old = std::mem::replace(&mut self.k.mode, mode);
        let old: Vec<_> = self.slots[..=self.mask].iter().filter(|s| s.1 == self.gen).copied().collect();
        let one = self.lsucc(z);
        let one = |c: &mut Cx, k: Name, x: E| { let k = c.const0(k); c.app(k, x) };
        let p = self.k.proofs;
        let params = (k.n >> 16) as usize;
        let Pi(a, _) = self.n(r) else { crate::fail!("proj", "{}", show(s)) };
        let Proj(..) = self.n(self.head(e)) else { return None };
        let r = (w, self.unfold_trace(f));
        let r = f(self);
        let r = go(self, e, base, n, 0, &mut m);
        let r = match next { Some(r) => self.whc(r, cheap), None => { self.drop_to(m); e } };
        let r = match node.n {
        let r = match op {
        let r = match self.n(e) {
        let r = match self.n(h) {
        let r = self.core(a, b);
        let r = self.defeq(dom, t);
        let r = self.field_of(w, i)?;
        let r = self.in_mode(0, |c| c.deq(a, b));
        let r = self.in_mode(0, |c| c.infer_new_term(e));
        let r = self.k.infer.get(e);
        let r = self.k.proof.get(h);
        let r = self.ki(e, xs, 0, lams, &mut m);
        let r = self.level_eq_at(a, b, &mut vec![]);
        let r = self.merge(s, t);
        let r = self.needs(t).unfold.into_iter().any(|e| boxed(self.head_const(e).unwrap()).is_some());
        let r = self.shut_names(t).iter().all(|&c| self.allowed(c));
        let r = self.sides(law.thm, &ys).1;
        let r = self.whc(e, false);
        let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| f(self)));
        let rhs = match self.k.rules.get(&(f, rule.ctor)) {
        let rule;
        let s = self.infer(t);
        let sides = |n: TN| ((n.bits >> 32) as T, n.bits as T);
        let Some((p, mut long)) = self.nat_shape(if cmp { a } else { b }) else { self.drop_to(m); return None };
        let Some((y, x)) = self.nat_val(b).and_then(|y| Some((y, self.nat_val(a)?))) else { self.drop_to(m); return None };
        let Some(mut c) = self.head_const(ty) else { return false };
        let t = *self.table.entry(n).or_insert(k);
        let t = if op == Op::Mod { self.mod_trace(f, if x.is_zero() { 0 } else if y.le(&x) { 1 } else { 2 }) } else { self.unfold_trace(f) };
        let t = self.atom(a as u32);
        let t = self.check(x);
        let t = self.const_type(c, ls);
        let t = self.const_type(ind.ctors[0], ls);
        let t = self.head_beta(t);
        let t = self.kinst(t, ys);
        let t = self.squash(m);
        let t = self.take(m);
        let t = self.unfold_trace(f);
        let t = self.unfold_trace(f);
        let t = self.unfold_trace(h);
        let two = |c: &mut Cx, k: Name, x: E, y: E| { let k = c.const0(k); c.apps(k, &[x, y]) };
        let ty = self.infer(s);
        let ty = self.infer(t);
        let ty = self.quiet(|c| c.in_mode(0, |c| c.whnf(ty)));
        let ty = self.whnf(ty);
        let ty = self.whnf(ty);
        let u = self.apps(u, &xs[..b.n]);
        let u = self.kbeta(v, &ys);
        let u = self.mk(Const(b.unwrap, ls));
        let v = self.value(h).0;
        let view = |c: &Cx, e: E| c.head_const(e).and_then(|k| env().views.get(&k).copied());
        let w = self.whnf(e);
        let w = self.whnf(e);
        let w = self.whnf(e);
        let w = self.whnf(e);
        let w = self.whnf(s);
        let w = self.whnf(t);
        let which = !cheap as u8;
        let x = self.local(self.level(lam).max(self.level(s)) + 1, a, 0);
        let xs = self.args(e).1;
        let xs = self.args(t).1;
        let ys = self.bounded(100_000, |c| c.in_mode(mode, |c| xs.iter().map(|&x| c.numeral(x)).collect::<Option<Vec<E>>>()))??;
        let z = self.lzero();
        let z = self.lzero();
        loop {
        loop {
        loop {
        loop {
        loop { let s = &self.slots[i]; if s.1 != self.gen || s.0 == k { return i } i = (i + 1) & self.mask }
        loop { match self.lazy_step(&mut x, &mut y) { Step::Yes => return true, Step::Go => {} _ => break } }
        m.set(key, r);
        match (self.field_of(x, i), self.field_of(y, i)) {
        match (self.n(f), self.n(g)) {
        match (self.n(t), self.n(s)) {
        match ci(c).kind { CK::Thm => return 2, CK::Ind => return 1, _ => {} }
        match d.as_ref().map(|d| (d.name, &d.kind)) {
        match r {
        match self.k.eq.get(&key).copied() {
        match self.known_eq(*t, *s).or_else(|| self.quick(*t, *s)) { Some(true) => Step::Yes, Some(false) => Step::No, None => Step::Go }
        match self.ln(l) {
        match self.n(e) {
        match self.n(e) {
        match self.n(e) {
        match self.n(g) { Const(c, _) if ci(c).op != Op::None => self.nat_op(e, ci(c).op).filter(|&r| r != NO), _ => None }
        match self.n(h) {
        match self.n(t) {
        match self.n(w) {
        match self.n(w) {
        n == self.lss[b as usize].len() && (0..n).all(|i| { let (x, y) = (self.lss[a as usize][i], self.lss[b as usize][i]); self.level_eq(x, y) })
        of_list: f("String.ofList"), quot_mk: f("Quot.mk"), acc: f("Acc"), eager: f("eagerReduce"),
        Ok(())
        Op::Add | Op::Sub => y,
        Op::Beq | Op::Ble | Op::Mod => x.min(y) / 10.0,
        Op::Mul => (x + 1.0) * y,
        Op::Pow => x.powf(y) + y,
        Op::Shl => x * 2f64.powf(y) + y,
        Op::Shr => y,
        r
        r
        r
        r
        r
        r
        r
        r
        r
        r
        r
        r
        r
        r
        r
        r
        r
        r
        r
        r.sort_unstable(); r.dedup();
        self.0[e as usize] = x
        self.app(f, r)
        self.atom_of.insert(c, t);
        self.atoms.push(c);
        self.deq(b, s)
        self.deq(t, s)
        self.drop_to(m);
        self.drop_to(m);
        self.drop_to(m);
        self.drop_to(m);
        self.drop_to(m);
        self.gen += 1;
        self.gen += 1; self.mask = 255; self.used = 0
        self.hard(Hard::Other);
        self.hard(Hard::Other);
        self.hard_kinds(t) & 1 << Hard::BigNat as u8 != 0
        self.implied(ty, b)
        self.in_mode(0, |c| c.opens_int());
        self.in_mode(0, |c| { let w = c.whnf(e); if c.head_const(w) == Some(known().succ) { c.nat_val(w); } });
        self.k.checked.set(e, (r + 1, t, p));
        self.k.const_proof.insert(c, 1);
        self.k.cost += nat_cost(op, &x, &y);
        self.k.eager = old;
        self.k.field_proof[&(s, i)]
        self.k.infer.set(e, r + 1);
        self.k.leq.insert(key, r);
        self.k.less.fits.insert(t, r);
        self.k.limit = limit;
        self.k.limit = mine;
        self.k.memos.push(m);
        self.k.memos.push(m);
        self.k.mod_trace[case]
        self.k.mode = old;
        self.k.proof.set(h, 1 + r as u8);
        self.k.proofs = self.union(outer, p);
        self.k.sets.each(t, &mut |a| atoms.push(a));
        self.k.sets.each(t, &mut |a| atoms.push(a));
        self.k.sets.each(t, &mut |a| if a < 4 { r.hard.push(HARDS[a as usize]) } else if a > 6 { r.unfold.push(self.k.sets.atoms[a as usize]) });
        self.k.sets.each_shut(t, &mut |e| if let Const(c, _) = self.n(e) { r.push(c) });
        self.k.shut.fits.insert(t, r);
        self.k.steps += 1;
        self.k.types.insert((c, ls), t);
        self.k.types.insert((c, ls), ty);
        self.k.values.insert(f, (val, t));
        self.k.values.insert(f, r);
        self.kbeta(v, &xs)
        self.kinst(a, &xs)
        self.kinst(e, &xs)
        self.last_resort(tn, sn)
        self.level_class(l)
        self.mask = self.mask * 4 + 3;
        self.memo[h] = (s, t, r);
        self.mk(TN { bits, prefix, bit: 0 }, h)
        self.mk(TN { bits: (l as u64) << 32 | r as u64, prefix, bit }, h)
        self.n += 1
        self.n = n
        self.push(r.1);
        self.push(t);
        self.push(t);
        self.push(t);
        self.push(t);
        self.push(t);
        self.quiet(|c| c.bounded(steps, |c| c.in_mode(SOFT | LESS, f)))
        self.quiet(|c| c.in_mode(0, |c| { let w = c.whnf(u); if matches!(c.n(w), Const(k, _) if k == known().tt || k == known().ff) { Some(w) } else { c.numeral(w) } }))
        self.save(2, e, t, m)
        self.save(which, e, r, m)
        self.shut[a >> 6] |= (!marked as u64) << (a & 63);
        self.slots[i] = (k, self.gen, r);
        self.tick();
        self.tick();
        self.tick();
        self.tick();
        self.tick();
        self.used += 1;
        Sets { nodes: vec![TN::default()], hard: vec![0], table: Map::default(), memo: vec![], atoms: vec![0; 7], atom_of: Map::default(), shut: vec![0] }
        Some((xs[b.n], self.app(u, y)))
        Some(a)
        Some(atoms.into_iter().filter(|&a| a > 3).fold(0, |r, a| { let a = self.k.sets.atom(a); self.union(r, a) }))
        Some(match op {
        Some(r)
        Some(r.0 - 1)
        Some(rest)
        Some(self.deq(x, y))
        Some(self.eq_args(l, x))
        Some(self.kbeta(r, &xs[law.args..]))
        Some(self.kbeta(rhs, &ys))
        Some(self.nat(n))
        Some(self.nat(r))
        Some(self.unfold(e, h))
        Some(self.value(f).0)
        t
        t
        t
        t
        t
        t = self.refold(c, d.ty, t, "statement: Quot.rec folded");
        true
        true
        true
        w = self.refold(c, v, w, "body: Quot.rec folded");
        while k.trail.len() > mark { let s = k.trail.pop().unwrap(); t = k.sets.union(t, s) }
        while let (Lam(a, b), Lam(c, d)) | (Pi(a, b), Pi(c, d)) = (self.n(t), self.n(s)) {
        while let App(f, _) = self.n(h) { n += 1; h = f }
        while let App(f, x) = self.n(h) { n -= 1; s[n] = x; h = f }
        while let Let(_, v, b) = self.n(e) { let v = self.kinst(v, &xs); xs.push(v); e = b }
        while let Pi(_, r) = self.n(b) { b = r }
        x = self.whc(x, true); y = self.whc(y, true);
        xs.truncate(ind.params);
        xs.truncate(ind.params);
        ys.extend(&xs[..first]);
        ys.extend(&xs[mi + 1..]);
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        } else if op > Op::Mod { self.drop_to(m); return None }
        } else if rec.k {
        } else if self.unit_like(tn, sn) { return true }
        } else {
        } else { self.each((n.bits >> 32) as T, f); self.each(n.bits as T, f) }
        } else { self.each_shut((n.bits >> 32) as T, f); self.each_shut(n.bits as T, f) }
        } }
        } } }
        })
        };
        };
        };
        };
        };
        };
        };
        };
    #[cold] fn grow(&mut self) {
    #[inline]
    #[inline] fn allowed(&self, c: Name) -> bool { if self.k.less.types { !shut_type(c) } else if self.k.less.deny { !sealed(c) } else { self.k.less.allow.contains(&c) } }
    #[inline] fn fits(&mut self, t: T) -> bool {
    #[inline] fn get(&self, e: u32) -> X { match self.0.get(e as usize) { Some(&x) => x, None => X::default() } }
    #[inline] fn set(&mut self, e: u32, x: X) {
    #[inline] fn slot(&self, k: u64) -> usize {
    #[inline] fn zeros(n: usize) -> Args { Args { n, a: [0; 16], v: if n > 16 { vec![0; n] } else { Vec::new() } } }
    #[inline] pub fn is_hard(&self, t: T) -> bool { self.k.sets.hard[t as usize] & 15 != 0 }
    #[inline] pub fn mark(&self) -> usize { self.k.trail.len() }
    #[inline] pub fn new() -> Args { Args { n: 0, a: [0; 16], v: Vec::new() } }
    #[inline] pub fn push(&mut self, t: T) { if t != 0 { self.k.trail.push(t) } }
    #[inline] pub fn push(&mut self, x: E) {
    #[inline] pub fn take(&mut self, mark: usize) -> T {
    #[inline] pub(crate) fn args(&self, e: E) -> (E, Args) {
    #[inline] pub(crate) fn cached(&mut self, which: u8, e: E) -> Option<E> {
    #[inline] pub(crate) fn drop_to(&mut self, mark: usize) { self.k.trail.truncate(mark) }
    #[inline] pub(crate) fn get(&self, k: u64) -> Option<E> { let s = &self.slots[self.slot(k)]; (s.1 == self.gen).then_some(s.2) }
    #[inline] pub(crate) fn head_n(&self, mut e: E) -> (E, usize) { let mut n = 0; while let App(f, _) = self.n(e) { n += 1; e = f } (e, n) }
    #[inline] pub(crate) fn height(&self, e: E) -> Option<(E, CI)> {
    #[inline] pub(crate) fn in_mode<R>(&mut self, mode: u8, f: impl FnOnce(&mut Cx) -> R) -> R {
    #[inline] pub(crate) fn known_eq(&mut self, a: E, b: E) -> Option<bool> {
    #[inline] pub(crate) fn save(&mut self, which: u8, e: E, r: E, mark: usize) -> E {
    #[inline] pub(crate) fn set(&mut self, k: u64, r: E) {
    #[inline] pub(crate) fn side(&mut self) -> &mut Map<(u8, E), (E, T)> { if self.k.mode & LESS != 0 { &mut self.k.less.side } else if self.k.mode & (SOFT | SHUT) == SHUT { &mut self.k.shut.side } else { &mut self.k.side } }
    #[inline] pub(crate) fn squash(&mut self, mark: usize) -> T { let t = self.take(mark); self.push(t); t }
    #[inline] pub(crate) fn tick(&mut self) {
    // Constants
    // Conversion
    // Levels
    // Reduction
    // Terms
    // Types
    /// 0: none.
    /// 1: data at all levels, 2: a proof at all levels, 3: by the levels.
    /// A closed operation that two different heads unfold to: antt may compute it before it sees that the two agree.
    /// A definition that the environment lacks, at these levels.
    /// A function is a proof exactly if its values are, so the head decides.
    /// An equation that antt's typed conversion does not ask for: it follows from the two sides having one type. No trace.
    /// An operation of base's own ℤ. 1: it has Lean's body; 2: that holds at a constructor; 3: it computes at numerals. Elsewhere Lean's body is a law.
    /// As abstr, for locals at the levels base, base + 1, …, above all others in e.
    /// As beta, for closed terms.
    /// As inst, for closed xs.
    /// Before a declaration: an empty trail, no steps yet, this limit.
    /// Bit k for Hard kind k.
    /// By leaf: the atoms that are not open by their kind. A set that has one has bit 4 in hard.
    /// Checks a term whole, as Lean's kernel does, and gives its type. What the proofs among the arguments need
    /// Def: open in antt by its kind, so an unfolding costs nothing.
    /// Def: the higher unfolds first. Ctor: parameters << 16 | fields. Quot: the place of the major.
    /// defeq tries to do without each definition that is not open by its kind.
    /// Eq.rec computes between two such trees.
    /// Equal by soft steps, within so many, over what is allowed. No trace.
    /// f with at most so many steps more; None if it runs out.
    /// f with no hard step, and with nothing unfolded but what is open everywhere.
    /// Field i of a constructor's application.
    /// From now on 'cheaply' unfolds these, beside what is open.
    /// goes to k.proofs.
    /// h is the structure s, its constructor or its recursor, at levels where s has a twin without η.
    /// If t computes on a sealed ℤ: the rest of t.
    /// Ind, Ctor and Rec: large elimination.
    /// Ind, Ctor and Rec: the type is a structure with η. Quot: Lean has a body. Law and Other: a reducible definition, shut for its laws.
    /// Lean's own body of what base makes primitive.
    /// Literal operations are tried on open terms too.
    /// Notes that a step computes on ℤ; false if it may not.
    /// O(1).
    /// One of t and s is made by a constructor that is a definition now: η is a hard step.
    /// One step of an operation that base defines by clauses.
    /// Proofs with the casts of boxed types put in.
    /// Runs f and drops its trace.
    /// s is a constructor's application.
    /// Some(NO): a hard step, not taken.
    /// t : Prop. No trace.
    /// t and s under one head, if they have it once the reducible definitions that are kept shut for their laws unfold.
    /// t as a Π: t itself if it is one, else by whnf. Traced.
    /// t unfolds a boxed type or its casts.
    /// t with no hard step, if its hard steps are operations that antt can bear in unary (a million steps each).
    /// Takes what was pushed since the mark off the trail, as one trace.
    /// The arguments of two applications, pairwise.
    /// The atoms that are not open by their kind.
    /// The definitions in t that are open neither by their kind nor by need.
    /// The head and its CI, if it unfolds.
    /// The level as a maximum of parameter + k, where cases says which parameters are zero (false) or not; else a parameter to split on.
    /// The level l of a term that reduces to Sort l. Traced.
    /// The level l with t : Sort l. No trace.
    /// The literal that e reduces to.
    /// The numeral, of ℕ or of ℤ, that e reduces to.
    /// The obligation of an argument x of type t against a domain: eager if x is under eagerReduce.
    /// The projections p of x and q of y: unfolds x and y only until they agree or show their fields.
    /// The statement with the lets in its conclusion substituted, down through ∀ ∃ ∧ ∨ ↔ ¬, so that the conclusion shows its shape.
    /// The step of an operation of base's ℤ, where antt takes it.
    /// The trace of one unfolding of a Const node.
    /// The two sides of a law at ys.
    /// The type of a constant at levels.
    /// The type of field i of x, whose type t is the structure in whnf.
    /// The type, with no checks and no trace.
    /// The unary cost of the operations that were computed.
    /// The value of a definition, theorem or opaque constant at levels.
    /// Unfolds the head h of e, or computes an operation on ℕ. None: it is stuck.
    /// What Lean's body of Nat.mod unfolds on a numeral: zero, at least the modulus, below it.
    /// What the proofs inside a checked term have needed (check only).
    /// What the successful steps so far have needed. A failed attempt leaves it as it was.
    /// Where the first path takes a hard step, looks for one that takes none.
    /// Whether a path with this trace may be taken in the present mode.
    /// Whether e : ty reduces to a closed tree of constructors and literals; proofs are skipped. Traced, with the types:
    /// whnf of a number: None if stuck, NO if zero, else the predecessor; and whether it is a long literal.
    /// whnf of a part, with theorems open only if the part is a proof.
    /// whnf_core with cheap projections, whnf_core, whnf
    /// x is wrap a, and y is not written so: a, and the field of y.
    Add, Sub, Mul, Pow, Shl, Shr, Beq, Ble, /// native at numerals, else stuck
    ALL[c as usize]
    args_no: Set<(u8, E, E)>,
    carried: Map<E, E>,
    checked: Dense<(E, T, T)>,
    const_proof: Map<Name, u8>,
    deny: bool, /** all but the sealed types and the casts */ types: bool, allow: Vec<Name>, fits: Map<T, bool>, side: Map<(u8, E), (E, T)>, no: Set<(E, E)>, args_no: Set<(E, E)> }
    Div, AddN, SubN, MulN, PowN, ShlN, ShrN, BeqN, BleN, ModCore, /// antt runs Lean's body
    eq: Map<(E, E), T>,
    field_proof: Map<(Name, u32), u8>,
    fn atom(&mut self, a: u32) -> T { self.leaf(a >> 6, 1 << (a & 63)) }
    fn branch(&mut self, prefix: u32, bit: u32, l: T, r: T) -> T {
    fn by_law(&mut self, e: E) -> Option<E> {
    fn dear(&mut self, e: E) -> bool {
    fn default() -> Sets {
    fn each(&self, t: T, f: &mut impl FnMut(u32)) {
    fn each_shut(&self, t: T, f: &mut impl FnMut(E)) {
    fn eq_view(&mut self, t: E, s: E) -> Option<bool> {
    fn leaf(&mut self, prefix: u32, bits: u64) -> T {
    fn merge(&mut self, s: T, t: T) -> T {
    fn mk(&mut self, n: TN, hard: u8) -> T {
    fn numeral(&mut self, e: E) -> Option<E> {
    fn on_int(&mut self, e: E, h: E, clean: u8) -> Option<E> {
    fn opens_int(&mut self) -> bool {
    fn start(&mut self) {
    fn unfold(&mut self, c: E, marked: bool) -> T {
    fn union(&mut self, s: T, t: T) -> T {
    fn without_lets(&mut self, t: E) -> E {
    for &c in env.views.keys() { ci[c as usize].kind = CK::Other }
    for &c in env.views.keys().chain(env.laws.keys()) { ci[c as usize].eta = decl(c).red == Red::Reducible && matches!(decl(c).kind, Kind::Def(..)) }
    for (&c, &k) in &env.clean {
    for (&c, l) in &env.laws { ci[c as usize] = CI { kind: CK::Law, op: Op::None, eta: false, large: false, marked: true, clean: 0, n: if l.major.is_some() { u32::MAX - 1 } else { 1 } } }
    for (s, n, eta) in [("Quot.lift", 5, false), ("Quot.ind", 4, false)].into_iter().chain(QUOT_PRIMS.map(|(s, n)| (s, n, true))) {
    for (s, op) in [("add", Op::Add), ("sub", Op::Sub), ("mul", Op::Mul), ("div", Op::Div), ("mod", Op::Mod), ("modCore", Op::ModCore), ("gcd", Op::Gcd), ("beq", Op::Beq), ("ble", Op::Ble),
    for (s, op) in crate::twin::OPS.iter().zip([Op::AddN, Op::SubN, Op::MulN, Op::PowN, Op::ShlN, Op::ShrN, Op::BeqN, Op::BleN]) {
    if !env.twin.is_empty() { for k in &mut ci { if k.op > Op::Mod { k.op = Op::None } } }
    if native(op) { return 0.0 }
    infer: Dense<E>,
    Known { int: f("Int"), int_rec: env.shut_rec.unwrap_or(u32::MAX), ci, nat: f("Nat"), string: f("String"), zero: f("Nat.zero"), succ: f("Nat.succ"), tt: f("Bool.true"), ff: f("Bool.false"),
    later: bool,
    Law }
    least: Set<(E, E)>,
    leq: Map<(L, L), bool>,
    less: Less,
    let (x, y) = (a.approx(), b.approx());
    let env = env();
    let f = |s| find(s).unwrap_or(u32::MAX);
    let ind = |c: Name| match env.decls[c as usize].as_ref().map(|d| &d.kind) { Some(Kind::Ind(i)) => Some(i), _ => None };
    let large = |c: Name| find(&format!("{}.rec", show(c))).is_some_and(|r| decl(r).levels.len() > decl(c).levels.len());
    let list = if std::env::var("TR_BOXED").as_deref() == Ok("") { "" } else { include_str!("../base/BOXED.txt") };
    let mut ci: Vec<CI> = env.decls.iter().map(|d| {
    list.lines().filter_map(|s| { let ty = find(s)?; Some(Boxed { ty, wrap: find(&format!("{s}.wrap")).filter(|c| env().casts.contains(c))?, unwrap: find(&format!("{s}.unwrap"))?, n: env().binders(decl(ty).ty).len() }) })
    match op {
    Mod, Gcd, Land, Lor, Xor }
    mod_trace: [T; 3],
    proof: Dense<u8>,
    pub clean: u8,
    pub cost: f64,
    pub eager: bool,
    pub eta: bool,
    pub fn allow(&mut self, names: Vec<Name>) { let l = &mut self.k.less; l.allow = names; l.fits.clear(); l.side.clear(); l.no.clear(); l.args_no.clear() }
    pub fn bearable(&mut self, t: T) -> Option<T> {
    pub fn begin(&mut self, limit: u64) {
    pub fn cheaply(&mut self, a: E, b: E, steps: u64) -> bool { a == b || self.quiet(|c| c.bounded(steps, |c| c.in_mode(SOFT | LESS, |c| c.deq(a, b)))) == Some(true) }
    pub fn check(&mut self, e: E) -> E {
    pub fn check_against(&mut self, x: E, d: E) {
    pub fn const_type(&mut self, c: Name, ls: Ls) -> E {
    pub fn const_value(&mut self, c: Name, ls: Ls) -> Option<E> {
    pub fn defeq(&mut self, a: E, b: E) -> bool {
    pub fn defeq_arg(&mut self, dom: E, t: E, x: E) -> bool {
    pub fn define(&mut self, f: E, ty: E, val: E) {
    pub fn deny(&mut self) { self.k.less.deny = true }
    pub fn deny_types(&mut self, on: bool) { self.allow(vec![]); self.k.less.types = on }
    pub fn ensure_pi(&mut self, t: E) -> (E, E) {
    pub fn ensure_sort(&mut self, s: E) -> L {
    pub fn extend(&mut self, xs: &[E]) { for &x in xs { self.push(x) } }
    pub fn field_type(&mut self, t: E, i: u32, x: E) -> E {
    pub fn ground(&mut self, e: E, ty: E, fuel: &mut u32) -> bool {
    pub fn hard_kinds(&self, t: T) -> u8 { self.k.sets.hard[t as usize] & 15 }
    pub fn hard_trace(&mut self, h: Hard) -> T { self.k.sets.atom(h as u32) }
    pub fn infer(&mut self, e: E) -> E {
    pub fn is_proof(&mut self, e: E) -> bool {
    pub fn is_prop(&mut self, t: E) -> bool { let l = self.sort_of(t); self.is_zero(l) }
    pub fn kbeta(&mut self, mut f: E, mut xs: &[E]) -> E {
    pub fn kinst(&mut self, e: E, xs: &[E]) -> E {
    pub fn level_eq(&mut self, a: L, b: L) -> bool {
    pub fn needs(&self, t: T) -> Needs {
    pub fn openly<R>(&mut self, steps: u64, f: impl FnOnce(&mut Cx) -> R) -> Option<R> {
    pub fn quiet<R>(&mut self, f: impl FnOnce(&mut Cx) -> R) -> R { let m = self.mark(); let r = f(self); self.k.trail.truncate(m); r }
    pub fn shut_names(&self, t: T) -> Vec<Name> {
    pub fn sort_of(&mut self, t: E) -> L {
    pub fn truncate(&mut self, n: usize) {
    pub fn unboxes(&mut self, t: T) -> bool {
    pub fn undeny(&mut self) { self.k.less.deny = false }
    pub fn unfold_trace(&mut self, c: E) -> T { let Const(d, _) = self.n(c) else { unreachable!() }; self.k.sets.unfold(c, free(d)) }
    pub fn union(&mut self, s: T, t: T) -> T { self.k.sets.union(s, t) }
    pub fn whnf(&mut self, e: E) -> E {
    pub fn whnf_core(&mut self, e: E) -> E { self.whc(e, false) }
    pub fn without_int(&mut self, t: T) -> Option<T> {
    pub int_rec: Name, pub ci: Vec<CI>, pub nat: Name, pub string: Name, pub zero: Name, pub succ: Name, pub tt: Name, pub ff: Name, pub of_list: Name, pub quot_mk: Name, pub acc: Name, pub eager: Name, pub add: Name, pub mul: Name, pub div: Name, pub pred: Name, pub eq: Name, pub big: f64 }
    pub kind: CK, pub op: Op,
    pub large: bool,
    pub limit: u64,
    pub marked: bool,
    pub minimize: bool,
    pub n: u32,
    pub proofs: T,
    pub steps: u64,
    pub trail: Vec<T>,
    pub(crate) fn bounded<R>(&mut self, steps: u64, f: impl FnOnce(&mut Cx) -> R) -> Option<R> {
    pub(crate) fn close_pis(&mut self, t: E, base: u32, lams: &[E]) -> E {
    pub(crate) fn const0(&mut self, c: Name) -> E { self.konst(c, &[]) }
    pub(crate) fn core(&mut self, t: E, s: E) -> bool {
    pub(crate) fn delta(&mut self, e: E, h: E, k: CI) -> Option<E> {
    pub(crate) fn deq(&mut self, a: E, b: E) -> bool {
    pub(crate) fn eq_args(&mut self, t: E, s: E) -> bool {
    pub(crate) fn eq_binders(&mut self, mut t: E, mut s: E) -> bool {
    pub(crate) fn eq_offset(&mut self, t: E, s: E) -> Option<bool> {
    pub(crate) fn eq_proj(&mut self, p: E, mut x: E, q: E, mut y: E) -> bool {
    pub(crate) fn eta(&mut self, lam: E, s: E) -> bool {
    pub(crate) fn eta_box(&mut self, x: E, y: E) -> Option<(E, E)> {
    pub(crate) fn eta_struct(&mut self, t: E, s: E) -> bool {
    pub(crate) fn field_class(&mut self, s: Name, i: u32) -> u8 {
    pub(crate) fn field_of(&self, w: E, i: u32) -> Option<E> {
    pub(crate) fn generic(&mut self, c: Name) -> Ls { let ls: Vec<L> = decl(c).levels.iter().map(|&p| self.lmk(LN::Param(p))).collect(); self.levels(&ls) }
    pub(crate) fn hard(&mut self, h: Hard) { let t = self.hard_trace(h); self.push(t) }
    pub(crate) fn implied(&mut self, a: E, b: E) -> bool {
    pub(crate) fn infer_new_term(&mut self, e: E) -> E {
    pub(crate) fn is_ctor_app(&self, w: E) -> bool { matches!(self.n(self.head(w)), Const(c, _) if ci(c).kind == CK::Ctor) }
    pub(crate) fn is_true(&self, e: E) -> bool { matches!(self.n(e), Const(c, _) if c == known().tt) }
    pub(crate) fn kabstr(&mut self, e: E, base: u32, n: u32) -> E {
    pub(crate) fn ki(&mut self, e: E, xs: &[E], d: u32, lams: bool, m: &mut Memo) -> E {
    pub(crate) fn last_resort(&mut self, t: E, s: E) -> bool {
    pub(crate) fn lazy_step(&mut self, t: &mut E, s: &mut E) -> Step {
    pub(crate) fn level_class(&self, l: L) -> u8 { if self.is_zero(l) { 2 } else if self.never_zero(l) { 1 } else { 3 } }
    pub(crate) fn level_eq_at(&self, a: L, b: L, cases: &mut Vec<(Name, bool)>) -> bool {
    pub(crate) fn level_terms(&self, l: L, k: u32, cases: &[(Name, bool)], out: &mut Vec<(Name, u32)>) -> Result<(), Name> {
    pub(crate) fn levels_eq(&mut self, a: Ls, b: Ls) -> bool {
    pub(crate) fn made(&mut self, s: Name, h: E) -> bool {
    pub(crate) fn may_unfold(&self, c: Name) -> bool { free(c) || self.allowed(c) }
    pub(crate) fn meet(&mut self, t: E, s: E) -> Option<(E, E)> {
    pub(crate) fn memo(&mut self) -> Memo { let mut m = self.k.memos.pop().unwrap_or_default(); m.start(); m }
    pub(crate) fn mod_trace(&mut self, f: E, case: usize) -> T {
    pub(crate) fn nat_op(&mut self, e: E, op: Op) -> Option<E> {
    pub(crate) fn nat_rule(&mut self, e: E, h: E, op: Op) -> Option<E> {
    pub(crate) fn nat_shape(&mut self, e: E) -> Option<(E, bool)> {
    pub(crate) fn nat_val(&mut self, e: E) -> Option<Big> {
    pub(crate) fn proof_class(&mut self, c: Name) -> u8 {
    pub(crate) fn quick(&mut self, t: E, s: E) -> Option<bool> {
    pub(crate) fn reduce_nat(&mut self, e: E) -> Option<E> {
    pub(crate) fn reduce_proj(&mut self, i: u32, x: E, cheap: bool) -> Option<E> {
    pub(crate) fn reduce_rec(&mut self, e: E, c: Name) -> Option<E> {
    pub(crate) fn sides(&mut self, thm: Name, ys: &[E]) -> (E, E) {
    pub(crate) fn str_ctor(&mut self, s: u32) -> E {
    pub(crate) fn unfold(&mut self, e: E, h: E) -> E {
    pub(crate) fn unfold_proj_app(&mut self, e: E) -> Option<E> {
    pub(crate) fn unit_like(&mut self, t: E, s: E) -> bool {
    pub(crate) fn value(&mut self, f: E) -> (E, T) {
    pub(crate) fn whc(&mut self, e: E, cheap: bool) -> E {
    pub(crate) fn whnf_part(&mut self, x: E) -> E {
    pub(crate) fn zeta(&mut self, mut e: E) -> E {
    pub(crate) memos: Vec<Memo>,
    pub(crate) mode: u8,
    pub(crate) twins: crate::twin::Memo,
    Quot, /// reduces by its law, in a hard step
    rules: Map<(E, Name), E>,
    sets: Sets,
    shut: Less,
    shut: Vec<u64> }
    side: Map<(u8, E), (E, T)>,
    soft_no: Set<(E, E)>,
    static ALL: std::sync::LazyLock<Vec<bool>> = std::sync::LazyLock::new(|| env().decls.iter().map(|d| d.as_ref().is_some_and(|d| sealed(d.name) && (env().casts.contains(&d.name) || env().former(d.ty) == Some(true)))).collect());
    types: Map<(Name, Ls), E>,
    values: Map<E, (E, T)>,
    whnf: [Dense<(E, T)>; 3],
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }).collect();
#[cold]
#[derive(Clone, Copy)]
#[derive(Clone, Copy)]
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
#[derive(Clone, Copy, PartialEq, Eq, Hash, Default)]
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Debug)]
#[derive(Default)]
#[derive(Default)]
#[derive(Default)]
#[derive(Default)]
#[derive(Default, Clone)]
#[inline] fn free(c: Name) -> bool { ci(c).marked || OPENED[c as usize].load(Relaxed) }
#[inline] pub fn boxed(c: Name) -> Option<Boxed> { if BOXES.is_empty() { None } else { BOXES.get(&c).copied() } }
#[inline] pub(crate) fn ci(c: Name) -> CI { known().ci[c as usize] }
#[inline] pub(crate) fn known() -> &'static Known { KNOWN.get_or_init(make_known) }
//
//
//
//
//
// Author: Leonardo de Moura
// Author: Leonardo de Moura
// Author: Leonardo de Moura
// Author: Leonardo de Moura
// Copyright (c) 2013-14 Microsoft Corporation. All rights reserved.
// Copyright (c) 2015 Microsoft Corporation. All rights reserved.
// Copyright (c) 2018 Microsoft Corporation. All rights reserved.
// Copyright (c) 2018 Microsoft Corporation. All rights reserved.
// Modified by Anthropic, 2026-12-13
// Quotient types.
// Released under Apache 2.0 license as described in the file LICENSE.
// Released under Apache 2.0 license as described in the file LICENSE.
// Released under Apache 2.0 license as described in the file LICENSE.
// Released under Apache 2.0 license as described in the file LICENSE.
//! Differences from Lean: theorems unfold and proofs reduce only in the major of a recursor into data; proofs are never compared;
//! Lean's inference, reduction and conversion, with a trace of what antt needs for the same steps.
//! the recursor of a structure always reduces, by the fields.
/// A cache by term. The default value is none.
/// A Patricia tree over atoms / 64. A leaf has bit 0 and a mask; a branch has its two sides in bits.
/// A sealed type that is a record of one field in antt (base/BOXED.txt; an empty TR_BOXED: none): it and its casts unfold by a hard step alone.
/// A sealed type, or a cast.
/// A step that Lean takes by computation and antt doesn't. All other steps are soft.
/// A trace: a set of unfolded Const nodes and Hard kinds, interned, so equal sets are equal numbers. 0 is empty.
/// Alone: hard steps are taken, but boxed types stay shut.
/// Arguments, on the stack if few.
/// Definitions that base replaces by a primitive on Quot.mk: the function is argument 3, the major is at this place.
/// Hard steps are not taken.
/// The definitions that are open by need. Set between passes, before the threads make their Cx: minimize then spares them.
/// The library defines the operation as antt's own. It runs at numerals, and Lean's clauses are laws.
/// The memo of one substitution.
/// Theorems unfold and proofs reduce.
/// What the kernel asks of a constant at each step.
/// Whether the operation is too long for antt to run: its cost passes Known::big steps.
/// With SOFT: of the definitions that are not open by their kind, only those of less.allow unfold.
const HARDS: [Hard; 4] = [Hard::K, Hard::Acc, Hard::BigNat, Hard::Other];
const QUOT_PRIMS: [(&str, u32); 1] = [("Quot.rec", 5)];
fn make_known() -> Known {
impl Args {
impl Cx {
impl Default for Sets {
impl Memo {
impl Sets {
impl std::ops::Deref for Args { type Target = [E]; #[inline] fn deref(&self) -> &[E] { if self.n <= 16 { &self.a[..self.n] } else { &self.v } } }
impl std::ops::DerefMut for Args { #[inline] fn deref_mut(&mut self) -> &mut [E] { if self.n <= 16 { &mut self.a[..self.n] } else { &mut self.v } } }
impl<X: Copy + Default> Dense<X> {
pub enum Hard { K, Acc, BigNat, Other }
pub enum Op { None, /// by base's clauses
pub fn big_nat(op: Op, a: &Big, b: &Big) -> bool { nat_cost(op, a, b) > known().big }
pub fn boxes() -> bool { !BOXES.is_empty() }
pub fn nat_cost(op: Op, a: &Big, b: &Big) -> f64 {
pub fn native(op: Op) -> bool { op == Op::Mul }
pub fn open_by_mark(c: Name) -> bool { marked(decl(c)) }
pub fn set_open(cs: impl IntoIterator<Item = Name>) { for c in cs { OPENED[c as usize].store(true, Relaxed) } }
pub fn shut_type(c: Name) -> bool {
pub struct Args { n: usize, a: [E; 16], v: Vec<E> }
pub struct Boxed { pub ty: Name, pub wrap: Name, pub unwrap: Name, /** parameters */ pub n: usize }
pub struct Caches {
pub struct Needs { pub unfold: Vec<E>, pub hard: Vec<Hard> }
pub type T = u32;
pub(crate) const LESS: u8 = 4;
pub(crate) const NO: T = u32::MAX;
pub(crate) const OPEN: u8 = 1;
pub(crate) const SHUT: u8 = 8;
pub(crate) const SOFT: u8 = 2;
pub(crate) enum CK { None, Other, Def, Thm, Ind, Ctor, Rec, /// reduces on Quot.mk: Quot.lift, Quot.ind, and what base makes primitive
pub(crate) enum Step { Yes, No, Go, Stuck }
pub(crate) struct CI {
pub(crate) struct Known { pub int: Name, /// Int.rec, if ℤ is sealed: what computes on ℤ needs it on the line
pub(crate) struct Memo { slots: Vec<(u64, u32, E)>, gen: u32, mask: usize, used: usize }
static BOXES: std::sync::LazyLock<Map<Name, Boxed>> = std::sync::LazyLock::new(|| {
static KNOWN: OnceLock<Known> = OnceLock::new();
static OPENED: std::sync::LazyLock<Vec<AtomicBool>> = std::sync::LazyLock::new(|| env().decls.iter().map(|_| AtomicBool::new(false)).collect());
struct Dense<X>(Vec<X>);
struct Less { /// all but the sealed definitions unfold
struct Sets { nodes: Vec<TN>, hard: Vec<u8>, table: Map<TN, T>, memo: Vec<(T, T, T)>, atoms: Vec<E>, atom_of: Map<E, T>,
struct TN { bits: u64, prefix: u32, bit: u32 }
use crate::big::Big;
use crate::env::*;
use crate::term::*;
use crate::term::N::*;
use crate::util::*;
use std::sync::atomic::{AtomicBool, Ordering::Relaxed};
use std::sync::OnceLock;
}
}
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
