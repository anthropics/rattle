










                            let r = self.eta(e, k + 1);
                            return self.infer(r);
                        crate::rec::made(self, c, &xs, r);
                        else { let f = tr.base(["↔ᵖ_mp", "↔ᵖ_mpr"][k], "", &[u, v, t]); tr.coerce(f, e, q, s1, q) }
                        for q in sig.params[xs.len()..].iter().rev() { s = self.sh(Shape::Pi(if let PK::Proof(d) = q.kind { Some(d) } else { None }, s)) }
                        if coded { self.l.sites.codes.entry(r).or_insert((e, self.l.in_proof)); }
                        if enc { let f = tr.l.o.proj(t, ["0", "1"][k]); tr.coerce(f, s1, q, e, q) }
                        if let Some(k) = sig.params[xs.len()..].iter().rposition(|p| p.mode != Mode::Explicit || matches!(p.kind, PK::Type { .. })) {
                        if want == Want::Val { return self.bundle(e) }
                        let (bx, v, xv) = (self.cx.inst(b, &[x]), self.v(x, false), self.var(x, false));
                        let (f, t) = self.telescope(f, t, &sig, &sig.takes, &xs, false);
                        let (p1, p2) = (tr.cx.mk(Pi(xs[k], xs[1 - k])), tr.cx.mk(Pi(ys[k], ys[1 - k])));
                        let (s1, q) = (tr.sh(Shape::Pi(Some(a), b)), tr.cx.mk(Pi(xs[k], xs[1 - k])));
                        let (s1, s2) = (tr.sh(Shape::Pi(Some(a), b)), tr.sh(Shape::Pi(Some(a2), b2)));
                        let (x, y) = (tr.l.o.proj(t, "0"), tr.l.o.proj(t, "1"));
                        let (x, y) = (tr.to_el(x, a, xs[0]), tr.to_el(y, b, xs[1]));
                        let arg = match d { Some(d) => self.from_el(xv, d, a), None => xv };
                        let coded = want == Want::Code;
                        let f = self.global(&u, if coded { "coded" } else { "main" });
                        let f = self.global(&u, if sig.res == Res::Pred { "code" } else { "main" });
                        let f = tr.l.o.proj(t, ["0", "1"][k]);
                        let r = self.first_apply(f, t, &xs[xs.len().min(sig.params.len())..]);
                        let r = self.telescope(f, t, &sig, if coded { &sig.coded_takes } else { &sig.takes }, &xs, coded).0;
                        let whole = t;
                        let x = self.fresh_over(p, a, tag, &[p], t);
                        r
                        self.has_rest(f, whole, &sig, &xs);
                        self.named_term(t, s, p, |tr, t| { let r = tr.l.o.app(t, arg); let r = tr.to_el(r, c, bx); tr.lam(v, r) })
                        self.unbundle(r, want)
                        tr.base("∧ᵖ_intro", "", &[u, v, x, y])
                        tr.coerce(f, s1, p1, s2, p2)
                        }
                    && xs.iter().zip(&ys).all(|(&x, &y)| self.soft(x, y))
                    (f, s, p, n.min(xs.len()))
                    (t, s, p, 2)
                    (t, s, p, pr.params + 1)
                    _ => {
                    go(t, c, b, acc)
                    if (show(c).rsplit('.').next().unwrap().starts_with("_aux_") || crate::derive::element(c)) && env().size(*v) < 400 { let v = self.cx.const_value(c, ls).unwrap(); let r = self.cx.beta(v, &xs); return self.data(r, want) }
                    if a == EL { f } else { self.over(a, xs[0], &[p], Some(t), |tr, h| { let h = tr.to_el(h, a, xs[0]); tr.l.o.app(f, h) }) }
                    if enc { return self.named_term(t, s, p, |tr, t| tr.l.o.proj(t, "out")) }
                    if enc { tr.base("↔ᵖ_intro", "", &[u, v, r[0], r[1]]) } else { tr.l.o.tuple(&r) }
                    if matches!(decl(c).kind, Kind::Ctor { .. }) { crate::rec::inline(self, c, ls, &xs, Want::Val); }
                    if self.cx.level(q) < self.cx.level(x) { return (self.l.o.mk(AN::Let(v, ta, tv, r)), s, q) }
                    if xs.len() < n {
                    if xs.len() <= p.params { let r = self.eta(e, p.params + 1 - xs.len()); return self.val(r) }
                    if xs.len() <= pr.params { let r = self.eta(e, pr.params + 1 - xs.len()); return self.infer(r) }
                    let ((r, s, q), v) = (self.infer(b), self.v(x, false));
                    let (b, b2) = (self.cx.inst(b, &[x]), self.cx.inst(b2, &[x]));
                    let (b, b2) = (self.cx.inst(b, &[x]), self.cx.inst(b2, &[x]));
                    let (by, yv, w) = (self.cx.inst(b, &[y]), self.var(y, false), self.v(y, false));
                    let (f, p) = self.telescope(f, ty, &sig, &sig.takes, &xs, false);
                    let (f, t, _) = self.as_proj(c, ls, &xs);
                    let (f, ty) = (self.global(&u, "main"), self.cx.const_type(c, ls));
                    let (l, c) = (self.alev(a), self.val(b));
                    let (l, x) = (self.l.o.sym("out"), self.l.o.list(&[t]));
                    let (r, u) = (self.l.o.mk(AN::Record(l, x)), self.form_ty(s, p));
                    let (r, v) = (self.check(b, b2, c), self.v(x, false));
                    let (s, q) = (self.sh(Shape::Pi(Some(a), b)), self.cx.mk(Pi(ys[i], ys[1 - i])));
                    let (t, p, s) = self.as_proj(c, ls, &xs);
                    let (t, s, p) = self.unstated(xs[1], xs[0]).unwrap_or_else(|| self.stated(xs[1], xs[0]));
                    let (u, sig) = self.use_sig_at(c, ls, &xs);
                    let (u, x) = (self.cx.infer(a), match form { Some(s) => self.form_arg(a, dom, arity, s, false), None => self.family_arg(a, dom, arity, Want::Ty) });
                    let (x, y) = (self.base("∧ᵖ_left", "", &[u, v, t]), self.base("∧ᵖ_right", "", &[u, v, t]));
                    let (x, y) = (tr.l.o.proj(t, "0"), tr.l.o.proj(t, "1"));
                    let arg = match d { Some(d) => self.to_el(yv, d, a), None => yv };
                    let b = t.cx.inst(b, &[x]);
                    let c = self.lam(v, c);
                    let f = if a == EL { t } else { self.named_term(t, s, p, |tr, t| tr.over(EL, xs[0], &[p], Some(t), |tr, h| { let h = tr.from_el(h, a, xs[0]); tr.l.o.app(t, h) })) };
                    let f = if d.unwrap_or(EL) == EL && c == EL { t } else {
                    let f = self.base("¬ᵖ_elim", "", &[u, t]);
                    let form = sig.forms.iter().find(|f| f.0 == i).map(|f| f.1);
                    let l = self.l.o.list(&[l]);
                    let m = self.cx.infer(b);
                    let n = sig.params.len();
                    let Pi(a, b) = t.cx.n(p) else { unreachable!() };
                    let r = [(0, a, b), (1, b, a)].map(|(k, a, b)| {
                    let r = [(0, a, b, a2, b2), (1, b, a, b2, a2)].map(|(k, a, b, a2, b2)| {
                    let r = [self.from_el(x, a, xs[0]), self.from_el(y, b, xs[1])];
                    let r = [tr.coerce(x, a, xs[0], a2, ys[0]), tr.coerce(y, b, xs[1], b2, ys[1])];
                    let r = self.base("∀ᵖ_elim", &l, &[ta, vb, t, arg]);
                    let r = self.check(e, w, u);
                    let r = self.check(e, w, u);
                    let r = self.first_apply(f, t, &xs[p.params + 1..]);
                    let r = self.from_el(r, c, by);
                    let r = self.l.o.app(f, r);
                    let r = self.l.o.app(f, r);
                    let r = self.unbundle(r, want);
                    let Res::Proof(mut s) = sig.res else { fail!("internal", "data as a proof: {}", self.cx.show(e, 2)) };
                    let Some(s) = s else { fail!("internal", "a field is no proof: {}", self.cx.show(e, 2)) };
                    let v = self.v(x, false);
                    let x = self.fresh(e, if d.is_some() { a2 } else { a }, d.map_or(DATA, proof_tag), &[e, q]);
                    let x = t.fresh(p, a, d.map_or(DATA, proof_tag), &[p]);
                    let y = self.fresh_over(p, a, d.map_or(DATA, proof_tag), &[p], t);
                    match d { Some(d) => go(t, d, a, acc), None => data(t, a, acc) }
                    Res::Former => {
                    Res::Proof(_) => fail!("internal", "a proof as data: {}", self.cx.show(e, 2)),
                    return if crate::dec_elim::coded_fold(self.cx.head_const(q).unwrap()) { self.coerce(r, EL, q, s, p) } else { r };
                    return if self.small(&[]) { self.l.o.optional(u, r) } else { self.l.o.mk(AN::Ann(u, r)) };
                    return r;
                    return self.base("Allᵖ", &l, &[ta, c]);
                    return self.coerce(r, EL, p, s, p);
                    return self.lam(v, r);
                    return self.named_term(t, s, p, |tr, t| { let r = tr.l.o.app(t, arg); let r = tr.coerce(r, c, b, c2, b2); tr.lam(v, r) });
                    self.base("¬ᵖ_intro", "", &[u, f])
                    self.base("∀ᵖ_intro", &l, &[ta, vb, f])
                    self.called(f, c, ls, &sig, &xs);
                    self.check(xs[2 + i], q, s)
                    self.conv(x, u, dom, false)
                    self.cx.ensure_sort(m);
                    self.has_rest(f, ty, &sig, &xs);
                    self.l.o.tuple(&r)
                    self.lam(w, r)
                    self.made_of(r, Site::Data(e, want, self.l.in_proof), true);
                    self.named_term(t, s, p, |tr, t| {
                    tr.l.o.tuple(&r)
                    tr.l.o.tuple(&r)
                    }
                    }
                    }
                    })
                    });
                    });
                    };
                (r, self.cx.field_type(w, i, x), Some(if and { EL } else { self.sh(Shape::Pi(Some(EL), EL)) }))
                (self.check(e, t, EL), t, Some(EL))
                (t, s, p) = (self.base("∀ᵖ_elim", &l, &[ta, vb, h, y]), EL, self.cx.inst(b, &[a]));
                (t, s, p) = (self.l.o.app(f, h), u, w)
                (t, s, p) = (self.l.o.app(t, x), c, self.cx.inst(b, &[a]));
                (t, s, p) = self.apply_proof(r.0, r.1, r.2, &[a]);
                _ => {}
                c == d && (l1 == l2 || self.cx.ls(l1).iter().zip(self.cx.ls(l2)).all(|(&a, b)| self.cx.level_eq(a, b)))
                else { let l = level::alevel(&mut self.cx, l); self.base(if ty { "U" } else { "U-coded" }, &l, &[]) }
                f = self.l.o.named(f, code.0, code.1, c);
                if !enc && self.l.o.inferable(t) && self.small(&[a, pr, tq]) { let (u, r) = (self.form_ty(s, p), self.base("ex-out-con", "", &[t, f])); return self.l.o.optional(u, r) }
                if !match d { Some(d) => self.same_form_in(d, a, a2), None => self.soft(a, a2) } { return false }
                if !matches!(&decl(c).kind, Kind::Ind(i) if i.structure_like()) {
                if !self.soft(xs[0], ys[0]) { return false }
                if d.is_some() || self.soft(a, a2) {
                if enc {
                if enc {
                if enc {
                if enc { self.at("prf", &l, &[("{P", a), ("", t)]) } else { let m = self.plain_at(p, true); self.at("unbox", &l, &[("{P", a), ("⦃m", m), ("", t)]) }
                if enc { self.base("≡ᵖ_intro", &l, &[a, x, y, t]) } else { let c = self.code(xs[0]); self.base("≡ᵖ_elim", &l, &[a, c, x, y, t]) }
                if let Kind::Def(v, _) = &decl(c).kind {
                if let Some((f, q, u, w)) = self.fold_part(p, s, "fold") {
                if let Some((f, u, w)) = self.step_at(p, "lam") {
                if let Some(arg) = arg {
                if let Some(l) = self.form_sort(s, a) { r = Some(r.map_or(l, |k| self.cx.lmk(LN::Max(k, l)))) }
                if let Some(l) = self.l.rec.label.get(&a).cloned() { self.l.rec.label.insert(b, l); } if self.l.rec.laws.contains(&a) { self.l.rec.laws.insert(b); }
                if let Some(p) = decl(c).proj.filter(|_| self.l.sites.call != Some(e)) {
                if let Some(pr) = decl(c).proj.filter(|_| self.l.sites.call != Some(e)) {
                if let Some(r) = crate::rec::inline(self, c, ls, &xs, want) { return r }
                if let Some(r) = self.connective(c, e, &xs) { return r }
                if let Some(x) = self.whole_again(c, e, &xs) { return self.data(x, want) }
                if prop {
                if q == p && !matches!(self.cx.n(b), Lam(..)) {
                if self.cx.is_zero(l) { self.base(if ty { "Ω" } else { "Ω-coded" }, "", &[]) }
                if self.is_plain(h) { let (l, a) = (self.plain_sort(h), self.plain_at(e, false)); let l = level::alevel(&self.cx, l); return self.base("⟪◌⟫", &l, &[a]) }
                if want == Want::Ty { return self.l.o.mk(AN::Pi(Mode::Explicit, v, ta, tb)) }
                if want == Want::Val && !prop { return self.bundle(e) }
                if want == Want::Val { return self.bundle(e) }
                if want == Want::Val { return self.bundle(e) }
                if xs.len() != 4 { return None }
                if xs.len() != 4 { return None }
                if xs.len() < least { let r = self.eta(e, least - xs.len()); return self.val(r) }
                if xs.len() < n { let r = self.eta(e, n - xs.len()); return self.val(r) }
                let (a, b) = (self.form_ty(a, xs[0]), self.form_ty(b, xs[1]));
                let (a, b) = (self.form_ty(a, xs[0]), self.form_ty(b, xs[1]));
                let (a, b) = (self.val(xs[0]), self.val(xs[1]));
                let (a, b, v) = (self.ty(xs[0]), self.form_ty(b, q), self.v(x, false));
                let (a2, b2) = self.cx.quiet(|c| c.ensure_pi(p));
                let (b, b2) = (self.cx.inst(b, &[x]), self.cx.inst(b2, &[x]));
                let (Const(c, l1), Const(d, l2)) = (self.cx.n(f), self.cx.n(g)) else { unreachable!() };
                let (g, t) = (self.global(&u, "form"), self.cx.const_type(c, ls));
                let (g, ty) = (self.global(&u, if enc { "enc" } else { "dec" }), self.cx.const_type(c, ls));
                let (h, a) = (self.cx.local(l, w, 0), self.cx.local(l, xs[0], 0));
                let (h, dom, b) = self.as_pi(h, p, true);
                let (l, a) = (self.form_lev(s, p), self.form_ty(s, p));
                let (l, a, pr) = self.ex_parts(&xs);
                let (l, a, x, y) = self.ends(&xs);
                let (l, ca, cb) = (format!("{}, {}", self.alev(a), self.alev(b)), self.code(a), self.code(b));
                let (l, ta, vb, v) = (self.alev(a), self.ty(a), self.val(bx), self.v(x, false));
                let (l, ta, vb, v) = (self.alev(dom), self.ty(dom), self.val(bx), self.v(x, false));
                let (l, tq, v) = (format!("{l}, {}", self.form_lev(b, q)), self.form_ty(b, q), self.v(x, false));
                let (m, mode) = (self.cx.mark(), self.cx.k.mode);
                let (m, p) = (self.cx.mark(), self.cx.infer(e));
                let (motive, minor) = (self.cx.bind(Lam, &[h], t), self.cx.bind(Lam, &[a, b], if i == 0 { a } else { b }));
                let (Pi(a, b), Pi(a2, b2)) = (self.cx.n(p), self.cx.n(q)) else { unreachable!() };
                let (Pi(a, b), Pi(a2, b2)) = (self.cx.n(q), self.cx.n(q2)) else { unreachable!() };
                let (r, v) = (self.check(b, p, s), self.v(x, false));
                let (t, l) = (self.cx.field_type(w, i, x), self.cx.above(&[w, x]));
                let (ta, tb) = (match d { Some(d) => self.form_ty(d, a), None => self.ty(a) }, self.form_ty(c, b));
                let (tb, cb) = (self.l.o.lam(v, tb), self.l.o.lam(v, cb));
                let (tq, f) = (self.l.o.lam(v, tq), self.l.o.lam(v, f));
                let (u, sig) = self.use_sig(c, ls);
                let (u, sig) = self.use_sig(c, ls);
                let (u, sig) = self.use_sig(c, ls);
                let (u, v) = (self.cx.beta(xs[1], &[x]), self.cx.beta(ys[1], &[x]));
                let (u, v) = (self.val(xs[0]), self.val(xs[1]));
                let (u, v, e) = (self.val(xs[0]), self.val(xs[1]), self.sh(Shape::Pi(Some(EL), EL)));
                let (u, v, x, y) = (self.val(xs[0]), self.val(xs[1]), self.form_ty(a, xs[0]), self.form_ty(b, xs[1]));
                let (v, b) = (self.v(x, false), self.val(b));
                let (v, ta) = (self.v(x, false), self.ty(a));
                let (vb, y) = (self.lam(v, vb), self.first_arg(a, dom));
                let (w, d) = (self.cx.mk(Pi(a2, b2)), self.cx.is_prop(a2).then_some(EL));
                let (x, q) = self.ex_body(&xs);
                let (x, q) = self.ex_body(&xs);
                let (x, ta, tv, b) = self.bound(b, &[e, p]);
                let (x, ta, tv, b) = self.bound(b, &[e, p]);
                let (xs, ys) = (self.cx.spine(e).1, self.cx.spine(p).1);
                let (xs, ys) = (self.cx.spine(e).1, self.cx.spine(p).1);
                let (xs, ys) = (self.cx.spine(q).1, self.cx.spine(q2).1);
                let (xs, ys) = (self.cx.spine(q).1, self.cx.spine(q2).1);
                let [f, g] = [(a, xs[0]), (b, xs[1])].map(|(a, q)| self.over(if enc { a } else { EL }, q, &[p], None, |tr, h| tr.across(h, a, q, enc)));
                let a = self.cx.local_type(x);
                let and = c == self.known.and;
                let arg = match (d, d2) { (Some(d), Some(d2)) => Some(self.coerce(xv, d2, a2, d, a)), _ => self.soft(a2, a).then_some(xv) };
                let b = self.cx.inst(b, &[x]);
                let b = self.cx.inst(b, &[x]);
                let b = self.cx.inst(b, &[x]);
                let b = self.cx.local(l + 1, q, 0);
                let bx = self.cx.inst(b, &[x]);
                let bx = self.cx.inst(b, &[x]);
                let c = if let Some(f) = sig.forms.iter().find(|f| f.0 == i) { self.form_arg(a, dom, arity, f.1, true) } else if p.plain { self.mere_arg(a, dom, arity) } else { self.family_arg(a, dom, arity, Want::Code) };
                let c = self.val(e);
                let Const(_, ls) = self.cx.n(f) else { unreachable!() };
                let Const(c, ls) = self.cx.n(f) else { unreachable!() };
                let Const(c, ls) = self.cx.n(f) else { unreachable!() };
                let e = self.cx.call("Exists.rec", &ls, &[xs[0], xs[1], motive, minor, x]);
                let f = self.over(if enc { b } else { EL }, q, &[p, x], None, |tr, h| tr.across(h, b, q, enc));
                let f = self.var(h, want == Want::Code);
                let g = self.telescope(g, ty, &sig, &sig.takes, &xs, false).0;
                let h = if crate::dec_elim::coded_fold(self.cx.head_const(q).unwrap()) { self.to_el(t, s, p) } else { t };
                let h = self.coerce(v, s, p, EL, w);
                let h = self.coerce(v, s, p, rec, w);
                let h = self.named_term(h, rec, w, |_, h| h);
                let h = self.to_el(t, s, p);
                let iff = matches!(self.shape(s), Shape::Iff(..));
                let l = format!("{}, {}", self.form_lev(a, xs[0]), self.form_lev(b, xs[1]));
                let l = format!("{}, {}", self.form_lev(a, xs[0]), self.form_lev(b, xs[1]));
                let l = self.form_lev(s, p);
                let least = sig.least();
                let ls = self.cx.ls(ls);
                let n = self.family(t).unwrap().0 as usize;
                let Pi(a, b) = self.cx.n(p) else { unreachable!() };
                let Pi(a, b) = self.cx.n(p) else { unreachable!() };
                let Pi(a2, b2) = self.cx.n(q) else { unreachable!() };
                let Pi(dom, b) = self.cx.n(q) else { unreachable!() };
                let prop = self.cx.is_prop(e);
                let q = self.cx.beta(xs[1], &[a]);
                let q = self.cx.infer(b);
                let r = [(0, a, b), (1, b, a)].map(|(i, a, b)| {
                let r = [self.check(xs[2], ys[0], a), self.check(xs[3], ys[1], b)];
                let r = self.base(match (and, i) { (true, 0) => "∧ᵖ_left", (true, _) => "∧ᵖ_right", (false, 0) => "↔ᵖ_mp", _ => "↔ᵖ_mpr" }, "", &[a, b, h]);
                let r = self.check(e, w, u);
                let rec = self.sh(Shape::Rec);
                let s = self.strict_shape(a);
                let t = self.cx.const_type(c, ls);
                let t = self.l.o.mk(AN::Sigma(v, a, b));
                let tag = self.first_tag(a);
                let tag = self.first_tag(a);
                let tag = self.first_tag(a);
                let tag = self.first_tag(dom);
                let tag = self.first_tag(xs[0]);
                let tb = self.ty(b);
                let ty = want == Want::Ty;
                let u = self.sh(Shape::Pi(d, EL));
                let u = self.val(xs[0]);
                let v = self.l.o.blank();
                let v = self.v(x, false);
                let vb = self.lam(v, vb);
                let w = self.cx.mk(Pi(dom, b));
                let x = match d { Some(d) => self.check(a, dom, d), None => self.data_arg(a, dom) };
                let x = self.fresh(e, a, tag, &[e]);
                let x = self.fresh(e, a, tag, &[e]);
                let x = self.fresh(p, a, d.map_or(DATA, proof_tag), &[p, q]);
                let x = self.fresh(p, a, d.map_or(DATA, proof_tag), &[p]);
                let x = self.fresh(p, a, tag, &[p]);
                let x = self.fresh(w, dom, tag, &[w]);
                let x = self.fresh(xs[1], xs[0], tag, &[p, q]);
                let x = self.fresh_over(q2, a2, d2.map_or(DATA, proof_tag), &[q, q2], t);
                let xv = self.var(x, false);
                match attempt(|| self.proof_arg(b, p, s)) { Ok(h) => return h, Err(_) => { self.cx.drop_to(m); (self.l.in_proof, self.cx.k.mode) = (false, mode) } }
                match sig.res {
                ne: f("Ne"), ge: f("GE.ge"), gt: f("GT.gt"), id: f("id"), nat: f("Nat"), refl: f("Eq.refl"), rfl: f("rfl"), and_intro: f("And.intro"), iff_intro: f("Iff.intro"), let_fun: f("letFun"), ndrec: f("Eq.ndrec") } }
                PK::Data => self.data_arg(a, dom),
                PK::Proof(s) => { if !self.l.in_proof && p.name.chars().count() > 2 { self.l.rec.label.entry(a).or_insert_with(|| p.name.clone()); } self.proof_arg(a, dom, s) }
                PK::Type { arity, .. } => {
                return self.base(if want == Want::Ty { "El" } else { "El-coded'" }, "", &[c]);
                return self.coerce(r, u, w, s, p);
                return self.l.o.mk(AN::Let(v, ta, tv, r));
                return self.named_term(t, s, p, |tr, t| {
                return self.named_term(t, s, p, |tr, t| {
                return self.stated(e, p)
                self.base("Π_coded'", &l, &[ta, tb, ca, cb])
                self.base("∥◌∥₁", &l, &[t])
                self.base(if enc { "∃ᵖ_intro" } else { "∃ᵖ_elim" }, &l, &[a, pr, tq, f, t])
                self.base(if enc { "∨ᵖ_intro" } else { "∨ᵖ_elim" }, &l, &[u, v, x, y, f, g, t])
                self.base(if iff { "◌↔◌" } else { "◌∨₁◌" }, &l, &[a, b])
                self.cx.drop_to(m);
                self.field(h, w, i, x)
                self.first_apply(f, t, &xs)
                self.l.o.app(g, t)
                self.l.o.mk(AN::Pi(Mode::Explicit, v, ta, tb))
                self.l.o.mk(AN::Sigma(v, a, b))
                self.lam(v, b)
                self.named_term(t, if enc { s } else { EL }, p, |tr, t| {
                self.same_form_in(b, u, v)
                self.same_form_in(c, b, b2)
                self.telescope(g, t, &sig, &sig.takes, &xs, false).0
                Shape::And(a, b) | Shape::Iff(a, b) | Shape::Or(a, b) => { go(t, a, xs[0], acc); go(t, b, xs[1], acc) }
                Shape::Ex(b) => { data(t, xs[0], acc); let (_, q) = t.ex_body(&xs); go(t, b, q, acc) }
                Shape::Not(a) => go(t, a, xs[0], acc),
                Shape::Path => data(t, xs[0], acc),
                Shape::Pi(d, c) => {
                Some(self.l.o.tuple(&r))
                Some(self.l.o.tuple(&r))
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                } else if c == self.known.id && xs.len() >= 2 && self.cx.is_prop(xs[0]) {
                } else {
                } else {
                } else {
                } else {
                })
                });
                });
                });
            (self.l.o.proj(v, if i == 0 { "0" } else { "1" }), t, Some(self.sh(Shape::Pi(Some(a), b))))
            (self.l.o.proj(v, if i == 0 { "0" } else { "1" }), xs[i as usize], Some(if i == 0 { a } else { b }))
            (Shape::And(a, b), Shape::And(a2, b2)) => {
            (Shape::Iff(a, b), Shape::Iff(a2, b2)) => {
            (Shape::Pi(d, c), Shape::Pi(d2, c2)) if d.is_some() == d2.is_some() => {
            // the binder's own type, where there is one, spares comparisons
            // the lemma that is made here takes in the one that Lean made
            _ => fail!("internal", "head {}", self.cx.show(e, 2)),
            _ => fail!("internal", "proof head {}", self.cx.show(e, 2)),
            _ => None,
            _ => return None,
            _ => self.apply(e, want),
            _ => true,
            _ => {}
            b = self.cx.beta(b, &[x]);
            Const(c, _) if c == self.known.let_fun && xs.len() >= 4 => { let r = self.cx.apps(xs[3], &[&xs[2..3], &xs[4..]].concat()); return Some(Err(r)) }
            Const(c, ls) => {
            Const(c, ls) => {
            else if c == k.not { ("Notᵖ", 1) } else if c == k.exists { ("Existsᵖ", 2) } else if c == k.tru { ("Trueᵖ", 0) } else if c == k.fals { ("Falseᵖ", 0) } else { return None };
            f = self.l.o.app(g, x);
            f = self.l.o.named(f, mode, name, x);
            for &x in &xs[i.params..] {
            if !self.counts(k, p, p2) { return self.opened(t, k).unwrap_or_else(|| { self.cx.push(k); t }) }
            if b != a {
            if c == self.known.and || c == self.known.iff {
            if h.2.is_empty() { return self.l.o.call(h.1, levels, xs) }
            if i == named { self.has(f, Has::Rest(t), 0, 0) }
            if let (PK::Type { arity, .. }, true) = (p.kind, takes[i]) {
            if let (true, Some(c)) = (coded, &p.coded) { (mode, name) = (c.0, &c.1); if let Some(k) = &c.2 { code = (k.0, &k.1) } }
            if let Shape::Pi(d, c) = self.shape(u) {
            if let Shape::Pi(d, c) = self.shape(u) {
            if let Some((f, q, u, w)) = self.fold_part(p, s, "unfold") {
            if let Some((f, u, w)) = if matches!(self.shape(s), Shape::El | Shape::Rec) { self.step_at(p, "app") } else { None } { let h = self.to_el(t, s, p); (t, s, p) = (self.l.o.app(f, h), u, w) }
            if matches!(s, Shape::El | Shape::True | Shape::False) { return }
            if mode == Mode::Inst { self.l.sites.args.entry(x).or_insert((a, dom, p.kind, self.l.in_proof)); }
            if proof && self.l.dec.on && !self.l.dec.sure { if let Some(r) = self.cast_by_rfl(term, from, to) { return r } }
            if s == Shape::Rec { acc.extend(t.record_sort(p)); return }
            if s == Shape::Var { let l = t.plain_sort(t.cx.head(p)); acc.push(l); return }
            if self.cx.is_zero(l) {
            known: Known { eq: f("Eq"), and: f("And"), iff: f("Iff"), or: f("Or"), not: f("Not"), exists: f("Exists"), tru: f("True"), fals: f("False"),
            l = self.cx.call("List.cons", &[z], &[ch, c, l])
            Lam(..) => { let p = self.cx.infer(e); return self.stated(e, p) }
            Lam(..) => { let r = self.cx.beta(h, &xs); self.data(r, want) }
            Lam(a, b) => {
            Lam(a, b) if !xs.is_empty() => (a, xs[0], b, &xs[1..], h),
            let ((u, sig), t, ps) = (self.use_sig(p, ls), self.cx.const_type(p, ls), self.cx.spine(w).1);
            let (a, b) = if i == 0 { (a, b) } else { (b, a) };
            let (dom, a) = (self.cx.inst(d, &args[..i]), args[i]);
            let (f, xs) = self.cx.spine(w);
            let (g, d, b) = self.as_pi(f, t, false);
            let (g, w) = crate::paths::cast_whnf(self, f, t, proof);
            let (l, a, p) = self.ex_parts(xs);
            let (l, a, x, y) = self.ends(xs);
            let (m, mode) = (self.cx.mark(), self.cx.k.mode);
            let (mut mode, mut name, mut code) = (sig.mode(p, coded), &p.name, (p.code_mode, &p.code));
            let (named, d) = if let Lam(d2, _) = self.cx.n(b) { (b, d2) } else { (t, d) };
            let (u, q) = self.not_as_pi(s, p);
            let (u, q) = self.not_as_pi(s, p);
            let b = crate::rec::whole(self, a, 20_000);
            let b = self.cx.inst(b, &[v]);
            let b = self.cx.inst(b, &[v]);
            let c = self.cx.call("Char.ofNat", &[], &[n]);
            let c = self.cx.head_const(f).unwrap();
            let data = |t: &mut Tr, a: E, acc: &mut Vec<L>| { let l = t.cx.sort_of(a); if !t.cx.is_zero(l) { acc.push(l) } };
            let f = self.l.o.global(h.1, levels);
            let f = self.l.o.named(f, Mode::Implicit, h.2, xs[0]);
            let frozen = std::mem::replace(&mut self.l.sites.frozen, true);
            let g = self.global(&u, "main");
            let g = self.telescope(g, t, &sig, &sig.takes, &ps, false).0;
            let k = self.cx.take(m);
            let l = self.cx.ensure_sort(s);
            let n = self.cx.nat(crate::big::Big::of(c as u32));
            let p = t.view(p);
            let Pi(a, b) = self.cx.n(w) else { fail!("paths", "no function: {}", self.cx.show(w, 3)) };
            let Pi(a, b) = self.cx.n(w) else { unreachable!() };
            let Pi(d, b) = self.cx.n(t) else { unreachable!() };
            let Pi(d, r) = self.cx.n(t) else { unreachable!() };
            let prop = self.cx.mk(Sort(z));
            let q = &sig.params[ps.len()];
            let r = attempt(|| self.proof_arg(b, p, s));
            let s = self.cx.infer(e);
            let s = t.shape(s);
            let t = self.cx.field_type(p, i, x);
            let tag = self.first_tag(d);
            let v = self.cx.call("id", &[z], &[a, v]);
            let w = if let Pi(..) = self.cx.n(t) { t } else { let (a, b) = self.cx.ensure_pi(t); self.cx.mk(Pi(a, b)) };
            let w = self.cx.quiet(|c| c.whnf(at.unwrap_or(p)));
            let x = match p.kind {
            let x = self.cx.local(l + i as u32, a, 0);
            let x = self.first_arg(a, d);
            let x = self.fresh(named, d, tag, &[a, dom, *xs.last().unwrap_or(&a)]);
            let xs = self.cx.spine(p).1;
            let xs = t.cx.spine(p).1;
            let ys: Vec<A> = xs.iter().map(|&x| self.data_arg(x, prop)).collect();
            let z = self.cx.lzero();
            let z = self.cx.lzero();
            Let(_, v, b) => { if let Some(r) = crate::rec::binding(self, e, want) { return r } let b = self.cx.inst(b, &[v]); self.data(b, want) }
            Let(_, v, b) => { let b = self.cx.inst(b, &[v]); let r = self.cx.beta(b, &xs); self.data(r, want) }
            Let(a, v, b) => (a, v, b, &xs[..], h),
            LetLocal(..) if self.cx.tag(h) == crate::rec::ALT => crate::rec::alternative(self, h, &xs, want),
            Local(..) if self.l.rec.me.as_ref().is_some_and(|m| m.x == h) => crate::clauses::call(self, &xs, want),
            Local(_, p, tag) if tag & 0xfffff > 1 => (self.var(h, false), (tag & 0xfffff) - 2, p, 0),
            Local(_, t, _) | LetLocal(_, t, _) => { let f = self.var(h, false); let r = self.first_apply(f, t, &xs); self.unbundle(r, want) }
            Local(_, t, UNBUNDLED) => {
            match r { Ok(r) => return r, Err(_) => { self.cx.drop_to(m); (self.l.in_proof, self.cx.k.mode) = (false, mode) } }
            match s {
            names.push(self.cx.binder.get(&w).copied());
            Nat(n) => { let n = self.cx.nats[n as usize].clone(); self.l.o.nat(n) }
            None => {}
            None => {}
            Pi(a, b) => {
            Proj(_, i, x) => { let (f, t, _) = self.project(i, x, None); let r = self.first_apply(f, t, &xs); let r = self.unbundle(r, want); self.made_of(r, Site::Data(e, want, self.l.in_proof), false); r }
            Proj(_, i, x) => { let (t, p, s) = self.project(i, x, None); let Some(s) = s else { fail!("internal", "a field is no proof: {}", self.cx.show(e, 2)) }; (t, s, p, 0) }
            return (g, a, b);
            return (self.l.o.named(g, q.mode, &q.name, v), self.cx.field_type(w, i, x), None);
            return crate::paths::cast(self, term, from, to, proof, t)
            return self.l.o.apps(f, &xs[1..]);
            return Some(Err(self.cx.apps(b, rest)));
            return Some(Err(self.cx.apps(b, rest)));
            self.base(name, "", &ys)
            self.base(name, &l, &[a, p])
            self.base(name, &l, &[a, x, y])
            self.cx.drop_to(m)
            self.data.retain(|_, x| keep(x.0)); self.forms.retain(|_, x| keep(x.0)); self.projected.retain(|_, x| keep(x.0.0));
            self.inferred.retain(|_, x| keep(x.0)); self.checked.retain(|_, x| keep(x.0)); self.paths.retain(keep);
            self.l.sites.frozen = frozen;
            self.swap_memo();
            Shape::And(a, b) => {
            Shape::And(a, b) => {
            Shape::And(a, b) if c == k.and_intro => {
            Shape::And(a, b) | Shape::Iff(a, b) | Shape::Or(a, b) => self.same_form_in(a, xs[0], ys[0]) && self.same_form_in(b, xs[1], ys[1]),
            Shape::El => unreachable!(),
            Shape::El => unreachable!(),
            Shape::Ex(b) => {
            Shape::Ex(b) => {
            Shape::Ex(b) => {
            Shape::False => self.base("⊥", "", &[]),
            Shape::False => self.base(if enc { "⊥ᵖ_intro" } else { "⊥ᵖ_elim" }, "", &[t]),
            Shape::Iff(a, b) => {
            Shape::Iff(a, b) if c == k.iff_intro => {
            Shape::Iff(a, b) | Shape::Or(a, b) => {
            Shape::Not(a) => self.same_form_in(a, xs[0], ys[0]),
            Shape::Not(a) => {
            Shape::Not(a) => { let l = self.form_lev(a, xs[0]); let a = self.form_ty(a, xs[0]); self.base("¬◌", &l, &[a]) }
            Shape::Or(a, b) => {
            Shape::Path => self.soft(p, q),
            Shape::Path => {
            Shape::Path => { let (l, a, x, y) = self.ends(&xs); self.base("Path", &l, &[a, x, y]) }
            Shape::Path | Shape::El if c == k.refl || c == k.rfl => crate::paths::refl(self, p, s),
            Shape::Pi(d, c) => {
            Shape::Pi(d, c) => {
            Shape::Pi(d, c) => {
            Shape::Rec => {
            Shape::Rec => {
            Shape::Rec => {
            Shape::True => if enc { self.base("⊤ᵖ_intro", "", &[]) } else { self.base("tt", "0", &[]) },
            Shape::True => self.base("Unit", "0", &[]),
            Shape::Var => self.plain_at(p, false),
            Shape::Var => {
            Some(Err(r)) => return self.check(r, p, s),
            Some(Err(r)) => return self.infer(r),
            Some(Ok(_)) => { let p = self.cx.infer(e); return self.stated(e, p) }
            Some(Ok(b)) => {
            Some(Ok(b)) if self.cheap() && self.l.split.whole.is_some() => {
            Sort(l) => {
            Str(s) => { let s = self.cx.strs[s as usize].clone(); let e = self.spell(&s); self.val(e) }
            t = b;
            t = self.cx.inst(b, &[a]);
            t = self.cx.inst(b, &[x]);
            t = self.cx.inst(r, &[x]);
            Var(_) => unreachable!(),
            xs.push(x);
            xs.push(x);
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            } else if c == self.known.exists {
            } else if let Some(r) = if self.l.dec.on && !matches!(self.cx.n(p), Pi(..)) { crate::dec_elim::unfold_at(self, t, s, p, |s| matches!(s, Shape::Pi(..) | Shape::Not(_))) } else { None } {
            } else {
            } else {
            } else {
            };
        (a, s, p)
        (crate::ind::project(self, v, w, i as usize).unwrap_or_else(|| self.l.o.proj(v, &label)), self.cx.field_type(w, i, x), if let PK::Proof(h) = kind { Some(h) } else { None })
        (f, a, b)
        (f, self.cx.inst(t, &args[..n]))
        (self.alev(xs[0]), self.ty(xs[0]), self.data_arg(xs[1], d))
        (self.cx.k.mode, self.cx.k.eager, self.cx.k.proofs) = flags;
        (self.cx.k.trail, self.cx.k.steps) = (trail, steps);
        (self.l.o.mk(AN::Ann(u, r)), s, p)
        (self.sh(Shape::Pi(Some(a), no)), self.cx.mk(Pi(x, f)))
        (t, s, p)
        (t.cx.k.limit, t.cx.k.minimize) = (self.cx.k.limit, self.cx.k.minimize);
        (x, self.cx.beta(xs[1], &[x]))
        (x, ta, tv, self.cx.apps(b, &rest))
        (x, w)
        a
        a
        acc.into_iter().reduce(|a, b| self.cx.lmk(LN::Max(a, b)))
        deep();
        deep();
        deep();
        deep();
        f
        f(self, t)
        fn go(t: &mut Tr, s: Sh, p: E, acc: &mut Vec<L>) {
        for &a in args {
        for &a in xs {
        for (i, p) in sig.params[..n].iter().enumerate() {
        for _ in 0..2 {
        for _ in 0..arity {
        for _ in 0..p.params { let Pi(_, b) = self.cx.n(t) else { unreachable!() }; t = b }
        for c in s.chars().rev() {
        for i in 0..k {
        for n in names { if let Some(n) = n { self.cx.binder.entry(y).or_insert(n); } let Lam(_, b) = self.cx.n(y) else { break }; y = b }
        go(self, s, p, &mut acc);
        h
        if !i.structure_like() || !crate::base::all(c).is_empty() { return None }
        if !matches!(self.l.o.n(h), AN::Var(_)) { self.l.rec.proofs.insert(h, (a, p, s)); if h != r { self.l.rec.hoists.insert(h); } }
        if !own { if let Some(f) = crate::ind::made(self, w, &label, false, "") { return (self.l.o.app(f, v), self.cx.field_type(w, i, x), if let PK::Proof(h) = kind { Some(if turned { h } else { EL }) } else { None }) } }
        if !r { self.cx.k.trail.truncate(m) }
        if !self.cheap() || !self.l.in_proof { return self.base("U-mk", &l, &[a, c]) }
        if !self.cheap() || self.l.split.whole.is_none() || matches!(self.cx.n(e), Lam(..)) || self.cx.head_const(e).is_some_and(|c| crate::lines::checked(c)) { return None }
        if !self.cx.defeq(a, b) { return false }
        if !self.cx.defeq(from, to) { fail!("conv", "{} ≟ {}", self.cx.show(from, 4), self.cx.show(to, 4)) }
        if !self.cx.is_prop(a) || matches!(self.cx.n(v), Local(_, t, _) if t == a) {
        if !self.near(q, p) { return None }
        if !self.soft(a, b) { return false }
        if a == b { return true }
        if a == b { return true }
        if arity == 0 { return self.data(a, want) }
        if from == to { return term }
        if let (true, PK::Data, Some(p)) = (!own && crate::base::made(u.item).is_some(), kind, crate::inst::projection(s, i).filter(|&p| p != self.l.item)) {
        if let Lam(a, b) = self.cx.n(e) {
        if let Pi(a, b) = self.cx.n(t) { return (f, a, b) }
        if let Some(&(a, s, p, t)) = self.l.inferred.get(&e) { self.cx.push(t); return (a, s, p) }
        if let Some(&(a, t)) = self.l.checked.get(&(e, p, s)) { self.cx.push(t); return a }
        if let Some(&(a, t)) = self.l.data.get(&key) { self.cx.push(t); return a }
        if let Some(&(a, t)) = self.l.forms.get(&key) { self.cx.push(t); return a }
        if let Some(&(r, t)) = self.l.projected.get(&key) { self.cx.push(t); return r }
        if let Some(&r) = seen.get(&(e, k)) { return r }
        if let Some(&r) = self.sorts.get(&(c, ls)) { return r }
        if let Some(&v) = self.l.vars.get(&(x, code)) { return v }
        if let Some(b) = crate::rec::found_again(self, a) {
        if let Some(b) = crate::rec::found_again(self, e) { return self.infer(b) }
        if let Some(d) = at { v = self.conv(v, t, d, false); t = d }
        if let Some(h) = HEADS.iter().find(|h| h.0 == name).filter(|_| self.l.in_proof && self.cheap()) {
        if let Some(n) = n { self.l.hints.entry(x).or_insert(n); }
        if let Some(r) = crate::clauses::fold(self, e) { return self.data(r, want) }
        if let Some(r) = self.dec_coerce(t, s, p, s2, p2) { return r }
        if let Some(r) = self.line_check(e, p, s) { return r }
        if let Some(r) = self.line_infer(e) { return r }
        if let Some(r) = self.long_step(t, s, p0, enc) { return r }
        if let Some(r) = self.shortcut(e, p, s) { return r }
        if let Var(j) = self.cx.n(e) { return (j == k) as u8 }
        if match self.cx.n(self.cx.head(e)) { Const(c, _) => decl(c).proj.is_some(), Proj(..) => true, _ => false } { self.made_of(r, Site::Proof(e, p, s), false) }
        if matches!(self.cx.n(a), Local(_, t, UNBUNDLED) if self.family(t).is_some_and(|f| f.0 == arity)) && !self.is_plain(a) { return self.var(a, want == Want::Code) }
        if matches!(self.cx.n(x), Nat(_)) { let u = self.ty(t); v = self.l.o.mk(AN::Ann(u, v)) }
        if matches!(shape, Shape::El | Shape::Var) { return self.soft(p, q) }
        if p != p0 { let ok = self.soft(p0, p); assert!(ok) }
        if p == q { return true }
        if p == q { return true }
        if proof && self.l.in_proof && self.counts(t, from, to) { if let Some(r) = crate::paths::over_numerals(self, term, from, to) { return r } }
        if proof { if let Some(r) = self.opened(f, tr) { return (r, a, b) } }
        if proof { if let Some(r) = self.opened(term, t) { return r } }
        if s == EL && s2 == EL { return self.conv(t, p, p2, true) }
        if s == EL { return self.ty(p) }
        if s == s2 && s != EL && self.same_form(s, p, p2) {
        if self.aux.len() <= k { return }
        if self.cheap() && self.l.split.whole.is_some() && self.uses(b, 0, &mut Map::default()) < 2 {
        if self.cx.is_hard(t) {
        if self.cx.is_hard(t) { return false }
        if self.cx.is_hard(tr) {
        if self.cx.is_hard(tr) { return crate::paths::cast_whnf(self, x, t, proof) }
        if self.cx.is_prop(t) { return self.project_proof(i, x, at) }
        if self.cx.is_zero(l) { "0".into() } else { level::alevel(&mut self.cx, l) }
        if self.cx.loose(e) <= k { return 0 }
        if self.cx.needs(t).unfold.len() > NEAR { return false }
        if self.cx.side { return self.apart(f) }
        if self.l.dec.on { if let Some(r) = crate::dec_elim::across(self, t, s, p0, enc) { return r } }
        if self.l.dec.on { if let Some(r) = crate::dec_elim::short(self, name, levels, xs) { return r } }
        if self.l.in_proof { return self.check(a, p, s) }
        if self.l.o.inferable(t) { return f(self, t) }
        if self.wide(a) || self.wide(b) { return false }
        if shape == Shape::El { return t }
        if t != 0 && !self.l.hoisted.contains_key(&(r, p)) && self.cx.head_const(a).is_some_and(is_aux_proof) && self.is_hoisted(t) {
        if t != 0 && self.is_hoisted(t) { if let Some(h) = crate::clauses::over_calls(self, a, p, s) { return h } }
        if want != Want::Val {
        if xs.len() < n { let r = self.eta(e, n - xs.len()); return Some(self.val(r)) }
        if xs[i.params..].iter().all(|&x| { let a = self.cx.local_type(x); self.cx.is_prop(a) }) {
        let ((f, xs), (g, ys)) = (self.cx.spine(p), self.cx.spine(q));
        let ((u, q), (u2, q2)) = (self.not_as_pi(s, p), self.not_as_pi(s2, p2));
        let (a, b) = self.cx.ensure_pi(t);
        let (a, s, p) = match self.dec_infer(e) { Some(r) => r, None => self.infer_new(e) };
        let (a, t) = if self.l.dec.on && !self.l.sites.frozen { self.unsealed(a, t) } else { (a, t) };
        let (a, t) = self.opened_whole(a, t);
        let (a, t) = self.split(a, e, p, s, t, from);
        let (a, v, b, rest, node) = match self.cx.n(h) {
        let (c, vs) = (self.val(b), xs.iter().map(|&x| self.v(x, false)).collect::<Vec<_>>());
        let (ch, z) = (self.cx.call("Char", &[], &[]), self.cx.lzero());
        let (f, xs) = self.cx.spine(p);
        let (f, xs) = self.cx.spine(p);
        let (h, xs) = self.cx.spine(e);
        let (h, xs) = self.cx.spine(e);
        let (h, xs) = self.cx.spine(e);
        let (l, a, c) = (self.alev(t), self.ty(t), self.code(t));
        let (ls, u) = ([o.sym("carrier"), o.sym("coded")], o.global("U", &l));
        let (ls, xs) = (o.list(&ls), o.list(&[a, c]));
        let (m, _in) = (self.cx.mark(), crate::dec_arith::InData::enter());
        let (m, from) = (self.cx.mark(), self.weight());
        let (m, v) = (self.cx.mark(), self.val(a));
        let (made, sig) = self.use_sig(ind.ctors[0], ls);
        let (mut t, mut xs, mut b) = (dom, vec![], a);
        let (mut xs, mut t, mut names) = (vec![], t, vec![]);
        let (n, k) = (self.name(u.item, part), if part == "main" { 0 } else { level::plain(level::item_mask(u.item).0).len() });
        let (name, n) = if c == k.eq { ("Eqᵖ", 3) } else if c == k.and { ("Andᵖ", 2) } else if c == k.or { ("Orᵖ", 2) } else if c == k.iff { ("Iffᵖ", 2) }
        let (p, q) = if shape == Shape::Rec { (self.unalias(p), self.unalias(q)) } else { (self.view(p), self.view(q)) };
        let (t, s, p, from) = match self.cx.n(h) {
        let (t, s1, p1) = self.infer(e);
        let (ta, tv) = (self.form_ty(s, a), self.check(v, a, s));
        let (trail, steps) = (std::mem::take(&mut self.cx.k.trail), std::mem::take(&mut self.cx.k.steps));
        let (u, _) = self.use_sig(s, ls);
        let (u, r) = (self.form_ty(s, p), self.check(e, p, s));
        let (v, s, p) = if self.l.dec.on && matches!(self.shape(s), Shape::El | Shape::Rec) { crate::dec_elim::unfold_at(self, v, s, p, |s| matches!(s, Shape::And(..) | Shape::Iff(..))).unwrap_or((v, s, p)) } else { (v, s, p) };
        let (v, s, p) = self.infer(x);
        let (v, w) = self.as_whnf(v, t, false);
        let (v, x) = (self.v(h, false), self.var(h, false));
        let (x, f) = (self.cx.spine(p).1[0], self.cx.konst(self.known.fals, &[]));
        let (xs, b) = crate::dec_elim::open_family(self, a, dom, arity as usize, &[dom]);
        let (xs, b) = crate::dec_elim::open_family(self, a, dom, arity as usize, &[dom]);
        let a = if crate::kernel::boxes() { crate::seal::inside(&mut self.cx, u32::MAX, a, p) } else { a };
        let a = if self.l.dec.on { self.in_part(e, p, s) } else { self.check_new(e, p, s) };
        let a = self.data_new(e, want);
        let b = crate::rec::contract(&mut self.cx, a); if b != a { if let Some(l) = self.l.rec.label.get(&a).cloned() { self.l.rec.label.insert(b, l); } if self.l.rec.laws.contains(&a) { self.l.rec.laws.insert(b); } return self.proof_arg(b, p, s) }
        let b = self.cx.beta(e, &xs);
        let b = self.cx.inst(b, &[x]);
        let c = self.cx.head_const(e)?;
        let Const(c, ls) = self.cx.n(self.cx.head(p)) else { return None };
        let Const(s, ls) = self.cx.n(self.cx.head(w)) else { fail!("proj", "{}", self.cx.show(w, 3)) };
        let d = self.cx.inst(d, &xs[..p.params]);
        let d = self.cx.mk(Pi(xs[0], prop));
        let f = |s: &str| find(s).unwrap_or(u32::MAX);
        let flags = (self.cx.k.mode, self.cx.k.eager, self.cx.k.proofs);
        let gone = self.o.retire(&names);
        let h = if h.is_empty() || h.starts_with('_') || h == "[anonymous]" { if self.cx.tag(x) > 1 { "h" } else { "x" } } else { h };
        let h = if let Some(t) = t { self.fresh_over(u32::MAX, p, proof_tag(s), es, t) } else { self.fresh(u32::MAX, p, proof_tag(s), es) };
        let h = if t == 0 { r } else { self.hoist(r, a, p, s, t) };
        let h = self.conv(h, p, p2, true);
        let h = self.l.hints.get(&x).map_or("x", |&n| show(n));
        let h = self.to_el(t, s, p);
        let k = &self.known;
        let k = &self.known;
        let keep = |a: A| a == NONE || !gone[a as usize];
        let key = (e, want, self.l.in_proof);
        let key = (p, s, self.l.in_proof);
        let key = (xs[p.params], d, p.index as u32, self.l.in_proof);
        let kind = sig.params[ind.params + i as usize].kind;
        let Kind::Ind(i) = &decl(c).kind else { return None };
        let Kind::Ind(ind) = &decl(s).kind else { fail!("proj", "{}", self.cx.show(w, 3)) };
        let l = self.cx.above(&[e, t]);
        let l = self.cx.above(es).max(self.cx.level(ty) + 1).max(self.l.o.depth(t) / 2 + 1);
        let l = self.cx.above(es).max(self.cx.level(ty) + 1);
        let l = self.cx.sort_of(t);
        let label = field_label(u.item, i as usize);
        let ls: Vec<&str> = u.alevels.split(", ").collect();
        let m = self.cx.mark();
        let m = self.cx.mark();
        let m = self.cx.mark();
        let m = self.cx.mark();
        let m = self.cx.mark();
        let m = self.cx.mark();
        let m = self.cx.mark();
        let m = self.cx.mark();
        let m = self.cx.mark();
        let m = self.cx.mark();
        let m = self.cx.mark();
        let m = self.cx.mark();
        let more = match n { Some(n) if tag != UNBUNDLED => show(n).bytes().take_while(|&b| b != b'.').fold(0u32, |h, b| h.wrapping_mul(31).wrapping_add(b as u32)) % 4093 + 1 << 20, _ => 0 };
        let mut acc = vec![];
        let mut l = self.cx.call("List.nil", &[z], &[ch]);
        let mut o = self.other.take().unwrap_or_default();
        let mut r = 0;
        let mut r = None;
        let mut t = self.cx.const_type(c, ls);
        let mut t = self.cx.infer(x);
        let mut t = SIDE.take().filter(|t| t.cx.nodes.len() < 8_000_000).unwrap_or_else(|| Box::new(Tr::new()));
        let mut v = self.val(x);
        let mut y = r;
        let n = args.len().min(sig.params.len());
        let n = self.cx.binder_name(b);
        let named = (0..n).rposition(|i| coded || sig.params[i].mode != Mode::Explicit || takes[i]).map_or(NONE as usize, |i| i + 1);
        let names: Vec<String> = self.aux.drain(k..).map(|s| s.name).collect();
        let no = self.sh(Shape::False);
        let o = &mut self.l.o;
        let own = label == "0" || i == 0 && crate::base::view(u.item);
        let p = decl(c).proj.unwrap();
        let p = if self.shape(s) == Shape::Rec { p } else { self.view(p) };
        let p = if shape == Shape::Rec { self.unalias(p0) } else { self.view(p0) };
        let p = self.unalias(p);
        let p = self.view(p);
        let Pi(d, _) = self.cx.n(t) else { unreachable!() };
        let prop = self.cx.mk(Sort(z));
        let q = self.cx.infer(e);
        let r = attempt(|| f(self));
        let r = f(self, x);
        let r = if let (Shape::And(a, b), true) = (self.shape(s), true) {
        let r = if mere { let (h, l) = (self.is_prop_form(s, b), self.l.o.sym("prop")); let (l, h) = (self.l.o.list(&[l]), self.l.o.list(&[h])); self.l.o.mk(AN::Record(l, h)) } else { self.form_ty(s, b) };
        let r = match self.shape(s) {
        let r = o.mk(AN::Record(ls, xs));
        let r = self.at("El-mere", "", &[("{p", c)]);
        let r = self.coerce(t, s1, p1, s, p);
        let r = self.conv(v, t, dom, false);
        let r = self.cx.bind(Lam, &xs, b);
        let r = self.data(b, want);
        let r = self.infer(e);
        let r = self.project(p.index as u32, xs[p.params], Some(d));
        let r = self.same_form_in(s, p, q);
        let r = t.apart(f);
        let r = { let _d = crate::cases::Dearly::of(self.l.item); self.check(a, p, s) };
        let s = self.shape_of(a, Style::Native, false);
        let s = self.shape_of(p, Style::Native, false);
        let saved = std::mem::take(&mut self.l);
        let shape = self.shape(s);
        let shape = self.shape(s);
        let shape = self.shape(s);
        let Shape::Not(a) = self.shape(s) else { return (s, p) };
        let t = self.cx.const_type(i.ctors[0], ls);
        let t = self.cx.infer(a);
        let t = self.cx.infer(e);
        let t = self.cx.squash(m);
        let t = self.cx.take(m);
        let t = self.cx.take(m);
        let t = self.cx.take(m);
        let t = self.cx.take(m);
        let t = self.cx.take(m);
        let t = self.cx.take(m);
        let t = self.cx.take(m);
        let t = self.cx.take(m);
        let t = self.cx.take(m);
        let t = self.l.o.mk(AN::Ann(u, t));
        let tag = self.first_tag(xs[0]);
        let tr = self.cx.take(m);
        let tr = self.cx.take(m);
        let turned = made.uniform && self.sig(made.item).params[ind.params + i as usize].kind == PK::Data;
        let u = self.form_ty(s, p);
        let v = self.l.o.new_var(&if code { crate::names::code_of(h) } else { h.to_string() }, self.cx.level(x) * 2 + code as u32);
        let vs: Vec<V> = xs.iter().map(|&x| self.v(x, false)).collect();
        let vs: Vec<V> = xs.iter().map(|&x| self.v(x, false)).collect();
        let w = self.cx.whnf(t);
        let was = std::mem::replace(&mut self.l.in_proof, true);
        let x = self.cx.local(l, ty, tag | more);
        let x = self.fresh(node, a, proof_tag(s), es);
        let x = self.fresh(xs[1], xs[0], tag, xs);
        let xs = self.cx.open_pis(t, 1, usize::MAX).0;
        let z = self.cx.lzero();
        match (self.shape(u), self.shape(u2)) {
        match self.binding(e) {
        match self.binding(e) {
        match self.cx.n(e) {
        match self.cx.n(h) {
        match shape {
        match shape {
        match shape {
        match want { Want::Val => a, Want::Ty => self.l.o.proj(a, "carrier"), Want::Code => self.l.o.proj(a, "coded") }
        o.optional(u, r)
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
        r.min(2)
        seen.insert((e, k), r.min(2));
        self.apply_proof(t, s, p, &xs[from..])
        self.cx.call("String.ofList", &[], &[l])
        self.cx.drop_to(m);
        self.cx.n(e).map(|x, d| { if r < 2 { r += self.uses(x, k + d, seen) } x });
        self.cx.push(t);
        self.cx.push(t);
        self.cx.push(t);
        self.cx.push(t);
        self.cx.push(t);
        self.cx.push(t);
        self.cx.push(t);
        self.cx.push(t);
        self.cx.push(tr);
        self.cx.push(tr);
        self.data.retain(|k, _| !k.2); self.forms.retain(|k, _| !k.2); self.projected.retain(|k, _| !k.3);
        self.dec.elim.later.retain(|x| !names.contains(&x.0));
        self.field(v, w, i, x)
        self.from_el(h, s2, p2)
        self.has(a, Has::Form(s, p), t, 1);
        self.has(r, Has::Type(dom), t, 1);
        self.has_else(t, if enc { s } else { EL }, p0);
        self.has_else(t, s, p);
        self.has_own(a, Has::Form(s, p), t);
        self.has_own(a, match want { Want::Val => Has::TypeOf(e), Want::Ty => Has::Universe(e), Want::Code => Has::Code(e) }, t);
        self.has_own(r.0, match r.2 { Some(s) => Has::Form(s, r.1), None => Has::Type(r.1) }, t);
        self.hoisted.retain(|_, h| keep(*h));
        self.inferred.clear(); self.checked.clear(); self.split.steps.clear(); self.split.closed.clear(); self.paths.forget();
        self.l = saved;
        self.l.checked.insert((e, p, s), (a, t));
        self.l.data.insert(key, (a, t));
        self.l.forms.insert(key, (r, t));
        self.l.in_proof = false;
        self.l.in_proof = true;
        self.l.in_proof = was;
        self.l.inferred.insert(e, (a, s, p, t));
        self.l.o.global(&n, &ls[..ls.len() - k].join(", "))
        self.l.o.inferable(r.0).then_some(r)
        self.l.o.lams(&vs, r)
        self.l.o.lams(&vs, r)
        self.l.projected.insert(key, (r, t));
        self.l.vars.insert((x, code), v);
        self.lam(v, r)
        self.named_local(b, l, ty, tag)
        self.named_local(b, l, ty, tag)
        self.other = Some(o);
        self.short(name, levels, xs).unwrap_or_else(|| self.l.o.call(name, levels, xs))
        self.sorts.insert((c, ls), r);
        self.split.steps.retain(|_, x| keep(x.0)); self.split.closed.retain(|_, x| keep(x.0));
        SIDE.set(Some(t));
        Some(if name == "Eqᵖ" {
        Some(Ok((a, v, b, node, rest.to_vec())))
        std::mem::swap(&mut self.data, &mut o.data); std::mem::swap(&mut self.forms, &mut o.forms); std::mem::swap(&mut self.projected, &mut o.projected);
        std::mem::swap(&mut self.inferred, &mut o.inferred); std::mem::swap(&mut self.checked, &mut o.checked); std::mem::swap(&mut self.paths, &mut o.paths);
        t.cx.side = true;
        term
        thread_local!(static SIDE: std::cell::Cell<Option<Box<Tr>>> = Default::default());
        Tr { cx: Cx::default(), l: State::default(), shapes: Shapes::default(), uses: Map::default(), sorts: Map::default(), congrs: Map::default(), may_form: Map::default(), formed: Map::default(), open: None,
        true
        true
        v
        vs.iter().rev().fold(r, |r, &v| self.lam(v, r))
        x
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        } else if let Shape::Iff(a, b) = self.shape(s) {
        } else if name == "Existsᵖ" {
        } else {
        } else {
        })
        };
        };
        };
        };
    // Data
    // Levels
    // Obligations
    // Proofs
    // Variables
    /// A datum as an argument.
    /// A let or a redex at the head: the bound type, value, and the node that names it; or the term with the value put in.
    /// A local for the binder of node b, above the terms es.
    /// A parameter that is a type (or its Mere) at its arguments.
    /// A projection function at its structure, as a projection.
    /// A proof as an argument, in data or in a proof.
    /// A term of the type 'from' stands where 'to' is wanted. For a proof both are read as El.
    /// A term that can stand at a head and more than once.
    /// An argument of a first-class function.
    /// As fresh, and above the variables of t.
    /// Before a second translation of a proof.
    /// Before a second translation of data.
    /// Binders of different names have different variables.
    /// Do the types of the shape s at p and at q convert? The trace is pushed if so.
    /// Drops the lemmas from the k-th on, and all that is kept of terms that name them.
    /// e proves p in the shape s.
    /// e proves p. Its own term, shape and type, if antt infers a type near p.
    /// e, η-expanded until its head has k more arguments.
    /// enc: from the shape s to El, else back.
    /// Equal with no hard step; the trace is pushed if so.
    /// f : t, as a function.
    /// Field i of x: the term, its Lean type, and its shape if it is a proof.
    /// From a term of U.
    /// How often the variable k stands in e, written out as a tree; 2 for more.
    /// In the body of a sealed definition, which has an unfolding line.
    /// In the second pass: the definitions that unfold everywhere.
    /// Introductions against their native forms.
    /// Lemmas for proofs of classes.
    /// Other decompiled proofs with their lines: the shortest text is taken.
    /// Runs f on the thread's second Tr: what all threads share is computed there, so that the first goes the same way whoever computes it.
    /// Runs f with a declaration's state of its own.
    /// Slots made on the way.
    /// That El of the predicate a is a family of propositions.
    /// The AnTT type of the elements of t.
    /// The AnTT type of the proofs of p in the shape s.
    /// The carrier or the code of a family, as a function of its arguments.
    /// The conversion is soft and unfolds little. The trace is pushed if so.
    /// The decompiled proofs, by slot.
    /// The family of the forms of the predicate a in the shape s, or that they are propositions.
    /// The head at the arguments of its telescope, and the type of what is left. coded: explicit parameters become implicit (a code instance).
    /// The level of form_ty s p.
    /// The level of ty t.
    /// The parts of items that the text names.
    /// The proof t of p at further arguments.
    /// The Sort of form_ty s p, if something of data stands in it.
    /// The Sort of the record of a structure of proofs, if it is above Type 0.
    /// The structure stands at the parameters that are written.
    /// The tag of a first-class variable of this type.
    /// The term, its shape and what it proves.
    /// The variable of λ x _ _. x
    /// What is kept of translated terms changes place with another set.
    /// What the statements of hoisted proofs need.
    /// What they unfold.
    /// λ h. f h, for a new variable h that proves p in the shape s.
    checked: Map<(E, E, Sh), (A, T)>,
    fn bundle(&mut self, t: E) -> A {
    fn connective(&mut self, c: Name, e: E, xs: &[E]) -> Option<A> {
    fn data(&mut self, e: E, want: Want) -> A {
    fn data_new(&mut self, e: E, want: Want) -> A {
    fn field(&mut self, v: A, w: E, i: u32, x: E) -> (A, E, Option<Sh>) {
    fn form_arg(&mut self, a: E, dom: E, arity: u32, s: Sh, mere: bool) -> A {
    fn named_local(&mut self, b: E, l: u32, ty: E, tag: u32) -> E {
    fn project_proof(&mut self, i: u32, x: E, at: Option<E>) -> (A, E, Option<Sh>) {
    fn same_form_in(&mut self, s: Sh, p: E, q: E) -> bool {
    fn shortcut(&mut self, e: E, p: E, s: Sh) -> Option<A> {
    fn spell(&mut self, s: &str) -> E {
    fn unstated(&mut self, e: E, p: E) -> Option<(A, Sh, E)> {
    forms: Map<(E, Sh, bool), (A, T)>,
    other: Option<Box<State>>,
    projected: Map<(E, E, u32, bool), ((A, E, Option<Sh>), T)>,
    pub any: Option<V>,
    pub aux: Vec<Slot>,
    pub calls: crate::wrap::Calls,
    pub congrs: Map<Name, Option<std::rc::Rc<crate::lines::Congr>>>,
    pub cx: Cx,
    pub data: Map<(E, Want, bool), (A, T)>,
    pub dec: crate::dec::Dec,
    pub dims: Map<u32, V>,
    pub fn across(&mut self, t: A, s: Sh, p0: E, enc: bool) -> A {
    pub fn alev(&mut self, t: E) -> String {
    pub fn apart<R>(&mut self, f: impl FnOnce(&mut Tr) -> R) -> Result<R, Fail> {
    pub fn apply(&mut self, e: E, want: Want) -> A {
    pub fn apply_proof(&mut self, mut t: A, mut s: Sh, mut p: E, xs: &[E]) -> (A, Sh, E) {
    pub fn as_pi(&mut self, f: A, t: E, proof: bool) -> (A, E, E) {
    pub fn as_proj(&mut self, c: Name, ls: Ls, xs: &[E]) -> (A, E, Option<Sh>) {
    pub fn as_whnf(&mut self, x: A, t: E, proof: bool) -> (A, E) {
    pub fn aside<R>(&mut self, f: impl FnOnce(&mut Tr) -> R) -> Result<R, Fail> {
    pub fn base(&mut self, name: &str, levels: &str, xs: &[A]) -> A {
    pub fn binding(&mut self, e: E) -> Option<Result<(E, E, E, E, Vec<E>), E>> {
    pub fn bound(&mut self, (a, v, b, node, rest): (E, E, E, E, Vec<E>), es: &[E]) -> (E, A, A, E) {
    pub fn check(&mut self, e: E, p: E, s: Sh) -> A {
    pub fn check_new(&mut self, e: E, p: E, s: Sh) -> A {
    pub fn code(&mut self, t: E) -> A { self.data(t, Want::Code) }
    pub fn coerce(&mut self, t: A, s: Sh, p: E, s2: Sh, p2: E) -> A {
    pub fn conv(&mut self, term: A, from: E, to: E, proof: bool) -> A {
    pub fn data_arg(&mut self, a: E, dom: E) -> A {
    pub fn ends(&mut self, xs: &[E]) -> (String, A, A, A) { (self.alev(xs[0]), self.ty(xs[0]), self.first_arg(xs[1], xs[0]), self.first_arg(xs[2], xs[0])) }
    pub fn eta(&mut self, e: E, k: usize) -> E {
    pub fn ex_body(&mut self, xs: &[E]) -> (E, E) {
    pub fn ex_parts(&mut self, xs: &[E]) -> (String, A, A) {
    pub fn family_arg(&mut self, a: E, dom: E, arity: u32, want: Want) -> A {
    pub fn first_apply(&mut self, mut f: A, mut t: E, args: &[E]) -> A {
    pub fn first_arg(&mut self, a: E, dom: E) -> A { if self.cx.is_prop(dom) { self.proof_arg(a, dom, EL) } else { self.data_arg(a, dom) } }
    pub fn first_tag(&mut self, ty: E) -> u32 { if self.cx.is_prop(ty) { proof_tag(EL) } else { DATA } }
    pub fn forget_data(&mut self) { self.data.retain(|k, _| k.2); self.forms.retain(|k, _| k.2); self.projected.retain(|k, _| k.3) }
    pub fn forget_proofs(&mut self) {
    pub fn form_lev(&mut self, s: Sh, p: E) -> String { match self.form_sort(s, p) { None => "0".into(), Some(l) => level::alevel(&mut self.cx, l) } }
    pub fn form_sort(&mut self, s: Sh, p: E) -> Option<L> {
    pub fn form_ty(&mut self, s: Sh, p: E) -> A {
    pub fn fresh(&mut self, b: E, ty: E, tag: u32, es: &[E]) -> E {
    pub fn fresh_over(&mut self, b: E, ty: E, tag: u32, es: &[E], t: A) -> E {
    pub fn from_el(&mut self, t: A, s: Sh, p: E) -> A { self.across(t, s, p, false) }
    pub fn give_up(&mut self, k: usize) {
    pub fn global(&mut self, u: &Use, part: &'static str) -> A {
    pub fn has_val(&self, e: E) -> bool { self.l.data.contains_key(&(e, Want::Val, self.l.in_proof)) }
    pub fn infer(&mut self, e: E) -> (A, Sh, E) {
    pub fn infer_new(&mut self, e: E) -> (A, Sh, E) {
    pub fn mere_arg(&mut self, a: E, dom: E, arity: u32) -> A {
    pub fn name(&mut self, item: ItemId, part: &'static str) -> String { self.l.used.insert((item, part)); item_name(item, part) }
    pub fn named_term(&mut self, t: A, s: Sh, p: E, f: impl FnOnce(&mut Tr, A) -> A) -> A {
    pub fn near(&mut self, a: E, b: E) -> bool {
    pub fn new() -> Tr {
    pub fn not_as_pi(&mut self, s: Sh, p: E) -> (Sh, E) {
    pub fn over(&mut self, s: Sh, p: E, es: &[E], t: Option<A>, f: impl FnOnce(&mut Tr, A) -> A) -> A {
    pub fn plain_at(&mut self, p: E, code: bool) -> A { let (h, xs) = self.cx.spine(p); let (f, t) = (self.var(h, code), self.cx.local_type(h)); self.first_apply(f, t, &xs) }
    pub fn project(&mut self, i: u32, x: E, at: Option<E>) -> (A, E, Option<Sh>) {
    pub fn proof_arg(&mut self, a: E, p: E, s: Sh) -> A {
    pub fn record_sort(&mut self, p: E) -> Option<L> {
    pub fn same_form(&mut self, s: Sh, p: E, q: E) -> bool {
    pub fn soft(&mut self, a: E, b: E) -> bool {
    pub fn stated(&mut self, e: E, p: E) -> (A, Sh, E) {
    pub fn swap_memo(&mut self) {
    pub fn telescope(&mut self, mut f: A, mut t: E, sig: &Sig, takes: &[bool], args: &[E], coded: bool) -> (A, E) {
    pub fn to_el(&mut self, t: A, s: Sh, p: E) -> A { self.across(t, s, p, true) }
    pub fn ty(&mut self, t: E) -> A { self.data(t, Want::Ty) }
    pub fn unbundle(&mut self, a: A, want: Want) -> A {
    pub fn uses(&self, e: E, k: u32, seen: &mut Map<(E, u32), u8>) -> u8 {
    pub fn v(&mut self, x: E, code: bool) -> V {
    pub fn val(&mut self, e: E) -> A { self.data(e, Want::Val) }
    pub fn var(&mut self, x: E, code: bool) -> A { let v = self.v(x, code); self.l.o.var(v) }
    pub formed: Map<(Name, Ls, Vec<(usize, Sh)>), Arc<Sig>>,
    pub found: Vec<Slot>,
    pub hints: Map<E, Name>,
    pub hoisted: Map<(A, E), A>,
    pub in_proof: bool,
    pub inferred: Map<E, (A, Sh, E, T)>,
    pub item: ItemId,
    pub known: Known,
    pub l: State,
    pub may_form: Map<(Name, Ls), Vec<(usize, usize)>>,
    pub ne: Name, pub ge: Name, pub gt: Name, pub id: Name, pub nat: Name, pub refl: Name, pub rfl: Name, pub and_intro: Name, pub iff_intro: Name, pub let_fun: Name, pub ndrec: Name }
    pub o: Out,
    pub open: Option<&'static Set<ItemId>>,
    pub paths: crate::paths::Memo,
    pub ralts: Map<String, Vec<(A, Vec<String>)>>,
    pub rec: crate::rec::Memo,
    pub rlines: Map<String, Vec<String>>,
    pub rterms: Map<String, A>,
    pub shapes: Shapes,
    pub shut_body: bool,
    pub sig_extra: Vec<T>,
    pub sites: crate::inst::Sites,
    pub split: crate::split::Split,
    pub types: crate::stated::Types,
    pub used: Set<(ItemId, &'static str)>,
    pub uses: Map<(Name, Ls), (Use, Arc<Sig>)>,
    pub vars: Map<(E, bool), V>,
    sorts: Map<(Name, Ls), Option<L>>,
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
#[derive(Clone, Default)]
#[derive(Default)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! The translation of terms: val, ty and code for data, check and infer for proofs.
/// A stated type is left out if it is so few unfoldings away from the type that antt will meet.
/// What one declaration's translation keeps.
const NEAR: usize = 8;
impl State {
impl Tr {
pub const DATA: u32 = 0;
pub const UNBUNDLED: u32 = 1;
pub enum Want { Val, Ty, Code }
pub fn proof_tag(s: Sh) -> u32 { s + 2 }
pub struct Known { pub eq: Name, pub and: Name, pub iff: Name, pub or: Name, pub not: Name, pub exists: Name, pub tru: Name, pub fals: Name,
pub struct State {
pub struct Tr {
use crate::base::{field_label, item_name};
use crate::env::*;
use crate::fail;
use crate::inst::Site;
use crate::kernel::T;
use crate::level::{self, ItemId, Use};
use crate::out::*;
use crate::sig::*;
use crate::stated::Has;
use crate::term::{N::*, *};
use crate::util::*;
use std::sync::Arc;
}
}
}
}
