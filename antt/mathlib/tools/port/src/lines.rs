






                    (App(f, x), App(g, y)) | (Lam(f, x), Lam(g, y)) | (Pi(f, x), Pi(g, y)) => todo.extend([(f, g), (x, y)]),
                    (Local(..), Local(..)) => { own.insert(a); if a != b && !pairs.contains(&(a, b)) { pairs.push((a, b)) } }
                    (Proj(_, _, x), Proj(_, _, y)) => todo.push((x, y)),
                    // above all that the line may give it as an argument
                    _ => if a != b { return None },
                    _ => return None,
                    if !self.soft(d, xs[0]) { return None }
                    if k == K::Funext { return Some(x) }
                    if let Some(r) = if fits { self.line_path(e, p, u, a, b) } else { None } { return Some(if s == EL { self.to_el(r, path, p) } else { r }) }
                    if let Some(r) = self.rewritten(f) { let r = self.cx.apps(r, &xs[n..]); return Some(self.infer(r)) }
                    K::EqSelf if back && trivial => { let ls = self.cx.ls(ls); self.cx.call("Eq.refl", &ls, &ys) }
                    K::EqTrue if back && trivial => ys[1],
                    K::Propext => self.lean(if back { "Iff.mpr" } else { "Iff.mp" }, &[ys[0], ys[1], ys[2], xs[3]]),
                    K::Refl | K::Rfl => xs[3],
                    K::Symm => self.lean(if back { "Eq.mp" } else { "Eq.mpr" }, &[xs[1], xs[0], ys[3], xs[3]]),
                    K::Trans => { let r = self.lean("Eq.mp", &[xs[0], ys[2], ys[4], xs[3]]); self.lean("Eq.mp", &[ys[2], xs[1], ys[5], r]) }
                    K::Trans if back => { let r = self.lean("Eq.mpr", &[ys[2], xs[1], ys[5], xs[3]]); self.lean("Eq.mpr", &[xs[0], ys[2], ys[4], r]) }
                    let (h, f, g) = (self.cx.inst(h, &[y]), self.cx.beta(xs[n - 3], &[y]), self.cx.beta(xs[n - 2], &[y]));
                    let (i, mut r, mut ps) = ((zs[1] == z) as usize, [part(self, 0), part(self, 1)], [zs[0], zs[1]]);
                    let (r, fam) = (self.l.o.lam(v, r), self.cx.bind(Pi, &[y], u));
                    let (t, s, p) = self.infer(f);
                    let (v, from, to) = (self.v(y, false), self.line_end(&mv, body, false), self.line_end(&mv, body, true));
                    let (ys, q) = self.cx.open_pis(a, xs.len() as u32 + 1, usize::MAX);
                    let [from, to] = [from, to].map(|x| { let l = self.cx.bind(Lam, &[y], x); let Lam(d, b) = self.cx.n(l) else { unreachable!() }; self.cx.remk(xs[n - 1], Lam(d, b)) });
                    let a = self.cx.local_type(xs[j]);
                    let body = self.along_line(mo, h, u, f, g)?;
                    let d = self.vars[v as usize].depth;
                    let f = self.cx.apps(f, &xs[..n]);
                    let fits = self.along_congr(&mut mo, e).is_some();
                    let floor = self.cx.local(mo.top, d, tag);
                    let m = self.cx.mark();
                    let mark = mo.mv.len();
                    let mv = mo.mv.split_off(mark);
                    let r = self.first_arg(body, u);
                    let r = self.settle(&mv, r);
                    let r = self.subst(b, &[(v, x)].into_iter().collect(), d, &mut Map::default());
                    let tag = self.first_tag(d);
                    let u = if k == K::Funext { self.cx.beta(xs[1], &[y]) } else { sort(self, f) };
                    let x = self.mover(mo, fam, r, from, to);
                    let y = self.fresh(xs[n - 1], d, tag, &[&xs[..], &[floor]].concat());
                    let z = self.cx.app(x, z);
                    let z = self.cx.mk(Var(0));
                    let zs: Vec<E> = ys.iter().copied().filter(|&y| !self.cx.is_proof(y)).collect();
                    mo.top = mo.top.max(self.cx.level(y));
                    ps[i] = side(ys[2], ys[3]);
                    r[i] = self.lean(name, &[ys[2], ys[3], ys[5], r[i]]);
                    return r;
                    return Some(self.apply_proof(t, s, p, &xs[n..]))
                    return Some(self.cx.remk(xs[n - 1], Pi(d, z)));
                    seen.insert(a, r);
                    self.cx.call("And.intro", &[], &[ps[0], ps[1], r[0], r[1]])
                    self.cx.drop_to(m);
                    self.equation(q).is_some_and(|q| q[1] == self.cx.apps(u, &zs) && q[2] == self.cx.apps(v, &zs))
                _ => return e,
                _ => unreachable!(),
                along(self, xs[0], xs[1], xs[4], f, xs[5], xs[3])
                AN::App(g, x)
                AN::Coe(v, l) => { let xs = self.lists[l as usize].clone(); let xs = [xs[0], xs[1], inner(self, xs[2]), go!(xs[3])]; AN::Coe(v, self.list(&xs)) }
                AN::Inst(v, b) => AN::Inst(v, inner(self, b)),
                AN::Lam(v, b) => AN::Lam(v, inner(self, b)),
                AN::Let(v, t, e, b) => AN::Let(v, go!(t), go!(e), inner(self, b)),
                AN::Pi(m, v, t, b) => AN::Pi(m, v, go!(t), inner(self, b)),
                AN::Sigma(v, t, b) => AN::Sigma(v, go!(t), inner(self, b)),
                AN::TLam(v, t, b) => AN::TLam(v, go!(t), inner(self, b)),
                else if c == self.known.and && zs.len() == 2 && zs.contains(&z) && zs.iter().any(|&w| self.cx.level(w) < l) {
                if !matches!(o.n(h), AN::Global(g, _) if crate::names::is_ctor(o.text(g)) || short(o.text(g))) { return f }
                if !matches!(self.cx.n(zs[4]), Const(c, _) if c == self.known.and) { return None }
                if !right { return Some(along(self, t, b, c, f, h2, h1)) }
                if !self.cheap() || !matches!(self.shape(s), Shape::El | Shape::Rec) { return None }
                if !self.soft(xs[0], ys[0]) { return None }
                if !self.soft(xs[0], ys[0]) || !self.fits_line(b, q) { return None }
                if c == self.known.not && zs == [z] { lam(self, side(ys[2], ys[3]), &mut |tr, y| { let z = tr.lean(other, &[ys[2], ys[3], ys[5], y]); tr.cx.app(x, z) }) }
                if let (AN::Lam(v, b), true) = (self.n(g), g != f) {
                if let (Lam(..), Lam(d, b)) = (self.cx.n(ys[3]), self.cx.n(r)) { self.cx.remk(ys[3], Lam(d, b)) } else { r } }
                if let (Some([u, a, b]), true) = (self.equation(p), s == EL || s == path) {
                if let Lam(d, h) = self.cx.n(xs[n - 1]) {
                if s != path { return None }
                if s == EL { let r = self.check(e, p, path); return Some(self.to_el(r, path, p)) }
                if self.cheap() { if let Some(r) = self.inside(back, h, xs[3]) { return Some(r) } }
                if self.cx.level(b) > l { return None }
                if xs.len() > n {
                let (a, mut b) = (part(self, 0), part(self, 1));
                let (back, h) = (k == K::Mpr, self.bare(xs[2]));
                let (f, x) = (self.along_line(mo, xs[6], u, xs[2], xs[3])?, self.along_line(mo, xs[7], xs[0], xs[4], xs[5])?);
                let (f, xs) = self.cx.spine(e);
                let (f, zs) = self.cx.spine(b);
                let (g, x) = (go!(f), go!(x));
                let (h, a, b) = (self.check(xs[2], ys[(k == K::Inr) as usize], EL), self.val(ys[0]), self.val(ys[1]));
                let (h, l, a, f) = (self.check(xs[3], q, EL), self.alev(ys[0]), self.ty(ys[0]), self.val(p));
                let (k2, ys, ls) = self.kind(h)?;
                let (l, right) = (self.cx.above(&xs), matches!(self.kind(self.bare(h2)), Some((K::Trans, ..))));
                let (p, q) = (self.along_line(mo, xs[4], u, xs[0], xs[1])?, self.along_line(mo, xs[5], v, xs[2], xs[3])?);
                let (p, q, h) = (self.cx.beta(f, &[a]), self.cx.beta(f, &[b]), self.congr_arg(t, a, b, f, h1));
                let (path, mut mo) = (self.sh(Shape::Path), self.new_motion(&[e, p], false));
                let (t, r) = (o.call("◌∨₁◌", l, &xs[2..4]), o.call("or-out-con", "", &[xs[6], xs[4], xs[5]]));
                let (t, s1, p1) = self.tried(|tr| tr.transport(k, &xs, Some((s, p))))?;
                let (t, s1, p1) = self.tried(|tr| tr.transport_proof(xs[..].try_into().unwrap(), Some((s, p))))?;
                let (u, a, b) = (self.sh(Shape::Pi(Some(EL), EL)), self.cx.mk(Pi(ys[0], ys[1])), self.cx.mk(Pi(ys[1], ys[0])));
                let (u, v) = (sort(self, xs[0]), sort(self, xs[2]));
                let (w, q) = (self.first_arg(xs[2], ys[0]), self.cx.beta(ys[1], &[xs[2]]));
                let (w, q) = (self.first_arg(xs[2], ys[0]), self.cx.beta(ys[1], &[xs[2]]));
                let (x, y) = (self.cx.local(l, d, DATA), self.cx.local(l + 1, d, DATA));
                let [t, a, b, c, h1, h2] = xs[..] else { unreachable!() };
                let [u, a, b] = self.equation(p)?;
                let a = self.lean(name, &[zs[2], zs[3], zs[5], a]);
                let AN::App(_, f) = self.l.o.n(f) else { return None };
                let b = self.cx.beta(ys[4], &[z]);
                let b = self.cx.inst(b, &[x, y]);
                let by = (0..xs.len()).find(|&j| {
                let c = self.cx.head_const(f)?;
                let f = if right { self.mk_eq(t, x, c) } else { self.mk_eq(t, a, x) };
                let f = self.cx.bind(Lam, &[x], b);
                let f = self.cx.bind(Lam, &[x], f);
                let fixed = own.iter().any(|&w| { let a = self.cx.local_type(w); self.cx.abstr(a, &[u]) != a });
                let h = if k == K::Inl { self.check(xs[2], ys[0], a) } else { self.check(xs[2], ys[1], b) };
                let h = self.check(xs[3], q, b);
                let l = self.cx.above(&xs);
                let Lam(_, b) = self.cx.n(b) else { return None };
                let Lam(d, b) = self.cx.n(xs[2]) else { return None };
                let mut h = f;
                let n = xs.len();
                let path = self.sh(Shape::Path);
                let q = if k == K::Fun { ys[5] } else { b = self.lean(name, &[ys[4], ys[5], ys[7], b]); side(ys[4], ys[5]) };
                let q = self.cx.infer(e);
                let r = [self.val(ys[0]), self.val(ys[1]), self.check(xs[2], a, u), self.check(xs[3], b, u)];
                let r = [self.val(ys[0]), self.val(ys[1]), self.check(xs[2], ys[0], EL), self.check(xs[3], ys[1], EL)];
                let r = self.l.o.tuple(&[w, h]);
                let r = self.tried(|tr| tr.intro(k, &xs, q, EL))?;
                let short = |g: &str| h == f && matches!(g, "all-at" | "eq-out" | "and-fst" | "and-snd" | "iff-fst" | "iff-snd" | "not-at");
                let Some((K::Arg, zs, _)) = self.kind(self.bare(ys[if k == K::Fun { 4 } else { 6 }])) else { return None };
                let t = self.form_ty(s, p);
                let trivial = self.cx.is(xs[3], "True.intro");
                let u = self.cx.mk(Pi(xs[0], xs[1]));
                let x = self.cx.local(l, t, DATA);
                let z = self.cx.local(l, ys[0], DATA);
                match (self.cx.n(a), self.cx.n(b)) {
                match k2 {
                o.optional(t, r)
                out.push((place(u), place(v), by, fixed));
                return Some(self.cx.beta(f, &[x]));
                return Some(self.cx.mk(Pi(p, q)));
                self.cx.call("And.intro", &[], &[side(zs[2], zs[3]), q, a, b])
                self.lean("Eq.mpr", &[p, q, h, h2])
                self.line_path(e, p, u, a, b)
                self.small(&[t]).then(|| con(self, if k == K::Inl { "inl-con" } else { "inr-con" }, &[h]))
                Some((K::Arg, xs, _)) if self.cheap() && matches!(self.cx.n(xs[4]), Lam(_, b) if self.cx.n(b) == Var(0)) => e = xs[5],
                Some((K::Id, xs, _)) => e = xs[1],
                Some((K::Symm, xs, _)) if self.cheap() => match self.kind(xs[3]) { Some((K::Symm, ys, _)) => e = ys[3], Some((K::Refl | K::Rfl, ..)) => e = xs[3], _ => return e },
                Some(con(self, "∣◌∣₁", &[r]))
                Some(if self.small(&[a, b]) { con(self, if k == K::Inl { "or-l-con" } else { "or-r-con" }, &[h]) } else { self.l.o.call(if k == K::Inl { "∨ᵖ_left" } else { "∨ᵖ_right" }, "", &[a, b, h]) })
                Some(if self.small(&[a, f]) { con(self, "ex-in-con", &[w, h]) } else { self.l.o.call("∃ᵖ_of", &l, &[a, f, w, h]) })
                Some(self.base("↔ᵖ_intro", "", &r))
                Some(self.base("∧ᵖ_intro", "", &r))
                Some(self.coerce(r, EL, q, s, p))
                Some(self.coerce(t, s1, p1, s, p))
                Some(self.coerce(t, s1, p1, s, p))
                while let AN::App(g, _) | AN::Named(g, ..) = o.n(h) { h = g }
                }
                }
                }
                }
                }
                }
                } else { return None }
                });
            "¬ᵖ_elim" if o.inferable(xs[1]) => o.call("not-at", "", &xs[1..]),
            "¬ᵖ_intro" => con(o, "Notᵖ", "", 1, "not-con", &xs[1..]),
            "↔ᵖ_intro" => con(o, "Iffᵖ", "", 2, "iff-con", &xs[2..]),
            "∀ᵖ_elim" if o.inferable(xs[2]) => o.call("all-at", "", &xs[2..]),
            "∀ᵖ_intro" => con(o, "Allᵖ", l, 2, "all-con", &xs[2..]),
            "∃ᵖ_intro" if o.inferable(xs[4]) => con(o, "Existsᵖ", one, 2, "ex-con", &[xs[4], xs[3]]),
            "∧ᵖ_intro" => con(o, "Andᵖ", "", 2, "and-con", &xs[2..]),
            "∧ᵖ_left" | "∧ᵖ_right" | "↔ᵖ_mp" | "↔ᵖ_mpr" if o.inferable(xs[2]) => o.call(match name { "∧ᵖ_left" => "and-fst", "∧ᵖ_right" => "and-snd", "↔ᵖ_mp" => "iff-fst", _ => "iff-snd" }, "", &xs[2..]),
            "∨ᵖ_elim" if o.inferable(xs[6]) => {
            "∨ᵖ_intro" if o.inferable(xs[6]) => con(o, "Orᵖ", "", 2, "or-con", &[xs[6], xs[4], xs[5]]),
            "≡ᵖ_elim" if o.inferable(xs[4]) => o.call("eq-out", "", &[xs[4], xs[1]]),
            "≡ᵖ_intro" => con(o, "Eqᵖ", l, 3, "eq-con", &xs[3..]),
            ("and_self", 1) if back => return Some(self.cx.call("And.intro", &[], &[ys[0], ys[0], x, x])),
            ("eq_false" | "eq_false'", 2) if !back => return Some(self.cx.app(ys[1], x)),
            ("implies_true", 1) if trivial => return Some(self.cx.mk(Lam(ys[0], x))),
            ("not_false_eq_true", 0) if trivial => { let (f, y) = (self.cx.konst(self.known.fals, &[]), self.cx.mk(Var(0))); return Some(self.cx.mk(Lam(f, y))) }
            (K::AndI, Shape::El) if c == known.and && ys.len() == 2 => {
            (K::ExI, Shape::El) if c == known.exists && ys.len() == 2 => {
            (K::ExI, Shape::Ex(b)) => {
            (K::IffI, Shape::El) if c == known.iff && ys.len() == 2 && self.cheap() => {
            (K::Inl | K::Inr, Shape::El) if c == known.or && ys.len() == 2 => {
            (K::Inl | K::Inr, Shape::Or(a, b)) => {
            _ => false,
            _ => false,
            _ => None,
            _ => None,
            _ => return None,
            _ => return None,
            _ => return None,
            _ => { let q = self.mk_eq(t, a, b); (self.coerce(h, s, p, path, q), a, b) }
            _ => {}
            _ => {}
            AN::Ann(t, e) => AN::Ann(go!(t), go!(e)),
            AN::App(f, x) => {
            AN::App(g, x) => AN::App(go!(g), go!(x)),
            AN::Case(c, s, b) => AN::Case(c, s, go!(b)),
            AN::Coe(v, xs) => AN::Coe(v, all!(xs)),
            AN::Elim(x, ms, cs) => AN::Elim(go!(x), all!(ms), all!(cs)),
            AN::Inst(v, b) => AN::Inst(v, go!(b)),
            AN::Lam(v, b) => AN::Lam(v, go!(b)),
            AN::Let(v, t, e, b) => AN::Let(v, go!(t), go!(e), go!(b)),
            AN::Mark(k, x) => AN::Mark(k, go!(x)),
            AN::Named(g, m, s, x) => AN::Named(go!(g), m, s, go!(x)),
            AN::Pi(m, v, t, b) => AN::Pi(m, v, go!(t), go!(b)),
            AN::Proj(x, l) => AN::Proj(go!(x), l),
            AN::Proj(x, l) => { let x = go!(x); let r = self.field(x, l); seen.insert(a, r); return r }
            AN::Raw(s, xs) => AN::Raw(s, all!(xs)),
            AN::Record(l, xs) => AN::Record(l, all!(xs)),
            AN::Sigma(v, t, b) => AN::Sigma(v, go!(t), go!(b)),
            AN::Site(k, x) => AN::Site(k, go!(x)),
            AN::TLam(v, t, b) => AN::TLam(v, go!(t), go!(b)),
            AN::Tuple(xs) => AN::Tuple(all!(xs)),
            AN::Unfold(k, x) => AN::Unfold(k, go!(x)),
            AN::Var(v) => { let r = by.get(&v).copied().unwrap_or(a); seen.insert(a, r); return r }
            for &(u, v) in &pairs {
            i
            if !(tr.soft(w, u) && tr.soft(from, a) && tr.soft(to, b)) { return None }
            if !matches!(decl(c).kind, Kind::Thm(_)) || !show(c).contains("congr") || KINDS.contains_key(&c) { return None }
            if !self.cheap() || self.l.split.whole.is_none() || !self.fits_line(s, xs[0]) { return None }
            if d.is_some() != self.cx.is_prop(a) || d.is_some_and(|d| !self.fits_line(d, a)) { return false }
            if fixed && mo.mv.len() > mark { return None }
            if let Some(&(K::Ndrec | K::Rec | K::Subst | K::Mp | K::Mpr, n)) = self.cx.head_const(e).and_then(|c| KINDS.get(&c)) {
            if let Some(r) = self.case_infer(e) { return Some(r) }
            if let Some(r) = self.case_rewritten(e) { return Some(self.infer(r)) }
            if let Some(r) = self.tried(|tr| tr.along_congr(mo, e)) { return Some(r) }
            if let Some(r) = self.tried(|tr| tr.by_eqn(e)) { return Some(r) }
            if o.n(x) == AN::Var(v) && o.depth(f) < o.vars[v as usize].depth && o.inferable(f) {
            if self.congruence(c, ls).is_some_and(|k| k.n == self.cx.head_n(e).1) {
            if us.is_empty() || self.cx.subst(l, &us, &vs) != r || self.cx.abstr(t, &us) != t { return None }
            if xs.len() > n { let f = self.cx.apps(f, &xs[..n]); if let Some(r) = self.rewritten(f) { let r = self.cx.apps(r, &xs[n..]); return Some(self.check(r, p, s)) } }
            if xs[0] == p { return Some(self.check(xs[1], p, s)) }
            K::AndI | K::ExI | K::Inl | K::Inr | K::IffI => self.tried(|tr| tr.intro(k, &xs, p, s)).or_else(|| {
            K::Arg if matches!(self.cx.n(ys[0]), Sort(_)) => {
            K::Arg | K::Fun | K::Congr | K::Imp | K::ImpL | K::ImpR | K::Forall | K::Funext | K::Refl | K::Rfl => {
            K::Congr | K::Fun => {
            K::Forall => { let r = lam(self, ys[0], &mut |tr, y| { let z = [ys[1], ys[2], ys[3], x].map(|f| tr.cx.beta(f, &[y])); tr.lean(name, &z) });
            K::Imp if matches!(self.kind(self.bare(ys[4])), Some((K::Refl | K::Rfl, ..))) => lam(self, ys[0], &mut |tr, y| { let z = tr.cx.app(x, y); tr.lean(name, &[ys[2], ys[3], ys[5], z]) }),
            K::Imp if self.cx.is_prop(ys[0]) => lam(self, side(ys[0], ys[1]), &mut |tr, y| { let z = tr.lean(other, &[ys[0], ys[1], ys[4], y]); let z = tr.cx.app(x, z); tr.lean(name, &[ys[2], ys[3], ys[5], z]) }),
            K::ImpL if self.cx.is_prop(ys[0]) => lam(self, side(ys[0], ys[1]), &mut |tr, y| { let z = tr.lean(other, &[ys[0], ys[1], ys[3], y]); tr.cx.app(x, z) }),
            K::ImpR => lam(self, ys[0], &mut |tr, y| { let z = tr.cx.app(x, y); tr.lean(name, &[ys[1], ys[2], ys[3], z]) }),
            K::Mp | K::Mpr => {
            K::Mpr | K::Mp => {
            K::Ndrec => along(self, xs[0], xs[1], xs[4], xs[2], xs[5], xs[3]),
            K::Ndrec | K::Rec | K::Subst if self.cheap() && self.cx.is_prop(xs[0]) => xs[if k == K::Subst { 5 } else { 3 }],
            K::OfTrue => { let (t, i) = (self.cx.konst(self.known.tru, &[]), self.cx.call("True.intro", &[], &[])); self.lean("Eq.mpr", &[xs[0], t, xs[1], i]) }
            K::Rec => {
            K::Rec if self.cheap() => {
            K::Subst => along(self, xs[0], xs[2], xs[3], xs[1], xs[4], xs[5]),
            K::Trans => {
            less.remove(&v);
            let (f, xs) = self.cx.spine(e);
            let (from, to, w) = (tr.line_end(&mo.mv, t, false), tr.line_end(&mo.mv, t, true), tr.cx.infer(t));
            let (h, mark, t) = (self.pointwise(xs[by], xs[u], xs[v])?, mo.mv.len(), self.cx.infer(xs[u]));
            let (mark, top) = (mo.mv.len(), mo.top);
            let (mut todo, mut pairs, mut own) = (vec![(l, r)], vec![], Set::default());
            let (p, q, h) = (tr.cx.beta(f, &[a]), tr.cx.beta(f, &[b]), tr.congr_arg(t, a, b, f, h));
            let (us, vs): (Vec<E>, Vec<E>) = pairs.iter().copied().unzip();
            let (xs, r) = self.cx.open_pis(t, 1, usize::MAX);
            let [t, l, r] = self.equation(r)?;
            let b = self.cx.inst(b, &[x]);
            let i = self.l.o.new_var("i", top * 2);
            let inner = |o: &mut Out, b| o.subst(b, &less, low, &mut Map::default());
            let mut less = by.clone();
            let mut mo = tr.new_motion(&[e, p], false);
            let mut out = vec![];
            let n = match n {
            let Pi(a, b) = self.cx.n(p) else { return false };
            let place = |x: E| xs.iter().position(|&y| y == x).unwrap();
            let r = self.mk(n);
            let r = tr.first_arg(t, u);
            let r = tr.settle(&mo.mv, r);
            let Some(by) = by else { if self.soft(xs[u], xs[v]) { continue } return None };
            let t = self.cx.const_type(c, ls);
            let t = tr.along_line(&mut mo, e, u, a, b)?;
            let x = self.fresh(p, a, d.map_or(DATA, proof_tag), &[p]);
            match self.kind(e) {
            mo.mv.truncate(mark);
            mo.top = top;
            n => n,
            n => self.map(n, &mut |o, x| o.subst(x, by, low, seen)),
            None => self.shape_of(fam, Style::Native, false),
            None => self.shape_of(t, Style::Native, false),
            pairs.sort_by_key(|p| self.cx.level(p.0));
            return r;
            return self.fits_line(c, b);
            return self.tried(|tr| (tr.near(xs[0], p) && tr.same_form(s, xs[0], p)).then(|| tr.check(xs[1], xs[0], s)))
            seen.insert(a, r);
            self.l.dims.insert(top, i);
            self.l.o.vars[i as usize].ty = self.l.o.global("𝕀", "");
            Shape::And(a, b) => c == k.and && n == 2 && self.fits_line(a, xs[0]) && self.fits_line(b, xs[1]),
            Shape::Ex(b) => c == k.exists && n == 2 && { let tag = self.first_tag(xs[0]); let x = self.fresh(xs[1], xs[0], tag, &xs); let q = self.cx.beta(xs[1], &[x]); self.fits_line(b, q) },
            Shape::False => c == k.fals,
            Shape::Iff(a, b) => c == k.iff && n == 2 && self.fits_line(a, xs[0]) && self.fits_line(b, xs[1]),
            Shape::Not(a) => c == k.not && n == 1 && self.fits_line(a, xs[0]),
            Shape::Or(a, b) => c == k.or && n == 2 && self.fits_line(a, xs[0]) && self.fits_line(b, xs[1]),
            Shape::Path => c == k.eq && n == 3,
            Shape::Rec => self.shape_of(p, Style::Native, false) == s,
            Shape::True => c == k.tru,
            Some((k @ (K::Forall | K::Funext), xs, _)) if !mo.flip && !self.cx.is_prop(t) => {
            Some((K::Arg, xs, _)) => self.reversed(xs[5], seen),
            Some((K::Arg, xs, _)) => { let x = self.along_line(mo, xs[5], xs[0], xs[2], xs[3])?; return Some(self.cx.beta(xs[4], &[x])) }
            Some((K::Congr, xs, _)) => self.reversed(xs[6], seen) && self.reversed(xs[7], seen),
            Some((K::Congr, xs, _)) => {
            Some((K::Fun, xs, _)) => self.reversed(xs[4], seen),
            Some((K::Fun, xs, _)) => { let u = self.cx.infer(xs[2]); let f = self.along_line(mo, xs[4], u, xs[2], xs[3])?; return Some(self.cx.beta(f, &[xs[5]])) }
            Some((K::Imp, xs, _)) => self.reversed(xs[4], seen) && self.reversed(xs[5], seen),
            Some((K::Imp, xs, _)) => {
            Some((K::ImpL | K::ImpR, xs, _)) => self.reversed(xs[3], seen),
            Some((K::ImpL, xs, _)) => { let u = sort(self, xs[0]); let p = self.along_line(mo, xs[3], u, xs[0], xs[1])?; return Some(self.cx.mk(Pi(p, xs[2]))) }
            Some((K::ImpR, xs, _)) => { let u = sort(self, xs[1]); let q = self.along_line(mo, xs[3], u, xs[1], xs[2])?; return Some(self.cx.mk(Pi(xs[0], q))) }
            Some((K::Refl | K::Rfl | K::Symm, ..)) => true,
            Some((K::Refl | K::Rfl, xs, _)) => return Some(xs[1]),
            Some((s, _)) => if s != EL && self.fits_line(s, t) && want.is_some_and(|w| { let m = self.cx.mark(); let r = self.same_form(s, dst, w.1); self.cx.drop_to(m); r }) { s } else { EL },
            Some((s, p)) => if s != EL && self.fits_line(s, fam) && { let m = self.cx.mark(); let r = self.same_form(s, dst, p); self.cx.drop_to(m); r } { s } else { EL },
            Some([u, c, d]) if s == path && self.soft(u, t) => (h, c, d),
            Some(std::rc::Rc::new(Congr { n: xs.len(), pairs: out }))
            Some(tr.l.o.lam(mo.i, r))
            tr.lean("Eq.mp", &[p, q, h, m])
            while let Some((a, b)) = todo.pop() {
            ys[u] = self.along_line(mo, h, t, xs[u], xs[v])?;
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }),
            };
        (matches!(self.cx.n(f), Const(c, _) if c == self.known.eq) && xs.len() == 3).then(|| [xs[0], xs[1], xs[2]])
        (want.is_some() || self.l.o.inferable(r)).then_some((r, path, dst))
        (xs.len() == n).then_some((k, xs, ls))
        .iter().filter_map(|&(s, k, n)| Some((find(s)?, (k, n)))).collect()
        // A binder of one of the variables hides it.
        deep();
        deep();
        for &(u, v, by, fixed) in &k.pairs {
        for _ in 0..k.n { let Pi(_, b) = self.cx.n(t) else { unreachable!() }; t = b }
        if !crate::cases::lemmas() { return None }
        if !matches!(self.kind(self.bare(b)), Some((K::Refl | K::Rfl, ..))) { return None }
        if !mo.flip && self.cheap() {
        if !seen.insert(e) { return true }
        if !self.small(&[]) { return None }
        if !self.small(&xs[..left]) { return None }
        if a == NONE || self.depth(a) < low || by.is_empty() { return a }
        if k == K::Id {
        if k == K::Rec && self.cheap() { return self.tried(|tr| tr.transport_proof(xs[..].try_into().unwrap(), None)) }
        if let (AN::App(f, x), true) = (o.n(b), self.small(&[])) {
        if let (true, Some((s, p))) = (mo.mv.is_empty(), want) { if self.soft(t, p) { return Some((self.check(xs[3], p, s), s, p)) } }
        if let Const(c, ls) = self.cx.n(self.cx.head(e)) {
        if let Shape::Pi(d, c) = shape {
        if let Some(&(K::Ndrec | K::Rec | K::Subst | K::Mp | K::Mpr, n)) = self.cx.head_const(e).and_then(|c| KINDS.get(&c)) {
        if let Some(&r) = seen.get(&a) { return r }
        if let Some((s, p)) = want { let m = self.cx.mark(); if s == path && !self.same_form(s, dst, p) { return None } self.cx.drop_to(m) }
        if let Some(r) = self.case_rewritten(e) { return Some(self.check(r, p, s)) }
        if let Some(r) = self.congrs.get(&c) { return r.clone() }
        if let Some(r) = self.rewritten(e) { return Some(self.check(r, p, s)) }
        if let Some(r) = self.rewritten(e) { return Some(self.infer(r)) }
        if let Some(r) = self.tried(|tr| tr.case_check(e, p, s)) { return Some(r) }
        if let Some(v) = self.parts(n, |_| {}).filter(|v| by.contains_key(v) && !matches!(n, AN::Var(_))) {
        if matches!(k, K::Arg | K::Congr | K::Fun) { while let Some(r) = self.rewritten(x) { x = r } }
        if matches!(k, K::Mp | K::Mpr) { self.tried(|tr| tr.transport(k, &xs, None)) } else { None }
        if mo.steps > LONGEST { return None }
        if r.is_none() { self.cx.drop_to(m) }
        if seen.is_empty() { self.replaced.extend(by.keys()) }
        if self.cheap() {
        if self.cheap() { if let Some(r) = self.cheap_check(e, p, s) { return Some(r) } }
        if self.cheap() { if let Some(r) = self.tried(|tr| tr.line_alone(&mo, (k == K::Mpr) != mo.flip, t, xs[3], src, dst, want)) { return Some(r) } }
        if self.cx.is_prop(a) { return if self.uses(b, 0, &mut Map::default()) == 0 { let b = self.cx.inst(b, &[h]); self.pointwise(b, f, g) } else { None } }
        if self.cx.level(u) >= low || self.cx.level(other) >= low || !self.soft(x, y) { return None }
        if self.l.dec.on || OFF.get() { return None }
        if self.l.dec.on || OFF.get() { return None }
        if shape == Shape::El { return true }
        if shape == Shape::Var { return self.is_plain(f) }
        if xs.len() != k.n { return None }
        let &(k, n) = KINDS.get(&c)?;
        let ([u, l, r], [_, x, y], low) = (self.equation(t)?, self.equation(src)?, self.cx.level(mo.mv.first()?.0));
        let (along, q, refl) = (self.l.o.call("eq-along", &lev, &[u, v, w, p, i]), self.mk_eq(t, a, x), self.cx.call("Eq.refl", &[l], &[t, a]));
        let (b, u, v) = (self.cx.inst(b, &[x]), self.cx.beta(f, &[x]), self.cx.beta(g, &[x]));
        let (c, known) = (self.cx.head_const(p)?, self.known.clone());
        let (e, a, b) = match self.kind(e) { Some((K::Symm, xs, _)) if mo.flip => (xs[3], b, a), _ => (e, a, b) };
        let (f, xs) = self.cx.spine(p);
        let (f, xs) = self.cx.spine(p);
        let (fam, m) = (self.settle(&mo.mv, fam), self.check(m, src, s));
        let (h, a, b) = match self.equation(p) {
        let (h, s, p) = self.infer(e);
        let (k, n) = (self.known.clone(), xs.len());
        let (k, xs, _) = self.kind(e)?;
        let (k, xs, _) = self.kind(e)?;
        let (k, xs, _) = self.kind(e)?;
        let (k, ys, _) = self.kind(h)?;
        let (l, z) = (self.cx.sort_of(t), self.cx.lzero());
        let (lev, u, v, w) = self.ends(&[t, a, b]);
        let (name, other) = if back { ("Eq.mpr", "Eq.mp") } else { ("Eq.mp", "Eq.mpr") };
        let (one, prop) = (self.cx.lsucc(z), self.cx.mk(Sort(z)));
        let (p, i) = (self.named_term(p, path, q, |_, p| p), self.l.o.var(mo.i));
        let (path, q, l) = (self.sh(Shape::Path), self.mk_eq(t, a, b), self.cx.sort_of(t));
        let (r, q) = (self.l.o.mk(AN::Dim(0)), self.l.o.mk(AN::Dim(1)));
        let (r, q) = (self.l.o.mk(AN::Dim(r)), self.l.o.mk(AN::Dim(1 - r)));
        let (r, w) = (self.cx.bind(Lam, &[x], r), self.cx.bind(Lam, &[x], w));
        let (r, w) = (self.pointwise(b, u, v)?, self.cx.infer(u));
        let (side, other, path) = (if back { l } else { r }, if back { r } else { l }, self.sh(Shape::Path));
        let (src, dst) = (self.line_end(&mo.mv, fam, false), self.line_end(&mo.mv, fam, true));
        let (src, dst) = (self.line_end(&mo.mv, t, k == K::Mpr), self.line_end(&mo.mv, t, k == K::Mp));
        let (xs, ys): (Vec<E>, Vec<E>) = mv.iter().map(|m| (m.0, if to { m.3 } else { m.2 })).unzip();
        let along = |tr: &mut Tr, t: E, a: E, b: E, f: E, h: E, m: E| {
        let App(_, l) = self.cx.n(l) else { unreachable!() };
        let App(l, _) = self.cx.n(t) else { unreachable!() };
        let at = self.l.o.app(p, i);
        let b = self.check(xs[3], src, s);
        let by: Map<V, A> = mv.iter().map(|m| (self.v(m.0, false), m.1)).collect();
        let c = self.cx.head_const(h)?;
        let con = |o: &mut Out, code: &str, l: &str, n: usize, name: &str, ys: &[A]| { let (c, r) = (o.call(code, l, &xs[..n]), o.call(name, "", ys)); let t = o.call("El", "", &[c]); o.optional(t, r) };
        let con = |tr: &mut Tr, name: &str, xs: &[A]| { let (t, r) = (tr.form_ty(s, p), tr.l.o.call(name, "", xs)); tr.l.o.optional(t, r) };
        let Const(c, _) = self.cx.n(f) else { return false };
        let Const(c, ls) = self.cx.n(self.cx.head(e)) else { return None };
        let Const(c, ls) = self.cx.n(self.cx.head(e)) else { return None };
        let e = self.bare(e);
        let e = self.bare(e);
        let fam = self.cx.beta(f, &[x, y]);
        let fam = self.form_ty(s, fam);
        let fam = self.form_ty(s, t);
        let fam = self.settle(&mo.mv, fam);
        let flip = self.reversed(xs[2], &mut Set::default());
        let h = if self.l.o.inferable(h) { h } else { let q = self.mk_eq(t, a, b); let u = self.form_ty(path, q); self.l.o.mk(AN::Ann(u, h)) };
        let h = self.l.o.app(h, i);
        let i = match self.l.dims.get(&top) { Some(&i) => i, None => {
        let i = self.l.o.var(mo.i);
        let k = self.congruence(c, ls)?;
        let l = self.cx.above(&[h, f, g]);
        let l = self.cx.above(&[h, x]);
        let l = self.l.o.list(&[r, q, fam, b]);
        let l = self.l.o.list(&[r, q, fam, m]);
        let lam = |tr: &mut Tr, a: E, f: &mut dyn FnMut(&mut Tr, E) -> E| { let y = tr.cx.local(l, a, DATA); let b = f(tr, y); tr.cx.bind(Lam, &[y], b) };
        let Lam(_, b) = self.cx.n(h) else { return None };
        let Lam(d, r) = self.cx.n(r) else { unreachable!() };
        let left = match name { "∀ᵖ_intro" | "∀ᵖ_elim" | "∧ᵖ_intro" | "∧ᵖ_left" | "∧ᵖ_right" | "↔ᵖ_intro" | "↔ᵖ_mp" | "↔ᵖ_mpr" => 2, "¬ᵖ_intro" | "¬ᵖ_elim" => 1, "≡ᵖ_intro" | "∃ᵖ_intro" => 3, "≡ᵖ_elim" | "∨ᵖ_intro" | "∨ᵖ_elim" => 4, _ => return None };
        let ls = [self.cx.sort_of(a), self.cx.sort_of(w)];
        let m = self.cx.mark();
        let mut mo = self.new_motion(&[t, a, f, m, b, h], false);
        let mut mo = self.new_motion(xs, flip);
        let mut t = self.cx.const_type(c, ls);
        let mut x = x;
        let mut ys = xs.clone();
        let n = match n {
        let n = self.n(a);
        let o = &mut self.l.o;
        let o = &self.l.o;
        let one = l.split(',').next().unwrap();
        let p = if shape == Shape::Rec { p } else { self.view(p) };
        let p = self.check(h, q, path);
        let part = |tr: &mut Tr, i: usize| match tr.kind(x) { Some((K::AndI, zs, _)) => zs[2 + i], _ => { let and = tr.known.and; tr.cx.mk(Proj(and, i as u32, x)) } };
        let path = self.sh(Shape::Path);
        let Pi(a, _) = self.cx.n(t) else { return Some(h) };
        let prop = self.cx.infer(xs[0]);
        let r = ((k == K::Mpr) != mo.flip) as u8;
        let r = (|| {
        let r = f(self);
        let r = self.cx.remk(h, Lam(d, r));
        let r = self.cx.subst(e, &xs, &ys);
        let r = self.first_arg(side, u);
        let r = self.lam(mo.i, r);
        let r = self.mk(n);
        let r = self.settle(&mo.mv, r);
        let s = match want {
        let s = match want {
        let shape = self.shape(s);
        let side = |a: E, b: E| if back { a } else { b };
        let Some(first) = mv.first() else { return a };
        let sort = |tr: &mut Tr, p: E| tr.cx.infer(p);
        let t = self.along_line(&mut mo, xs[2], prop, xs[0], xs[1])?;
        let t = self.cx.infer(h);
        let tag = self.first_tag(t);
        let top = self.cx.above(es);
        let trivial = back && self.cx.is(x, "True.intro");
        let x = self.cx.local(l, a, DATA);
        let x = self.cx.local(mo.top, t, tag);
        let x = self.mover(&mut mo, t, at, a, b);
        let xs = self.cx.spine(e).1;
        let xs = self.cx.spine(e).1;
        let y = self.mover(&mut mo, q, along, refl, h);
        let ys = self.cx.spine(h).1;
        let ys = self.cx.spine(p).1;
        loop {
        macro_rules! all { ($l:expr) => {{ let xs: Vec<A> = self.lists[$l as usize].clone().into_iter().map(|x| go!(x)).collect(); self.list(&xs) }} }
        macro_rules! go { ($x:expr) => { if $x == NONE { NONE } else { f(self, $x) } } }
        macro_rules! go { ($x:expr) => { self.subst($x, by, low, seen) } }
        match (k, self.shape(s)) {
        match (show(c), ys.len()) {
        match k {
        match n {
        match self.kind(e) {
        match self.kind(e) {
        match shape {
        mo.mv.push((x, value, from, to));
        mo.steps += 1;
        mo.top = (mo.top + 1).max(self.l.o.depth(value) / 2 + 1).max(self.cx.above(&[t, from, to]));
        Motion { i, top, flip, mv: vec![], steps: 0 }
        None
        r
        r
        r
        seen.insert(a, r);
        self.congrs.insert(c, r.clone());
        self.cx.call("congrArg", &[l, one], &[t, prop, a, b, f, h])
        self.cx.head_beta(r)
        self.l.o.lam(v, b)
        self.l.o.subst(a, &by, self.cx.level(first.0) * 2, &mut Map::default())
        self.tried(|tr| {
        Some((self.l.o.mk(AN::Coe(mo.i, l)), s, dst))
        Some((self.l.o.mk(AN::Coe(mo.i, l)), s, dst))
        Some(if mo.flip { self.mover(mo, t, h, b, a) } else { self.mover(mo, t, h, a, b) })
        Some(match k {
        Some(match k {
        Some(match name {
        Some(self.cx.call("funext", &ls, &[a, w, f, g, r]))
        Some(self.cx.inst(l, &ys))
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
        } };
        })
        })
        })
        })
        })();
        };
        };
        };
        };
        };
     ("And.intro", K::AndI, 4), ("Iff.intro", K::IffI, 4), ("Exists.intro", K::ExI, 4), ("Or.inl", K::Inl, 3), ("Or.inr", K::Inr, 3)]
     ("Eq.refl", K::Refl, 2), ("rfl", K::Rfl, 2), ("id", K::Id, 2), ("implies_congr", K::Imp, 6), ("implies_congr_left", K::ImpL, 4), ("implies_congr_right", K::ImpR, 4),
     ("forall_congr", K::Forall, 4), ("pi_congr", K::Forall, 4), ("funext", K::Funext, 5), ("Eq.symm", K::Symm, 4), ("Eq.trans", K::Trans, 6), ("Eq.mpr", K::Mpr, 4), ("Eq.mp", K::Mp, 4), ("cast", K::Mp, 4),
     ("of_eq_true", K::OfTrue, 2), ("eq_self", K::EqSelf, 2), ("eq_true", K::EqTrue, 2), ("propext", K::Propext, 3), ("Eq.ndrec", K::Ndrec, 6), ("Eq.rec", K::Rec, 6), ("Eq.subst", K::Subst, 6),
    /// A step between El and a native type, with the codes left to antt (Base.Exact.Short).
    /// a with terms for variables, none of a depth below low. No binder in a may catch a variable of the terms. A λ put at a head is contracted.
    /// along_line for a theorem that `congruence` accepts, if its premises don't use their own hypotheses.
    /// Are all leaves of the tree e reversed?
    /// e without the ids around it.
    /// Eq.mp or Eq.mpr along a congruence at a connective, as a proof that goes under the connective. x proves the side that is given.
    /// Eq.mp or Eq.mpr as a coe: in the shape s, if the line has it and ends at p.
    /// Eq.mp or Eq.mpr at xs as a coe.
    /// Eq.rec with a motive f that names the proof h of a = b, as a coe.
    /// h proves f xs = g xs for all xs, under hypotheses that it doesn't use. Gives a proof of f = g.
    /// In a theorem's proof, antt may find these terms by itself.
    /// Introductions, against El or their native forms.
    /// rfl, carried along an equation t of which one side moves, is the line of that side. back: it is carried from 1 to 0.
    /// The node with f of its parts.
    /// The pairs of parameters, if c is a theorem with congr in its name that says L = R, where R is L with other parameters for some of its own.
    /// The same proof, nearer to a coe or shorter.
    /// The term that goes from a to b in t as e says, over the moving locals.
    /// The tree e, which proves p, that is a = b in u, as λ i. t.
    /// The written proposition p has the structure of s.
    /// λ v. b, η-contracted in a theorem's proof.
    [("congrArg", K::Arg, 6), ("congr_arg", K::Arg, 6), ("congrFun", K::Fun, 6), ("congr_fun", K::Fun, 6), ("congrFun'", K::Fun, 6), ("congr", K::Congr, 8),
    fn along_congr(&mut self, mo: &mut Motion, e: E) -> Option<E> {
    fn along_line(&mut self, mo: &mut Motion, e: E, t: E, a: E, b: E) -> Option<E> {
    fn bare(&self, mut e: E) -> E {
    fn cheap_check(&mut self, e: E, p: E, s: Sh) -> Option<A> {
    fn congr_arg(&mut self, t: E, a: E, b: E, f: E, h: E) -> E {
    fn congruence(&mut self, c: Name, ls: Ls) -> Option<std::rc::Rc<Congr>> {
    fn equation(&mut self, p: E) -> Option<[E; 3]> {
    fn inside(&mut self, back: bool, h: E, x: E) -> Option<E> {
    fn intro(&mut self, k: K, xs: &[E], p: E, s: Sh) -> Option<A> {
    fn kind(&self, e: E) -> Option<(K, Vec<E>, Ls)> {
    fn lean(&mut self, name: &str, xs: &[E]) -> E { let z = self.cx.lzero(); let ls: &[L] = if name.starts_with("Eq.") { &[z] } else { &[] }; self.cx.call(name, ls, xs) }
    fn line_alone(&mut self, mo: &Motion, back: bool, t: E, b: E, src: E, dst: E, want: Option<(Sh, E)>) -> Option<(A, Sh, E)> {
    fn line_end(&mut self, mv: &[(E, A, E, E)], e: E, to: bool) -> E {
    fn mk_eq(&mut self, t: E, a: E, b: E) -> E { let l = self.cx.sort_of(t); let f = self.cx.konst(self.known.eq, &[l]); self.cx.apps(f, &[t, a, b]) }
    fn mover(&mut self, mo: &mut Motion, t: E, value: A, from: E, to: E) -> E {
    fn new_motion(&mut self, es: &[E], flip: bool) -> Motion {
    fn pointwise(&mut self, h: E, f: E, g: E) -> Option<E> {
    fn reversed(&self, e: E, seen: &mut Set<E>) -> bool {
    fn rewritten(&mut self, e: E) -> Option<E> {
    fn settle(&mut self, mv: &[(E, A, E, E)], a: A) -> A {
    fn transport(&mut self, k: K, xs: &[E], want: Option<(Sh, E)>) -> Option<(A, Sh, E)> {
    fn transport_proof(&mut self, [t, a, f, m, b, h]: [E; 6], want: Option<(Sh, E)>) -> Option<(A, Sh, E)> {
    if ["Eq.mp", "Eq.mpr", "congrArg", "Eq.refl", "True.intro", "Iff.mp", "Iff.mpr"].iter().any(|s| find(s).is_none()) { return Map::default() }
    pub fn fits_line(&mut self, s: Sh, p: E) -> bool {
    pub fn lam(&mut self, v: V, b: A) -> A {
    pub fn line_cast(&mut self, back: bool, xs: &[E], want: Option<(Sh, E)>) -> Option<(A, Sh, E)> { self.tried(|tr| tr.transport(if back { K::Mpr } else { K::Mp }, xs, want)) }
    pub fn line_check(&mut self, e: E, p: E, s: Sh) -> Option<A> {
    pub fn line_infer(&mut self, e: E) -> Option<(A, Sh, E)> {
    pub fn line_path(&mut self, e: E, p: E, u: E, a: E, b: E) -> Option<A> {
    pub fn map(&mut self, n: AN, f: &mut dyn FnMut(&mut Out, A) -> A) -> AN {
    pub fn short(&mut self, name: &str, l: &str, xs: &[A]) -> Option<A> {
    pub fn small(&self, xs: &[A]) -> bool { SHORT > 0 && !self.l.dec.on && self.l.split.whole.is_some() && (xs.is_empty() || !*LONG && xs.iter().all(|&x| self.l.o.tree(x) <= SHORT)) }
    pub fn subst(&mut self, a: A, by: &Map<V, A>, low: u32, seen: &mut Map<A, A>) -> A {
    pub fn tried<R>(&mut self, f: impl FnOnce(&mut Tr) -> Option<R>) -> Option<R> {
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
#[derive(Clone, Copy, PartialEq, Eq)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! Congruences as lines and rewriting as coe: a tree of congrArg, congr, funext and their kin is one term over a dimension.
/// A line is given up after this many steps. A proof that shares its parts can be far larger as a tree.
/// A proof with this head is best checked against a type.
/// n is the number of parameters. A pair: the places of the two parameters, that of the premise that equates them, and whether another parameter's type names the first.
/// The locals that move: each with its value over the dimension, and its two ends.
/// What antt fills in costs its kernel more than what is written, so a text that nobody reads leaves nothing out.
/// What is left to antt is written out as a tree: so many nodes at most.
const LONGEST: u32 = 5000;
const SHORT: u32 = 200;
enum K { Arg, Fun, Congr, Refl, Rfl, Id, Imp, ImpL, ImpR, Forall, Funext, Symm, Trans, Mpr, Mp, OfTrue, EqSelf, EqTrue, Propext, Ndrec, Rec, Subst, AndI, ExI, Inl, Inr, IffI }
impl Out {
impl Tr {
pub fn checked(c: Name) -> bool { KINDS.get(&c).is_some_and(|r| matches!(r.0, K::Arg | K::Fun | K::Congr | K::Refl | K::Rfl | K::Imp | K::ImpL | K::ImpR | K::Forall | K::Funext | K::AndI | K::ExI | K::Inl | K::Inr | K::IffI)) }
pub fn on() -> bool { !KINDS.is_empty() && !OFF.get() }
pub struct Congr { n: usize, pairs: Vec<(usize, usize, Option<usize>, bool)> }
static KINDS: LazyLock<Map<Name, (K, usize)>> = LazyLock::new(|| {
static LONG: LazyLock<bool> = LazyLock::new(|| std::env::var_os("TR_EXACT").is_some());
struct Motion { i: V, top: u32, flip: bool, mv: Vec<(E, A, E, E)>, steps: u32 }
thread_local! { pub static OFF: std::cell::Cell<bool> = const { std::cell::Cell::new(false) } }
use crate::env::*;
use crate::out::*;
use crate::sig::*;
use crate::term::{N::*, *};
use crate::tr::*;
use crate::util::*;
use std::sync::LazyLock;
}
}
});
