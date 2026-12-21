



                    (None, xs[..2].to_vec(), self.coerce(t, st, q, EL, ex))
                    let (f1, f2) = (self.branch(xs[f1], xs[0], proof_tag(EL), ys, p, s, &top), self.branch(xs[f2], xs[1], proof_tag(EL), ys, p, s, &top));
                    let (f1, f2) = (self.branch(xs[f1], zs[0], proof_tag(a), ys, p, s, &[e, p, q]), self.branch(xs[f2], zs[1], proof_tag(b), ys, p, s, &[e, p, q]));
                    let (l, z) = (self.cx.above(&xs), self.cx.lzero());
                    let (la, a, pr) = self.ex_parts(&zs);
                    let (ls, a, fam, v) = (format!("{}, {}, {l}", self.alev(zs[0]), self.form_lev(b, body)), self.ty(zs[0]), self.form_ty(b, body), self.v(x, false));
                    let (ls, x, y) = (format!("{}, {}, {l}", self.form_lev(a, zs[0]), self.form_lev(b, zs[1])), self.form_ty(a, zs[0]), self.form_ty(b, zs[1]));
                    let (t, x, y) = (self.coerce(t, st, q, EL, or), self.val(xs[0]), self.val(xs[1]));
                    let (x, body) = self.ex_body(&zs);
                    let b = self.cx.app(xs[4], h);
                    let ex = self.cx.call("Exists", &ls, &xs[..2]);
                    let fam = self.l.o.lam(v, fam);
                    let h = self.cx.call("Eq.mp", &[z], &[xs[0], xs[1], xs[3], x]);
                    let or = self.cx.call("Or", &[], &xs[..2]);
                    let x = self.cx.local(l, xs[0], DATA);
                    let zs = self.cx.spine(q).1;
                    self.cx.bind(Lam, &[x], b)
                    self.l.o.call("ex_rec", &ls, &[a, fam, g, w, t, f])
                    self.l.o.call("ex_recᵖ", &format!("{la}, {l}"), &[a, pr, g, w, t, f])
                    self.l.o.call("or_rec", &ls, &[x, y, g, w, t, f1, f2])
                    self.l.o.call("or_recᵖ", &l, &[x, y, g, w, t, f1, f2])
                _ => return None,
                Case::Eq if self.cx.is_prop(xs[0]) => xs[5],
                Case::IntroEq => {
                Case::Same => { let z = self.cx.lzero(); self.cx.call("id", &[z], &xs[..2]) }
                if let Shape::Or(a, b) = self.shape(st) {
                if let Some(b) = b {
                if s == no { t } else { self.l.o.call("void", &l, &[g, t]) }
                let (a, b) = (self.branch(xs[a], xs[c], proof_tag(d), ys, p, s, &top), self.branch(xs[b], q, proof_tag(not), ys, p, s, &top));
                let (b, w, y) = (self.cx.inst(b, &[x]), self.v(x, false), self.var(x, false));
                let (b, zs, t) = if let Shape::Ex(b) = self.shape(st) { (Some(b), self.cx.spine(q).1, t) } else {
                let (f, v) = (self.branch(f, body, proof_tag(b.unwrap_or(EL)), ys, p, s, &[e, p, q, x]), self.v(x, false));
                let (l, x, y) = (format!("{}, {}", self.form_lev(a, xs[0]), self.form_lev(b, xs[1])), self.form_ty(a, xs[0]), self.form_ty(b, xs[1]));
                let (la, a, w, t, tag) = (self.alev(xs[0]), self.ty(xs[0]), self.is_prop_form(s, p), self.check(xs[t], q, EL), self.first_tag(xs[0]));
                let (lc, t, w) = (self.form_lev(d, xs[c]), self.form_ty(d, xs[c]), self.is_prop_form(d, xs[c]));
                let (ls, z) = ([self.cx.lzero(), self.cx.sort_of(xs[0])], [xs[0], xs[1], xs[2], xs[5], xs[3], xs[4]]);
                let (no, f) = (self.sh(Shape::False), self.cx.konst(self.known.fals, &[]));
                let (not, q) = (self.sh(Shape::Not(d)), self.cx.call("Not", &[], &xs[c..c + 1]));
                let (t, st, q) = self.infer(xs[t]);
                let (t, st, q) = self.infer(xs[t]);
                let (tag, w) = (self.first_tag(zs[0]), self.is_prop_form(s, p));
                let (u, v) = (self.l.o.app(u, y), self.l.o.app(v, y));
                let (x, f) = self.enter(xs[f], zs[0], tag, &[e, p, q]);
                let body = self.cx.beta(zs[1], &[x]);
                let d = self.shape_of(xs[c], Style::Native, false);
                let e = self.cx.call("Classical.byCases", &[], &[&[xs[0], p, xs[a], xs[b]], ys].concat());
                let f = self.branch(xs[f], xs[0], tag, ys, p, s, &top);
                let f = self.lam(v, f);
                let Pi(a, b) = self.cx.n(p) else { unreachable!() };
                let q = self.cx.call("Nonempty", &ls, &xs[..1]);
                let r = self.cx.call("Eq.rec", &ls, &[&z[..], ys].concat());
                let r = self.prop_line(c, b, u, v, i, x);
                let t = if k == Case::Void { xs[1] } else { self.cx.app(xs[3], xs[2]) };
                let t = self.check(t, f, no);
                let w = self.is_prop_form(s, p);
                let x = self.fresh(p, a, d.map_or(DATA, proof_tag), &[p, top]);
                return self.case_check(e, p, s);
                return self.l.o.lam(w, r);
                self.l.o.call("or-prop", &l, &[x, y])
                self.l.o.call("prop_cases", &format!("{lc}, {l}"), &[t, w, g, a, b])
                self.l.o.call("some_rec", &format!("{la}, {l}"), &[a, g, w, t, f])
                Some(self.check(r, p, s))
                }
                }
                }
                } else {
                } else {
                };
            (xs[2], xs[3]) = (motive, m);
            _ => return None,
            _ => true,
            _ => unreachable!(),
            _ => unreachable!(),
            Case::Ex(t, f) => {
            Case::Or(t, a, b) if find("Classical.byCases").is_some() && (self.cx.is(xs[t], "Classical.em") || self.cx.is(xs[t], "em")) && self.cx.head_n(xs[t]).1 == 1 => {
            Case::Or(t, f1, f2) => {
            Case::Some(t, f) => {
            Case::Split(c, a, b) => {
            Case::Void | Case::Absurd => {
            if !matches!(self.cx.n(y), Local(..)) || n == 0 { return None }
            if !self.soft(made, x) { return None }
            if !ys.is_empty() || s == EL || !self.fits_line(s, xs[0]) || !self.same_form(s, xs[0], p) { return None }
            if !ys[ind(t).params..].iter().all(|&y| self.cx.is_proof(y)) { return None }
            if keep[k] { (g, body) = (g2, b2) }
            if xs.len() < n { return None }
            keep[k] = self.cx.loose(u) > 0 || self.cx.loose(v) > 0;
            let (d, q) = (self.sh(Shape::Not(s)), self.cx.call("Not", &[], &[p]));
            let (d, q) = (self.sh(Shape::Pi(Some(d), no)), self.cx.mk(Pi(q, f)));
            let (f, mut xs) = self.cx.spine(e);
            let (f, xs) = t.cx.spine(q);
            let (g, ty, all) = (t.global(&u, part), t.cx.const_type(c, ls), sig.params.iter().map(|p| matches!(p.kind, PK::Type { .. })).collect::<Vec<_>>());
            let (g2, b2) = (self.cx.bind(Pi, &zs[k..k + 1], g), self.cx.bind(Lam, &ws[k..k + 1], body));
            let (k, ls) = (ind(t).ctors[0], self.cx.ls(ls));
            let (l, g, w, h) = (self.form_lev(s, p), self.form_ty(s, p), self.is_prop_form(s, p), self.check(xs[h], q, d));
            let (motive, m, ys) = self.trimmed(xs[2], xs[3], &xs[6..])?;
            let (no, f) = (self.sh(Shape::False), self.cx.konst(self.known.fals, &[]));
            let (Pi(_, u), Lam(_, v)) = (self.cx.n(g2), self.cx.n(b2)) else { unreachable!() };
            let (q, s2, b) = crate::dec_elim::folded(t, p, s).filter(|f| matches!(t.shape(f.1), Shape::Pi(..) | Shape::Not(_)))?;
            let (u, sig) = t.use_sig(c, ls);
            let (x, blank) = (self.l.o.var(u), self.l.o.blank());
            let Const(_, ls) = self.cx.n(self.cx.head(e)) else { unreachable!() };
            let Const(_, ls) = self.cx.n(self.cx.head(e)) else { unreachable!() };
            let Const(c, ls) = t.cx.n(f) else { unreachable!() };
            let ls = self.cx.levels(&ls[ls.len() - decl(t).levels.len()..]);
            let ls = self.cx.ls(ls);
            let made = self.cx.apps(made, &[&xs[..ind(t).params], &fs].concat());
            let made = self.cx.konst(ind(t).ctors[0], &ls[ls.len() - decl(t).levels.len()..]);
            let mut y = x;
            let r = match k {
            let u = *self.l.any.get_or_insert_with(|| self.l.o.new_var("x", 0));
            let u = self.cx.const_type(k, ls);
            let xs = self.cx.spine(e).1;
            let ys = self.cx.open_pis(u, 1, usize::MAX).0;
            return self.l.o.lams(&[u, blank, blank], x);
            return self.tried(|tr| tr.cases_eq(&xs, p, s)).or_else(|| {
            return Some(self.cx.apps(f, &[&xs[..6], &ys].concat()));
            return Some(self.cx.apps(r, &xs[n..]));
            return Some(self.l.o.call("by_contra", &l, &[g, w, h]));
            Shape::And(a, b) => [(a, xs[0]), (b, xs[1])],
            Shape::And(a, b) | Shape::Iff(a, b) => self.strict(a) && self.strict(b),
            Shape::Ex(_) => { let (l, t) = (self.form_lev(s, p), self.form_ty(s, p)); let AN::App(_, x) = self.l.o.n(t) else { unreachable!() }; self.l.o.call("trunc-prop", &l, &[x]) }
            Shape::Iff(a, b) => [(self.sh(Shape::Pi(Some(a), b)), self.cx.mk(Pi(xs[0], xs[1]))), (self.sh(Shape::Pi(Some(b), a)), self.cx.mk(Pi(xs[1], xs[0])))],
            Shape::Or(a, b) => {
            Shape::Path => { let ((l, a, x, y), c) = (self.ends(&xs), self.code(xs[0])); self.l.o.call("path-prop", &l, &[a, c, x, y]) }
            Shape::Path | Shape::Ex(_) | Shape::Or(..) | Shape::Var => false,
            Shape::Pi(_, c) => self.strict(c),
            Shape::Pi(d, c) => {
            Shape::Var => { let m = self.plain_at(p, true); self.l.o.proj(m, "prop") }
            Some((t.telescope(g, ty, &sig, &all, &xs, true).0, q, s2, b))
            while let Proj(_, _, z) = self.cx.n(y) { y = z }
            }
            }
            }
            }
            }
            }
            }
            }
            });
            };
        (x, self.cx.beta(f, &[x]))
        .iter().filter_map(|&(s, k, n)| Option::Some((find(s)?, (k, n)))).collect()
        for k in (0..n).rev() {
        if !(0..fields).all(|i| self.cx.n(xs[params + i]) == Proj(t, i as u32, x)) || !ind(t).structure_like() || crate::base::made(t).is_some() { return None }
        if !CASES.contains_key(&self.cx.head_const(e)?) { return None }
        if !crate::table::on() { return None }
        if !d.structure_like() || crate::base::made(t).is_some() || matches!(&decl(c).kind, Kind::Rec(r) if r.motives > 1) { return None }
        if !keep.contains(&false) { return None }
        if !matches!(k, "casesOn" | "recOn" | "rec") { return None }
        if !self.cx.is(q, "Eq") || qs.len() != 3 || qs[0] != xs[0] || qs[2] != xs[1] || !self.cx.is(he, "HEq") || hs.len() != 4 || self.cx.loose(he) > 0 { return None }
        if !self.l.o.variables(&[r]).contains(&v) { return Some(r) }
        if !self.takes_all() || self.open.is_none() || !matches!(self.shape(s), Shape::El | Shape::Rec) || matches!(self.cx.n(p), Pi(..)) { return None }
        if c == self.known.ndrec && self.cx.head_n(e).1 > 6 {
        if fields == 0 || xs.len() != params + fields || !self.l.in_proof || !self.cheap() { return None }
        if k == Case::Eq {
        if let Case::Contra(h) = k {
        if let Some(&(k, n)) = CASES.get(&c) {
        if let Some(f) = self.prop_lemma(s, p) { return f }
        if let Some(f) = self.prop_lemma(s, p) { return self.l.o.apps(f, &[u, v, i]) }
        if refl != Some(self.known.refl) && refl != Some(self.known.rfl) || !self.soft(qs[1], xs[3]) { return None }
        if self.cx.is_proof(x) {
        if self.strict(s) {
        if self.strict(s) { return u }
        if self.uses(g, 2, &mut Map::default()) + self.uses(g, 3, &mut Map::default()) > 0 { return None }
        if u.item == self.l.item || !crate::table::present(&crate::base::item_name(u.item, "eqn")) && crate::table::has(u.item) { return None }
        if xs.len() < 8 { return None }
        if xs.len() < all { return None }
        if xs.len() < n || matches!(k, Case::Same | Case::IntroEq) || !lemmas() { return None }
        let &(k, n) = CASES.get(&self.cx.head_const(e)?)?;
        let (a, b) = (self.cx.infer(x), self.cx.infer(e));
        let (f, ys) = self.cx.spine(h);
        let (g, r) = self.telescope(g, ty, &sig, &sig.takes, &ys, false);
        let (g, ty) = (self.global(&u, "eqn"), self.cx.const_type(c, ls));
        let (h, b) = self.enter(f, a, d, top);
        let (h, false) = self.as_eqn(e)? else { return None };
        let (l, g) = (self.form_lev(s, p), self.form_ty(s, p));
        let (mut keep, n) = (vec![true; ys.len()], ws.len());
        let (mut ws, mut body) = (vec![], m);
        let (qs, hs, refl) = (self.cx.spine(q).1, self.cx.spine(he).1, self.cx.head_const(xs[6]));
        let (r, v) = (self.check(b, p, s), self.v(h, false));
        let (r, v) = (self.check(body, p, s), self.v(x, false));
        let (t, h) = (self.ty(he), self.l.o.call("heq-any", "", &ys));
        let (t, k) = show(c).rsplit_once('.')?;
        let (t, major, minor, n) = self.record_cases(c)?;
        let (u, sig) = self.use_sig(c, ls);
        let (x, y) = self.eqn_sides(c, s, r)?;
        let (ys, top) = (&xs[n..], [e, p]);
        let (z, prop) = (self.cx.lzero(), self.cx.infer(x));
        let (zs, g) = self.cx.open_pis(b, l + 1, ys.len());
        let [u, v, i] = vs.map(|v| self.l.o.var(v));
        let a = match self.cx.n(f) { Lam(b, _) if tag == DATA && self.soft(b, a) => b, _ => a };
        let all = major.max(minor) + 1;
        let b = self.cx.apps(b, ys);
        let b = self.cx.beta(xs[2], &[xs[1], refl]);
        let b = self.cx.inst(b, &[y]);
        let back = self.cx.call("Eq.symm", &[l], &[xs[0], xs[1], xs[3], xs[4]]);
        let body = self.cx.apps(body, &xs[8..]);
        let body = self.cx.beta(xs[5], &[back, x]);
        let c = self.cx.head_const(e)?;
        let Const(_, ls) = self.cx.n(self.cx.head(e)) else { unreachable!() };
        let Const(c, ls) = self.cx.n(f) else { unreachable!() };
        let fs: Vec<E> = (0..n).map(|i| self.cx.mk(Proj(t, i as u32, x))).collect();
        let Kind::Ctor { fields, .. } = decl(d.ctors[0]).kind else { return None };
        let Kind::Ctor { ind: t, params, fields, .. } = decl(c).kind else { return None };
        let Kind::Ind(d) = &env().decls[t as usize].as_ref()?.kind else { return None };
        let l = self.cx.above(&[&[f, m], ys].concat());
        let l = self.cx.above(&[p]);
        let l = self.cx.sort_of(xs[0]);
        let Lam(_, m) = self.cx.n(m) else { return None };
        let Lam(_, m) = self.cx.n(xs[2]) else { return None };
        let Lam(a, b) = self.cx.n(f) else { return None };
        let ls = self.cx.ls(ls);
        let mut g = self.cx.bind(Pi, &zs[n..], g);
        let one = self.cx.lsucc(z);
        let p = self.cx.head_beta(p);
        let p = self.cx.infer(e);
        let p = self.view(p);
        let parts = match self.shape(s) {
        let Pi(_, g) = self.cx.n(m) else { return None };
        let Pi(_, m) = self.cx.n(m) else { return None };
        let Pi(he, _) = self.cx.n(b) else { return None };
        let Pi(q, b) = self.cx.n(b) else { return None };
        let Proj(_, 0, x) = self.cx.n(xs[params]) else { return None };
        let r = [0, 1].map(|k| { let l = ["0", "1"][k]; let (u, v) = (self.l.o.proj(u, l), self.l.o.proj(v, l)); self.prop_line(parts[k].0, parts[k].1, u, v, i, top) });
        let r = self.cx.beta(xs[minor], &fs);
        let r = self.prop_line(s, p, u, v, i, top);
        let r = self.tried(|tr| tr.case_check(e, p, s))?;
        let refl = self.cx.call("Eq.refl", &[l], &xs[..2]);
        let Res::Proof(s) = sig.res else { unreachable!() };
        let s = self.shape_of(p, Style::Native, false);
        let sig = sig.at_codes();
        let t = find(t)?;
        let top = self.cx.local(l + 2, p, DATA);
        let vs = [("u", l), ("v", l + 1), ("i", l + 2)].map(|(h, l)| self.l.o.new_var(h, l * 2));
        let x = self.fresh(b, he, proof_tag(EL), &[xs, &[p]].concat());
        let x = self.fresh(f, a, tag, es);
        let x = xs[major];
        let xs = self.cx.spine(e).1;
        let xs = self.cx.spine(e).1;
        let xs = self.cx.spine(p).1;
        let xs = self.cx.spine(p).1;
        let y = self.cx.local(l, a, DATA);
        let ys = [self.val(hs[0]), self.check(hs[1], hs[0], EL), self.val(hs[2]), self.check(hs[3], hs[2], EL)];
        match self.shape(s) {
        self.l.o.lams(&vs, r)
        self.l.o.tuple(&r)
        self.lam(v, r)
        self.soft(a, b).then_some(x)
        self.tried(|t| {
        Some((g, self.sh(Shape::Path), self.cx.call("Eq", &[one], &[prop, x, y])))
        Some((self.cx.bind(Lam, &[y], g), body, ys.iter().zip(keep).filter(|x| x.1).map(|x| *x.0).collect()))
        Some((self.named_term(r, s, p, |_, r| r), s, p))
        Some(if k == "rec" { (t, d.params + 2, d.params + 1, fields) } else { (t, d.params + 1, d.params + 2, fields) })
        Some(match k {
        Some(match self.shape(s) {
        Some(self.cx.apps(r, &xs[all..]))
        Some(self.l.o.mk(AN::Let(v, t, h, r)))
        while let (Lam(a, b), true) = (self.cx.n(body), ws.len() < zs.len()) { let w = self.cx.local(l + 1 + ws.len() as u32, a, DATA); ws.push(w); body = self.cx.inst(b, &[w]) }
        }
        }
        }
        }
        }
        }
        }
        }
        } else {
        })
        })
        })
        };
     ("Classical.byContradiction", Contra(1), 2), ("Decidable.byContradiction", Contra(2), 3), ("by_contra", Contra(1), 2), ("by_contradiction", Contra(1), 2),
     ("dite", Split(1, 3, 4), 5), ("Classical.byCases", Split(0, 2, 3), 4), ("Decidable.byCases", Split(0, 3, 4), 5), ("by_cases", Split(0, 2, 3), 4),
     ("eagerReduce", Same, 2), ("inferInstance", Same, 2), ("Lean.Grind.nestedProof", Same, 2), ("Lean.Grind.intro_with_eq", IntroEq, 5), ("Eq.casesOn", Eq, 6), ("Eq.recOn", Eq, 6)]
     ("False.elim", Void, 2), ("False.casesOn", Void, 2), ("False.recOn", Void, 2), ("False.rec", Void, 2), ("absurd", Absurd, 4),
     ("Nonempty.casesOn", Some(2, 3), 4), ("Nonempty.recOn", Some(2, 3), 4), ("Nonempty.rec", Some(3, 2), 4), ("Nonempty.elim", Some(2, 3), 4),
     ("Or.casesOn", Or(3, 4, 5), 6), ("Or.recOn", Or(3, 4, 5), 6), ("Or.rec", Or(5, 3, 4), 6), ("Or.elim", Or(3, 4, 5), 6),
    /// A new local x of the type a, or of f's own binder type if a is data, and f applied to x.
    /// A proof of what e proves, without the split or wrapper at its head.
    /// A proof that form_ty s p is a proposition, if one lemma gives it.
    /// A proof that form_ty s p is a proposition.
    /// Any two elements of a type of this shape convert.
    /// e proves p in the shape s, by a lemma of Base.Exact.Cases.
    /// Eq.casesOn as the tactic cases writes it: the motive is y = b → HEq h t → G, where G names neither b nor t. The branch is then the proof, with no cast.
    /// If c is casesOn, recOn or rec of a structure: the structure, the places of the major premise and the branch, and the number of fields.
    /// p unfolds to a predicate that has a fold and an unfold: this part at its arguments, the predicate, and the shape of its body with the body.
    /// propext, eq_true or eq_false of a theorem that has an equation of codes beside it.
    /// The motive f, the proof m and the further arguments ys of an Eq.ndrec, without the arguments that neither f nor m uses.
    /// The point at i of a path from u to v in form_ty s p.
    /// The rules apply in the proof of an item that takes every code, so a step may name one that the first pass hasn't seen. Not so in its statement, whose lemmas take the codes that they name.
    /// The rules for cheap exact proofs apply here.
    /// Tr::infer by a lemma of Base.Exact.Cases.
    /// x, if e is the constructor c of a record at the fields of x.
    /// λ h. f h ys as a proof of p, where h proves a in the shape d.
    [("Exists.casesOn", Ex(3, 4), 5), ("Exists.recOn", Ex(3, 4), 5), ("Exists.rec", Ex(4, 3), 5), ("Exists.elim", Ex(3, 4), 5),
    fn branch(&mut self, f: E, a: E, d: u32, ys: &[E], p: E, s: Sh, top: &[E]) -> A {
    fn cases_eq(&mut self, xs: &[E], p: E, s: Sh) -> Option<A> {
    fn enter(&mut self, f: E, a: E, tag: u32, es: &[E]) -> (E, E) {
    fn prop_lemma(&mut self, s: Sh, p: E) -> Option<A> {
    fn prop_line(&mut self, s: Sh, p: E, u: A, v: A, i: A, top: E) -> A {
    fn record_cases(&self, c: Name) -> Option<(Name, usize, usize, usize)> {
    fn strict(&mut self, s: Sh) -> bool {
    fn trimmed(&mut self, f: E, m: E, ys: &[E]) -> Option<(E, E, Vec<E>)> {
    pub fn by_eqn(&mut self, e: E) -> Option<(A, Sh, E)> {
    pub fn case_check(&mut self, e: E, p: E, s: Sh) -> Option<A> {
    pub fn case_infer(&mut self, e: E) -> Option<(A, Sh, E)> {
    pub fn case_rewritten(&mut self, e: E) -> Option<E> {
    pub fn cheap(&self) -> bool { on() && !self.l.dec.on && !crate::lines::OFF.get() && !DEARLY.get() }
    pub fn fold_part(&mut self, p: E, s: Sh, part: &'static str) -> Option<(A, E, Sh, E)> {
    pub fn is_prop_form(&mut self, s: Sh, p: E) -> A {
    pub fn takes_all(&self) -> bool { let c = crate::level::item_mask(self.l.item).0; self.cheap() && self.l.split.whole.is_some() && matches!(decl(c).kind, Kind::Thm(_)) && !own_codes(c) }
    pub fn whole_again(&mut self, c: Name, e: E, xs: &[E]) -> Option<E> {
    use Case::*;
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
#[derive(Clone, Copy, PartialEq)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! Here a structure is taken apart by its projections, and other splits call the lemmas of Base.Exact.Cases, which keep the goal's shape.
//! Rules for case splits in proofs. Lean eliminates into Prop through a motive, so the goal and the branches would be under El.
/// In an exact text over a library, proofs are written so that they cost the check little.
/// The lemmas of Base.Exact.Cases may be called.
/// The numbers are places of arguments: what is split, then the branches. Contra has the place of the refutation of ¬p.
/// While this lives, the rules are off if the item is a library's: which codes and lemmas its declarations take must not go by them.
enum Case { Ex(usize, usize), Or(usize, usize, usize), Some(usize, usize), Void, Absurd, Contra(usize), Split(usize, usize, usize), Same, IntroEq, Eq }
fn ind(c: Name) -> &'static Ind { let Kind::Ind(i) = &decl(c).kind else { unreachable!() }; i }
impl Dearly { pub fn of(i: crate::level::ItemId) -> Dearly { Dearly(DEARLY.replace(on() && crate::table::has(i))) } }
impl Drop for Dearly { fn drop(&mut self) { DEARLY.set(self.0) } }
impl Tr {
pub fn lemmas() -> bool { !crate::table::held() }
pub fn on() -> bool { static ON: LazyLock<bool> = LazyLock::new(|| std::env::var_os("TR_EXACT").is_some() && crate::table::on()); *ON }
pub struct Dearly(bool);
static CASES: LazyLock<Map<Name, (Case, usize)>> = LazyLock::new(|| {
thread_local!(static DEARLY: std::cell::Cell<bool> = const { std::cell::Cell::new(false) });
use crate::env::*;
use crate::out::*;
use crate::sig::*;
use crate::term::{N::*, *};
use crate::tr::*;
use crate::util::*;
use std::sync::LazyLock;
}
});
