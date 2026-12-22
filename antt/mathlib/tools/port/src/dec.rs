



                        let (l, v, u, q, i) = (self.form_lev(c, b), self.v(x, false), self.val(a), self.form_ty(c, b), self.enc_inst(c, b)?);
                        let (q, i) = (self.l.o.lam(v, q), self.l.o.lam(v, i));
                        let b = self.cx.inst(b, &[x]);
                        let x = self.fresh(p, a, proof_tag(EL), &[p]);
                        Some(self.at("Π_proof_encodes", &l, &[("{p", u), ("{P", q), ("⦃a", i)]))
                    _ => { let x = self.fresh(p, a, d.map_or(DATA, proof_tag), &[p]); let b = self.cx.inst(b, &[x]); family(self, "Π_encodes", a, x, c, b) }
                    Some(_) => {
                    Some(d) if d != EL => None,
                    Some(d) if self.cx.loose(b) == 0 => two(self, "→_encodes", d, a, c, b),
                    }
                alts.extend(self.decompiled(name, b, r, s));
                c == match shape { Shape::And(..) => k.and, Shape::Iff(..) => k.iff, _ => k.or } && xs.len() == 2 && self.has_shape(a, xs[0]) && self.has_shape(b, xs[1]),
                for x in xs { let k = self.hash(x); h.write_u64(k); h.write_u64(k >> 29) }
                h.write_u32(match n { App(..) => 7, Lam(..) => 8, Pi(..) => 9, Let(..) => 10, Proj(_, i, _) => 11 + i, _ => 0 });
                if !self.int_on_line() { self.l.dec.unsealed = 0 }
                let mut xs = vec![];
                let Pi(a, b) = self.cx.n(p) else { unreachable!() };
                match d {
                n.map(|x, _| { xs.push(x); x });
                self.l.dec.lift = how;
                self.l.forget_proofs();
                }
            (self.l.dec.lift, self.l.dec.pruned) = (0, false);
            (self.l.dec.wide, self.l.dec.pruned) = (false, false);
            (slot.body, slot.unfolding) = (Body::Term(b), self.line(&needs));
            .or_else(|| self.rule(|t| crate::dec_elim::check(t, e, p, s)))
            .or_else(|| self.rule(|t| crate::dec_elim::first(t, e, p, s)))
            .or_else(|| self.rule(|t| crate::dec_elim::infer(t, e)))
            .or_else(|| self.rule(|t| crate::dec_rw::check(t, e, p, s)))
            .or_else(|| self.rule(|t| crate::dec_rw::infer(t, e)))
            _ => c == k.fals,
            _ => unreachable!(),
            alts.extend(self.decompiled(name, b, r, s));
            Const(c, _) => { h.write_u32(4); h.write(crate::env::show(c).as_bytes()) }
            crate::dec_cases::with_helpers(self, a)
            Err(x) => { if logs("rule") { eprintln!("rule\t{}\t{}\t{}", crate::level::show_item(self.l.item), x.kind, x.msg.chars().take(300).collect::<String>()) } (self.l.in_proof, self.cx.k.mode, self.l.dec.within) = (true, mode, part); None }
            Err(x) if matches!(x.kind, "deep" | "steps" | "too-large" | "hard-data") => std::panic::resume_unwind(Box::new(x)),
            f = if let Some(l) = l.strip_prefix('{') { self.l.o.named(f, Mode::Implicit, l, x) } else if let Some(l) = l.strip_prefix('⦃') { self.l.o.named(f, Mode::Inst, l, x) } else { self.l.o.app(f, x) }
            f = self.l.o.named(f, mode(q.mode), &q.name, xs.pop().unwrap());
            for how in [1, 2] {
            if !proofs { return slot }
            if !self.int_on_line() { self.l.dec.unsealed = 0 }
            if !self.int_on_line() { self.l.dec.unsealed = 0 }
            if d.is_some() != self.cx.is_prop(a) || d.is_some_and(|d| !self.has_shape(d, a)) { return false }
            if let (true, Some(x)) = (long, other) { alts.push(x) }
            if name == "Π_encodes" { let c = t.code(a); if !crate::dec_elim::codes_ok(t, c) { return None } r.push(("⦃c", c)) }
            if self.int_on_line() { l.push(INT_HANDLE.into()) }
            if self.l.rec.grow && !need.iter().any(|n| n == name || !self.l.rec.here && !line.contains(n) && crate::pretty::flex(n)) { self.l.rec.need = need; return Some(r) }
            if sig.takes[i] && matches!(q.kind, PK::Type { .. }) { f = self.l.o.named(f, mode(q.code_mode), &q.code, xs.pop().unwrap()) }
            if w(&other) <= w(&best) { std::mem::swap(&mut best, &mut other) }
            items.retain(|&i| !crate::decl::open_by_mark(crate::level::item_const(i).0));
            let (l, v) = (format!("{}, {}", t.alev(a), t.form_lev(c, b)), t.v(x, false));
            let (long, mut other) = (w(&other).max(w(&best)) > 1500, other);
            let (q, i) = (t.l.o.lam(v, q), t.l.o.lam(v, i));
            let (ta, q, i) = (t.ty(a), t.form_ty(c, b), t.enc_inst(c, b)?);
            let a = top.and_then(|(_, sig, xs)| self.rule(|t| crate::dec_cases::theorem(t, name, &sig, &xs, b, r, s))).unwrap_or_else(|| self.check_repaired(b, r, s));
            let b = crate::dec_elim::simplify(self, b);
            let b = crate::prune::prune(self, b, r);
            let b = crate::seal::inside(&mut self.cx, crate::env::decl(crate::level::item_const(self.l.item).0).module, b, r);
            let b = if self.l.dec.wide { crate::seal::inside_all(&mut self.cx, crate::env::decl(crate::level::item_const(self.l.item).0).module, b, r) } else { b };
            let b = self.check(e, q, path);
            let b = self.cx.inst(b, &[x]);
            let l = format!("{}, {}", t.form_lev(a, x), t.form_lev(b, y));
            let mode = |m| if m == Mode::Inst && crate::base::row(u.item, part).is_none() { m } else { Mode::Implicit };
            let mut items = self.items_of(t);
            let mut r = vec![("{α", ta), ("{P", q)];
            let mut slot = Slot { name: name.clone(), lean: String::new(), result, ..main.clone() };
            let need = self.line(&items);
            let needs = self.items_of(t);
            let other = self.decompiled(name, b, r, s);
            let Pi(a, b) = self.cx.n(p) else { return false };
            let r = [("{P", t.form_ty(a, x)), ("{Q", t.form_ty(b, y)), ("⦃a", t.enc_inst(a, x)?), ("⦃b", t.enc_inst(b, y)?)];
            let r = f(self)?;
            let result = self.form_ty(path, q);
            let t = self.cx.take(m);
            let t = self.cx.take(m);
            let top = self.l.dec.elim.top.clone().filter(|x| x.0 == name);
            let w = |x: &Option<(A, Vec<String>)>| x.as_ref().map_or(usize::MAX, |x| crate::prune::weight(&self.l.o, x.0, &x.1));
            let x = self.fresh(p, a, d.map_or(DATA, proof_tag), &[p]);
            Local(_, t, _) | LetLocal(_, t, _) => { h.write_u32(2); h.write_u64(self.hash(t)) }
            n => {
            Nat(n) => { h.write_u32(5); h.write(self.cx.nats[n as usize].to_string().as_bytes()) }
            need.iter().all(|n| line.contains(n)).then_some(r)
            Ok(r) => r,
            r.push(("⦃a", i));
            return self.has_shape(c, b);
            self.decompile(&name, e, q, path);
            self.l.dec.elim.scope = top.as_ref().map(|x| x.2.clone());
            self.l.dec.rw.long = self.words(b) > 400;
            self.l.dec.rw.own = None;
            self.l.dec.rw.own = Some(c);
            self.l.dec.whole = false;
            self.l.dec.whole = true;
            self.l.dec.wide = true;
            self.l.forget_proofs();
            self.l.forget_proofs();
            self.l.forget_proofs();
            self.l.in_proof = false;
            self.l.in_proof = true;
            self.l.rlines.insert(name.into(), l); self.l.rterms.insert(name.into(), t);
            Shape::And(a, b) => two(self, "×_encodes", a, xs[0], b, xs[1]),
            Shape::And(a, b) | Shape::Iff(a, b) | Shape::Or(a, b) =>
            Shape::Ex(b) => c == k.exists && xs.len() == 2 && { let (_, q) = self.ex_body(&xs); self.has_shape(b, q) },
            Shape::Ex(b) => { let (x, q) = self.ex_body(&xs); family(self, "∃_encodes", xs[0], x, b, q) }
            Shape::False => Some(self.at("⊥_encodes", "", &[])),
            Shape::Iff(a, b) => two(self, "↔_encodes", a, xs[0], b, xs[1]),
            Shape::Not(a) => c == k.not && xs.len() == 1 && self.has_shape(a, xs[0]),
            Shape::Or(a, b) => two(self, "∨_encodes", a, xs[0], b, xs[1]),
            Shape::Path => c == k.eq && xs.len() == 3,
            Shape::Path => { let (l, a, x, y) = self.ends(&xs); let c = self.code(xs[0]); if !crate::dec_elim::codes_ok(self, c) { return None } Some(self.at("≡_encodes", &l, &[("{A", a), ("{a", x), ("{b", y), ("⦃c", c)])) }
            Shape::Pi(d, c) => {
            Shape::True => c == k.tru,
            Shape::True => Some(self.at("Unit-encodes", "", &[])),
            slot
            Some(t.at(name, &l, &r))
            Some(t.at(name, &l, &r))
            Sort(_) => h.write_u32(3),
            Str(s) => { h.write_u32(6); h.write(self.cx.strs[s as usize].as_bytes()) }
            Var(k) => { h.write_u32(1); h.write_u32(k) }
            }
            }
            }
        (if matches!(self.l.o.n(a), AN::Unfold(INT, _)) { a } else { self.l.o.mk(AN::Unfold(INT, a)) }, rest)
        (self.cx.k.mode, self.cx.k.eager, self.cx.k.proofs) = flags;
        (self.l.dec.on, self.l.dec.in_data, self.l.in_proof, self.l.sites.frozen) = (false, false, was.0, was.1);
        (self.l.dec.on, self.l.dec.in_data, self.l.in_proof, self.l.sites.frozen, self.cx.k.steps, self.l.dec.rw.thin) = (true, true, true, true, 0, true);
        (self.l.dec.on, self.l.dec.sure, self.l.in_proof, self.l.dec.elim.missing) = (false, false, false, None);
        (self.l.dec.on, self.l.dec.sure, self.l.in_proof, self.l.dec.elim.missing) = (true, true, true, Some(Set::default()));
        (self.l.dec.on, self.l.in_proof, self.cx.k.mode, self.l.dec.elim.scope) = (false, false, 0, None);
        (self.l.dec.on, self.l.in_proof, self.cx.k.steps, self.l.dec.arith.base) = (true, true, 0, crate::dec_arith::depth());
        (self.l.dec.within, self.l.dec.rw.thin, self.l.dec.rw.local) = (false, true, true);
        // the keys of parts end in ff, those of blanks in fe, of steps by ap in fc, and of sides in fa
        // these have no key of their own
        // with casts in its data, and the shut types opened at the step alone
        crate::dec_elim::as_function(self, s)
        deep();
        f
        f
        for &(l, x) in xs {
        for (i, q) in sig.params.iter().enumerate() {
        h
        h.write(rule.as_bytes());
        h.write_u64(self.hash(e));
        if !run || self.l.dec.within || self.l.dec.sure || self.l.dec.bare { return go(self) }
        if !self.l.dec.on { return None }
        if !self.l.dec.on { return None }
        if !self.l.dec.on { return None }
        if (6..u32::MAX).contains(&self.l.dec.unsealed) { self.l.dec.unsealed = u32::MAX; self.l.forget_proofs(); return self.decompiled(name, b, r, s) }
        if ["obtain", "elim", "poly", "brec", "pair", "law", "fold", "unfold", "dec", "enc", "dec_iff", "enc_iff"].contains(&rule) { return Some(0) }
        if best.as_ref().is_some_and(|x| crate::prune::weight(&self.l.o, x.0, &[]) > 300) {
        if crate::seal::enters() && best.as_ref().is_some_and(|x| x.1.iter().any(|n| crate::names::names().constant(n).is_some_and(crate::kernel::shut_type))) {
        if let Shape::Pi(d, c) = shape {
        if let Some(&h) = self.l.dec.hash.get(&e) { return h }
        if let Some((t, mut l)) = best {
        if let Some(a) = self.rule(|t| crate::dec_elim::stored_law(t, e, p, s)) { return Some(a) }
        if name == "dec" { if let Some(r) = self.recode(x, &l, q, i, p) { return Some(r) } }
        if o.text(g) != "enc" { return None }
        if r.is_none() { self.cx.drop_to(m) }
        if self.int_on_line() { for x in &mut alts { x.1.push(INT_HANDLE.into()) } }
        if self.int_on_line() { h.write_u8(1) }
        if self.l.dec.bare && crate::rec::names(&self.l.o, i, &["Π_proof_encodes"]) { return None }
        if self.l.dec.bare || self.l.dec.in_data && matches!(rule, "along" | "parted") { return None }
        if self.l.dec.on { return None }
        if self.l.dec.sure { return ["enc", "dec", "enc_iff", "dec_iff", "obtain", "elim", "brec", "law", "twin", "poly", "pair", "id", "let"].contains(&rule).then_some(0) }
        if self.l.dec.sure { return self.rule(|t| crate::dec_elim::check(t, e, p, s)) }
        if self.l.dec.sure { return self.rule(|t| crate::dec_elim::infer(t, e)) }
        if self.l.dec.sure || k == 0 { return a }
        if self.l.dec.unsealed == u32::MAX { return (a, t) }
        if self.open.is_none() || IDLE.get() { return }
        if shape == Shape::El { let c = self.val(p); return Some(self.at("El-encodes", "", &[("{p", c)])) }
        if shape == Shape::El { return true }
        if shape == Shape::Rec { return self.has_form(p) }
        if shape == Shape::Rec { return Some(self.form_inst(p, "encodes")) }
        if shape == Shape::Var { let (l, a, m) = (self.form_lev(s, p), self.form_ty(s, p), self.plain_at(p, true)); return Some(self.at("Mere-encodes", &l, &[("{P", a), ("⦃m", m)])) }
        if shape == Shape::Var { return self.is_plain(self.cx.head(p)) }
        if std::mem::take(&mut self.l.dec.pruned) {
        if t.is_ok() { let items = self.items_of(needs); if crate::dec_arith::again(self, &items) { if !self.int_on_line() { self.l.dec.unsealed = 0 } self.l.forget_proofs(); return self.decompiled(name, b, r, s) } }
        key.map_or(r, |k| self.mark(k, r))
        let (c, ls) = self.own(item);
        let (f, xs) = self.cx.spine(p);
        let (l, c) = (format!("{}, {l}", o.text(k)), self.val(p));
        let (l, q, i) = (self.form_lev(s, p), self.form_ty(s, p), self.enc_inst(s, p)?);
        let (m, aux) = (self.cx.mark(), self.l.aux.len());
        let (m, flags, was) = (self.cx.mark(), (self.cx.k.mode, self.cx.k.eager, self.cx.k.proofs), (self.l.in_proof, self.l.sites.frozen));
        let (m, mode, part) = (self.cx.mark(), self.cx.k.mode, self.l.dec.within);
        let (m, path, name) = (self.cx.mark(), self.sh(Shape::Path), self.name(item, "eqn"));
        let (mut a, mut xs) = (self.form_ty(rec, p), vec![]);
        let (mut best, mut alts) = (self.decompiled(name, b, r, s), vec![]);
        let (q, e) = self.eqn_proof(c, ls, xs, s, r)?;
        let (s, p) = self.not_as_pi(s, p);
        let (u, sig) = self.use_sig(c, ls);
        let AN::App(f, y) = o.n(x) else { return None };
        let AN::Global(g, k) = o.n(f) else { return None };
        let AN::Named(f, _, _, a) = o.n(f) else { return None };
        let AN::Named(f, _, _, from) = o.n(f) else { return None };
        let Const(c, _) = self.cx.n(f) else { return false };
        let Const(c, ls) = self.cx.n(self.cx.head(p)) else { unreachable!() };
        let e = self.at("SameCode-refl", "", &[("{p", c)]);
        let f = self.at(name, &l, &r);
        let family = |t: &mut Tr, name: &str, a, x, c, b| {
        let go = |t: &mut Tr| { let w = std::mem::replace(&mut t.l.dec.within, run); let r = t.dec_check(e, p, s).unwrap_or_else(|| t.check_new(e, p, s)); t.l.dec.within = w; r };
        let h = h.finish();
        let i = *self.l.dec.marks.entry(k).or_insert_with(|| { o.sites.push((k, false)); o.sites.len() as u32 - 1 });
        let k = h.finish() >> 16 | 1;
        let k = if rule.starts_with("part") { k | 0xff } else if ["end", "last"].contains(&rule) { k & !0xff | 0xfe } else if rule == "along" { k & !0xff | 0xfc } else if rule == "sides" { k & !0xff | 0xfa } else if k & 0xff == 0xff { k ^ 2 } else { k };
        let k = self.known.clone();
        let key = self.site(e, "part");
        let l = format!("{}, {}", self.form_lev(s, p), self.form_lev(s2, p2));
        let made = attempt(|| {
        let mut f = self.global(&u, part);
        let mut f = self.l.o.global(name, levels);
        let mut h = Quick::default();
        let mut h = Quick::default();
        let mut marks = vec![];
        let needs = self.cx.take(m);
        let o = &mut self.l.o;
        let o = &self.l.o;
        let p = self.unalias(p);
        let p = self.view(p);
        let p = self.view(p);
        let p = self.view(p);
        let r = [("{P", self.form_ty(s, p)), ("{Q", self.form_ty(s2, p2)), ("⦃a", self.enc_inst(s, p)?), ("⦃b", self.enc_inst(s2, p2)?)];
        let r = attempt(|| {
        let r = go(self);
        let r = match attempt(|| f(self)) {
        let r = self.at("recode", &l, &[("{P", from), ("{Q", q), ("⦃a", a), ("⦃b", i), ("⦃e", e), ("", y)]);
        let rec = self.sh(Shape::Rec);
        let run = crate::dec_rw::rewrites(self, e);
        let shape = self.shape(s);
        let shape = self.shape(s);
        let Some(l) = self.l.rlines.get(&s.name) else { return };
        let Some(rest) = self.cx.without_int(t) else { return (a, t) };
        let t = attempt(|| {
        let t = attempt(|| { let b = crate::dec_elim::simplify(self, b); self.check_repaired(b, r, s) });
        let two = |t: &mut Tr, name, a, x, b, y| {
        let xs = self.cx.spine(p).1;
        made.ok()
        match self.cx.n(e) {
        match self.shape(s) {
        match shape {
        match t { Ok(t) => (crate::dec_elim::codes_ok(self, t) || { if logs("dec") { eprintln!("dec\t{name}\tcodes") } false }).then(|| { let mut items = self.items_of(needs); items.retain(|&i| !crate::decl::open_by_mark(crate::level::item_const(i).0)); (t, self.line(&items)) }), Err(f) => { if logs("dec") { eprintln!("dec\t{name}\t{}\t{}", f.kind, f.msg.chars().take(200).collect::<String>()) } None } }
        o.mk(AN::Mark(i, a))
        r
        r.ok().flatten()
        s.unfolding = l.iter().filter(|n| has_slot(n)).cloned().collect();
        s.unfolding.sort(); s.unfolding.dedup();
        self.cx.drop_to(m);
        self.cx.drop_to(m);
        self.l.dec.hash.insert(e, h);
        self.l.dec.rw.onward.clear();
        self.l.dec.unsealed += 1;
        self.l.dec.unsealed = 0;
        self.l.dec.unsealed = 0;
        self.l.forget_proofs();
        self.l.forget_proofs();
        self.l.forget_proofs();
        self.l.give_up(aux);
        self.l.in_proof = false;
        self.l.ralts.insert(name.into(), alts);
        self.l.swap_memo();
        self.l.swap_memo();
        self.rule(|tr| crate::dec_elim::coerce(tr, t, s, p, s2, p2))
        self.rule(|t| crate::dec_arith::check(t, e, p, s))
        self.rule(|t| crate::dec_arith::infer(t, e))
        Some(k)
        Some(marks.into_iter().rev().fold(r, |r, k| self.l.o.mk(AN::Mark(k, r))))
        Some(self.at(name, &l, &[("{P", q), ("⦃d", i), ("", x)]))
        Some(self.l.o.apps(f, xs))
        t.unwrap_or_else(|f| std::panic::resume_unwind(Box::new(f)))
        while let AN::App(f, x) | AN::Named(f, _, _, x) = self.l.o.n(a) { xs.push(x); a = f }
        while let AN::Mark(k, y) = self.l.o.n(x) { marks.push(k); x = y }
        }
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
        });
        });
        };
        };
        };
    ("subst⁻¹", "std.Path"), ("path_j", "std.Path"), ("◌≡⟨◌⟩◌", "std.Path"), ("◌∎", "std.Path"), ("◌≡◌", "std.Path"), ("◌≢◌", "std.Logic"), ("◌⊎◌", "std.Logic"), ("prf", "ml.Base.Prop"), ("⟪◌⟫", "ml.Base.Prop"), ("logic", "ml.Base.Plain"), ("logicᵖ", "ml.Base.Encode"), ("ap_left", "ml.Base.AnyProof")];
    /// A name at its levels and arguments; "{x" is an implicit argument, "⦃x" an instance and "" an explicit one.
    /// A proof that stands in data, in the slot 'name' with this unfolding line.
    /// A rule that fails (fail!, a panic) has given no answer; the four kinds below are passed on.
    /// An instance beside the record of the predicate p (encodes, mere), all arguments implicit.
    /// As dec_check, else the plain translation. A run of Lean's rewriting has one mark around it.
    /// Beside a theorem that states an iff, or that simp restates: the equation between codes.
    /// dec (enc y) as one step
    /// e proves p in the shape s.
    /// f, with the rules on; nothing if it needs more than the line.
    /// Has the written p the structure s?
    /// How often the proof opens ℤ in place; u32::MAX: on its line.
    /// In a proof that stands in data.
    /// In a run of rewriting.
    /// name {P} {Q} ⦃a⦄ ⦃b⦄ xs, for iff_by, iff_of_true, eqv and via
    /// name {P} ⦃d⦄ x, for enc, dec, of_true, of_false, is_true and is_false
    /// No rule answers; the steps have their short names.
    /// pruned: prune.rs has changed the proof. whole: prune.rs is to leave it.
    /// t proves p in the shape s, and p2 in the shape s2 is wanted.
    /// The answer a of the site k.
    /// The instance of Enc (form_ty s p), written out.
    /// The key of a rule at the term e, or None if the rule may not answer now. Ask before the work; give the answer to mark.
    /// The line of a slot that takes its decompiled proof.
    /// The rules of logic alone, for the exact proof of a theorem over types.
    /// The same in every run: a local counts by its type.
    /// The second translation of the proof b of r, for the slot name.
    /// The term and its line. The caches of proofs are the decompiler's.
    /// What the exact proof unfolds.
    /// x : El (val p), as a proof in the shape s
    /// x proves p in the shape s, and El (val p) is wanted
    /// ℤ is opened for the smallest proof that computes on it, since tactics see through what the line opens.
    fn bare(o: &Out, a: A) -> Vec<A> { match o.n(a) { AN::Site(_, x) | AN::Mark(_, x) => bare(o, x), AN::App(f, x) | AN::Named(f, _, _, x) => [bare(o, f), vec![NONE], bare(o, x)].concat(), _ => vec![a] } }
    for (e, &x) in list.split(", ").zip(xs) { if seen.insert((bare(x), e)) { es.push(e); ys.push(x) } }
    hash: Map<E, u64>,
    if es.len() == n { return None }
    if list.matches('$').count() != n { return None }
    in_data: bool,
    let (list, rest) = text[1..].strip_prefix("simp (")?.split_once(')')?;
    let (mut es, mut ys, mut seen): (Vec<&str>, Vec<A>, Set<(Vec<A>, &str)>) = Default::default();
    let bare = |a: A| bare(o, a);
    let n = list.split(", ").count();
    marks: Map<u64, u32>,
    pub arith: crate::dec_arith::Memo,
    pub bare: bool,
    pub before: Option<(E, E)>, /// lift 1: proofs in data are stated once; 2: and case analyses are made direct
    pub elim: crate::dec_elim::Memo,
    pub fn at(&mut self, name: &str, levels: &str, xs: &[(&str, A)]) -> A {
    pub fn by_enc(&mut self, name: &str, s: Sh, p: E, x: A) -> Option<A> {
    pub fn by_enc2(&mut self, name: &str, s: Sh, p: E, s2: Sh, p2: E, xs: &[A]) -> Option<A> {
    pub fn dec_check(&mut self, e: E, p: E, s: Sh) -> Option<A> {
    pub fn dec_coerce(&mut self, t: A, s: Sh, p: E, s2: Sh, p2: E) -> Option<A> {
    pub fn dec_infer(&mut self, e: E) -> Option<(A, Sh, E)> {
    pub fn dec_proof(&mut self, name: &str, line: &[String], a: E, p: E, s: Sh) -> Option<A> { self.with_dec(name, line, |t| Some(t.check(a, p, s))) }
    pub fn dec_term(&mut self, x: A, s: Sh, p: E) -> Option<A> { if s == EL { Some(x) } else { self.by_enc("dec", s, p, x) } }
    pub fn decompile(&mut self, name: &str, b: E, r: E, s: Sh) {
    pub fn decompiled(&mut self, name: &str, b: E, r: E, s: Sh) -> Option<(A, Vec<String>)> {
    pub fn enc_inst(&mut self, s: Sh, p: E) -> Option<A> {
    pub fn enc_term(&mut self, x: A, s: Sh, p: E) -> Option<A> { if s == EL { Some(x) } else { self.by_enc("enc", s, p, x) } }
    pub fn eqn_slot(&mut self, item: crate::level::ItemId, main: &Slot, xs: &[E], s: Sh, r: E, proofs: bool) -> Option<Slot> {
    pub fn form_inst(&mut self, p: E, part: &'static str) -> A {
    pub fn has_shape(&mut self, s: Sh, p: E) -> bool {
    pub fn hash(&mut self, e: E) -> u64 {
    pub fn in_part(&mut self, e: E, p: E, s: Sh) -> A {
    pub fn int_on_line(&self) -> bool { self.l.dec.unsealed == u32::MAX }
    pub fn mark(&mut self, k: u64, a: A) -> A {
    pub fn recode(&mut self, mut x: A, l: &str, q: A, i: A, p: E) -> Option<A> {
    pub fn rline(&mut self, s: &mut Slot) {
    pub fn site(&mut self, e: E, rule: &'static str) -> Option<u64> {
    pub fn sure(&mut self, b: E, r: E, s: Sh) -> A {
    pub fn unsealed(&mut self, a: A, t: crate::kernel::T) -> (A, crate::kernel::T) {
    pub fn with_dec(&mut self, name: &str, line: &[String], f: impl FnOnce(&mut Tr) -> Option<A>) -> Option<A> {
    pub on: bool,
    pub opened: Vec<crate::env::Name>,
    pub pruned: bool, pub whole: bool, /// the last proof, and what it was pruned to
    pub rw: crate::dec_rw::Memo,
    pub sure: bool,
    pub wide: bool, pub lift: u8,
    pub(crate) fn rule<R>(&mut self, f: impl FnOnce(&mut Tr) -> Option<R>) -> Option<R> {
    Some((format!("{}simp {}{rest}", &text[..1], if es == ["$,"] { "$;".into() } else { format!("({})", es.join(", ")) }), ys))
    unsealed: u32,
    within: bool,
    ys.extend(&xs[n..]);
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
#[derive(Default)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! dec_rw, dec_arith and dec_elim may answer with a shorter term or a tactic's call. An answer stands under a mark (Tr::site, Tr::mark), which prints nothing.
//! The decompiler: a second translation of a theorem's value, with State::dec on. At the head of check, infer and coerce the rules of
/// A theorem over types, whose exact proof is Dec::sure's.
/// Names that rules print, outside the open modules of base, with their modules.
/// Not a definition of Lean's that the library has folded away.
/// simp's list with each bare name once.
/// Their signatures, for pretty.rs.
impl Tr {
pub const FIXED: &[(&str, &str)] = &[("refl", "std.Path"), ("sym", "std.Path"), ("◌∙◌", "std.Path"), ("ap", "std.Path"), ("fun_ext", "std.Path"), ("subst", "std.Path"),
pub const SIGS: &str = "pub path_j {ℓ κ} : {A : Type ℓ} {x : A} (P : (y : A) → x ≡ y → Type κ) → P x refl → {y : A} (p : x ≡ y) → P y p\npub ◌∙◌ {ℓ} : {A : Type ℓ} {a b c : A} → a ≡ b → b ≡ c → a ≡ c\npub ap {ℓ κ} : {A : Type ℓ} {B : Type κ} (f : A → B) {x y : A} → x ≡ y → f x ≡ f y\npub fun_ext {ℓ κ} : {A : Type ℓ} {B : A → Type κ} {f g : (x : A) → B x} → ((x : A) → f x ≡ g x) → f ≡ g\npub subst {ℓ κ} : {A : Type ℓ} (P : A → Type κ) {x y : A} → x ≡ y → P x → P y\npub subst⁻¹ {ℓ κ} : {A : Type ℓ} (P : A → Type κ) {x y : A} → x ≡ y → P y → P x\npub ◌≡⟨◌⟩◌ {ℓ} : {A : Type ℓ} (x : A) {y z : A} → x ≡ y → y ≡ z → x ≡ z\npub ◌∎ {ℓ} : {A : Type ℓ} (x : A) → x ≡ x\n";
pub fn has_slot(n: &str) -> bool { crate::pretty::tele(n).is_some() || crate::names::names().constant(n).is_none_or(|c| !crate::base::all(c).is_empty()) }
pub fn once(o: &Out, text: &str, xs: &[A]) -> Option<(String, Vec<A>)> {
pub fn sure_exact(c: crate::env::Name) -> bool { !crate::level::plain(c).is_empty() }
pub struct Dec {
thread_local!(/** No readable proof is wanted. */ pub static IDLE: std::cell::Cell<bool> = const { std::cell::Cell::new(false) });
use crate::out::*;
use crate::sig::*;
use crate::term::{N::*, *};
use crate::tr::*;
use crate::util::*;
use std::hash::Hasher;
}
}
}
