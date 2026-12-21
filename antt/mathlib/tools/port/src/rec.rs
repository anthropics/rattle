
















                                    break 'r self.o.mk(AN::Record(ls, zs));
                                    if rest.is_empty() { break 'r x }
                                    let (ls, zs) = (self.o.list(&ls), self.o.list(&zs));
                                    let (x, rest): (A, Vec<usize>) = (self.go(x, false), (0..ys.len()).filter(|&k| !from[k]).collect());
                                    let ls: Vec<Sym> = std::iter::once("\u{1}").chain(rest.iter().map(|&k| &labels[k][..])).map(|l| self.o.sym(l)).collect();
                                    let zs: Vec<A> = std::iter::once(x).chain(rest.iter().map(|&k| ys[k])).collect();
                                break 'r self.o.mk(AN::Record(ls, ys));
                                if labels.first().is_some_and(|l| l == "0") { break 'r self.o.tuple(&ys) }
                                if let (true, Some((from, x))) = (self.update, self.from.get(&a).cloned()) {
                                let (ls, ys) = (self.o.list(&ls), self.o.list(&ys));
                                let ls: Vec<Sym> = labels.iter().map(|l| self.o.sym(l)).collect();
                                let ys: Vec<A> = xs[n - labels.len()..].iter().map(|x| self.go(x.2, true)).collect();
                                }
                            break 'r f;
                            for (b, x) in bs.split(' ').zip(&xs) { let y = self.go(x.2, false); f = match b.strip_suffix('{') { Some(b) => self.o.named(f, Mode::Implicit, b, y), None => self.o.named(f, Mode::Inst, b.trim_end_matches('⦃'), y) } }
                            if *n == xs.len() {
                            let l = self.o.text(l).to_string();
                            let mut f = self.o.global(name, &l);
                            }
                        AN::Var(v) if self.o.variables(&self.o.lists[cs as usize]).contains(&v));
                        if let (true, Some((labels, n))) = (checked, self.m.mks.get(&g)) {
                        if let Some((name, bs)) = to.filter(|t| t.1.split(' ').count() == xs.len()) {
                        let to = match self.o.text(g) { "Π_coded'" => Some(("Π_coded", "α{ β{ a⦃ b⦃")), "Σ_coded'" => Some(("Σ_coded", "α{ β{ a⦃ b⦃")), "El-coded'" => Some(("El-coded", "p{")), _ => None };
                        }
                        }
                    && !matches!(self.o.n(match self.o.n(x) { AN::App(f, y) if matches!(self.o.n(f), AN::Named(f, ..) if matches!(self.o.n(f), AN::Global(g, _) if self.o.text(g) == "id")) => y, AN::Ann(_, y) => y, _ => x }),
                    _ => other.push(a),
                    AN::Global(g, _) if m.mks.get(&g).is_some_and(|k| k.1 == xs.len()) => for &x in &xs[..m.mks[&g].0.len()] { go(o, m, x, around, r, other) },
                    f
                    for x in xs { let y = self.go(x.2, known); let y = if fix && self.update && x.0 == Mode::Explicit { crate::wf::step(self.o, y) } else { y }; f = self.o.mk(if x.0 == Mode::Explicit { AN::App(f, y) } else { AN::Named(f, x.0, x.1, y) }) }
                    if let AN::Global(g, l) = self.o.n(h) {
                    let fix = matches!(self.o.n(h), AN::Global(g, _) if matches!(self.o.text(g), "WellFounded-fix" | "WellFounded-Nat-fix"));
                    let known = matches!(self.o.n(h), AN::Var(_) | AN::Proj(..) | AN::Elim(..));
                    let mut f = if h == a || matches!(self.o.n(h), AN::Global(..)) { h } else { self.go(h, false) };
                    }
                (tr.l.dec.bare, tr.l.rec.grow) = (false, grow);
                _ => { let f = unfolded(tr, c, f, most, seen); tr.cx.apps(f, &xs) }
                AN::Elim(x, ms, self.list(cs, true))
                Const(..) => tr.cx.apps(f, &xs),
                Const(k, ls) if (is_aux_proof(k) || show(k).contains("definition._proof_")) && !crate::dec_arith::solver_made(k) && matches!(decl(k).kind, Kind::Thm(v) if env().size(v) <= if tr.l.rec.shared.get_or_insert_with(|| shared(c)).contains(&k) { 120 } else if part_of(k, c) || !is_aux_proof(k) { most } else { 400 }) => { let v = tr.cx.const_value(k, ls).unwrap(); let v = unfolded(tr, c, v, most, seen); tr.cx.beta(v, &xs) }
                count("inlined");
                family(self, "Π_reads", a, x, c, b)
                if !d.matcher { let (h, zs) = tr.cx.spine(e); let Const(r, l) = tr.cx.n(h) else { return None }; let Kind::Rec(d) = &decl(r).kind else { return None }; recursor(tr, r, d, l, &zs, want) } else { Some(by(tr, e, want)) }
                if crate::base::is_base(t) && crate::base::row(t, "fields").is_none() || crate::base::made(t).is_some() { return None }
                if let Some(x) = plain { return x }
                if self.l.rec.shut { let items = self.items_of(needs); self.l.rec.line = (name.into(), self.line(&items)) }
                if tr.l.rec.here && !more.is_empty() && !lined { return shut_form(tr, a, &more, r) }
                let (mut h, mut xs) = (a, vec![]);
                let (mut h, mut xs) = (a, vec![]);
                let b = self.cx.inst(b, &[x]);
                let bare = checked && matches!(self.o.lists[ms as usize][..], [m] if matches!(self.o.n(m), AN::Lam(v, _) if self.m.plain.contains(&v)))
                let grow = std::mem::take(&mut tr.l.rec.grow);
                let l = format!("{}, {}", self.form_lev(a, xs[0]), self.form_lev(b, xs[1]));
                let labels = (0..*fields).map(|k| crate::base::field_label(t, k)).collect();
                let more: Vec<A> = more.iter().map(|n| tr.l.o.global(n, "")).collect();
                let more: Vec<String> = crate::pretty::short_line(&need).into_iter().filter(|n| !line.contains(n) && !short.contains(n)).collect();
                let ms = if bare { self.o.list(&[]) } else { self.list(ms, false) };
                let need = std::mem::take(&mut tr.l.rec.need);
                let Pi(a, b) = self.cx.n(p) else { unreachable!() };
                let plain = tr.dec_proof(&name, &line, whole, p, s).filter(|&x| fits(tr, x) && weight(&tr.l.o, x, 99, &mut Map::default()) < weight(&tr.l.o, r, 99, &mut Map::default()));
                let r = 'r: {
                let r = [("{P", self.form_ty(a, xs[0])), ("{Q", self.form_ty(b, xs[1])), ("⦃a", self.reads(a, xs[0])), ("⦃b", self.reads(b, xs[1]))];
                let short = crate::pretty::short_line(&line);
                let t = tr.use_sig(*ind, ls).0.item;
                let x = self.fresh(p, a, d.map_or(DATA, proof_tag), &[p]);
                let x = self.go(x, false);
                loop { match self.o.n(h) { AN::App(f, x) => { xs.push((Mode::Explicit, 0, x)); h = f } AN::Named(f, m, l, x) => { xs.push((m, l, x)); h = f } _ => break } }
                match o.n(h) {
                return r;
                return r;
                self.at(if let Shape::And(..) = sh { "×_reads" } else { "∨_reads" }, &l, &r)
                self.l.rterms.insert(name.into(), t);
                self.seen.insert((a, checked), r);
                tr.l.dec.bare = true;
                tr.l.rec.grown.extend(need);
                tr.l.rec.mks.insert(g, (Arc::new(labels), xs.len() + sig.takes.iter().filter(|&&k| k).count()));
                while let AN::App(f, x) | AN::Named(f, _, _, x) = o.n(h) { xs.push(x); h = f }
                xs.reverse();
                }
                };
            (r, t.l.used.clone())
            // in a statement a few words may stand shut
            // where no form may stand, a shut definition has its line
            _ => return leaf(self, p, boxed),
            _ => Some(p),
            _ => unreachable!(),
            _ => {
            _ => {}
            AN::Ann(_, b) => go(o, b, free && o.is_optional(a), r, seen),
            AN::Ann(t, e) => { let t = self.go(t, false); AN::Ann(t, self.go(e, true)) }
            AN::App(..) | AN::Named(..) | AN::Global(..) => {
            AN::Case(c, s, b) => AN::Case(c, s, self.go(b, true)),
            AN::Case(c, s, o.lams(&vs, x))
            AN::Elim(x, ms, cs) => {
            AN::Global(g, _) => if REFLECT.iter().any(|p| o.text(g).contains(p)) { return true },
            AN::Inst(_, b) => go(o, b, free, r, seen),
            AN::Lam(_, b) | AN::TLam(_, _, b) | AN::Mark(_, b) | AN::Unfold(_, b) => go(o, b, free, r, seen),
            AN::Lam(v, b) => AN::Lam(v, self.go(b, checked)),
            AN::Lam(v, b) | AN::TLam(v, _, b) => { around.push(v); go(o, m, b, around, r, other); around.pop(); }
            AN::Let(_, _, e, b) => { go(o, e, false, r, seen); go(o, b, free, r, seen) }
            AN::Let(_, _, e, b) => { other.push(e); go(o, m, b, around, r, other) }
            AN::Let(v, t, e, b) => { let (t, e) = (self.go(t, false), self.go(e, false)); AN::Let(v, t, e, self.go(b, checked)) }
            AN::Mark(k, b) => AN::Mark(k, self.go(b, checked)),
            AN::Pi(m, v, t, b) => { let t = self.go(t, false); AN::Pi(m, v, t, self.go(b, false)) }
            AN::Proj(x, l) => AN::Proj(self.go(x, false), l),
            AN::Raw(t, _) => { let t = o.text(t)[1..].trim_start(); if !["Id.refl", "∣", "record", "unfold", "keep", "split", "elim", "$,"].iter().any(|p| t.starts_with(p)) && t != "$" && t.get(1..5) != Some("elim") { return true } }
            AN::Raw(t, _) if o.text(t).starts_with("cunfold ") => r[!free as usize].push(o.text(t).split('\u{7}').nth(1).map_or(NONE, |k| k.parse().unwrap())),
            AN::Record(_, xs) => for &x in &o.lists[xs as usize] { go(o, m, x, around, r, other) },
            AN::Record(l, xs) => AN::Record(l, self.list(xs, true)),
            AN::Record(l, xs) => for (&l, &x) in o.lists[l as usize].iter().zip(&o.lists[xs as usize]) { go(o, x, free && o.text(l) != "\u{1}", r, seen) },
            AN::Sigma(v, t, b) => { let t = self.go(t, false); AN::Sigma(v, t, self.go(b, false)) }
            AN::TLam(v, t, b) => { let t = self.go(t, false); AN::TLam(v, t, self.go(b, checked)) }
            AN::Tuple(xs) => AN::Tuple(self.list(xs, true)),
            AN::Tuple(xs) => for &x in &o.lists[xs as usize] { go(o, x, free, r, seen) },
            AN::Unfold(k, _) if k != OPT => r[!free as usize].push(NONE),
            code_names(t, &[code], &mut r, fuel - 1);
            count(why)
            cx.apps(ys[0], &ys[1..])
            guarded(tr, |tr| {
            if !below.labels.is_disjoint(&r.labels) || !below.records.is_disjoint(&r.records) { continue }
            if !i.structure_like() || xs.len() != params + fields { return None }
            if !tr.l.in_proof && i.fields.is_some() { for k in 0..*fields { if let PK::Proof(_) = sig.params[params + k].kind { if decl(*ind).class || *fields > 2 { tr.l.rec.laws.insert(xs[params + k]); } if !tr.l.rec.label.contains_key(&xs[params + k]) { tr.l.rec.label.insert(xs[params + k], crate::names::field(*ind, k)); } } } }
            if !tr.l.rec.mks.contains_key(&g) {
            if !ys[d.params..].iter().all(|&y| { let t = tr.cx.local_type(y); tr.cx.is_prop(t) }) { return None }
            if brief && tr.l.rec.need.is_empty() && r.is_some_and(|r| solves(&tr.l.o, r) || !rests(&tr.l.o, r)) { tr.l.rec.need.push("law".into()) }
            if bs.iter().any(|b| b.name == *n && b.var != v) { continue }
            if g.trim_end_matches('\'').ends_with("coded") && !matches!(g, "Π_coded'" | "Σ_coded'" | "El-coded'" | "Prod-coded" | "U-coded" | "Ω-coded" | "ℕ_coded" | "Bool-coded") && !more.iter().any(|n| n == g) { more.push(g.into()) }
            if idle { o.n(x) } else { AN::App(polish(o, f, seen), x) }
            if let Some(&n) = env().ids.get("h") { tr.cx.binder.insert(r, (n, Bi::Explicit)); }
            if let Some(b) = bs.iter_mut().find(|b| b.var == v) { (b.mode, b.name) = (if code { Mode::Inst } else { p.mode }, n.clone()) }
            if let Some(r) = r {
            if r.is_some() { why = "codes" }
            if recs[f] { vs.push(tr.v(zs[h], false)); h += 1; shape.push_str("rh") } else { shape.push('x') }
            if show(*f).strip_prefix("to") != show(p).rsplit('.').next() || labels_of(p).is_none_or(|l| l.is_empty()) { continue }
            if sig.res != Res::Data && !laws || sig.params.len() != xs.len() { return None }
            if tr.cx.head(end) != motive || !matches!(tr.cx.n(xs[k]), Lam(..)) { continue }
            let ((c, ls), sig) = (t.own(i), t.sig(i));
            let (_, end) = { let t = tr.cx.local_type(ps[k]); tr.cx.open_pis(t, n as u32 + 1, usize::MAX) };
            let (code, mut r) = (t.code(b), vec![]);
            let (f, s, d) = match by_enc { Some(d) => ("encoded", s, ("⦃d", d)), None if boxed < 2 => ("code_of", spelled, ("⦃r", t.reads(spelled, b))), None => return None };
            let (f, xs) = tr.cx.spine(e);
            let (l, p) = (t.form_lev(s, b), t.form_ty(s, b));
            let (l, v) = (format!("{}, {}", t.alev(a), t.form_lev(c, b)), t.v(x, false));
            let (q, i) = (t.l.o.lam(v, q), t.l.o.lam(v, i));
            let (t, mut b) = (tr.cx.const_type(k, ls), tr.cx.const_value(k, ls).unwrap());
            let (ta, q, i) = (t.ty(a), t.form_ty(c, b), t.reads(c, b));
            let (u, sig) = tr.use_sig(c, ls);
            let (xs, _) = t.open_sig(ty, &sig);
            let (ys, _) = tr.cx.open_pis(t, 1, usize::MAX);
            let AN::Global(g, _) = tr.l.o.n(g) else { return None };
            let b = self.cx.inst(b, &[x]);
            let b = t.cx.beta(v, &xs);
            let b = tr.cx.beta(f, &[h]);
            let below = opens(p);
            let brief = tr.l.rec.seen.0 && !tr.l.rec.field && tr.l.rec.need.len() < 6 && r.is_some_and(|r| weight(&tr.l.o, r, 25, &mut Map::default()) < 25 && !names(&tr.l.o, r, REFLECT));
            let by_enc = if boxed > 0 && native { t.enc_inst(s, b) } else { None };
            let c = self.spelled(b, boxed);
            let calm = std::mem::take(&mut tr.l.rec.calm);
            let d = self.cx.is_prop(a).then(|| leaf(self, a, boxed));
            let e = unfold_cases(tr, c, ls, xs, false)?;
            let from = env().binders(decl(k).ty).iter().position(|b| show(b.0) == "t");
            let g = o.text(g);
            let g = tr.global(&u, "main");
            let h = tr.cx.local(top, q, DATA);
            let idle = matches!(o.n(bare(o, f)), AN::Proj(h, _) if matches!(o.n(bare(o, h)), AN::Named(g, ..) if matches!(o.n(g), AN::Global(g, _) if o.text(g) == "↔_refl")));
            let k = t.site(b, "reads")?;
            let Kind::Ind(i) = &decl(*ind).kind else { return None };
            let l = self.cx.above(&[p]);
            let laws = matches!(sig.res, Res::Proof(s) if tr.shape(s) == Shape::Rec) && *fields > 1 && !u.uniform && sig.params.iter().skip(*params).all(|p| matches!(p.kind, PK::Proof(_))) && crate::base::all(*ind).is_empty();
            let lined = shut && r.is_some_and(|r| !may_shut(tr, a, r));
            let ls = tr.own(k).1;
            let mut vs = vec![];
            let mut why = "failed";
            let n = env().binders(decl(k).ty).len();
            let n = if code { &p.code } else { &p.name };
            let r = r.filter(|&r| fits(tr, r));
            let r = r.filter(|_| !lined || !tr.l.rec.seen.0 && !tr.l.rec.seen.1 && !tr.l.rec.need.iter().any(|n| !line.contains(n) && crate::pretty::flex(n)));
            let r = t.at(f, &l, &[("", p), d]);
            let r = tr.cx.bind(Lam, &[h], b);
            let r = tr.with_dec(&name, &line, |t| { let k = t.site(e, "inline")?; let r = t.check(whole, p, s); why = "long"; (weight(&t.l.o, r, MOST[1] + 1, &mut Map::default()) <= MOST[1]).then(|| { why = "line"; t.mark(k, r) }) });
            let shut = shut && !lined;
            let shut = tr.l.rec.here && (!tr.l.rec.seen.0 || brief) && tr.l.rec.need.iter().any(|n| !line.contains(n));
            let Some(&v) = tr.l.vars.get(&(x, code)) else { continue };
            let Some(p) = xs.get(i.params + k).and_then(|&x| cx.head_const(cx.local_type(x))) else { continue };
            let t = tr.cx.const_type(i.ctors[0], tl);
            let t = tr.cx.local_type(ps[k]);
            let t = tr.cx.subst(t, &ps[..k], &xs[..k]);
            let ty = t.cx.const_type(c, ls);
            let v = t.cx.const_value(c, ls).unwrap();
            let x = polish(o, x, seen);
            let x = polish(o, x, seen);
            let x = self.cx.local(l, a, 0);
            let xs: Vec<E> = xs.iter().map(|&x| unfolded(tr, c, x, most, seen)).collect();
            let ys: Vec<E> = xs[n - 1..].iter().map(|&x| uncast(cx, x, seen)).collect();
            Local(..) => used.extend(tr.l.vars.get(&(e, false))),
            match t.shape(s) { Shape::Iff(..) => false, Shape::Pi(d, c) => d.is_none_or(|d| plain(t, d)) && plain(t, c), Shape::And(a, b) | Shape::Or(a, b) => plain(t, a) && plain(t, b), Shape::Not(a) | Shape::Ex(a) => plain(t, a), _ => true }
            match tr.cx.n(f) {
            n => n,
            n => { let mut xs = vec![]; o.parts(n, |x| xs.push(x)); for x in xs { go(o, x, false, r, seen) } }
            n => { n.map(|x, _| { todo.push(x); x }); }
            None
            Ok(t) if !shut && !lacks => if t != exact {
            Pi(a, b) | Lam(a, b) if tr.cx.loose(e) == 0 => { let l = tr.cx.above(&[e]); let x = tr.cx.local(l, a, 0); todo.push(a); todo.push(tr.cx.inst(b, &[x])) }
            r
            r.at[k] = true;
            r.labels.extend(below.labels.iter().cloned());
            r.records.extend(&below.records);
            return self.sh(Shape::Pi(d, c));
            return some && sparse(k) && xs.len() >= n && from.is_some_and(|f| xs[f + 1..n].iter().all(|&x| go(cx, x, some)));
            sh @ (Shape::And(a, b) | Shape::Or(a, b)) => {
            Shape::And(..) => Shape::And(self.spelled(xs[0], boxed), self.spelled(xs[1], boxed)),
            Shape::Ex(_) if matches!(self.cx.n(xs[1]), Lam(..)) => { let q = self.ex_body(&xs).1; Shape::Ex(self.spelled(q, boxed)) }
            Shape::Ex(b) => { let (x, q) = self.ex_body(&xs); family(self, "∃_reads", xs[0], x, b, q) }
            Shape::False => self.at("⊥_reads", "", &[]),
            Shape::Not(_) => Shape::Not(leaf(self, xs[0], boxed)),
            Shape::Or(..) => Shape::Or(self.spelled(xs[0], boxed), self.spelled(xs[1], boxed)),
            Shape::Path => { let (l, a, x, y) = self.ends(&xs); self.at("≡_reads", &l, &[("{A", a), ("{a", x), ("{b", y)]) }
            Shape::Pi(d, c) => {
            Shape::True => self.at("Unit-reads", "", &[]),
            Some((m, n)) if *m != Mode::Explicit => (p != "_").then(|| { let (l, r) = if *m == Mode::Inst { ("⦃", "⦄") } else { ("{", "}") }; if p == *n { format!("{l}{n}{r}") } else { format!("{l}{n} = {p}{r}") } }),
            Some(t.mark(k, r))
            t => { if logs("fold") { eprintln!("  again {name}: shut {shut}, {:?}", t.err().map(|f| f.msg)) } self.l.give_up(aux); self.l.sig_extra.truncate(extra); self.l.forget_proofs() }
            t.at(name, &l, &[("{α", ta), ("{P", q), ("⦃a", i)])
            tr.is_class(t) && match tr.cx.n(tr.cx.head(b)) { Const(c, _) => crate::inst::instance(c) || is_aux_proof(c) || show(c).starts_with("inferInstance"), Var(_) | Proj(..) => true, _ => false }
            tr.l.rec.calm = calm && !shut;
            tr.l.rec.calm = calm;
            vs.push(tr.v(zs[f], false));
            while let (AN::Lam(v, b), true) = (o.n(x), vs.len() < o.text(s).len()) { vs.push(v); x = b }
            while let Lam(_, r) = tr.cx.n(b) { b = r }
            x @ (Shape::Ex(_) | Shape::Path | Shape::True | Shape::False) => x,
            ys[k] = tr.cx.let_local(top, t, xs[k], ALT);
            }
            }
            }
            }
            }
            }
            }
            }
            })
            },
        "Int.ofNat" => "Int-of_nat".into(), "Int.negSucc" => "Int-neg_succ".into(),
        "Int.ofNat" | "Int.negSucc" if env().shut_rec.is_some() => return None,
        "Nat.zero" => "zero".into(), "Nat.succ" => "suc".into(), "Bool.false" => "false".into(), "Bool.true" => "true".into(),
        (self.l.rec.on, self.cx.k.steps) = (true, 0);
        (self.l.rec.on, self.cx.k.steps) = (true, 0);
        (self.l.rec.on, self.l.in_proof, self.cx.k.mode) = (false, false, 0);
        (self.l.rec.on, self.l.in_proof, self.cx.k.mode) = (false, false, 0);
        (self.l.rec.on, self.l.in_proof, self.cx.k.mode) = (false, false, 0);
        (some || i.indices == 0) && xs.len() >= n && xs[n - i.ctors.len()..n].iter().all(|&x| go(cx, x, some))
        // a structure of proofs at the head is a literal
        // data that come out of a proof have no casts, so a statement over them may need what is sealed
        // the alternatives are the last written parameters whose types end in the motive
        // the hypotheses come behind the fields; a field is recursive if its type ends in the type
        [o.lam(h, out), o.lam(h, r)]
        _ => false,
        _ => None,
        _ => true,
        _ => { if crate::base::is_base(item) { return None } let n = tr.name(item, "con"); if tr.l.rec.on { crate::note::pattern(tr, &n).map_or(n, String::from) } else { n } }
        _ => { let m = cx.n(e).map(|x, _| uncast(cx, x, seen)); cx.remk(e, m) }
        AN::Ann(t, e) => AN::Ann(t, polish(o, e, seen)),
        AN::App(f, x) => weight(o, f, cap, seen) + weight(o, x, cap, seen),
        AN::App(f, x) => {
        AN::App(f, x) | AN::Named(f, _, _, x) => call && slight(o, f, true) && slight(o, x, false),
        AN::Case(c, s, mut x) => {
        AN::Elim(..) | AN::Coe(..) => false,
        AN::Elim(x, ms, cs) => AN::Elim(x, ms, list(o, cs)),
        AN::Global(..) => call,
        AN::Global(g, _) if matches!(o.text(g), "enc" | "dec") => 4,
        AN::Global(g, _) if o.text(g) == "recode" => 2,
        AN::Global(g, _) if o.text(g).starts_with("Omega-") => 30,
        AN::Lam(_, b) | AN::TLam(_, _, b) | AN::Mark(_, b) | AN::Ann(_, b) | AN::Let(_, _, _, b) | AN::App(b, _) | AN::Named(b, ..) | AN::Proj(b, _) => rests(o, b),
        AN::Lam(v, b) => { let b = polish(o, b, seen); match o.n(b) { AN::Mark(k, c) if matches!(o.n(c), AN::Lam(..)) => AN::Mark(k, o.lam(v, c)), _ => AN::Lam(v, b) } }
        AN::Let(v, t, e, b) => { let e = polish(o, e, seen); AN::Let(v, t, e, polish(o, b, seen)) }
        AN::Mark(_, x) => weight(o, x, cap, seen),
        AN::Mark(_, x) | AN::Site(_, x) => slight(o, x, call),
        AN::Mark(k, x) => AN::Mark(k, polish(o, x, seen)),
        AN::Named(f, m, _, x) => weight(o, f, cap, seen) + if matches!(o.n(x), AN::Lam(..) | AN::TLam(..)) && m == Mode::Implicit { weight(o, x, cap, seen) } else { mass(o, x, 40 * cap) / 40 },
        AN::Named(f, m, l, x) => AN::Named(polish(o, f, seen), m, l, x),
        AN::Named(f, Mode::Inst, _, x) if names(o, x, &["Π_proof_encodes"]) => weight(o, f, cap, seen) + 15,
        AN::Proj(x, _) => slight(o, x, call),
        AN::Proj(x, l) => AN::Proj(polish(o, x, seen), l),
        AN::Raw(t, _) => o.text(t)[1..].starts_with("unfold"),
        AN::Raw(t, xs) => !o.text(t).contains("elim") && !o.text(t).contains("split") && o.lists[xs as usize].iter().all(|&x| rests(o, x)),
        AN::Raw(t, xs) if o.text(t).starts_with("cunfold ") => AN::Raw(t, list(o, xs)),
        AN::Record(_, xs) | AN::Tuple(xs) => o.lists[xs as usize].iter().all(|&x| rests(o, x)),
        AN::Record(l, xs) => AN::Record(l, list(o, xs)),
        AN::TLam(v, t, b) => AN::TLam(v, t, polish(o, b, seen)),
        AN::Tuple(xs) => AN::Tuple(list(o, xs)),
        AN::Unfold(k, _) => k != OPT,
        AN::Var(_) => true,
        App(..) | Const(..) => {
        b = r;
        cases = cases.iter().zip(&bodies).filter(|x| *x.1 != Some(b)).map(|x| *x.0).collect();
        cases.push(tr.l.o.case(any, "", &[], b));
        cases.push(tr.l.o.case(f, &shape, &vs, body));
        Const(k, _) if env().casts.contains(&k) && xs.len() >= env().binders(decl(k).ty).len() => {
        deep();
        Err(_) => { (tr.l.in_proof, tr.cx.k.mode) = (false, mode); None }
        Err(x) if matches!(x.kind, "deep" | "steps" | "too-large") => std::panic::resume_unwind(Box::new(x)),
        false
        fn plain(t: &mut Tr, s: Sh) -> bool {
        for &z in &zs { let Lam(_, r) = tr.cx.n(b) else { break }; if let (Some(&(h, _)), false) = (tr.cx.binder.get(&b), tr.l.vars.contains_key(&(z, false))) { if !show(h).contains("._@.") { tr.l.hints.insert(z, h); } } b = r }
        for (i, c) in inner.char_indices() { match c { '(' | '{' => depth += 1, ')' | '}' => depth -= 1, '\u{2}' if depth == 0 => { parts.push(&inner[from..i]); from = i + 1 } _ => {} } }
        for (k, f) in i.fields.as_ref().unwrap().iter().enumerate() {
        for c in crate::items::all_constants() { if let Some(ls) = attempt(|| labels_of(c)).ok().flatten() { let o = opens(c); for (l, &b) in ls.into_iter().zip(&o.at) { *m.entry(l).or_insert(true) &= b } } }
        for code in [false, true] {
        for f in 0..n {
        for k in 0..ps.len() {
        for k in 1..4 { t = tr.cx.open_pis(t, 1000 * k, usize::MAX).1; if tr.cx.head_const(t) == Some(ind) { return true } t = tr.cx.quiet(|cx| cx.whnf(t)) }
        for k in ks { if is_aux_proof(k) || show(k).contains("definition._proof_") { if !seen.insert(k) { r.insert(k); } else if part_of(k, c) { todo.push(k) } } }
        if !cased(v) && !lets { return }
        if !matches!(self.cx.n(t), Sort(_)) { return }
        if !matches!(self.shape(s), Shape::Pi(..) | Shape::Ex(_) | Shape::And(..) | Shape::Or(..) | Shape::Not(_)) { return }
        if !may_shut(tr, a, r) { return if tr.cx.head_const(tr.l.rec.proofs[&a].0).is_some_and(is_aux_proof) { a } else { r } }
        if !structural && crate::clauses::off(level::item_mask(self.l.item).0) { return }
        if a == NONE { return a }
        if a == NONE || !seen.insert((a, free)) { return }
        if a == NONE || !seen.insert(a) { continue }
        if a == NONE || !seen.insert(a) { continue }
        if a == NONE || !seen.insert(a) { continue }
        if a == NONE || !seen.insert(a) { continue }
        if crate::base::made(d.ind).is_some() && !crate::base::view(d.ind) { return None }
        if cx.is_zero(l) { return None }
        if cx.loose(e) <= k { continue }
        if cx.n(e) == Var(k) { n += 1; if n > 1 { return true } continue }
        if env().casts.contains(&k) { return xs.last().is_some_and(|&x| go(cx, x, some)) }
        if i.structure_like() || hidden && i.all.len() > 1 { return None }
        if let (Local(..), Some(&(n, _)), false) = (tr.cx.n(x), tr.cx.binder.get(&b), tr.l.vars.contains_key(&(x, false))) { if !show(n).starts_with('_') && !show(n).contains("._@.") { tr.l.hints.insert(x, n); } }
        if let AN::Global(g, _) = o.n(a) {
        if let Pi(a, b) = self.cx.n(p) {
        if let Some(&r) = self.seen.get(&(a, checked)) { return r }
        if let Some(e) = attempt(|| crate::fold::along(self, own, b, r)).inspect_err(|f| if logs("fold") { eprintln!("  along {name}: {} {}", f.kind, f.msg) }).ok().flatten() { count("along"); self.again(name, e, r, res, exact, sig, xs); if self.l.rterms.contains_key(name) { return } }
        if let Some(e) = attempt(|| crate::fold::defaults(self, own, b)).ok().flatten() { count("defaults"); self.again(name, e, r, res, exact, sig, xs); if self.l.rterms.contains_key(name) { return } }
        if let Some(e) = attempt(|| if open && crate::fold::shares(self, b) { None } else { crate::fold::instance(self, own, xs, b, r) }).ok().flatten() { count("folded"); return self.again(name, e, r, res, exact, sig, xs) }
        if let Some(e) = met { count("met"); let e = attempt(|| crate::fold::defaults(self, own, e)).ok().flatten().unwrap_or(e); self.again(name, e, r, res, exact, sig, xs); if self.l.rterms.contains_key(name) { return } }
        if let Some(r) = r { self.l.rterms.insert(name.into(), r); }
        if lets { self.l.rec.lets = true; self.again(name, b, r, res, exact, sig, xs); self.l.rec.lets = false; if self.l.rterms.contains_key(name) || !cased(v) { return } }
        if m.0 != Mode::Explicit { o.vars[v as usize].hint = o.sym(&m.1) }
        if m.proofs.contains_key(&a) { r.insert(a, around.clone()); return }
        if matches!(o.n(a), AN::Global(g, _) if words.iter().any(|p| o.text(g).contains(p))) { return true }
        if matches!(show(k), "False.elim" | "absurd" | "Empty.elim" | "PEmpty.elim" | "False.casesOn" | "Empty.casesOn" | "PEmpty.casesOn") { return true }
        if matches!(t.o.n(h), AN::Global(g, _) if t.m.mks.contains_key(&g)) { t.update = false; if let Ok(t) = attempt(|| t.go(a, true)) { s.body = Body::Term(t) } }
        if prop {
        if s == EL { let c = self.val(p); return self.at("El-reads", "", &[("{p", c)]) }
        if seen.insert((e, k)) { cx.n(e).map(|x, d| { todo.push((x, k + d)); x }); }
        if self.open.is_none() || d.matcher || d.aux_rec || !cased(d.ty) { return }
        if self.open.is_none() || self.l.rterms.contains_key(name) { return }
        if self.open.is_none() || self.l.rterms.contains_key(name) { return }
        if tr.cx.level(e) == 0 || !seen.insert(e) || seen.len() > 3000 { continue }
        if whole != e || hoisted {
        if zs.len() != all || matches!(tr.cx.n(end), Pi(..)) && tr.cx.head(end) == end && false { return None }
        Kind::Ctor { ind, params, fields, .. } => {
        Kind::Def(..) if second => {
        Kind::Rec(r) if second => guarded(tr, |tr| recursor(tr, c, r, ls, xs, want)),
        KNOWN.write().unwrap().insert(k, r);
        ks.sort(); ks.dedup();
        let (e, f) = (tr.cx.beta(minors[0], &[&fs[..], rest].concat()), tr.cx.mk(Const(c, ls)));
        let (g, head) = (t.o.global(crate::clauses::CLAUSES, ""), t.o.global(&(0..n).fold("\u{1}".to_string(), |s, k| format!("{s} @{k}")), ""));
        let (h, xs) = cx.spine(e);
        let (h, ys) = tr.cx.spine(xs[params + k]);
        let (Kind::Def(v, _) | Kind::Opaque(v)) = decl(level::item_mask(self.l.item).0).kind else { return };
        let (m, aux) = (self.cx.mark(), self.l.aux.len());
        let (m, aux, extra) = (self.cx.mark(), self.l.aux.len(), self.l.sig_extra.len());
        let (m, aux, extra) = (self.cx.mark(), self.l.aux.len(), self.l.sig_extra.len());
        let (motive, top) = (tr.cx.head(r), tr.cx.above(xs));
        let (mut boxed, native) = (0, plain(self, s));
        let (mut parts, mut depth, mut from) = (vec![], 0, 0);
        let (mut vs, mut shape, mut h) = (vec![], String::new(), n);
        let (out, l, x) = (o.proj(hx, "out"), o.sym("out"), o.list(&[hx]));
        let (p, end) = p.strip_suffix(',').map_or((*p, ""), |p| (p, ","));
        let (ps, r) = tr.cx.open_pis(t, 1, n);
        let (r, x) = (by(tr, b, want), tr.v(x, false));
        let (s, p) = self.not_as_pi(s, p);
        let (s, xs) = (self.shape_of(p, Style::Native, false), self.cx.spine(p).1);
        let (Some(m), AN::Pi(_, v, a, b)) = (ms.first(), o.n(t)) else { return t };
        let (ta, tv) = (tr.form_ty(s, t), tr.proof_arg(v, t, s));
        let (u, s) = tr.use_sig(k, tl);
        let (x, blank) = (o.new_var("x", 0), o.blank());
        let (xs, _) = cx.open_pis(t, 1, usize::MAX);
        let (zs, _) = crate::ind::open_tagged(tr, ty, n, top, &mut |_, f, _| if let PK::Proof(h) = s.params[d.params + f].kind { proof_tag(h) } else { DATA });
        let (zs, end) = crate::ind::open_tagged(tr, ty, all, top, &mut |_, f, _| tags.get(f).copied().unwrap_or(DATA));
        let [a, b] = [(minors[1], p), (minors[0], no)].map(|(f, q)| {
        let [a, b] = [minors[1], minors[0]].map(|f| { let Lam(_, b) = tr.cx.n(f) else { unreachable!() }; b });
        let [f, g] = ["prf", "Prf-out"].map(|f| { let f = o.global(f, lev); o.named(f, Mode::Implicit, "P", form) });
        let all = n + recs.iter().filter(|&&r| r).count();
        let any = tr.l.o.global("_", "");
        let b = go(o, b, &ms[1..]);
        let b = tr.cx.inst(b, &[x]);
        let below = open.and_then(|i| tr.apart(|t| {
        let body = tr.data_arg(e, end);
        let Body::Term(a) = s.body else { return };
        let case = t.o.case(head, "", &[], h);
        let Const(k, _) = cx.n(h) else { return matches!(cx.n(h), Var(_)) };
        let d = decl(level::item_mask(self.l.item).0);
        let e = if tr.cx.loose(e) == 0 { tr.open_whnf(e) } else { e };
        let e = tr.cx.beta(minors[j], &zs);
        let f = tr.l.o.global(&name, "");
        let family = |t: &mut Tr, name: &str, a, x, c, b| {
        let fs: Vec<E> = (0..fields).map(|k| tr.cx.mk(Proj(d.ind, k as u32, major))).collect();
        let g = o.app(g, same);
        let h = o.new_var("h", 0);
        let hidden = env().binders(decl(c).ty)[params..].iter().any(|b| b.1 != Bi::Explicit);
        let hx = o.var(h);
        let item = tr.l.used.iter().find(|u| u.1 == "coded" && crate::base::item_name(u.0, "coded") == g).map(|u| u.0);
        let Kind::Ctor { fields, .. } = decl(i.ctors[0]).kind else { return None };
        let Kind::Ctor { fields: n, .. } = decl(k).kind else { return None };
        let Kind::Ind(i) = &decl(ind).kind else { return None };
        let l = o.list(&[l]);
        let lacks = t.as_ref().is_ok_and(|&t| self.codes_in(xs, &[t]).iter().zip(&sig.takes).any(|(&a, &b)| a && !b));
        let Lam(_, r) = tr.cx.n(b) else { break };
        let law = tr.l.o.global("law", "");
        let leaf = |t: &mut Tr, p: E, boxed: &mut u32| { let s = t.shape_of(p, Style::Native, false); if !matches!(t.shape(s), Shape::El | Shape::Path) { *boxed += 1 } EL };
        let lets = env().has_let(v) || structural;
        let ls = cx.levels(&ls);
        let ls = level::own_levels(&mut cx, item);
        let ls: Vec<L> = decl(s).levels.iter().map(|&u| cx.lmk(LN::Param(u))).collect();
        let met = if open { attempt(|| crate::fold::meet(self, own, xs, b, r)).inspect_err(|f| if logs("fold") { eprintln!("  meet {name}: {} {}", f.kind, f.msg) }).ok().flatten() } else { None };
        let mut b = minors[j];
        let mut cx = Cx::default();
        let mut cx = Cx::default();
        let mut h = a;
        let mut ks = [value(p), env().constants(decl(p).ty)].concat();
        let mut m: Map<String, bool> = Map::default();
        let mut t = cx.const_type(ind, ls);
        let mut t = tr.cx.local_type(x);
        let n = env().binders(decl(k).ty).len();
        let n = match self.o.n(a) {
        let name = con_name(tr, k, u.item)?;
        let needs = self.cx.take(m);
        let o = &mut tr.l.o;
        let open = crate::inst::instance(own) && !sealed(own) && res == Res::Data;
        let open = item.filter(|&i| fuel > 0 && !crate::base::is_base(i) && matches!(decl(level::item_mask(i).0).kind, Kind::Def(..)) && tr.open.is_some_and(|o| o.contains(&i)));
        let own = level::item_mask(self.l.item).0;
        let p = braces(p) + end;
        let p = self.view(p);
        let p = self.view(p);
        let r = match self.shape(s) {
        let r = o.mk(AN::Record(l, x));
        let r = self.o.mk(n);
        let r = self.with_dec(name, line, |t| {
        let r = tr.aside(|tr| {
        let recs = recursive(tr, k, tl);
        let s = self.shape_of(b, Style::Native, false);
        let s = tr.stored_shape(t, None, true);
        let same = o.lams(&[x, blank, blank], xv);
        let shut = self.l.sig_extra[extra..].iter().any(|&t| self.cx.shut_names(t).iter().any(|&c| sealed(c)));
        let Some(i) = show(k).strip_suffix(".casesOn").and_then(find).and_then(|t| if let Kind::Ind(i) = &decl(t).kind { Some(i) } else { None }) else {
        let Some(p) = tr.l.rec.xs.iter().position(|&y| y == x).map(|k| &sig.params[k]) else { continue };
        let Sort(l) = cx.n(t) else { return None };
        let spelled = self.spelled(b, &mut boxed);
        let structural = decl(level::item_mask(self.l.item).0).structural.is_some();
        let t = attempt(|| again(self));
        let t = attempt(|| if res == Res::Former { self.ty(b) } else { crate::clauses::body(self, self.l.item, sig, xs, false).unwrap_or_else(|| self.data_arg(b, r)) });
        let t = attempt(|| self.code(b));
        let t = cx.import(decl(i.ctors[0]).ty, &decl(s).levels, &ls);
        let t = self.cx.infer(b);
        let t = tr.cx.const_type(c, ls);
        let tags: Vec<u32> = zs.iter().map(|&z| tr.cx.tag(z)).collect();
        let top = tr.cx.above(&[minors[0], minors[1], p]);
        let ty = doms[d.params + 1 + j];
        let whole = tr.cx.apps(f, xs);
        let whole = unfolded(tr, own, e, MOST[0] as usize, &mut Map::default());
        let x = tr.fresh(e, t, proof_tag(s), &[e]);
        let xs = self.cx.spine(p).1;
        let xv = o.var(x);
        m
        match below { Some((r, used)) => { for n in r { if !named.contains(&n) { named.push(n) } } tr.l.used.extend(used.into_iter().filter(|u| u.1 == "coded")) } None => if !named.contains(&g) { named.push(g) } }
        match ms.as_ref().filter(|_| i > 0).and_then(|m| m.get(i - 1)) {
        match o.n(a) {
        match o.n(a) {
        match o.n(a) {
        match self.shape(s) {
        match t {
        match t { Ok((bs, r)) => { self.l.rec.sigs.insert(name.into(), (bs.iter().map(|b| b.ty).collect(), r)); } Err(_) => self.l.give_up(aux) }
        match t { Ok(t) if t != exact && self.l.aux.len() == aux => { self.l.rterms.entry(name.into()).or_insert(t); } _ => { self.l.give_up(aux); self.l.sig_extra.truncate(extra) } }
        match tr.cx.n(e) {
        match tr.cx.n(h) { Proj(s, j, x) if s == ind && j as usize == k && ys.is_empty() => Some(x), Const(p, _) if decl(p).proj.is_some_and(|p| p.ctor == c && p.index == k && ys.len() == p.params + 1) => ys.last().copied(), _ => None }
        match tr.l.o.n(a) { AN::Var(v) => { used.insert(v); } AN::Named(f, Mode::Implicit, ..) => todo.push(f), AN::Ann(_, e) => todo.push(e), n => { tr.l.o.parts(n, |x| todo.push(x)); } }
        n => n,
        n => { let m = n.map(|x, _| unfolded(tr, c, x, most, seen)); tr.cx.remk(e, m) }
        n => { let mut xs = vec![]; o.parts(n, |x| xs.push(x)); xs.into_iter().fold(1, |w, x| if w > cap { w } else { w + weight(o, x, cap, seen) }) }
        o.mk(AN::Pi(m.0, v, a, b))
        o.parts(o.n(a), |x| todo.push(x));
        o.parts(o.n(a), |x| todo.push(x));
        o.parts(o.n(a), |x| todo.push(x));
        Ok(r) => r,
        parts.push(&inner[from..]);
        r
        r
        result, body: Body::Term(body), abbrev, instance: p != "coded", unfolding: vec![], mutual: 0 }).collect()
        return format!("{{{}}}", parts.iter().map(|p| p.strip_suffix(';').map_or_else(|| braces(p), |p| braces(p) + ";")).collect::<Vec<_>>().join(" "));
        return shut_form(tr, a, &[law], r);
        return Some(in_place(tr, e, whole, want));
        return Some(tr.l.o.mk(AN::Let(x, ta, tv, r)));
        return;
        self.again(name, b, r, res, exact, sig, xs)
        self.cx.drop_to(m);
        self.cx.drop_to(m);
        self.l.forget_data();
        self.l.forget_data();
        self.l.forget_data();
        self.l.forget_data();
        self.l.forget_data();
        self.l.rec.on = true;
        self.seen.insert((a, checked), r);
        self.sh(r)
        Some(hidden || params > 0 || !level::level_params(item).is_empty())
        t.o.elim(g, &[], &[case])
        tr.cx.call("dite", &[l], &[t, p, x, a, b])
        tr.cx.call("ite", &[l], &[t, p, x, a, b])
        tr.l.rterms.insert(name("dec"), g);
        tr.l.rterms.insert(name("enc"), f);
        while let AN::Lam(_, f) | AN::TLam(_, _, f) | AN::Mark(_, f) | AN::Let(_, _, _, f) | AN::App(f, _) | AN::Named(f, ..) = t.o.n(h) { h = f }
        while let Lam(_, b) = cx.n(e) { e = b }
        while let Pi(_, b) = cx.n(t) { t = b }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        } else if tr.cx.head_const(e).is_some_and(is_aux_proof) { count(if part_of(tr.cx.head_const(e).unwrap(), own) { "large" } else { "of another" }) }
        }).ok());
        }).unwrap_or(false);
        });
        });
        };
        };
        };
        };
    (!tr.l.aux.iter().any(|x| x.name == name)).then_some(name)
    (plain_con(item).is_some() && s.params[params..].iter().any(|p| p.mode != Mode::Explicit)).then(|| Arc::new(s.params[params..].iter().map(|p| (p.mode, p.name.clone())).collect()))
    // A law of an open record is shut, since rw and simp walk all that the record unfolds to.
    // a match on a sealed type: under the line of a shut definition it needs no casts
    // f x y = (elim … ) y is f x = elim …
    // no look-up finds the way across a premise that is named
    // the value after decast.rs has taken its casts out
    // what antt fills into the body would name a form of the signature
    // what others compare holds no solver's work
    // what the first translation left sealed stays so
    // With its type at hand it can be bound where it stands twice.
    /// A proof that stands in data: what it was made of
    /// A signature with its matchers as elim
    /// A structure's constructor: the labels, and how many arguments a whole use has.
    /// A value of a structure that takes two fields or more from another: which, and from what
    /// It has a line, which takes in what the second translation unfolds
    /// Lean's lets stay
    /// Proofs whose forms the readable text puts where antt refuses them; NONE for one that is not of proof_at
    /// The body of a predicate as a plain statement, whose code a look-up finds.
    /// The code of the type b, as the type reads.
    /// The field that a proof fills
    /// The line of a shut definition may take in what its proofs need: what the last one needs, and all so far
    /// The locals of the item's telescope
    /// The motives that an elim can go without
    /// The part that is being made readable is a statement, an open body, or a body that can be opened; the laws that its literals hold
    /// The shape that Base.Reads takes; boxed counts the parts that keep an El around a compound code or a record's.
    /// The signature once more.
    /// The slot declares a type.
    /// The slot of the path to Lean's value, and the call outside it and in it
    /// The slot that is being made readable, its unfolding line, and whether such proofs are decompiled
    /// The value b of the definition 'name', once more. exact: its first translation.
    /// What a proof needs is unfolded where it stands
    /// What the body unfolds
    args.reverse();
    around.iter().all(|v| used.contains(v))
    const MOST: [u32; 2] = [1500, 70];
    cx.begin(10_000_000);
    deep();
    false
    false
    false
    false
    fields: (Map<A, Vec<V>>, Vec<(V, A)>),
    fn again(&mut self, name: &str, b: E, r: E, res: Res, exact: A, sig: &Sig, xs: &[E]) {
    fn go(&mut self, a: A, checked: bool) -> A {
    fn go(cx: &Cx, mut e: E, some: bool) -> bool {
    fn go(o: &mut Out, t: A, ms: &[(Mode, String)]) -> A {
    fn go(o: &Out, a: A, free: bool, r: &mut [Vec<A>; 2], seen: &mut Set<(A, bool)>) {
    fn go(o: &Out, m: &Memo, a: A, around: &mut Vec<V>, r: &mut Map<A, Vec<V>>, other: &mut Vec<A>) {
    fn list(&mut self, l: List, checked: bool) -> List { let xs: Vec<A> = self.o.lists[l as usize].clone().into_iter().map(|x| self.go(x, checked)).collect(); self.o.list(&xs) }
    fn reads(&mut self, s: Sh, p: E) -> A {
    fn spelled(&mut self, p: E, boxed: &mut u32) -> Sh {
    for &(v, t) in tr.l.rec.fields.1.iter().rev() { if used.contains(&v) { used.extend(tr.l.o.variables(&[t])) } }
    for &x in xs {
    for &x in xs {
    for (b, &t) in s.binders.iter_mut().zip(ts) { b.ty = t }
    for (i, c) in inner.char_indices() { match c { '(' | '{' => depth += 1, ')' | '}' => depth -= 1, '\u{2}' if depth == 0 => { parts.push(&inner[from..i]); from = i + 1 } _ => {} } }
    for (j, &k) in i.ctors.iter().enumerate() {
    for (p, &k) in sig.params.iter().zip(&sig.takes) { names.push((p.mode, p.name.clone())); if k { names.push((Mode::Inst, p.code.clone())) } }
    for g in more {
    for k in 0..=d.major() { let Pi(a, b) = tr.cx.n(t) else { return None }; doms.push(tr.cx.inst(a, &xs[..k])); t = b }
    for k in 0..n { match cx.n(b) { App(f, x) if cx.n(x) == Var(k) => b = f, _ => return e } }
    g.0.insert(main, con);
    g.1.insert(con.clone());
    go(&mut tr.l.o, t, &ms)
    go(&tr.l.o, &tr.l.rec, body, &mut s.binders.iter().map(|b| b.var).collect(), &mut r, &mut other);
    go(o, body, true, &mut r, &mut Set::default());
    if !(cases || d.matcher && simple(c, some) || whole.is_some()) || !crate::base::all(c).is_empty() { return None }
    if !cases {
    if !i.structure_like() || i.fields.is_none() || crate::base::made(s).is_some() { return None }
    if !is_aux_proof(k) { return None }
    if !label.contains("to_") { return false }
    if !matches!(part, "main" | "con") { return part }
    if !one {
    if !tr.has_shape(s, p) { return a }
    if !tr.l.o.inferable(x) || matches!(tr.l.o.n(x), AN::Global(g, _) if crate::names::is_ctor(tr.l.o.text(g))) { let u = tr.ty(doms[d.major()]); x = tr.l.o.mk(AN::Ann(u, x)) }
    if !tr.l.rec.grown.is_empty() && tr.l.rec.slot.0 == s.name { s.unfolding.extend(tr.l.rec.grown.iter().cloned()); s.unfolding.sort(); s.unfolding.dedup() }
    if !tr.l.rec.lets || tr.l.in_proof || !matches!(tr.cx.n(v), App(..) | Lam(..) | Let(..) | Proj(..)) || tr.family(t).is_some() || tr.cx.is_prop(t) || tr.is_class(t) || matches!(tr.cx.n(b), Var(0)) || tr.cx.loose(b) == 0 { return None }
    if !tr.l.rec.seen.0 && tr.l.rec.seen.1 && !tr.l.rec.busy.contains(&a) && tr.l.rec.proofs.get(&a).is_some_and(|x| tr.l.rec.laws.contains(&x.0)) && !slight(&tr.l.o, r, true) && !copied(&tr.l.o, r) {
    if !tr.l.rec.seen.2 { return true }
    if !tr.l.rec.slot.2 || tr.l.rec.busy.contains(&a) { return a }
    if !yes { return None }
    if a == NONE { return 0 }
    if a == NONE { return a }
    if constant { let AN::Lam(v, _) = tr.l.o.n(m) else { unreachable!() }; tr.l.rec.plain.insert(v); }
    if crate::base::is_base(s) { let r = crate::base::row(s, "fields")?; return (crate::base::row(s, "main")?.open == "data").then(|| r.antt.split(',').map(String::from).collect()) }
    if cx.loose(b) == 0 { b } else { e }
    if env().size(v) > 600 { return None }
    if hoisted { return a }
    if i.structure_like() {
    if let (Kind::Ind(i), false) = (&decl(s).kind, crate::base::is_base(s) || own.is_empty()) {
    if let Body::Term(a) = s.body { if let Ok(b) = attempt(|| polish(&mut tr.l.o, a, &mut Map::default())) { s.body = Body::Term(b) } }
    if let Kind::Def(raw, _) = d.kind { if !cases && env().constants(raw).iter().any(|k| env().casts.contains(k)) { if !tr.l.rec.shut || !tr.l.rec.on { return None } v = uncast(&mut tr.cx, v, &mut Map::default()) } }
    if let Ok(t) = attempt(|| t.go(a, true)) { s.body = Body::Term(t) }
    if let Some(&(n, _)) = tr.cx.binder.get(&e) { tr.l.hints.entry(x).or_insert(n); }
    if let Some(&r) = KNOWN.read().unwrap().get(&(c, some)) { return r }
    if let Some(&r) = KNOWN.read().unwrap().get(&item) { return r }
    if let Some(&r) = seen.get(&a) { return r }
    if let Some(&r) = seen.get(&e) { return r }
    if let Some(&r) = seen.get(&e) { return r }
    if let Some(&w) = seen.get(&a) { return w }
    if let Some((n, a, b)) = tr.l.rec.both.clone() { tr.l.rec.me = if n == s.name { b } else { a }; tr.l.forget_data() }
    if let Some(b) = bodies.iter().flatten().copied().max_by_key(|b| bodies.iter().filter(|x| **x == Some(*b)).count()).filter(|b| bodies.iter().filter(|x| **x == Some(*b)).count() > 1 && cases.len() > 2) {
    if let Some(e) = conditional(tr, d, motive, minors, major, rest) { return Some(by(tr, e, want)) }
    if let Some(inner) = t.strip_prefix('{').and_then(|t| t.strip_suffix('}')) {
    if let Some(ms) = hidden(item, s) { MODES.write().unwrap().insert(con.clone(), ms); }
    if let Some(n) = { let mut b = motive; for _ in 1..ys.len() { if let Lam(_, r) = tr.cx.n(b) { b = r } } tr.cx.binder.get(&b).copied() } { if matches!(tr.cx.n(motive), Lam(..)) { tr.l.hints.insert(*ys.last().unwrap(), n.0); } }
    if let Some(r) = first.filter(|&r| !names(&tr.l.o, r, &["Π_proof_encodes"])) { return r }
    if let Some(r) = KNOWN.read().unwrap().get(&s) { return r.clone() }
    if main == con { return true }
    if matches!(decl(own).kind, Kind::Thm(_)) { a } else { unfolded(tr, own, a, most, &mut Map::default()) }
    if matches!(s.kind, "thm" | "aux") {
    if n == 0 || !cx.head_const(b).is_some_and(is_aux_proof) { return e }
    if names.len() != args.len() { return None }
    if out.len() == 1 && ms.is_some() { out[0].clone() } else { format!("({})", out.join(" ")) }
    if plain_con(item).is_none() { return false }
    if plain_con(item).is_none() { return t }
    if prop || i.nested > 0 || i.all.len() > 1 { return None }
    if r == a || tr.l.o.inferable(r) || weight(&tr.l.o, r, 12, &mut Map::default()) < 12 { return r }
    if r.is_none() { tr.cx.drop_to(m) }
    if s.kind != "def" { return }
    if s.name != crate::base::item_name(c, "main") || !opens(c).at.get(i).is_some_and(|&b| b) { return false }
    if same { let v = tr.val(x); tr.l.rec.updates.push((r, Arc::new(from.iter().map(|y| *y == Some(x)).collect()), v)) }
    if show(d.ind) != "Bool" || matches!(show(level::item_mask(tr.l.item).0), "dite" | "ite") { return None }
    if show(s) != "Decidable" || x != y || tr.cx.loose(t) > 0 || decl(named("dite")).module > decl(level::item_mask(tr.l.item).0).module { return None }
    if tr.l.in_proof || fields < 3 || xs.len() != params + fields { return }
    if tr.l.rec.lets && !tr.l.in_proof && !matches!(tr.cx.n(v), Local(..)) && tr.cx.is_prop(t) && !tr.is_class(t) && twice(&tr.cx, b) {
    if tr.l.rec.line.0 == s.name { s.unfolding.extend(tr.l.rec.line.1.iter().cloned()); s.unfolding.sort(); s.unfolding.dedup() }
    if tr.l.rec.seen.0 { return false }
    if tr.l.rec.sigs.contains_key(&s.name) { let mut r = s.clone(); if attempt(|| { for b in &mut r.binders { b.ty = t.go(b.ty, false) } r.result = t.go(r.result, false) }).is_ok() { *s = r } }
    if tr.l.rec.slot.3 {
    if tr.open.is_none() { return None }
    if xs.len() < lams(&tr.cx, v) { return None }
    if xs.len() < n { return None }
    if xs.len() <= d.major() || d.motives != 1 { return None }
    in_place(tr, e, whole, want)
    is_aux_proof(k) && user(show(k)).rsplit_once('.').is_some_and(|p| p.0 == user(show(c)))
    KNOWN.write().unwrap().insert((c, some), r);
    KNOWN.write().unwrap().insert(item, r);
    KNOWN.write().unwrap().insert(s, r.clone());
    label.contains("to_") && ALL.get(label) == Some(&true)
    labels_of(c).is_some_and(|ls| ls.iter().zip(&opens(c).at).any(|(l, &b)| b && l == label))
    let (_, p, s) = tr.l.rec.proofs[&a];
    let (Const(c, ls), xs) = (tr.cx.n(h), &xs[..]) else { return None };
    let (e, whole) = (alternative_at(tr, h, xs), tr.cx.apps(h, xs));
    let (form, code) = (all(tr, "form"), all(tr, "code"));
    let (g, t) = (tr.global(&u, "form"), tr.cx.const_type(c, ls));
    let (h, xs) = cx.spine(e);
    let (h, xs) = tr.cx.spine(e);
    let (h, xs) = tr.cx.spine(p);
    let (h, ys) = tr.cx.spine(r);
    let (head, base) = if let Some(r) = crate::base::row(u.item, "form") { let n = base_part(&r.antt, part)?; (tr.l.o.global(&n, &u.alevels), true) } else { (tr.global(&u, part), false) };
    let (item, sig) = (tr.l.item, tr.sig(tr.l.item));
    let (l, no) = (tr.cx.sort_of(t), tr.cx.call("Not", &[], &[p]));
    let (ls, xs) = (o.list(&ls), o.list(&[code, ways[0], ways[1]]));
    let (m, aux) = (tr.cx.mark(), tr.l.aux.len());
    let (m, mode) = (tr.cx.mark(), tr.cx.k.mode);
    let (m, mut todo, mut seen) = (tr.cx.mark(), vec![p], Set::default());
    let (m, vs) = (tr.ty(goal), ys.iter().map(|&y| tr.v(y, false)).collect::<Vec<V>>());
    let (main, con) = (crate::base::item_name(item, "main"), crate::base::item_name(item, "con"));
    let (motive, minors, major, rest) = (xs[d.params], &xs[d.params + 1..][..d.minors], xs[d.major()], &xs[d.major() + 1..]);
    let (mut b, mut n) = (e, 0);
    let (mut h, mut n) = (a, s.binders.len());
    let (mut parts, mut depth, mut from) = (vec![], 0, 0);
    let (mut r, mut other, mut seen) = (Map::default(), vec![], Set::default());
    let (mut seen, mut r, mut todo): (Set<Name>, Set<Name>, Vec<Name>) = (Set::default(), Set::default(), vec![c]);
    let (mut seen, mut todo, mut more): (Set<A>, Vec<A>, Vec<String>) = (Set::default(), codes.iter().rev().copied().collect(), vec![]);
    let (mut todo, mut n) = (vec![a], 0);
    let (mut todo, mut seen) = (vec![a], Set::default());
    let (mut todo, mut seen) = (vec![a], Set::default());
    let (mut todo, mut seen, mut n) = (vec![(b, 0)], Set::default(), 0);
    let (mut used, mut todo, mut seen) = (Set::default(), vec![r], Set::default());
    let (name, line, ..) = tr.l.rec.slot.clone();
    let (Proj(s, 0, x), Proj(_, 1, y)) = (tr.cx.n(major), tr.cx.n(*rest.first()?)) else { return None };
    let (r, x) = (by(tr, b, want), tr.v(x, false));
    let (t, u) = (tr.cx.spine(w).1, &xs[..params]);
    let (ta, tv) = (tr.ty(t), tr.data_arg(v, t));
    let (u, sig) = tr.use_sig(c, ls);
    let (x, blank) = (o.new_var("x", 0), o.blank());
    let (xs, _) = tr.cx.open_pis(t, 1, usize::MAX);
    let (ys, _) = crate::ind::open_tagged(tr, doms[d.params], usize::MAX, top, &mut |tr, _, a| tr.first_tag(a));
    let _ = attempt(|| while let Some(e) = todo.pop() {
    let a = if h != a && matches!(t.o.n(h), AN::Elim(..)) && { let free = t.o.variables(&[h]); !s.binders[n..].iter().any(|b| free.contains(&b.var)) } {
    let all = |tr: &mut Tr, p: &str| { let f = tr.l.o.global(&name(p), &levels.join(", ")); tr.at_vars(f, bs) };
    let App(_, p) = tr.cx.n(w) else { return None };
    let b = tr.cx.inst(b, &[x]);
    let bare = |o: &Out, mut a: A| { while let AN::Mark(_, x) = o.n(a) { a = x } a };
    let binders: Vec<Binder> = bs.iter().map(|b| Binder { mode: if b.mode == Mode::Inst { Mode::Inst } else { Mode::Implicit }, ..b.clone() }).collect();
    let bodies: Vec<Option<A>> = cases.iter().map(|&c| plain(&tr.l.o, c)).collect();
    let Body::Term(a) = s.body else { return };
    let by = |o: &mut Out, f: &str, a: A| { let f = o.global(f, lev); let f = o.named(f, Mode::Implicit, "P", form); o.app(f, a) };
    let c = level::item_mask(item).0;
    let cases = d.aux_rec && matches!(last, "casesOn" | "recOn") || some && sparse(c);
    let Const(k, ls) = tr.cx.n(h) else { return None };
    let constant = d.indices == 0 && tr.cx.level(goal) < top;
    let count = |x: E| from.iter().filter(|y| **y == Some(x)).count();
    let d = decl(c);
    let d = decl(c);
    let e = if idle(&tr.cx, minors[0]) && idle(&tr.cx, minors[1]) {
    let encodes = if !one { by(o, "by_prf", same) } else { o.mk(AN::Record(ls, xs)) };
    let first = tr.dec_proof(name, line, e, p, s).filter(|&r| fits(tr, r));
    let free = tr.l.o.variables(&[a]);
    let from = tr.l.rec.updates.clone().into_iter().filter_map(|(a, m, x)| Some((crate::inst::called(tr, a)?, (m, attempt(|| crate::inst::calls(tr, x)).ok()?)))).collect();
    let from: Vec<Option<E>> = (0..fields).map(|k| {
    let goal = tr.cx.beta(motive, &ys);
    let grow = std::mem::take(&mut tr.l.rec.grow);
    let hoisted = tr.l.rec.hoists.contains(&a);
    let idle = |cx: &Cx, f: E| matches!(cx.n(f), Lam(_, b) if cx.loose(b) == 0);
    let keep = !base || part == "coded";
    let Kind::Ctor { ind, params, .. } = decl(c).kind else { return None };
    let Kind::Ctor { ind, params, .. } = decl(k).kind else { unreachable!() };
    let Kind::Ctor { ind, params, fields, .. } = decl(c).kind else { return };
    let Kind::Ctor { params, .. } = decl(level::item_mask(item).0).kind else { return None };
    let Kind::Def(..) = decl(c).kind else { return false };
    let Kind::Ind(i) = &decl(d.ind).kind else { return None };
    let Kind::Ind(i) = &decl(s).kind else { return None };
    let Kind::Thm(v) = decl(k).kind else { return None };
    let known = KNOWN.read().unwrap().get(&k).copied();
    let l = tr.cx.above(&[e]);
    let Lam(_, m) = tr.cx.n(motive) else { return None };
    let last = show(c).rsplit('.').next().unwrap();
    let Let(t, v, b) = tr.cx.n(e) else { return None };
    let LetLocal(_, _, i) = tr.cx.n(h) else { unreachable!() };
    let levels = level::level_params(item);
    let ls = [o.sym("code"), o.sym("enc"), o.sym("dec")];
    let ls = cx.levels(&ls);
    let ls: Vec<L> = decl(c).levels.iter().map(|&u| cx.lmk(LN::Param(u))).collect();
    let m = tr.cx.mark();
    let m = tr.l.o.lams(&vs, m);
    let ms = modes(parts[0]);
    let mt = tr.cx.infer(major);
    let mut args = vec![];
    let mut b = v;
    let mut cases = vec![];
    let mut cx = Cx::default();
    let mut doms = vec![];
    let mut f = tr.telescope(g, t, &sig, &sig.takes, xs, false).0;
    let mut g = RAW.write().unwrap();
    let mut list = |o: &mut Out, l: List| { let xs: Vec<A> = o.lists[l as usize].clone().into_iter().map(|x| polish(o, x, seen)).collect(); o.list(&xs) };
    let mut names = vec![];
    let mut r = [vec![], vec![]];
    let mut r = Opens { at: vec![false; own.len()], labels: own.iter().cloned().collect(), records: [s].into_iter().collect() };
    let mut t = Tidy { o: &mut tr.l.o, m: &tr.l.rec, seen: Map::default(), update: true, from };
    let mut t = tr.cx.const_type(c, ls);
    let mut used = said(tr, p, r);
    let mut v = whole.or_else(|| tr.cx.const_value(c, ls))?;
    let mut x = tr.data_arg(major, doms[d.major()]);
    let mut ys = xs.to_vec();
    let n = lams(&tr.cx, v);
    let n = match o.n(a) {
    let name = crate::base::item_name(item, tr.l.rec.label.get(&a)?.trim_end_matches('\''));
    let name = |p: &str| crate::base::item_name(item, p);
    let needs = tr.cx.take(m);
    let o = &mut tr.l.o;
    let o = &tr.l.o;
    let op = form.strip_prefix('◌')?.strip_suffix('◌')?;
    let out: Vec<String> = parts.iter().enumerate().filter_map(|(i, p)| {
    let own = labels_of(s).unwrap_or_default();
    let own = level::item_mask(tr.l.item).0;
    let own = level::item_mask(tr.l.item).0;
    let own = tr.cx.ls(ls);
    let p = tr.cx.apps(p, xs);
    let p = tr.cx.mk(Const(c, ls));
    let p = tr.l.rec.proofs[&a].1;
    let p = tr.unalias(p);
    let Pi(_, t) = tr.cx.n(m) else { return None };
    let plain = |o: &Out, c: A| { let AN::Case(_, s, mut b) = o.n(c) else { unreachable!() }; let mut vs = vec![]; for _ in 0..o.text(s).len() { let AN::Lam(v, r) = o.n(b) else { unreachable!() }; vs.push(v); b = r } let free = o.variables(&[b]); (!o.text(s).contains('r') && !vs.iter().any(|v| free.contains(v))).then_some(b) };
    let prop = tr.cx.is_prop(mt);
    let r = (|| {
    let r = Arc::new(r);
    let r = match attempt(|| f(tr)) {
    let r = match cx.n(h) {
    let r = match tr.cx.n(e) {
    let r = o.mk(n);
    let r = proof_bare(tr, a);
    let r = r.filter(|_| { let t = tr.cx.squash(m); !tr.cx.shut_names(t).iter().any(|&c| sealed(c) && !tr.l.rec.opened.contains(&c) && (!tr.l.rec.shut || crate::pretty::flex(&crate::base::item_name(c, "main")))) });
    let r = rest(tr, a, &name, &line, e, p, s);
    let r = tr.cx.beta(v, &xs);
    let r = tr.dec_proof(name, line, e, p, s).filter(|&r| fits(tr, r));
    let r = tr.first_apply(r, result, rest);
    let r = tr.l.o.elim(x, &[m], &cases);
    let r = v.is_some_and(|v| go(&cx, v, some));
    let refl = o.lams(&[blank, blank], refl);
    let refl = o.raw("c Id.refl", &[]);
    let result = tr.cx.inst(t, &xs[..=d.major()]);
    let rows = [("encodes", o.call("Enc", lev, &[form]), encodes, true), ("mere", o.call("Mere", lev, &[form]), by(o, "mere", same), false), ("coded", o.call("Coded", lev, &[form]), by(o, "by_law", refl), true)];
    let s = tr.sig(item);
    let same = o.lams(&[x, blank, blank], xv);
    let same = same && !tr.is_hoisted(needs);
    let same = t.len() == params && t.iter().zip(u).all(|(&a, &b)| tr.soft(a, b));
    let second = tr.l.rec.on && !tr.l.in_proof;
    let Some(&(e, p, s)) = tr.l.rec.proofs.get(&a) else { return a };
    let Some((ts, r)) = tr.l.rec.sigs.get(&s.name) else { return };
    let Some(around) = tr.l.rec.fields.0.get(&a).cloned().filter(|_| !tr.l.rec.banned.contains(&a)) else { return false };
    let Some(c) = crate::names::names().constant(record).filter(|&c| crate::base::item_name(c, "main") == record) else { return false };
    let Some(c) = find(&s.lean).filter(|&c| matches!(decl(c).kind, Kind::Ind(_))) else { return false };
    let Some(inner) = t.strip_prefix('(').and_then(|t| t.strip_suffix(')')) else { return t.replace('\u{2}', " ") };
    let Some(ms) = hidden(item, &s) else { return t };
    let Some(x) = from.iter().flatten().copied().max_by_key(|&x| count(x)).filter(|&x| count(x) > 1) else { return };
    let t = tr.cx.const_type(k, ls);
    let text = format!("cunfold {} in $:\u{7}{a}", vec!["$g"; names.len()].join(" "));
    let tl = tr.cx.levels(&own[own.len() - decl(d.ind).levels.len()..]);
    let top = tr.cx.above(xs);
    let u = attempt(|| { let u = tr.form_ty(s, p); crate::inst::calls(tr, u) }).ok().filter(|&u| tr.l.aux.len() == aux && tr.l.o.variables(&[u]).is_disjoint(&tr.l.sites.missing));
    let user = |s: &'static str| s.strip_prefix("_private.").and_then(|p| p.split_once(".0.")).map_or(s, |p| p.1);
    let v = attempt(|| cx.const_value(c, ls)).ok().flatten();
    let v = tr.cx.const_value(k, ls)?;
    let v = tr.cx.lets[i as usize].0;
    let value = |k: Name| match decl(k).kind { Kind::Thm(v) | Kind::Def(v, _) | Kind::Opaque(v) => env().constants(v), _ => vec![] };
    let w = match o.n(a) {
    let w = tr.cx.quiet(|c| { let t = c.infer(x); c.whnf(t) });
    let w = { let t = tr.cx.infer(x); tr.cx.whnf(t) };
    let ways = (!one).then(|| [all(tr, "enc"), all(tr, "dec")]);
    let ways = ways.unwrap_or_else(|| {
    let whole = if d.matcher { crate::wf::whole_cases(tr, c, ls) } else { None };
    let x = tr.cx.let_local(l, t, v, DATA);
    let xv = o.var(x);
    let yes = known.unwrap_or_else(|| {
    literals(tr, s);
    loop { match o.n(t) { AN::App(f, _) | AN::Named(f, ..) | AN::Site(_, f) | AN::Inst(_, f) | AN::Mark(_, f) | AN::Let(_, _, _, f) | AN::Ann(_, f) | AN::Unfold(_, f) => t = f, AN::Global(g, _) => return o.text(g) != "El" && !o.text(g).ends_with(['⁰', 'ˢ']), _ => return false } }
    match &d.kind {
    match o.n(a) {
    match o.n(a) {
    match plain_con(item) { None => part, Some(true) if part == "main" => "at", _ => "main" }
    match u { Some(u) => tr.l.o.optional(u, r), None => r }
    matches!(op, "≤" | "<" | "∣" | "⊆ₗ" | "⊂ₗ").then(|| format!("{}_{part}", op.trim_end_matches('ₗ')))
    mks: Map<Sym, (Arc<Vec<String>>, usize)>,
    n
    parts.push(&inner[from..]);
    plain: Set<V>,
    pub banned: Set<A>,
    pub both: Option<(String, Option<crate::clauses::Me>, Option<crate::clauses::Me>)>,
    pub busy: Set<A>,
    pub field: bool,
    pub fn plainly(&mut self, name: &str, b: E, line: &[String]) {
    pub fn readable(&mut self, name: &str, b: E, r: E, res: Res, exact: A, sig: &Sig, xs: &[E]) {
    pub fn readable_code(&mut self, name: &str, b: E, exact: A) {
    pub fn readable_sig(&mut self, name: &str, again: impl FnOnce(&mut Tr) -> (Vec<Binder>, A)) {
    pub grow: bool, pub need: Vec<String>, pub grown: Vec<String>,
    pub here: bool,
    pub hoists: Set<A>,
    pub label: Map<E, String>,
    pub lets: bool,
    pub me: Option<crate::clauses::Me>,
    pub on: bool,
    pub opened: Set<Name>,
    pub proofs: Map<A, (E, E, Sh)>,
    pub seen: (bool, bool, bool), pub laws: Set<E>, calm: bool,
    pub shut: bool, line: (String, Vec<String>),
    pub sigs: Map<String, (Vec<A>, A)>,
    pub slot: (String, Vec<String>, bool, bool),
    pub steps: Option<Slot>,
    pub xs: Vec<E>,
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
    r.or(first).unwrap_or(a)
    rows.into_iter().map(|(p, result, body, abbrev)| Slot { name: name(p), lean: show(level::item_const(item).0).into(), kind: if abbrev { "def" } else { "opaque" }, levels: levels.clone(), binders: binders.clone(),
    s.result = *r;
    seen.insert(a, r);
    seen.insert(a, w);
    seen.insert(e, r);
    seen.insert(e, r);
    shared: Option<Set<Name>>,
    Some(crate::names::fields(s))
    Some(if tr.cx.head_const(h).is_some_and(|c| show(c).starts_with("inferInstance")) && ys.len() == 2 { ys[1] } else { r })
    Some(match show(k) {
    Some(names.iter().zip(args).fold(head, |f, ((m, n), x)| tr.l.o.named(f, if keep && *m == Mode::Inst { Mode::Inst } else { Mode::Implicit }, n, x)))
    Some(tr.cx.apps(e, &rest[1..]))
    Some(tr.cx.beta(v, &ys))
    Some(tr.l.o.mk(AN::Let(x, ta, tv, r)))
    Some(tr.unbundle(r, want))
    static ALL: LazyLock<Map<String, bool>> = LazyLock::new(|| {
    static KNOWN: LazyLock<RwLock<Map<(Name, bool), bool>>> = LazyLock::new(Default::default);
    static KNOWN: LazyLock<RwLock<Map<ItemId, Option<bool>>>> = LazyLock::new(Default::default);
    static KNOWN: LazyLock<RwLock<Map<Name, Arc<Opens>>>> = LazyLock::new(Default::default);
    static KNOWN: LazyLock<RwLock<Map<Name, bool>>> = LazyLock::new(Default::default);
    tr.cx.beta(v, xs)
    tr.cx.drop_to(m);
    tr.cx.drop_to(m); tr.l.give_up(aux);
    tr.l.dec.bare = false;
    tr.l.dec.bare = true;
    tr.l.o.raw(&text, &[names, &[r]].concat())
    tr.l.rec.calm = tr.l.rec.seen.0 || tr.l.rec.seen.2 || tr.l.rec.seen.1 && !tr.l.rec.laws.contains(&e);
    tr.l.rec.fields = (r, s.binders.iter().map(|b| (b.var, b.ty)).collect());
    tr.l.rec.grow = grow;
    tr.l.vars.iter().all(|(k, v)| !k.1 || !free.contains(v) || bs.iter().any(|b| b.var == *v))
    updates: Vec<(A, Arc<Vec<bool>>, A)>,
    used
    w
    while let AN::App(f, x) = t.o.n(h) { if n > 0 && s.binders[n - 1].mode == Mode::Explicit && t.o.n(x) == AN::Var(s.binders[n - 1].var) { (h, n) = (f, n - 1) } else { break } }
    while let AN::App(h, x) | AN::Named(h, _, _, x) = tr.l.o.n(f) { args.push(x); f = h }
    while let Lam(_, r) = cx.n(b) { b = r; n += 1 }
    while let Some((e, k)) = todo.pop() {
    while let Some(a) = other.pop() { if a != NONE && seen.insert(a) { r.remove(&a); tr.l.o.parts(tr.l.o.n(a), |x| other.push(x)); } }
    while let Some(a) = todo.pop() {
    while let Some(a) = todo.pop() {
    while let Some(a) = todo.pop() {
    while let Some(a) = todo.pop() {
    while let Some(a) = todo.pop() { n += 1; if n >= cap { break } if a != NONE { o.parts(o.n(a), |x| todo.push(x)); } }
    while let Some(p) = todo.pop() {
    xs[params..].iter().map(|&x| {
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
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
    } else { a };
    })
    })();
    }).collect()
    }).collect();
    }).collect();
    });
    });
    });
    });
    }.min(cap);
    };
    };
    };
    };
    };
#[derive(Default)]
// Constructors. One whose fields are all explicit has Lean's name; the definition that takes its parameters ends in -at.
// Copyright 2026 Anthropic PBC
// Instances beside a predicate's record
// Parents that a record opens
// SPDX-License-Identifier: Apache-2.0
// The second translation
//! kept only if named, and a second translation of definitions with matchers as elim and constructors of structures as literals.
//! The readable side of records, data types and what Lean generates for them: instances beside a predicate's record, slots that are
/// A field of another record: it stays open, so that the two laws are one.
/// A half of ↔_refl is the identity, and λs in a row are one λ.
/// A hoisted proof takes in what Lean cut out of the definition.
/// A matcher whose value is cases alone, down to its alternatives; with some: also cases with a default.
/// A matcher with a default.
/// A pattern, its parts divided by \u{2}, with braces around implicit fields; those that bind nothing go.
/// A tactic's call, or a proof by reflection, stands in it.
/// A variable or its field, a name at such arguments, or what is shut already.
/// A whole use of casesOn, recOn or a simple matcher, unfolded.
/// About how many words the readable text has, up to a cap.
/// After inst::slot, before the notation.
/// An alternative at its arguments, which take its names.
/// An instance that Lean cut out of a term, put back.
/// Before inst::slot.
/// Cases on a decision, as dite or ite.
/// e for the term that unfolds to it, at that term's type.
/// e with the short proofs that were cut out of c put back.
/// Every record with this label opens it.
/// Field i of the record is a parent to be opened.
/// For each field of the constructor: does its type end in the constructor's type?
/// Gives a hoisted proof's binders the modes and names of the item's parameters; returns the proof's name.
/// let x = v in b, where v is a datum that is worth a name, or a proof that serves twice
/// Literals and bare elims where the type is known.
/// May r, which stands for the proof a, go under unfold … in?
/// Notes the constructor and the definition over it.
/// one: the record has the one field out.
/// r is the constructor c at xs.
/// The bound variable stands in two places or more.
/// The codes that a names are among the binders.
/// The codes that hlevel has to be told for these terms; an open synonym counts by what it stands for.
/// The decompiled form of a proof in data.
/// The forms of a readable body: the proofs of those that stand at fields, and of the others.
/// The instance 'part' of the record of the predicate c at xs.
/// The nodes of a term, up to a cap.
/// The part whose name this part has.
/// The proofs that stand as fields of the body, with the variables around them: antt takes unfold … in only there, and where it names them all.
/// The proofs that stand in more than one part of c.
/// The record opens its field.
/// The tag of a let-local that stands for a matcher's alternative.
/// The type of the constructor with its braces.
/// The variables that antt finds in a form for certain: in the explicit parts of r, and in p as it computes.
/// Under its λs it is a name or a variable at arguments, so a comparison finds nothing to compute.
/// unfold names in r, for the proof a.
/// What Lean cut out of the definition c.
/// λ xs. f xs as f, for a proof that Lean cut out
const REFLECT: &[&str] = &["Omega-", "of_decide", "Grind-", "Solver-", "-Linear-", "Arith-"];
fn base_part(form: &str, part: &str) -> Option<String> {
fn by(tr: &mut Tr, e: E, want: Want) -> A { match want { Want::Val => tr.val(e), Want::Ty => tr.ty(e), Want::Code => tr.code(e) } }
fn cased(e: Raw) -> bool { env().constants(e).iter().any(|&k| { let d = decl(k); d.matcher || d.aux_rec || matches!(d.kind, Kind::Rec(_)) }) }
fn conditional(tr: &mut Tr, d: &Rec, motive: E, minors: &[E], major: E, rest: &[E]) -> Option<E> {
fn copied(o: &Out, a: A) -> bool { match o.n(a) { AN::Mark(_, x) | AN::Site(_, x) => copied(o, x), AN::Proj(..) => true, _ => false } }
fn count(k: &'static str) { *COUNTS.lock().unwrap().entry(k).or_default() += 1 }
fn fits(tr: &Tr, r: A) -> bool { (tr.l.sites.missing.is_empty() || tr.l.o.variables(&[r]).is_disjoint(&tr.l.sites.missing)) && !(tr.l.rec.calm && (solves(&tr.l.o, r) || !rests(&tr.l.o, r) || tr.l.rec.banned.contains(&NONE) && standing(&tr.l.o, r).iter().any(|x| !x.is_empty()))) }
fn guarded(tr: &mut Tr, f: impl FnOnce(&mut Tr) -> Option<A>) -> Option<A> {
fn hidden(item: ItemId, s: &Sig) -> Option<Modes> {
fn in_place(tr: &mut Tr, e: E, whole: E, want: Want) -> A { if want == Want::Val { let t = tr.cx.infer(whole); tr.data_arg(e, t) } else { by(tr, e, want) } }
fn labels_of(s: Name) -> Option<Vec<String>> {
fn lams(cx: &Cx, mut e: E) -> usize { let mut n = 0; while let Lam(_, b) = cx.n(e) { e = b; n += 1 } n }
fn literals(tr: &mut Tr, s: &mut Slot) {
fn mass(o: &Out, a: A, cap: u32) -> u32 {
fn may_shut(tr: &mut Tr, a: A, r: A) -> bool {
fn opens(s: Name) -> Arc<Opens> {
fn part_of(k: Name, c: Name) -> bool {
fn plain_con(item: ItemId) -> Option<bool> {
fn polish(o: &mut Out, a: A, seen: &mut Map<A, A>) -> A {
fn proof_bare(tr: &mut Tr, a: A) -> A {
fn recursive(tr: &mut Tr, k: Name, ls: Ls) -> Vec<bool> {
fn recursor(tr: &mut Tr, c: Name, d: &Rec, ls: Ls, xs: &[E], want: Want) -> Option<A> {
fn rest(tr: &mut Tr, a: A, name: &str, line: &[String], e: E, p: E, s: Sh) -> A {
fn rests(o: &Out, a: A) -> bool {
fn said(tr: &mut Tr, p: E, r: A) -> Set<V> {
fn shared(c: Name) -> Set<Name> {
fn shut_form(tr: &mut Tr, a: A, names: &[A], r: A) -> A {
fn simple(c: Name, some: bool) -> bool {
fn slight(o: &Out, a: A, call: bool) -> bool {
fn solves(o: &Out, a: A) -> bool {
fn sparse(c: Name) -> bool { show(c).rsplit('.').next().unwrap().starts_with("_sparseCasesOn") }
fn twice(cx: &Cx, b: E) -> bool {
fn uncast(cx: &mut Cx, e: E, seen: &mut Map<E, E>) -> E {
fn unfolded(tr: &mut Tr, c: Name, e: E, most: usize, seen: &mut Map<E, E>) -> E {
fn weight(o: &Out, a: A, cap: u32, seen: &mut Map<A, u32>) -> u32 {
impl Tidy<'_> {
impl Tr {
pub const ALT: u32 = u32::MAX;
pub fn alternative(tr: &mut Tr, h: E, xs: &[E], want: Want) -> A {
pub fn alternative_at(tr: &mut Tr, h: E, xs: &[E]) -> E {
pub fn at_fields(tr: &mut Tr, s: &Slot, body: A) {
pub fn before(tr: &mut Tr, s: &mut Slot) {
pub fn binding(tr: &mut Tr, e: E, want: Want) -> Option<A> {
pub fn bound(tr: &Tr, a: A, bs: &[Binder]) -> bool {
pub fn braced(tr: &mut Tr, item: ItemId, t: A) -> A {
pub fn braces(t: &str) -> String {
pub fn code_names(tr: &mut Tr, codes: &[A], named: &mut Vec<String>, fuel: u32) {
pub fn con_name(tr: &mut Tr, k: Name, item: ItemId) -> Option<String> {
pub fn constructor(item: ItemId, s: &Sig) -> bool {
pub fn contract(cx: &mut Cx, e: E) -> E {
pub fn form_slots(tr: &mut Tr, item: ItemId, bs: &[Binder], one: bool, lev: &str) -> Vec<Slot> {
pub fn found_again(tr: &mut Tr, e: E) -> Option<E> {
pub fn has_default(k: Name) -> bool { decl(k).matcher && !simple(k, false) && simple(k, true) && !matches!(decl(k).kind, Kind::Def(w, _) if env().constants(w).iter().any(|k| env().casts.contains(k))) }
pub fn hoisted(tr: &mut Tr, a: E, xs: &[E], bs: &mut [Binder]) -> Option<String> {
pub fn inline(tr: &mut Tr, c: Name, ls: Ls, xs: &[E], want: Want) -> Option<A> {
pub fn instance(tr: &mut Tr, c: Name, ls: Ls, xs: &[E], part: &'static str) -> Option<A> {
pub fn is_raw(s: &str) -> bool { RAW.read().unwrap().1.contains(s) }
pub fn made(tr: &mut Tr, c: Name, xs: &[E], r: A) {
pub fn modes(con: &str) -> Option<Modes> { MODES.read().unwrap().get(con).cloned() }
pub fn names(o: &Out, a: A, words: &[&str]) -> bool {
pub fn opened(o: &Out, s: &Slot, i: usize, mut t: A) -> bool {
pub fn part<'a>(item: ItemId, part: &'a str) -> &'a str {
pub fn passes(label: &str) -> bool {
pub fn passes_in(record: &str, label: &str) -> bool {
pub fn proof_at(tr: &mut Tr, a: A) -> A {
pub fn raw(wrapper: &str) -> Option<String> { if !wrapper.contains("-at") { return None } RAW.read().unwrap().0.get(wrapper).cloned() }
pub fn report() { eprintln!("proofs in definitions: {:?}", COUNTS.lock().unwrap()) }
pub fn standing(o: &Out, body: A) -> [Vec<A>; 2] {
pub fn tidy(tr: &mut Tr, s: &mut Slot) {
pub fn unfold_cases(tr: &mut Tr, c: Name, ls: Ls, xs: &[E], some: bool) -> Option<E> {
pub fn whole(tr: &mut Tr, a: E, most: usize) -> E {
pub struct Memo {
static COUNTS: LazyLock<std::sync::Mutex<Map<&'static str, u32>>> = LazyLock::new(Default::default);
static MODES: LazyLock<RwLock<Map<String, Modes>>> = LazyLock::new(Default::default);
static RAW: LazyLock<RwLock<(Map<String, String>, Set<String>)>> = LazyLock::new(Default::default);
struct Opens { at: Vec<bool>, labels: Set<String>, records: Set<Name> }
struct Tidy<'a> { o: &'a mut Out, m: &'a Memo, seen: Map<(A, bool), A>, update: bool, from: Map<A, (Arc<Vec<bool>>, A)> }
type Modes = Arc<Vec<(Mode, String)>>;
use crate::env::*;
use crate::level::{self, ItemId};
use crate::out::*;
use crate::sig::*;
use crate::term::{N::*, *};
use crate::tr::*;
use crate::util::*;
use std::sync::{Arc, LazyLock, RwLock};
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
