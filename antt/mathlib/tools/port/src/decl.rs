




                        let (m, aux) = (self.cx.mark(), self.l.aux.len());
                        match attempt(|| self.found_lemma(x, e, p, s)) { Ok(h) => { self.l.sites.named.insert(x, h); todo.push(f); continue } Err(_) => { self.cx.drop_to(m); self.l.give_up(aux) } }
                    else if self.is_class(t) && !xs[i + 1..].iter().any(|&y| self.cx.local_type(y) == t) { Mode::Inst } else { Mode::Explicit };
                    if self.l.o.tree(x) > 40 && (crate::names::CLOSED.load(std::sync::atomic::Ordering::Relaxed) && crate::table::on() || !crate::inst::is_found(self, x)) {
                    }
                at = self.open_sig(t, &sig);
                bs.push(Binder { mode, name, var, ty: if code { self.local_ty(x, true) } else { tys[i] } });
                bs.push(Binder { mode: if inst { Mode::Inst } else if told { Mode::Implicit } else { Mode::Explicit }, name, var, ty: if code { self.local_ty(x, true) } else { tys[i] } });
                done.sig_needs.extend(needs);
                done.slots.extend(crate::rec::form_slots(self, item, &binders, true, "0"));
                done.slots.extend(self.bridge(item, p, &xs, &binders));
                done.slots.push(Slot { lean: String::new(), ..slot(n, "thm", bs.clone(), result, Body::Term(body), false, vec![]) });
                done.slots.push(slot(n, "data", binders.clone(), u, Body::Record(vec![("out".into(), v, e)]), false, vec![]));
                done.slots.push(slot(n, "def", binders.clone(), u, Body::Term(b), true, vec![]));
                if (code && tag != UNBUNDLED) || self.l.vars.contains_key(&(x, code)) { continue }
                if code && !codes[i] { continue }
                if code && !codes[i] { continue }
                if let Some(&(e, p, PK::Proof(s), false)) = self.l.sites.args.get(&x) {
                if p.anon && !code { self.l.o.anon.insert(v); }
                let (b, l) = (self.form_ty(rec, class), self.form_lev(rec, class));
                let (m, rec) = (self.cx.mark(), self.sh(Shape::Rec));
                let (result, n) = (self.l.o.mk(if enc { AN::Pi(Mode::Explicit, v, form, el) } else { AN::Pi(Mode::Explicit, v, el, form) }), self.name(item, part));
                let (sig, t) = (sig.at_codes(), self.cx.const_type(c, ls));
                let (var, t) = (self.v(x, code), self.cx.local_type(x));
                let _d = crate::cases::Dearly::of(item);
                let body = self.over(if enc { s } else { EL }, b, &xs, None, |t, h| t.across(h, s, b, enc));
                let hint = self.l.o.text(self.l.o.vars[var as usize].hint).to_string();
                let inst = code || self.is_class(t) && !xs[i + 1..].iter().any(|&y| self.cx.local_type(y) == t);
                let mode = if code { Mode::Inst } else if self.cx.tag(x) == UNBUNDLED { Mode::Implicit }
                let mut name = crate::names::binder(self.l.o.text(self.l.o.vars[var as usize].hint));
                let mut name = crate::names::names().param(&hint);
                let needs = self.items_of(t);
                let t = self.cx.local_type(x);
                let t = self.cx.take(m);
                let told = !inst && xs[i + 1..].iter().any(|&y| { let u = self.cx.local_type(y); !self.is_class(u) && crate::dec_elim::mentions(self, u, &[x]) });
                let u = self.l.o.univ(&l);
                let v = self.l.o.new_var(if code { &p.code } else { &p.name }, (xs.len() as u32 + 1) * 2 + code as u32);
                let var = self.v(x, code);
                main.binders = self.binders(&at.0, &sig, &sig.takes, false);
                main.levels.truncate(levels.len() - level::plain(c).len());
                self.body(c, ls, &xs, r, sig.res)
                self.l.give_up(aux); self.l.forget_proofs();
                self.l.vars.insert((x, code), v);
                while bs.iter().any(|b: &Binder| b.name == name) { name = crate::names::names().param(&format!("{name}'")) }
                while bs.iter().any(|b| b.name == name) { name.push('\'') }
                }
            (done.slots[0].body, done.slots[0].abbrev) = (Body::Term(t), true);
            (main, self.codes_in(&xs, &terms))
            (Res::Former, Sort(l)) => { let l = level::alevel(&mut self.cx, l); self.l.o.univ(&l) }
            (Res::Proof(s), _) => { let s = self.own_shape(s, r); self.form_ty(s, r) }
            (s.body, s.abbrev, s.unfolding) = (Body::Term(code), true, if abbrev { line.clone() } else { vec![name] });
            // open where it is declared, and else in place
            // The casts of a box are its constructor and field, and need no code. Those of Quiver.Hom take the code of the vertices all the same.
            _ => (self.data_arg(b, r), None),
            _ => self.ty(r),
            _ => {}
            done.sig_needs = self.items_of(t);
            done.slots = crate::ind::slots(self, item);
            done.slots.extend(self.eqn_slot(item, &main, &at.0, s, at.1, proofs))
            done.slots.push(Slot { name, lean: String::new(), kind: "thm", binders: [like.binders.clone(), more].concat(), result, body: Body::Term(body), abbrev: false, ..like.clone() });
            done.slots.push(slot(n, "def", binders.clone(), u, Body::Term(e), true, vec![]));
            done.slots.push(slot(n, "def", bs, result, Body::Hole, false, vec![]));
            for (part, enc) in [("lam", true), ("app", false)] {
            for _ in &sig.params { let Lam(_, b) = t.cx.n(v) else { return None }; v = b }
            for code in [false, true] {
            for code in [false, true] {
            for code in [false, true] {
            for enc in [true, false] { t.over(if enc { s } else { EL }, b, &xs, None, |t, h| t.across(h, s, b, enc)); }
            free.then_some(s)
            h
            if !r.contains(&u.item) { r.push(u.item) }
            if !self.l.aux.iter().chain(&self.l.found).any(|x| x.name == name) { continue }
            if a == NONE || !seen.insert(a) { continue }
            if b != a && !self.l.rterms.contains_key(&name) { self.decompile(&name, a, p, s) }
            if bare || base::valueless(item) && spare(c) { let stated = self.codes_in(&xs, &terms); return (stated.clone(), stated) }
            if class != p {
            if crate::dec::sure_exact(c) && !crate::dec::IDLE.get() && !self.l.rterms.contains_key(&name) { self.l.rterms.insert(name.clone(), b); self.l.rlines.insert(name.clone(), line.clone()); }
            if decl(c).proj.is_some() { continue }
            if let AN::Global(_, l) | AN::Univ(l) = n { for w in self.l.o.text(l).split([' ', ',', '(', ')']) { if own.iter().any(|u| u == w) { if !levels.iter().any(|u| u == w) { levels.push(w.into()) } shape.push_str(&format!("#{}", levels.iter().position(|u| u == w).unwrap())) } else { shape.push_str(w) } } }
            if let AN::Named(f, Mode::Inst, _, x) = self.l.o.n(a) {
            if let LetLocal(..) = self.cx.n(e) { fail!("let", "a lemma") }
            if let Local(_, t, _) = self.cx.n(e) { xs.push(e); todo.push(t) } else { self.cx.n(e).map(|x, _| { todo.push(x); x }); }
            if let Local(_, t, _) = self.cx.n(e) { xs.push(e); todo.push(t) } else { self.cx.n(e).map(|x, _| { todo.push(x); x }); }
            if let Ok(k) = k.parse::<usize>() { ys.push(self.var(xs[k], false)); s = s + "$" + rest; continue }
            if let Some(b) = crate::derive::body(self, c, &xs, v, r, &binders) { (done.slots[0].body, done.slots[0].abbrev) = (Body::Term(b), abbrev); return }
            if let Some(row) = base::row(i, "main") { if row.open == "unfoldable" { r.push(if let Some(h) = base::row(i, "handle") { h.antt.clone() } else if row.antt == "Membership-memᵖ" { "◌∈ᵖ◌".into() } else { row.antt.clone() }) } continue }
            if matches!(self.cx.n(e), LetLocal(..)) || self.l.rec.me.as_ref().is_some_and(|m| m.x == e) { fail!("let", "a hoist") }
            if proof && self.cheap() && self.codes_in(&xs, &[b.0]).iter().zip(&sig.takes).any(|(&a, &t)| a && !t) {
            if self.cx.level(e) == 0 || !seen.insert(e) { continue }
            if self.cx.level(e) == 0 || !seen.insert(e) { continue }
            if self.l.rterms.contains_key(&name) { self.readable_code(&n, v, code) }
            if self.open.is_some() && { let c = level::item_mask(i).0; open_by_mark(c) && !sealed(c) && !env().casts.contains(&c) && !crate::table::has(i) || show(c).rsplit('.').next().unwrap().starts_with("_aux_") || crate::derive::element(c) } { continue }
            if self.open.is_some_and(|o| o.contains(&i)) { continue }
            if sig.params.iter().any(|p| p.plain) {
            if sig.res != Res::Pred { return None }
            if sigs::on() || proofs && crate::table::held() { if let Err(f) = attempt(|| self.held(item, &mut done)) { done.fail = Some(f) } }
            if takes[i] { r.push(Binder { mode: p.code_mode, name: p.code.clone(), var: self.v(xs[i], true), ty: self.local_ty(xs[i], true) }) }
            if x == NONE && stated.is_none() { stated = Some((levels.len(), shape.len())) }
            if x == NONE || !seen.insert(x) { continue }
            Kind::Def(v, _) | Kind::Opaque(v) => { self.cx.import(*v, &d.levels, &ls); }
            Kind::Ind(i) => for &k in &i.ctors { self.cx.import(decl(k).ty, &d.levels, &ls); },
            Kind::Thm(v) if proofs => { self.cx.import(*v, &d.levels, &ls); }
            let (aux, b) = (self.l.aux.len(), self.body(c, ls, &xs, r, sig.res));
            let (b, bs, f, m) = (self.value_at(c, ls, &xs), self.binders(&xs, &sig, &all, false), self.own_global(item, "code"), self.cx.mark());
            let (b, code) = match crate::clauses::body(self, item, sig, &xs, true) { Some(b) => (b, None), None => self.body(c, ls, &xs, r, sig.res) };
            let (c, ls) = self.own(item);
            let (c, ls) = t.own(item);
            let (e, u, n) = (self.l.o.call("El", "", &[f]), self.l.o.univ("0"), self.name(item, "form"));
            let (e, v, u) = (self.l.o.call("El", "", &[f]), self.l.o.new_var("out", 0), self.l.o.univ("0"));
            let (el, v) = (self.l.o.call("El", "", &[f]), self.l.o.blank());
            let (f, form) = (self.at_vars(f, &binders), self.form_ty(s, b));
            let (f, vs) = (self.var(x, false), ys.iter().map(|&y| self.var(y, false)).collect::<Vec<_>>());
            let (k, rest) = p.split_at(p.find(|c: char| !c.is_ascii_digit()).unwrap_or(p.len()));
            let (mut main, mut at) = (done.slots[0].clone(), (xs.clone(), r));
            let (result, bs, n) = (self.l.o.call("Coded", &l, &[f]), self.binders(&xs, &sig, &sig.coded_takes, true), self.name(item, "coded"));
            let (ty, mut v) = (t.cx.const_type(c, ls), t.cx.const_value(c, ls)?);
            let (u, v) = (self.local_ty(y, false), self.v(y, false));
            let (v, n) = (self.value_at(c, ls, &xs), done.slots.last().unwrap().name.clone());
            let (v, s) = (self.value_at(c, ls, &xs), self.own_shape(s, r));
            let (x, rest) = p.split_once(' ').unwrap();
            let (xs, m) = (t.open_sig(ty, &sig).0, t.cx.mark());
            let (xs, r) = self.open_sig(t, sig);
            let _d = crate::cases::Dearly::of(item);
            let a = self.cx.inst(a, &xs);
            let all: Vec<bool> = sig.params.iter().map(|p| matches!(p.kind, PK::Type { .. })).collect();
            let b = crate::rec::whole(self, a, 200_000);
            let b = t.value_at(c, ls, &xs);
            let bare = boxed(c).is_some_and(|b| b.ty != c && show(b.ty) != "Quiver.Hom");
            let class = self.unalias(p);
            let Const(c, ls) = self.cx.n(e) else { unreachable!() };
            let f = self.at_vars(f, &binders);
            let f = self.at_vars(f, &binders);
            let f = self.at_vars(f, &binders);
            let f = self.l.o.apps(f, &vs);
            let f = self.l.o.global(&name, &levels.join(", "));
            let f = self.own_global(item, "code");
            let f = self.own_global(item, "code");
            let f = self.own_global(item, "main");
            let free = t.line(&needs).is_empty();
            let g = self.first_tag(d);
            let h = self.at_vars(f, &bs);
            let item = self.l.item;
            let l = level::alevel(&mut self.cx, l);
            let levels = self.levels_over(&xs);
            let m = self.cx.mark();
            let main = self.codes_in(&xs, &terms);
            let mode = sig.mode(p, coded);
            let mut terms: Vec<A> = xs.iter().map(|&x| self.local_ty(x, false)).collect();
            let n = self.l.o.n(a);
            let n = self.l.o.n(x);
            let n = self.name(item, "form");
            let name = crate::rec::hoisted(self, a, &xs, &mut bs).unwrap_or_else(|| base::item_name(item, &format!("aux{}", self.l.aux.len() + 1)));
            let name = self.name(c, part);
            let needs = t.items_of(tr);
            let p = self.cx.apps(p, &xs);
            let p = self.cx.mk(Const(c, ls));
            let part = if self.sig(i).res == Res::Pred { "code" } else { "main" };
            let Pi(..) = t.cx.n(v) else { return None };
            let Pi(a, b) = self.cx.n(t) else { unreachable!() };
            let s = done.slots.last_mut().unwrap();
            let s = t.shape_of(b, Style::Native, false);
            let sig = t.sig(item);
            let Sort(l) = self.cx.n(r) else { unreachable!() };
            let t = if c == b.wrap { record(&mut self.l.o, &[out], &[x]) } else { let (f, rest) = (self.l.o.proj(x, "out"), xs[b.n + 1..].iter().map(|&y| self.var(y, false)).collect::<Vec<A>>()); self.l.o.apps(f, &rest) };
            let t = self.cx.const_type(c, ls);
            let t = self.cx.take(m);
            let tag = match p.kind { PK::Data => DATA, PK::Type { .. } => UNBUNDLED, PK::Proof(s) => proof_tag(if p.mode != Mode::Inst && sig.params.iter().any(|p| p.plain) { self.shape_of(a, Style::Native, false) } else { s }) };
            let tr = t.cx.take(m);
            let u = level::resolve(&mut self.cx, c, ls);
            let v = self.value_at(c, ls, &xs);
            let was = std::mem::replace(&mut self.l.in_proof, true);
            let was = std::mem::replace(&mut t.open, open);
            let x = self.cx.local(xs.len() as u32 + 1, a, tag);
            let x = self.name(named(x), "main");
            let x = self.var(xs[b.n], false);
            let y = self.fresh(t, d, g, &[x, *ys.last().unwrap_or(&x)]);
            r = self.l.o.mk(AN::Pi(Mode::Explicit, v, u, r));
            r.push(Binder { mode, name: p.name.clone(), var: self.v(xs[i], false), ty: self.local_ty(xs[i], false) });
            r.push(self.name(i, part));
            Res::Former => (self.ty(b), Some(self.code(b))),
            Res::Proof(s) => { let s = self.own_shape(s, r); (self.l.in_proof, self.l.split.whole) = (true, Some(b)); let t = self.check_repaired(b, r, s); let t = self.wrap(t); self.l.in_proof = false; (t, None) }
            Res::Proof(s) if crate::dec::sure_exact(c) => { let s = self.own_shape(s, r); (self.sure(b, r, s), None) }
            return done;
            return;
            return;
            s = s + "$g" + rest;
            self.cx.drop_to(m);
            self.decompile(&name, b, p, s);
            self.decompile(&name, v, r, s);
            self.l.aux.push(Slot { name, lean: String::new(), kind: "aux", levels, binders: bs, result, body: Body::Term(r), abbrev: false, instance: false, unfolding: line, mutual: 0 });
            self.l.dec.elim.later.push((name.clone(), a, p, s, bs.iter().map(|b| b.var).collect()));
            self.l.dec.elim.later.push((name.clone(), a, p, s, bs.iter().map(|b| b.var).collect()));
            self.l.dec.elim.missing = Some(self.l.vars.iter().filter(|(k, v)| k.1 && !vs.contains(v)).map(|x| *x.1).collect());
            self.l.dec.elim.top = Some((name.clone(), sig.clone(), xs.clone()));
            self.l.dec.opened = self.cx.shut_names(t);
            self.l.found.push(Slot { name, lean: String::new(), kind: "aux", levels, binders: bs, result, body: Body::Term(r), abbrev: false, instance: false, unfolding: vec![], mutual: 0 });
            self.l.in_proof = was;
            self.l.o.call(if plain { "Mere" } else { "Coded" }, &l, &[f])
            self.l.o.parts(n, |x| todo.push(x));
            self.l.o.parts(n, |y| todo.push(y));
            self.l.paths.theorem = true;
            t = b;
            t = self.cx.inst(b, &[y]);
            t.form_ty(s, b);
            t.l.in_proof = true;
            t.l.item = item;
            t.open = was;
            terms.extend(code);
            terms.push(b);
            terms.push(self.result(r, sig.res));
            xs.push(x);
            ys.push(self.l.o.global(&x, ""));
            ys.push(y);
            }
            }
            }
            }
            }
            }
            }
            } else {
            } else { b }
        !self.line(&items).is_empty()
        (done.slots[0].body, done.slots[0].kind) = (Body::Record(vec![("out".into(), v, ta)]), "data");
        (level::item_const(item).0, self.cx.levels(&own))
        (s.body, s.abbrev) = (Body::Term(coded), true);
        (s.body, s.abbrev, s.unfolding) = (Body::Term(b), abbrev || env().casts.contains(&c), line);
        (xs, r)
        // the levels in the order in which they come
        // the record and its field are one point of U
        crate::inst::forget(self)
        crate::inst::mark(self, item, &mut done.slots);
        crate::note::extra(self, item, &mut done.slots);
        done
        done.sig_needs = self.items_of(t);
        done.sig_needs.extend(needs);
        done.slots.extend(ways);
        done.slots.push(slot(name.clone(), if proof { "thm" } else { "def" }, binders.clone(), result, Body::Hole, false, vec![]));
        done.slots.splice(0..0, aux.into_iter().chain(found));
        f
        for &i in items {
        for &y in ys.iter().rev() {
        for (i, &x) in xs.iter().enumerate() {
        for (i, &x) in xs.iter().enumerate() {
        for (i, p) in sig.params.iter().enumerate().take(xs.len()) {
        for (k, p) in plain.iter().enumerate().rev() { if !xs.iter().any(|&x| self.is_plain(x) && self.cx.level(x) as usize == p.0 + 1) { r.remove(from + k); } }
        for (name, a, p, s, vs) in std::mem::take(&mut self.l.dec.elim.later) {
        for (part, more, result, body) in [("point", vec![Binder { mode: Mode::Explicit, name: "x".into(), var: x, ty: tw }], h, point), ("path", vec![], p, path)] {
        for _ in &xs { let Lam(_, b) = self.cx.n(v) else { return None }; v = b }
        for b in bs { let x = self.l.o.var(b.var); f = self.l.o.named(f, b.mode, &b.name, x) }
        for e in self.cx.needs(t).unfold {
        for p in &sig.params {
        for p in level::plain(level::item_mask(item).0) { text = text.replace(&format!("ml.Base.Prop.El (${} ", p.0), &format!("(${} ", p.0)).replace("hlevel ml.Base.Mere.props", "hlevel (ml.Base.Mere.Mere-prop, ml.Base.Mere.props)") }
        for p in parts {
        for t in std::mem::take(&mut self.l.sig_extra) { let r = self.items_of(t); done.extra_needs.extend(&r); done.sig_needs.extend(r) }
        for x in &t.line { if base::whole_path(x) { line.push(x.clone()) } else { line.extend(self.line(&[named(x)])) } }
        h
        h
        if !crate::cases::on() || !env().own_open.contains(&d.name) || self.open.is_none() { return None }
        if !proof {
        if !proof { let (v, main) = (self.value_at(c, ls, &xs), s.name.clone()); if let Some(s) = crate::wf::step_slot(self, item, &sig, &xs, v, r, &main) { self.l.aux.push(s) } }
        if !proof { let main = s.clone(); done.slots.extend(crate::clauses::to_brec(self, item, &sig, &xs, &main, r)) }
        if !proof { let v = self.value_at(c, ls, &xs); if !abbrev { self.l.rec.shut = self.l.shut_body; self.l.rec.opened = needs.iter().map(|&i| level::item_mask(i).0).collect() } self.readable(&name, v, r, sig.res, b, &sig, &xs); if sig.res == Res::Pred { self.plainly(&name, v, &line) } done.data_needs = needs }
        if !self.cx.shut_names(extra).is_empty() { fail!("seal", "a lemma") }
        if !self.fits_line(s, w) { return None }
        if !self.l.found.iter().any(|x| x.name == name) {
        if !self.takes_all() || !matches!(decl(c).kind, Kind::Def(..)) { return None }
        if abbrev && !line.is_empty() { eprintln!("twin: {} is open", show(item)); return None }
        if base::is_base(item) {
        if c != b.ty {
        if crate::names::CLOSED.load(std::sync::atomic::Ordering::Relaxed) && name.contains("-found_") { fail!("inst", "a lemma that no draft has") }
        if d.proj.is_some() && sig.res != Res::Pred && !crate::inst::has_slot(item) { return }
        if done.fail.is_none() && self.open.is_some() { self.found(&done.slots) }
        if done.fail.is_none() { match attempt(|| crate::dec_elim::slots(self, item)) { Ok(s) => done.slots.extend(s), Err(f) => done.fail = Some(f) } }
        if let (Some(s), true) = (self.pi_body(item), proofs) {
        if let Err(f) = attempt(|| self.slots(item, proofs, &mut done)) { done.fail = Some(f) }
        if let Res::Proof(s) = sig.res {
        if let Some(&h) = self.l.hoisted.get(&(r, p)) { return h }
        if let Some(&r) = KNOWN.lock().unwrap().get(&item) { return r }
        if let Some((b, line)) = if proof && base::valueless(item) { self.twin_body(item, &sig, &xs, false) } else { None } { let s = &mut done.slots[0]; (s.body, s.unfolding) = (Body::Term(b), line); return }
        if let Some(b) = boxed(c) { return self.box_slots(b, c, ls, &xs, done) }
        if let Some(c) = cell { let _ = c.set(Box::new(r.clone())); }
        if let Some(code) = code {
        if let Some(r) = cell.and_then(|c| c.get()) { return (**r).clone() }
        if let Some(row) = crate::note::row(c).filter(|r| !r.never) { done.slots = crate::note::slots(self, item, row); return }
        if let Some(s) = crate::dec_arith::ruleset(self, item) { done.slots.push(s); return }
        if let Some(x) = by_cases { self.l.rterms.insert(name.clone(), x.1); } else if let (Res::Proof(s), true) = (sig.res, was == b) {
        if levels.len() > stated.unwrap().0 { fail!("inst", "a lemma") }
        if line.is_empty() { return r }
        if matches!(d.kind, Kind::Ind(_) | Kind::Ctor { .. } | Kind::Rec(_)) {
        if proof && (!proofs || crate::table::present(&name)) { return }
        if proofs && crate::table::held() && crate::table::has(item) { if let Err(f) = attempt(|| self.held(item, &mut done)) { done.fail = Some(f) } }
        if self.l.aux.len() != aux { fail!("inst", "a lemma") }
        if self.l.rec.on && !self.l.shut_body && self.cx.shut_names(extra).iter().any(|&c| sealed(c)) { fail!("seal", "a hoist") }
        if self.l.shut_body && self.cx.shut_names(extra).iter().any(|&c| sealed(c)) { self.cx.push(t); return r }
        if self.l.sites.frozen { fail!("inst", "a hoist") }
        if sig.res == Res::Former {
        if sig.res == Res::Pred && light(c) {
        if sig.res == Res::Pred && sig.form {
        if tag == DATA { return self.ty(a) }
        if tag > 1 { return self.form_ty(tag - 2, a) }
        if text.contains([' ', '$']) { return Some((self.twin_text(&text, xs), line)) }
        if u.uniform || sig.res != Res::Pred || xs.len() != sig.params.len() || u.item == self.l.item { return None }
        items.retain(|&i| !open_by_mark(level::item_const(i).0));
        items.retain(|&i| !open_by_mark(level::item_const(i).0));
        KNOWN.lock().unwrap().insert(item, r);
        let (a, tag) = (self.cx.local_type(x), self.cx.tag(x));
        let (aux, found) = (std::mem::take(&mut self.l.aux), std::mem::take(&mut self.l.found));
        let (b, code) = match by_cases.map(|x| x.0).or_else(|| crate::clauses::body(self, item, &sig, &xs, false)) { Some(b) => (b, None), None => {
        let (b, line) = self.twin_body(item, &sig, &xs, abbrev).inspect(|_| { self.l.rterms.remove(&done.slots[0].name); }).unwrap_or((b, line));
        let (blank, xo) = (o.blank(), o.proj(xv, "out"));
        let (c, ls) = self.own(item);
        let (c, ls) = self.own(item);
        let (code, inj, into) = (o.app(code, xo), o.apps(inj, &[xo, yo, pv]), record(o, &[out], &[zv]));
        let (code, inj, labels) = (o.lam(x, code), o.lams(&[x, y, p], inj), [o.sym("code"), o.sym("inj")]);
        let (d, ls) = (decl(c), self.cx.ls(ls));
        let (f, a) = (self.cx.mk(Const(c, ls)), self.value_at(c, ls, xs));
        let (f, xs) = self.cx.spine(p);
        let (g, into) = (o.named(g, Mode::Implicit, "B", tw), o.lam(z, into));
        let (g, t, mut v) = (self.global(&u, part), self.cx.const_type(c, ls), self.cx.const_value(c, ls)?);
        let (h, u) = (o.call("H", &l, &[uw, xv, ua, xo]), o.global("U", &l));
        let (l, tw, ta, ca) = (self.alev(a), self.ty(w), self.ty(a), self.code(a));
        let (like, cw, ca) = (s.clone(), self.code(w), self.code(a));
        let (m, aux) = (self.cx.mark(), self.l.aux.len());
        let (mut r, plain) = (level::level_params(self.l.item), level::plain(level::item_mask(self.l.item).0));
        let (mut s, mut ys) = (format!("c{}", parts.next().unwrap()), vec![]);
        let (mut t, mut ys) = (a, vec![]);
        let (mut todo, mut seen, mut stated): (Vec<A>, Set<A>, _) = (bs.iter().map(|b| b.ty).chain([result, NONE, r]).rev().collect(), Set::default(), None);
        let (mut xs, mut todo, mut seen) = (vec![], vec![a, p], Set::default());
        let (mut xs, mut todo, mut seen) = (vec![], vec![a, p], Set::default());
        let (n, l) = (self.name(item, part), level::level_params(item).join(", "));
        let (out, m) = (self.l.o.sym("out"), self.cx.mark());
        let (own, mut levels, mut shape): (_, Vec<String>, String) = (level::level_params(self.l.item), vec![], bs.iter().filter(|b| b.mode != Mode::Explicit).map(|b| &*b.name).collect());
        let (point, path) = (o.call("Box-H", &l, &[&args[..], &[xv]].concat()), o.call("Box-path", &l, &args));
        let (proof, levels) = (matches!(sig.res, Res::Proof(_)), level::level_params(item));
        let (u, sig) = self.use_sig(c, ls);
        let (uw, ua) = (o.call("U-mk", &l, &[tw, cw]), o.call("U-mk", &l, &[ta, ca]));
        let (was, b) = (b, if proof { crate::clauses::nat_eq(self, item, r, b) } else { b });
        let (xo, yo, code, inj) = (o.proj(xv, "out"), o.proj(yv, "out"), o.proj(ca, "code"), o.proj(ca, "inj"));
        let (xs, r) = self.open_sig(t, &sig);
        let [v, x, y, p, z] = ["out", "x", "y", "p", "z"].map(|n| o.new_var(n, depth + (n.as_bytes()[0] == b'y') as u32 + 2 * (n == "p") as u32 + 3 * (n == "z") as u32));
        let [xv, yv, pv, zv] = [x, y, p, z].map(|v| o.var(v));
        let abbrev = !proof && self.open.is_some_and(|o| o.contains(&item));
        let all: Vec<bool> = sig.params.iter().map(|p| matches!(p.kind, PK::Type { .. })).collect();
        let args = [tw, ta, ca, o.lam(x, xo), into, o.lams(&[x, blank], xv), o.lams(&[z, blank], zv), o.proj(cw, "inj")];
        let b = if boxes() && matches!(res, Res::Proof(_)) && !matches!(decl(c).kind, Kind::Thm(_)) { crate::seal::inside(&mut self.cx, decl(c).module, b, r) } else { b };
        let b = self.value_at(c, ls, xs);
        let binders = self.binders(&xs, &sig, &sig.takes, false);
        let by_cases = if proof { crate::clauses::eq_def(self, item, &sig, &xs, r).or_else(|| crate::wf::eq_def(self, item, &sig, &xs, r)).or_else(|| crate::wf::eq_by_cases(self, item, &sig, &xs, r)) } else { None };
        let ca = { let u = self.l.o.call("Coded", &l, &[ta]); self.l.o.mk(AN::Ann(u, ca)) };
        let cell = TAKES.get(item as usize).filter(|_| matches!(decl(item).kind, Kind::Thm(_)));
        let coded = record(o, &labels, &[code, inj]);
        let codes = self.codes_in(&xs, &[&tys[..], &[result, r]].concat());
        let codes = self.codes_in(&xs, &[&tys[..], &[result, r]].concat());
        let Const(c, ls) = self.cx.n(f) else { return None };
        let d = decl(c);
        let d = decl(level::item_mask(item).0);
        let depth = xs.len() as u32 * 2 + 4;
        let extra = self.cx.take(m);
        let extra = self.cx.take(m);
        let f = self.l.o.global(&name, &levels.join(", "));
        let free = self.l.o.variables(terms);
        let from = r.len() - plain.len();
        let g = o.global("Id-cong", &format!("{l}, {l}"));
        let g = o.named(g, Mode::Implicit, "A₁", ta);
        let h = if self.open.is_none() { self.l.o.mk(AN::Ann(result, r)) } else {
        let h = self.at_vars(f, &bs);
        let h = shape.bytes().fold(self.hash(whole) ^ module.wrapping_mul(0x9e3779b97f4a7c15), |h, b| (h ^ b as u64).wrapping_mul(0x100000001b3));
        let inj = o.apps(g, &[into, inj]);
        let l = if plain { self.plain_sort(x) } else { l };
        let l = level::alevel(&mut self.cx, l);
        let line = if abbrev { vec![] } else { self.line(&needs) };
        let line = self.line(&items);
        let m = self.cx.mark();
        let m = self.cx.mark();
        let m = self.cx.mark();
        let module = decl(level::item_mask(self.l.item).0).module as u64;
        let mut bs = vec![];
        let mut bs: Vec<Binder> = vec![];
        let mut done = Done::default();
        let mut end = p;
        let mut items = self.items_of(t);
        let mut items = self.items_of(t);
        let mut line = vec![];
        let mut parts = text.split('$');
        let mut r = if code {
        let mut r = vec![];
        let mut r = vec![];
        let mut r = vec![];
        let mut seen = Set::default();
        let mut text = t.labels.join(",");
        let mut todo: Vec<A> = slots.iter().filter(|s| !s.lean.is_empty()).flat_map(|s| s.binders.iter().map(|b| b.ty).chain([s.result])).collect();
        let mut xs = vec![];
        let name = crate::names::names().found(format!("{}-found_{:08x}", base::item_name(class, "form"), h >> 32));
        let name = self.name(item, part);
        let needs = self.items_of(t);
        let needs = self.items_of(t);
        let o = &mut self.l.o;
        let o = &mut self.l.o;
        let open = self.open;
        let own = level::own_levels(&mut self.cx, item);
        let p = self.l.o.call("Path", &up, &[u, uw, ua]);
        let part = if sig.res == Res::Pred { "code" } else { "main" };
        let plain = self.is_plain(x);
        let r = attempt(|| {
        let r = r.unwrap_or_else(|f| std::panic::panic_any(f));
        let r = self.aside(|t| {
        let r = self.cx.inst(t, &xs);
        let record = |o: &mut Out, ls: &[Sym], xs: &[A]| { let (l, x) = (o.list(ls), o.list(xs)); o.mk(AN::Record(l, x)) };
        let result = self.form_ty(s, p);
        let result = self.form_ty(s, p);
        let result = self.result(r, sig.res);
        let s = &mut done.slots[0];
        let s = &mut done.slots[0];
        let s = done.slots.last_mut().unwrap();
        let s = self.cx.infer(w);
        let s = self.pi_body(u.item)?;
        let sig = self.sig(item);
        let slot = |name: String, kind, binders, result, body, abbrev, unfolding| Slot { name, lean: show(c).into(), kind, levels: levels.clone(), binders, result, body, abbrev, instance: false, unfolding, mutual: 0 };
        let Some(class) = self.cx.head_const(end) else { fail!("inst", "a lemma") };
        let Some(v) = crate::wf::whole_cases(self, c, ls).or_else(|| self.cx.const_value(c, ls)) else { fail!("axiom", "{}", show(c)) };
        let Sort(l) = self.cx.n(t) else { unreachable!() };
        let t = base::twin(item)?;
        let t = self.cx.const_type(c, ls);
        let t = self.cx.take(m);
        let t = self.cx.take(m);
        let t = self.cx.take(m);
        let tys: Vec<A> = xs.iter().map(|&x| self.local_ty(x, false)).collect();
        let tys: Vec<A> = xs.iter().map(|&x| self.local_ty(x, false)).collect();
        let up = self.alev(s);
        let w = self.cx.apps(f, xs);
        let w = self.cx.inst(v, &xs);
        let was = self.open.take();
        let ways = crate::derive::ways(self, item);
        let whole = self.cx.bind(Pi, &xs, p);
        let ys: Vec<A> = xs.iter().zip(&sig.params).filter(|x| x.1.mode == Mode::Explicit).map(|x| self.var(*x.0, false)).collect();
        match &d.kind {
        match (res, self.cx.n(r)) {
        match res {
        r
        r
        r
        r
        r
        r
        r
        r.sort();
        self.cx.begin(200_000_000);
        self.cx.beta(v, xs)
        self.cx.import(d.ty, &d.levels, &ls);
        self.cx.k.minimize = true;
        self.cx.named.clear();
        self.cx.naming = false;
        self.cx.naming = true;
        self.l = State::default();
        self.l.hoisted.insert((r, p), h);
        self.l.item = item;
        self.l.o.global(&n, &l)
        self.l.o.levels = crate::names::levels(item);
        self.l.o.raw(&s, &ys)
        self.l.rec.xs = xs.clone();
        self.l.shut_body = sealed(c);
        self.l.sig_extra.push(extra);
        self.l.types.5 = done.slots.iter().filter(|s| s.lean.is_empty()).map(|s| s.name.clone()).collect();
        self.name_binders(item, proofs);
        self.open = was;
        self.readable_sig(&name, |t| (t.binders(&xs, &sig, &sig.takes, false), t.result(r, sig.res)));
        shape.truncate(stated.unwrap().1);
        Some((self.l.o.call(&t.labels[0], "", &ys), line))
        Some((self.telescope(g, t, &sig, &all, &xs, false).0, s, w))
        static KNOWN: std::sync::LazyLock<std::sync::Mutex<Map<ItemId, Option<Sh>>>> = std::sync::LazyLock::new(Default::default);
        todo.extend(self.l.rec.sigs.values().flat_map(|s| s.0.iter().copied().chain([s.1])));
        todo.sort(); todo.dedup();
        while let Pi(_, b) = self.cx.n(end) { end = b }
        while let Pi(d, b) = self.cx.n(t) {
        while let Some(a) = todo.pop() {
        while let Some(e) = todo.pop() {
        while let Some(e) = todo.pop() {
        while let Some(x) = todo.pop() {
        xs.iter().map(|&x| self.cx.tag(x) == UNBUNDLED && free.contains(&self.v(x, true))).collect()
        xs.sort_by_key(|&x| self.cx.level(x));
        xs.sort_by_key(|&x| self.cx.level(x));
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        } else { self.l.o.univ(&l) };
        } };
        }).unwrap_or(None);
        });
        };
    /// A boxed type is a record of one field, with the code of its field; its casts are the constructor and the projection.
    /// A long proof of a class in a statement, which no look-up finds, is a lemma. Its name goes by what it states, so a module has it once.
    /// A proof r of p that stands in data, and whose check needs t.
    /// A twin given as text: whole paths, $k for the parameter k, and $X for Lean's constant X, up to a space.
    /// For each x: does its code stand in the terms?
    /// Opens the telescope of the type t, from level 1.
    /// p is such a predicate at all its arguments: the part at them, the shape and the body.
    /// The AnTT type of a local; for an unbundled type, of its carrier or of its code.
    /// The body as terms: the main one, and the code of a type.
    /// The head at the variables of its telescope.
    /// The item is an open predicate of a client whose body is a Π: the body's shape. It has the parts "lam" and "app", from that shape to El and back.
    /// The item's levels, without those of propositions that are no types among xs.
    /// The item's own constant, as a use names it.
    /// The library's function at the explicit arguments, unless the item is open and the function is not.
    /// The names for an unfolding line.
    /// The slots of an item. proofs: theorems' bodies too.
    fn body(&mut self, c: Name, ls: Ls, xs: &[E], r: E, res: Res) -> (A, Option<A>) {
    fn box_slots(&mut self, b: Boxed, c: Name, ls: Ls, xs: &[E], done: &mut Done) {
    fn found(&mut self, slots: &[Slot]) {
    fn found_lemma(&mut self, r: A, a: E, p: E, s: Sh) -> A {
    fn name_binders(&mut self, item: ItemId, proofs: bool) {
    fn slots(&mut self, item: ItemId, proofs: bool, done: &mut Done) {
    fn twin_body(&mut self, item: ItemId, sig: &Sig, xs: &[E], abbrev: bool) -> Option<(A, Vec<String>)> {
    fn twin_text(&mut self, text: &str, xs: &[E]) -> A {
    fn value_at(&mut self, c: Name, ls: Ls, xs: &[E]) -> E {
    pub extra_needs: Vec<ItemId>, pub fail: Option<Fail> }
    pub fn at_vars(&mut self, mut f: A, bs: &[Binder]) -> A {
    pub fn binders(&mut self, xs: &[E], sig: &Sig, takes: &[bool], coded: bool) -> Vec<Binder> {
    pub fn body_takes(&mut self, item: ItemId, sig: &Sig) -> (Vec<bool>, Vec<bool>) {
    pub fn codes_in(&mut self, xs: &[E], terms: &[A]) -> Vec<bool> {
    pub fn hoist(&mut self, r: A, a: E, p: E, s: Sh, t: T) -> A {
    pub fn is_hoisted(&mut self, t: T) -> bool {
    pub fn items_of(&mut self, t: T) -> Vec<ItemId> {
    pub fn levels_over(&self, xs: &[E]) -> Vec<String> {
    pub fn line(&mut self, items: &[ItemId]) -> Vec<String> {
    pub fn local_ty(&mut self, x: E, code: bool) -> A {
    pub fn open_sig(&mut self, mut t: E, sig: &Sig) -> (Vec<E>, E) {
    pub fn own(&mut self, item: ItemId) -> (Name, Ls) {
    pub fn own_global(&mut self, item: ItemId, part: &'static str) -> A {
    pub fn pi_body(&mut self, item: ItemId) -> Option<Sh> {
    pub fn result(&mut self, r: E, res: Res) -> A {
    pub fn step_at(&mut self, p: E, part: &'static str) -> Option<(A, Sh, E)> {
    pub fn translate(&mut self, item: ItemId, proofs: bool) -> Done {
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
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
#[path = "sigs.rs"]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! Translates an item (level.rs) into AnTT declarations (out.rs's slots).
/// It unfolds everywhere by Lean's marks.
/// The codes that a theorem's proof names.
impl Tr {
pub fn open_by_mark(c: Name) -> bool { marked(decl(c)) }
pub mod sigs;
pub struct Done { pub slots: Vec<Slot>, pub sig_needs: Vec<ItemId>, pub data_needs: Vec<ItemId>, /// of hoisted proofs' statements
static TAKES: std::sync::LazyLock<Vec<std::sync::OnceLock<Box<(Vec<bool>, Vec<bool>)>>>> = std::sync::LazyLock::new(|| env().names.iter().map(|_| Default::default()).collect());
use crate::base;
use crate::env::*;
use crate::fail;
use crate::kernel::{boxed, boxes, Boxed, T};
use crate::level::{self, ItemId};
use crate::out::*;
use crate::sig::*;
use crate::term::{N::*, *};
use crate::tr::*;
use crate::util::*;
}
