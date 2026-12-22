












                        if sh[i] == b'h' { continue }
                        let x = p.kid(k, i + 1);
                        match *m { None => p.term(x, ARG), Some((m, l)) => { let (a, b) = Self::brackets(m); p.put(a); p.put(p.text(l)); p.put(" = "); p.term(x, TOP); p.put(b) } }
                        match xs.get(i + 1) { Some(h) if sh[i + 1] == b'h' && &**h != "_" => { p.put("("); p.put(x); p.put(" → "); p.put(h); p.put(")") } _ => p.put(x) }
                        p.gap();
                        p.put(" ");
                    _ => {}
                    for (i, m) in ms.iter().rev().enumerate() {
                    for (i, x) in xs.iter().enumerate() {
                    h = self.kid(h, 0);
                    if !self.in_place(h) || !matches!(self.node(h), AN::App(..)) { break }
                    if p.has_lets(j) || !p.in_place(x) || !matches!(p.node(x), AN::TLam(..)) { break }
                    j = x;
                    let AN::TLam(v, _, b) = p.node(j) else { unreachable!() };
                    let s = if p.uses_var(b, v) { p.fresh_var(v) } else { "_".into() };
                    let sh = sh.as_bytes();
                    let x = p.kid(j, 1);
                    old.push(p.set(v, s));
                    p.global(c);
                    p.head(p.kid(k, 0));
                    p.put(" ("); p.put(&s); p.put(" : "); p.term(p.kid(j, 0), TOP); p.put(")");
                    p.put(" ↦ ")
                    Some(AN::Ann(..)) if i == 0 && !typed && self.o.is_optional(key.node) => continue,
                    Some(AN::Let(..)) if i == 1 && typed => self.keys[x as usize].typed = true,
                    Some(AN::Proj(..) | AN::Elim(..)) if i == 0 => self.keys[x as usize].typed = true,
                    xs.push(self.kid(h, 1));
                    }
                    }
                &s.binders[..]
                // If antt can't infer the term's type, the stated type must mean the same at each use, so none of its variables may be bound again.
                else { p.put(". "); p.body(j, x, TOP) }
                for &c in self.list(cs) { ks.push(self.visit(c, true, 0)) }
                for &m in self.list(ms) { ks.push(self.visit(m, false, 0)) }
                for &x in xs.iter().rev() { ks.push(self.visit(x, false, 0)) }
                for (i, &l) in p.list(ls).iter().enumerate() { if i > 0 { p.put(";") } p.gap(); p.put(p.text(l)); p.put(" = "); p.term(p.kid(k, i), TOP) }
                for i in 1..=m { p.gap(); p.term(p.kid(k, i), ARG) }
                for i in m + 1..key.n as usize { p.gap(); if i > m + 1 { p.put("| ") } p.term(p.kid(k, i), TOP) }
                for x in p.unfolds[&u].clone().iter() { p.gap(); p.put(x); p.uses.insert(x.clone()); }
                if !p.has_lets(j) && p.in_place(x) && matches!(p.node(x), AN::Lam(..)) { p.lams(x, p.lam_run(x), |p, xs| { for x in xs { p.put(" "); p.put(x) } p.put(". ") }) }
                if g == "_" || g == self.own { pin = PINNED }
                if g == "_" || l.is_empty() && crate::names::is_ctor(g) { 0 } else { both }
                if let (Some(t), 0) = (states, i.flags & TYPED) { let fv = self.info[&t].fv; if self.meets(fv, &self.hidden) { states = None } else { self.leaned.push(fv) } }
                if let Some(&k) = self.memo.get(&(a, home)) { return k }
                if m > 1.5 && (m - 1.0) * size > COST + 4.0 * m { bound = true; typed = true; written = h }
                if marks { self.put(marks_of(s)) }
                if matches!(self.o.n(h), AN::Global(g, _) if plain(self.text(g))) { ms.fill(None) }
                if p.share && p.s.len() - p.line > p.indent && !p.s.ends_with('(') { p.newline() }
                if p.typed(t) { p.put(" : "); p.term(p.kid(k, 2), TOP) }
                if proof { self.put("λ "); self.put(&names[k]); self.put(".") } else { self.put("("); self.put(&names[k]); self.put(" : "); self.term(self.kid(chain[k], 0), TOP); self.put(") →") }
                if t != 0 { self.put(" : "); self.term(t, TOP) }
                if x & ATOM != 0 { continue }
                let (g, l) = (self.text(g), self.text(l));
                let (m, size) = (key.wanted / h, self.info[&key.node].size as f64);
                let (mark, mut old, mut j) = (p.trail.len(), vec![], k);
                let (mut h, mut ms) = (key.node, vec![]);
                let (mut h, mut xs) = (a, vec![]);
                let (mut h, mut xs) = (k, vec![]);
                let (r, s) = (self.visit(l[0], false, 0), self.visit(l[1], false, 0));
                let (sh, AN::Global(c, _)) = (self.text(sh), self.o.n(c)) else { crate::fail!("print", "a case has no constructor") };
                let b = self.kid(k, 0);
                let b = self.under(v, k, |p| p.visit(b, false, 0));
                let b = self.under(v, k, |p| p.visit(b, lams > 1, lams.saturating_sub(1)));
                let bare = self.bound(x) || matches!(self.node(x), AN::Var(_) | AN::Proj(..));
                let e = self.visit(e, false, 0);
                let h = self.keys[key.home as usize].written;
                let l = self.list(l);
                let m = p.list(ms).len();
                let mark = p.trail.len();
                let mark = p.trail.len();
                let mark = p.trail.len();
                let mut ks = vec![self.visit(h, true, 0)];
                let mut ks = vec![self.visit(x, false, 0)];
                let old = vec![p.set(v, s)];
                let old = vec![p.set(v, s)];
                let s = if p.uses_var(p.list(l)[2], v) { p.fresh_var(v) } else { "_".into() };
                let s = p.fresh("a".into(), false);
                let s = p.fresh_var(v);
                let t = if self.typed(t) { Some(self.visit(t, false, 0)) } else { None };
                let t = self.keys[l as usize].states;
                let t = self.under(v, k, |p| p.visit(l[2], false, 0));
                let x = if self.free(l) && !l.starts_with(|c: char| c.is_ascii_digit()) { let l: Rc<str> = l.as_str().into(); self.take(l.clone(), l) } else { let x = self.fresh_var(*v); self.put(" as "); self.put(&x); x };
                let x = p.kid(j, 1);
                let x = self.kid(k, 0);
                let x = self.kids[x];
                let x = self.visit(l[3], false, 0);
                loop {
                loop {
                loop { match self.o.n(h) { AN::App(f, _) => { ms.push(None); h = f } AN::Named(f, m, l, _) => { ms.push(Some((m, l))); h = f } _ => break } }
                match n {
                match t { Some(t) => self.close(k, &[e, b, t]), None => self.close(k, &[e, b]) }
                old.push(self.set(x.0, names[k].clone()));
                p.body(k, p.kid(k, 0), TOP)
                p.body(k, p.kid(k, 1), TOP);
                p.body(k, p.kid(k, 2), TOP);
                p.gap(); p.put("[");
                p.put(" = "); p.term(p.kid(k, 0), TOP); p.put(" in"); p.gap();
                p.put(" ]")
                p.put(" in"); p.gap();
                p.put(")"); p.gap(); p.term(p.kid(k, 3), ARG)
                p.put("coe "); p.term(p.kid(k, 0), ARG); p.put(" "); p.term(p.kid(k, 1), ARG); p.put(" (");
                p.put("elim "); p.term(p.kid(k, 0), ARG); p.put(" as");
                p.put("let "); p.put(&s);
                p.put("let "); p.put(&s); p.put(" : "); p.term(p.kid(k, 0), TOP); p.put(" = "); p.term(p.kid(k, 1), TOP); p.put(" in "); p.put(&s);
                p.put("record {");
                p.put("unfold");
                p.put("λ");
                p.put(&s); p.put(". ");
                p.put(if key.n == 0 { "}" } else { " }" })
                p.release(mark)
                p.unset(old); p.release(mark)
                p.unset(old); p.release(mark)
                p.unset(old); p.release(mark);
                self.close(k, &[b])
                self.close(k, &[r, s, t, x])
                self.close(k, &ks)
                self.close(k, &ks)
                self.gap();
                self.globals.insert(g);
                self.indent = pad + 2; self.newline(); self.indent = pad + 6;
                self.indent = pad + 2; self.newline(); self.indent = pad + 6;
                self.keys[x as usize].wanted += written;
                self.lams(b, sh.len(), |p, xs| {
                self.name.insert(*v, x);
                self.paren(!bare, |p| p.term(x, TOP));
                self.paren(prec > APP, |p| {
                self.paren(prec > APP, |p| { p.head(h); for &x in &xs { p.gap(); p.term(x, ARG) } })
                self.put(" : "); self.root(*t, TOP, SIG_TREE);
                self.put(" = "); self.put_node(l, TOP)
                self.put("."); self.put(self.text(l))
                self.put("pub "); self.put(&head);
                self.put("pub "); self.put(l);
                self.put(c); self.put(" : "); self.ctor_type(*t);
                self.put_lets(chain[k]);
                size = (g.len() + if l.is_empty() { 0 } else { l.len() + 3 }) as u32;
                states = states.filter(|t| self.info[t].flags & PINNED == 0 && self.in_scope(self.info[t].fv, h.0.max(self.wall.0)));
                while let AN::App(f, x) | AN::Named(f, _, _, x) = self.o.n(h) { xs.push(x); h = f }
                xs.reverse();
                }
                }
                }
                })
                })
            *self.count.get_mut(&b).unwrap() -= 1;
            _ => true,
            _ => unreachable!(),
            _ => unreachable!(),
            _ => unreachable!(),
            _ => {}
            AN::Ann(..) => self.paren(prec > TOP, |p| {
            AN::Ann(..) if !key.typed && self.o.is_optional(key.node) => self.term(self.kid(k, 1), prec),
            AN::Ann(t, e) => { kid!(t, 16); kid!(e, 0); both }
            AN::Ann(t, e) => { let t = self.visit(t, false, 0); let e = self.visit(e, false, 0); self.close(k, &[t, e]) }
            AN::Ann(t, e) if self.o.is_optional(a) => { let i = self.info(t); (fv, pin) = (i.fv, i.flags & PINNED); kid!(e, 0); TYPED }
            AN::App(..) => {
            AN::App(f, x) => { let f = self.visit(f, !self.may_bind_head(f), 0); let x = self.visit(x, false, 0); self.close(k, &[f, x]) }
            AN::App(f, x) => { let i = kid!(f, 2); kid!(x, 0); if i & INFER != 0 { both } else { 0 } }
            AN::Case(_, sh, b) => { let n = self.text(sh).len(); let b = self.visit(b, n > 0, n); self.close(k, &[b]) }
            AN::Case(c, _, b) => { let i = self.info(c); size = i.size; kid!(b, 2); 0 }
            AN::Case(c, sh, _) => {
            AN::Coe(_, l) => self.uses_var(self.list(l)[2], v),
            AN::Coe(v, l) => self.paren(prec > APP, |p| {
            AN::Coe(v, l) => {
            AN::Coe(v, l) => { let l = self.list(l); kid!(l[0], 10); kid!(l[1], 0); under!(v, l[2], 0); kid!(l[3], 0); both }
            AN::Dim(d) => self.put(if d == 0 { "0" } else { "1" }),
            AN::Elim(_, ms, _) => self.paren(prec > TOP, |p| {
            AN::Elim(x, ms, cs) => {
            AN::Elim(x, ms, cs) => { kid!(x, 16); for &m in self.list(ms) { kid!(m, 2); } for &c in self.list(cs) { kid!(c, 3); } both }
            AN::Global(g, l) => {
            AN::Global(g, l) => { let l = self.text(l); if l.is_empty() || self.inside.contains(self.text(g)) { self.global(g) } else { self.paren(prec > APP, |p| { p.global(g); p.put(" {"); p.put(l); p.put("}") }) } }
            AN::Lam(..) => self.paren(prec > TOP, |p| p.lams(k, p.lam_run(k), |p, xs| { p.put("λ"); for x in xs { p.put(" "); p.put(x) } p.put(". ") })),
            AN::Lam(_, b) | AN::Pi(_, _, b) | AN::Sigma(_, _, b) | AN::TLam(_, _, b) => self.uses_var(b, v),
            AN::Lam(v, b) => {
            AN::Lam(v, b) => { under!(v, b, 6); 0 }
            AN::Let(v, t, ..) => self.paren(prec > TOP, |p| {
            AN::Let(v, t, e, b) => {
            AN::Let(v, t, e, b) => { if self.typed(t) { kid!(t, 3); } kid!(e, 12); under!(v, b, 0) & both }
            AN::Named(..) => {
            AN::Named(..) => {
            AN::Named(f, _, l, x) => { let i = kid!(f, 6 + self.text(l).len() as u32); kid!(x, 0); if i & INFER != 0 { both } else { 0 } }
            AN::Nat(_) | AN::Dim(_) => { size = 2; 0 }
            AN::Nat(n) => self.put(&self.o.nats[n as usize].to_string()),
            AN::Pi(v, _, b) => self.paren(prec > ARROW, |p| p.binder(k, v, b, " →", TIMES, TOP)),
            AN::Pi(v, t, b) | AN::Sigma(v, t, b) => { let i = kid!(t, 8); let j = under!(v, b, 0); if i & j & INFER != 0 { both } else { 0 } }
            AN::Pi(v, t, b) | AN::Sigma(v, t, b) | AN::TLam(v, t, b) => { let t = self.visit(t, false, 0); let b = self.under(v, k, |p| p.visit(b, false, 0)); self.close(k, &[t, b]) }
            AN::Proj(_, l) => {
            AN::Proj(x, _) => { let x = self.visit(x, false, 0); self.close(k, &[x]) }
            AN::Proj(x, l) => { kid!(x, 2 + self.text(l).len() as u32); both }
            AN::Record(_, xs) | AN::Tuple(xs) => { let ks: Vec<u32> = self.list(xs).iter().map(|&x| self.visit(x, false, 0)).collect(); self.close(k, &ks) }
            AN::Record(ls, _) => self.paren(prec > APP, |p| {
            AN::Record(ls, xs) => { for (&l, &x) in self.list(ls).iter().zip(self.list(xs)) { kid!(x, 5 + self.text(l).len() as u32); } size = size.saturating_add(10); 0 }
            AN::Sigma(v, _, b) => self.paren(prec > TIMES, |p| p.binder(k, v, b, " ×", APP, APP)),
            AN::TLam(..) => self.paren(prec > TOP, |p| {
            AN::TLam(v, t, b) => { kid!(t, 8); under!(v, b, 2) & both }
            AN::Tuple(_) => { self.put("("); for i in 0..key.n as usize { if i > 0 { self.put(","); self.gap() } self.term(self.kid(k, i), TOP) } self.put(")") }
            AN::Tuple(xs) => { for &x in self.list(xs) { kid!(x, 2); } 0 }
            AN::Unfold(_, e) => { let e = self.walled(k, |p| p.visit(e, false, 0)); self.close(k, &[e]) }
            AN::Unfold(k, e) => { let i = kid!(e, 0); if self.unfold_names(k).is_empty() { i & !PINNED } else { size = size.saturating_add(20); 0 } }
            AN::Unfold(u, _) => self.paren(prec > TOP, |p| {
            AN::Univ(l) => { let l = self.text(l); self.paren(prec > APP, |p| { p.put("Type "); p.paren(l.contains(' '), |p| p.put(l)) }) }
            AN::Univ(l) => { size = 5 + self.text(l).len() as u32; both }
            AN::Var(v) => { fv = self.cell(v, 0); size = 2; both }
            AN::Var(v) => { let Some(s) = self.name.get(&v).cloned() else { crate::fail!("unbound", "the variable {} is not bound", self.text(self.o.vars[v as usize].hint)) }; self.put(&s) }
            Body::Data { ctors, .. } => for (c, t) in ctors {
            Body::Data { ctors, .. } => { self.inside.insert(&s.name); for c in ctors { self.info(c.1); self.globals.insert(&c.0); } }
            Body::Hole => {}
            Body::Record(fs) => for (l, v, t) in fs {
            Body::Record(fs) => for f in fs { self.info(f.2); },
            Body::Term(t) => { self.info(*t); }
            e.body = p.take_text();
            env: Map::default(), level: 0, wall: (0, 0), stamp: 0, stamps: 0, homes: vec![], share: false,
            for (i, x) in self.kids_of(k).enumerate() {
            for (k, x) in bs.iter().enumerate() {
            for (x, s) in bs[i..j].iter().zip(names) { self.name.insert(x.var, s); }
            home = if h.0 > self.wall.0 { h.1 } else { self.wall.1 };
            i = j;
            if !inline {
            if !s.unfolding.is_empty() { p.put("unfolding"); p.indent = 4; for u in &s.unfolding { p.gap(); p.put(u); p.uses.insert(u.clone()); } p.indent = 0; p.newline() }
            if !self.env.get(&v).map_or(self.name.contains_key(&v), |e| e.0 <= level) { return false }
            if !self.leaned.iter().any(|&s| self.meets(s, &self.hidden)) { break x }
            if !self.leaned.iter().any(|&s| self.meets(s, &self.hidden)) { break }
            if !self.uses_var(b, v) { self.root(a, TIMES + 1, u32::MAX); self.put(" →"); self.gap(); continue }
            if *c == 0 { self.live.remove(&s); }
            if bound && key.states != 0 && key.states & ATOM == 0 { self.keys[key.states as usize].wanted += written }
            if i > 0 { self.gap() }
            if k & ATOM != 0 || !stated.insert(k) { continue }
            if key.bound && key.states != 0 { todo.push(key.states) }
            if key.may_bind && key.wanted > 0.0 {
            if let AN::Ann(..) = self.node(l) { self.put(" : "); self.term(self.kid(l, 0), TOP); self.put(" = "); self.term(self.kid(l, 1), TOP) } else {
            if proof && !late.is_empty() { self.lets.insert(last, std::mem::take(&mut late)); self.put_lets(last) }
            if proof { e.term = self.take_text(); e.term_uses = self.take_uses(own) } else { e.sig = self.take_text(); e.uses = self.take_uses(own) }
            if proof { self.indent = 2; self.put(&lhs_of(&head)); self.put(" = ") }
            if self.free(&s) && !crate::names::is_global(&s) { return self.take(stem, s.into()) }
            if self.s.len() - self.line > self.indent && !self.s.ends_with('(') { self.newline() }
            if states == Some(NONE) { (states, never) = (None, true) }
            if t != NONE { self.info(t); }
            if thm { e.kind = "thm"; e.uses = p.take_uses(&own) }
            if thm { e.term = p.take_text(); e.term_uses = p.take_uses(&own); return e }
            k = self.kid(k, 0);
            keys: vec![], kids: vec![], post: vec![], memo: Map::default(), lets: Map::default(), letname: Map::default(),
            kk.written = written; kk.bound = bound; kk.typed = typed;
            let (b, mut j) = (&bs[i], i + 1);
            let (b, s) = self.trail.pop().unwrap();
            let (l, r) = Self::brackets(b.mode);
            let (mark, mut old) = (self.trail.len(), vec![]);
            let (mut bound, mut typed) = (false, key.typed);
            let (v, rest) = self.cells[s as usize];
            let AN::Lam(v, b) = self.node(k) else { crate::fail!("print", "a case has fewer λs than its shape has letters") };
            let c = self.live.get_mut(&s).unwrap(); *c -= 1;
            let fv = self.info(b.ty).fv;
            let h = self.home(i.fv);
            let i = self.info(e);
            let k = self.new_key(a, 0, false);
            let k = self.new_key(NONE, 0, false);
            let k = self.post[j];
            let key = self.keys[k as usize];
            let key = self.keys[k as usize];
            let kk = &mut self.keys[k as usize];
            let l = self.lets[&k][i];
            let last = chain[bs.len()];
            let mut e = Emitted { name: s.name.clone(), lean: s.lean.clone(), kind: "thm", ..Default::default() };
            let mut written = key.wanted;
            let n = if k == 0 || key.node == NONE { None } else { Some(self.o.n(key.node)) };
            let names: Vec<Rc<str>> = bs[i..j].iter().map(|x| self.fixed(&x.name)).collect();
            let s = format!("{stem}{sep}{}", n.max(1));
            let s = self.fresh(stem.clone(), true);
            let s = self.fresh_var(v);
            let s: Rc<str> = if self.uses_var(b, v) { self.fresh_var(v) } else { "_".into() };
            let skip = (!key.typed && self.o.is_optional(key.node)) as usize;
            let thm = matches!(s.kind, "thm" | "aux");
            let x = self.visit(a, false, 0);
            let x = self.visit_both(&bs, r, b);
            n += 1;
            name: Map::default(), live: Map::default(), count: Map::default(), stems: Map::default(), trail: vec![], uses: Set::default(), inside: Set::default(), s: String::new(), line: 0, indent: 4, own: "", hidden: Set::default(), leaned: vec![] }
            names.push(s.clone()); ks.push((k, v, s));
            None => {
            old.push(self.set(v, s));
            p.both(s, *b, &declared(s), &mut e);
            p.clause(&lhs_of(s), *t);
            return e;
            return i;
            s = rest;
            self.close(k, &[x]);
            self.close(k, &[x]);
            self.info.insert(a, i);
            self.keys.clear(); self.kids.clear(); self.post.clear(); self.memo.clear(); self.lets.clear(); self.letname.clear(); self.leaned.clear();
            self.keys.clear(); self.kids.clear(); self.post.clear(); self.memo.clear(); self.lets.clear(); self.letname.clear(); self.leaned.clear();
            self.letname.insert(l, s);
            self.put(" in");
            self.put("("); self.put(&s); self.put(" : "); self.root(a, TOP, u32::MAX); self.put(") →"); self.gap();
            self.put("let "); self.put(&s);
            self.put(&names.join(" ")); self.put(" : "); self.root(b.ty, TOP, SIG_TREE); self.put(r);
            self.put(l);
            self.put_lets(0);
            self.stamps += 1; self.stamp = self.stamps; self.level = 0; self.wall = (0, 0);
            self.stamps += 1; self.stamp = self.stamps; self.level = 0; self.wall = (0, 0);
            self.term(self.kid(last, proof as usize), TOP);
            self.unset(old); self.release(mark);
            Some((w, n)) => { self.put("pub "); self.put(w); self.put(" "); self.put(&head); if n > 0 { self.put(" "); self.binders(&s.binders[..n]) } &s.binders[n..] }
            states = mark;
            t = b;
            todo.extend(self.kids_of(k).skip(skip).map(|i| self.kids[i]));
            total += written * (4 + 4 * key.n) as f64;
            while j < bs.len() && bs[j].mode == b.mode && bs[j].ty == b.ty && !bs[i..j].iter().any(|x| self.has(fv, x.var)) { j += 1 }
            }
            }
            }
            }
            }
            }
            }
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
            }),
            }),
            }),
            }),
            }),
            }),
            },
            },
        !matches!(self.o.n(h), AN::Global(g, _) if self.text(g) == "◌≡◌")
        *self.count.entry(stem.clone()).or_insert(0) += 1;
        *self.live.entry(s.clone()).or_insert(0) += 1;
        // A variable that its scope doesn't name gets no name, so no stated type may name it.
        // The lets that only the proof needs come after all binders.
        Body::Hole => {}
        Body::Record(_) | Body::Data { .. } => { e.kind = "data"; if own.len() > 1 { e.names = own.clone() } }
        Body::Term(t) => {
        c
        false
        false
        for &k in &self.post { let key = &self.keys[k as usize]; if key.bound { self.lets.entry(key.home).or_default().push(k) } }
        for (j, v, s) in ks { old.push(self.set(v, s)); self.put_lets(j) }
        for _ in &bs { chain.push(self.kid(*chain.last().unwrap(), 1)) }
        for _ in 0..n {
        for b in &s.binders { self.info(b.ty); }
        for h in &homes { if let Some(l) = self.lets.get_mut(h) { late.extend(l.iter().filter(|k| !stated.contains(k))); l.retain(|k| stated.contains(k)); if l.is_empty() { self.lets.remove(h); } } }
        for i in 0..n {
        for j in (0..self.post.len()).rev() {
        for l in &s.levels { let l: Rc<str> = l.as_str().into(); self.take(l.clone(), l); }
        for l in levels { let l: Rc<str> = l.as_str().into(); self.take(l.clone(), l); }
        for proof in [false, true] {
        for u in &s.unfolding { self.globals.insert(u); }
        for u in us { let m = module_of(u); if m == "Prim" { continue } if !first { o.push(',') } first = false; o.push('['); quote(u, &mut o); o.push(','); quote(&m, &mut o); o.push(']') }
        for x in r.iter() { self.unfolded.insert(x.clone()); }
        for x in ss { p.survey(x) }
        i
        if !numbered && self.free(&stem) { return self.take(stem.clone(), stem) }
        if !rest.is_empty() { self.binders(rest); self.put(" →"); self.gap() }
        if !s.binders.is_empty() { self.binders(&s.binders); self.put(" →"); self.gap() }
        if !s.levels.is_empty() { self.put(" {"); self.put(&s.levels.join(" ")); self.put("}") }
        if !self.has(s, v) { return s }
        if !self.has_lets(k) { return self.term(b, prec) }
        if !self.uses_var(b, v) { self.term(self.kid(k, 0), left + 1); self.put(op); self.gap(); return self.body(k, self.kid(k, 1), right) }
        if a == 0 { return b }
        if a == b || b == 0 { return a }
        if c == n { self.cells.push((v, rest)) }
        if h.0 == self.stamp { return (h.1, h.2) }
        if k & ATOM != 0 { return self.put_atom(k & !ATOM, prec) }
        if k == 0 { let x = self.kid(k, 0); return self.body(k, x, prec) }
        if let (Some(t), true) = (states, may_bind) { self.keys[k as usize].states = self.visit(t, false, 0) }
        if let AN::Unfold(k, e) = n { if self.unfolds[&k].is_empty() { return self.visit(e, inline, lams) } }
        if let Some(&i) = self.info.get(&a) { return i }
        if let Some(&r) = self.unions.get(&key) { return r }
        if let Some((t, e)) = self.marked(a) {
        if let Some(r) = self.unfolds.get(&k) { return r.clone() }
        if matches!(self.o.n(f), AN::App(..)) { return false }
        if old.is_some() || self.name.contains_key(&v) { self.hidden.insert(v); }
        if p.info(*b).size > BODY_TREE / 2 {
        if params.is_none() { return }
        if s == 0 { return (0, 0) }
        if self.atom(a) { return a | ATOM }
        if self.bound(k) { let s = self.letname[&k].clone(); return self.put(&s) }
        if self.globals.contains(s) || self.unfolded.contains(s) { crate::fail!("name-clash", "the binder {s} hides a global") }
        if self.in_place(h) && matches!(self.node(h), AN::Lam(..) | AN::Tuple(_) | AN::Record(..)) { crate::fail!("print", "antt can't infer the type of an application's head") }
        if self.keys.len() > 200_000_000 { crate::fail!("too-large", "the term has too many parts to print") }
        if self.share && !inline { self.memo.insert((a, home), k); }
        if self.share {
        if total > LIMIT { crate::fail!("too-large", "the text would have about {total:.0} characters") }
        if w == v { return r }
        k
        key.kids = self.kids.len() as u32; key.n = kids.len() as u32;
        let ((v, x), (w, y)) = (self.cells[a as usize], self.cells[b as usize]);
        let (homes, mut late): (Vec<u32>, Vec<u32>) = ([0].into_iter().chain(chain[..bs.len()].iter().copied()).collect(), vec![]);
        let (mark, a) = self.marked(a).map_or((None, a), |(t, e)| (Some(t), e));
        let (mark, mut ks, mut names) = (self.trail.len(), vec![], vec![]);
        let (mark, mut old) = (self.trail.len(), vec![]);
        let (mut bs, mut r, mut b): (Vec<(V, A)>, A, A) = (s.binders[from..].iter().map(|x| (x.var, x.ty)).collect(), s.result, b);
        let (mut fv, mut size, mut pin) = (0u32, 0u32, 0u8);
        let (mut home, mut states, mut never) = (0, None, false);
        let (mut n, mut j) = (1, self.kid(k, 0));
        let (mut stated, mut todo): (Set<u32>, Vec<u32>) = (Set::default(), chain.iter().map(|&k| self.kid(k, 0)).collect());
        let (old, stamp) = (self.env.insert(v, (if named { self.level } else { u32::MAX }, k)), self.stamp);
        let (v, rest) = self.cells[s as usize];
        let (w, r) = self.cells[s as usize];
        let both = INFER | TYPED;
        let c = *self.celltab.entry((v, rest)).or_insert(n);
        let e = self.env.get(&v).copied().unwrap_or((0, 0));
        let f = self.marked(f).map_or(f, |m| m.1);
        let first = loop {
        let flags = match self.o.n(a) {
        let from = s.binders.iter().rposition(|b| b.mode != Mode::Explicit).map_or(0, |k| k + 1);
        let h = self.homes[s as usize];
        let h = self.o.vars[v as usize].hint;
        let head = if levels.is_empty() { s.name.clone() } else { format!("{} {{{}}}", s.name, levels.join(" ")) };
        let head = Slot { binders: s.binders[..from].to_vec(), ..s.clone() };
        let i = Info { fv, size, flags: flags | pin };
        let i = self.info[&a];
        let k = self.new_key(a, home, may_bind);
        let k = self.new_key(NONE, 0, false);
        let key = &mut self.keys[k as usize];
        let key = (a.min(b), a.max(b));
        let key = self.keys[k as usize];
        let levels = &s.levels;
        let mark = self.trail.len();
        let mark = self.trail.len();
        let mark = self.trail.len();
        let may_bind = self.share && !inline && !never && (i.flags & TYPED != 0 || states.is_some()) && i.flags & PINNED == 0 && i.size >= if i.flags & INFER != 0 { SHARE } else { SHARE_TYPED };
        let mut chain = vec![first];
        let mut first = true;
        let mut h = f;
        let mut i = 0;
        let mut n = self.count.get(&stem).copied().unwrap_or(0) + numbered as u32;
        let mut old = vec![];
        let mut p = Printer::new(o, opts);
        let mut total = 0.0;
        let mut v: Vec<String> = self.uses.drain().filter(|x| x != "_" && !own.contains(x)).collect();
        let n = self.cells.len() as u32;
        let n = self.o.n(a);
        let named = match self.keys[k as usize].node { NONE => true, a => match self.o.n(a) {
        let names: Vec<Rc<str>> = bs.iter().map(|x| if x.0 == 0 { "_".into() } else { self.fresh_var(x.0) }).collect();
        let old = std::mem::replace(&mut self.wall, (self.level, k));
        let old = vec![self.set(v, s)];
        let params = match &s.body { Body::Record(_) => Some(("record", s.binders.len())), Body::Data { params, .. } => Some(("data", *params)), _ => None };
        let r = f(self);
        let r = f(self);
        let r = if e.0 == self.level { e } else { let r = self.home(rest); if r.0 > e.0 { r } else { e } };
        let r = if v == w { let r = self.union(x, y); self.cell(v, r) } else if v > w { let r = self.union(x, b); self.cell(v, r) } else { let r = self.union(a, y); self.cell(w, r) };
        let r = Rc::new(if k == OPTIONAL { vec![] } else { (self.opts.unfold)(k) });
        let r = self.remove(r, v);
        let rest = match params {
        let s = self.fresh_var(v);
        let s: Rc<str> = s.into();
        let sep = if stem.ends_with(|c: char| c.is_ascii_digit()) { "_" } else { "" };
        let size = self.info(a).size;
        let Some((&(v, t), rest)) = bs.split_first() else { let (r, b) = (self.visit(r, false, 0), self.visit(b, false, 0)); return self.close(k, &[r, b]) };
        let Some(n) = self.lets.get(&k).map(|l| l.len()) else { return };
        let stem = match self.stems.get(&h) { Some(b) => b.clone(), None => { let b: Rc<str> = crate::names::names().param(self.text(h)).into(); self.stems.insert(h, b.clone()); b } };
        let stem: Rc<str> = "s".into();
        let t = self.visit(t, false, 0);
        let x = self.under(v, k, |p| p.visit_both(rest, r, b));
        loop {
        loop {
        macro_rules! kid { ($x:expr, $more:expr) => {{ let i = self.info($x); fv = self.union(fv, i.fv); size = size.saturating_add(i.size).saturating_add($more); pin |= i.flags & PINNED; i.flags }}; }
        macro_rules! under { ($v:expr, $x:expr, $more:expr) => {{ let i = self.info($x); let f = self.remove(i.fv, $v); fv = self.union(fv, f); size = size.saturating_add(i.size).saturating_add($more); pin |= i.flags & PINNED; i.flags }}; }
        match &s.body {
        match &s.body {
        match c { '"' => o.push_str("\\\""), '\\' => o.push_str("\\\\"), '\n' => o.push_str("\\n"), c if (c as u32) < 32 => write!(o, "\\u{:04x}", c as u32).unwrap(), c => o.push(c) }
        match n {
        match old { Some(e) => { self.env.insert(v, e); } None => { self.env.remove(&v); } }
        match self.o.n(a) {
        match self.o.n(a) { AN::Unfold(INLINE, e) => Some((NONE, e)), AN::Ann(t, e) => if let AN::Unfold(STATED, e) = self.o.n(e) { Some((t, e)) } else { None }, _ => None }
        match self.o.n(key.node) {
        n
        o.push(']');
        o.push_str(k);
        p.indent = 2; p.newline();
        p.sig(s, 2, false);
        pattern(self, &names);
        Printer { o, opts, info: Map::default(), cells: vec![(0, 0)], celltab: Map::default(), unions: Map::default(), unfolds: Map::default(), globals: Set::default(), unfolded: Set::default(),
        r
        r
        r
        r
        r
        s
        self.body(k, self.kid(k, 1), right);
        self.cell(w, r)
        self.close(k, &[t, x])
        self.decide();
        self.decide();
        self.fresh(stem, false)
        self.globals.insert(&s.name);
        self.homes.resize(self.cells.len(), (u32::MAX, 0, 0));
        self.homes.resize(self.cells.len(), (u32::MAX, 0, 0));
        self.homes[s as usize] = (self.stamp, r.0, r.1);
        self.indent = 2;
        self.indent = 4;
        self.indent = pad + 4;
        self.info(s.result);
        self.info.insert(a, i);
        self.keys.len() as u32 - 1
        self.keys.push(Key { node, home, kids: 0, n: 0, wanted: 0.0, written: 0.0, may_bind, bound: false, typed: false, states: 0 });
        self.keys[0].wanted = 1.0;
        self.kids.extend_from_slice(kids);
        self.level += 1;
        self.level += 1; self.stamps += 1;
        self.level -= 1; self.stamp = stamp;
        self.newline();
        self.own = &s.name;
        self.paren(prec > TOP, |p| { p.put_lets(k); p.term(b, TOP) });
        self.post.push(k);
        self.put(" : ");
        self.put(" : ");
        self.put(" where");
        self.put("("); self.put(&s); self.put(" : "); self.term(self.kid(k, 0), TOP); self.put(")"); self.put(op); self.gap();
        self.put(lhs); self.put(" = ");
        self.put(marks_of(s)); self.put("pub "); self.put(&s.name);
        self.put_node(k, prec)
        self.release(mark)
        self.release(mark);
        self.root(s.result, TOP, SIG_TREE);
        self.root(t, TOP, BODY_TREE)
        self.root(t, TOP, u32::MAX);
        self.share = size > tree;
        self.share = true;
        self.sig_head(&head);
        self.stamp = self.stamps;
        self.take(s.clone(), s)
        self.term(0, prec)
        self.term(h, if matches!(self.node(h), AN::Coe(..)) { ARG } else { APP })
        self.term(k, TOP);
        self.trail.push((stem, s.clone()));
        self.unfolds.insert(k, r.clone());
        self.unions.insert(key, r);
        self.unset(old); self.release(mark)
        self.unset(old); self.release(mark)
        self.unset(old); self.release(mark)
        self.wall = old; self.level -= 1;
        text.push_str(&p.take_text());
        true
        uses.extend(p.take_uses(&own));
        v
        v.sort();
        while i < bs.len() {
        while let (AN::Pi(v, t, u), AN::Lam(w, c)) = (self.o.n(r), self.o.n(b)) { if v != w { break } bs.push((v, t)); (r, b) = (u, c) }
        while let AN::App(g, x) | AN::Named(g, _, _, x) = self.o.n(h) { if matches!(self.o.n(self.marked(x).map_or(x, |m| m.1)), AN::Lam(..) | AN::TLam(..)) { return false } h = g }
        while let AN::Pi(v, a, b) = self.o.n(t) {
        while let Some(k) = todo.pop() {
        while s != 0 {
        while s != 0 { let (v, rest) = self.cells[s as usize]; if vs.contains(&v) { return true } s = rest }
        while s != 0 { let (w, r) = self.cells[s as usize]; if w <= v { return w == v } s = r }
        while self.in_place(j) && matches!(self.node(j), AN::Lam(..)) { n += 1; j = self.kid(j, 0) }
        while self.trail.len() > mark {
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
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
        };
        };
        };
    /// A chain of keys. Each has a binder's type and the next key, and the last has the result r and the proof b.
    /// A constructor's type, which may have no let.
    /// A definition's clause is in body, and a theorem's in term.
    /// A set of variables is an index into cells: a shared list, the greatest variable first. 0 is the empty set.
    /// A theorem's signature up to the end of its binders.
    /// All names that a data type or a mutual block declares.
    /// An entry of homes holds only in the scope whose stamp it has.
    /// An optional type must be written.
    /// Are the variables of the set s bound at this level or above?
    /// Binders side by side. Those of one mode and type share their brackets. Their names stay until the caller releases them.
    /// Decides what is bound, parents before children.
    /// Finds the info of the slot's terms, and the globals in them.
    /// hidden: the variables that are bound again in their own scope. leaned: the variables of the types stated for terms whose type antt can't infer.
    /// How many λs stand side by side from k on.
    /// How often the text mentions it, and how often it is written out.
    /// Its parts are kids[kids..kids + n].
    /// May a let bind f, the head of an application?
    /// Prints a theorem so that its statement and proof begin with the same binders and lets, which antt's kernel then reads and types once.
    /// Prints a, sharing its parts if it is larger than `tree`.
    /// Prints n λs from k on: `pattern` writes their names, and the lets and the body follow.
    /// The body of a binder k, behind the lets that stand there.
    /// The data types being declared, which are written without levels in their own declaration.
    /// The globals in the slot's terms, and those that its Unfolds name. No binder may hide them.
    /// The globals that sig and body mention, and those that term mentions: sorted, and without the slot's own names.
    /// The key of a, here. inline: it must print in place. lams: so many λs at its head belong to a case's pattern.
    /// The key of the type that its let states, or 0.
    /// The keys of the term that is printed. post has them with parts first, and lets has the bound ones by their homes.
    /// The lets of a scope. Their names stay until the caller releases them.
    /// The level and the key of each variable's binder, and of the innermost Unfold, out of which no let moves.
    /// The level and the key of the innermost binder of a variable in the set s.
    /// The name of a signature's binder. Named arguments mention it, so it can't change.
    /// The names for Unfold(k, e). With none, e prints alone.
    /// The names in scope: of each variable, how often each is taken, how many come from each stem, and the stem for each hint.
    /// The signature, or the whole of a data type or record, at this indentation. marks: with abbrev or unfoldable in front.
    /// The text, and where its last line starts.
    cells: Vec<(V, u32)>, celltab: Map<(V, u32), u32>, unions: Map<(u32, u32), u32>,
    e
    e.uses = p.take_uses(&own);
    Emitted { name: ss[0].name.clone(), lean: ss[0].lean.clone(), kind: "text", sig: text, uses, names: own, ..Default::default() }
    env: Map<V, (u32, u32)>, level: u32, wall: (u32, u32),
    fn atom(&self, a: A) -> bool { matches!(self.o.n(a), AN::Var(_) | AN::Global(..) | AN::Univ(_) | AN::Nat(_) | AN::Dim(_)) }
    fn binder(&mut self, k: u32, v: V, b: A, op: &str, left: Prec, right: Prec) {
    fn binders(&mut self, bs: &[Binder]) {
    fn body(&mut self, k: u32, b: u32, prec: Prec) {
    fn both(&mut self, s: &Slot, b: A, own: &[String], e: &mut Emitted) {
    fn bound(&self, k: u32) -> bool { k & ATOM == 0 && self.keys[k as usize].bound }
    fn brackets(m: Mode) -> (&'static str, &'static str) { match m { Mode::Explicit => ("(", ")"), Mode::Implicit => ("{", "}"), Mode::Inst => ("⦃", "⦄") } }
    fn cell(&mut self, v: V, rest: u32) -> u32 {
    fn clause(&mut self, lhs: &str, t: A) {
    fn close(&mut self, k: u32, kids: &[u32]) -> u32 {
    fn ctor_type(&mut self, mut t: A) {
    fn decide(&mut self) {
    fn fixed(&mut self, s: &str) -> Rc<str> {
    fn free(&self, s: &str) -> bool { !self.live.contains_key(s) && !self.globals.contains(s) && !self.unfolded.contains(s) }
    fn fresh(&mut self, stem: Rc<str>, numbered: bool) -> Rc<str> {
    fn fresh_var(&mut self, v: V) -> Rc<str> {
    fn gap(&mut self) { if self.s.len() - self.line > WIDTH { self.newline() } else { self.s.push(' ') } }
    fn global(&mut self, g: Sym) { let g = self.text(g); let n = if g.starts_with("ℤ.") { "ℤ" } else { g }; if !self.uses.contains(n) { self.uses.insert(n.into()); } self.put(g) }
    fn has(&self, mut s: u32, v: V) -> bool {
    fn has_lets(&self, k: u32) -> bool { self.lets.contains_key(&k) }
    fn head(&mut self, h: u32) {
    fn home(&mut self, s: u32) -> (u32, u32) {
    fn in_place(&self, k: u32) -> bool { k & ATOM == 0 && !self.keys[k as usize].bound }
    fn in_scope(&self, mut s: u32, level: u32) -> bool {
    fn info(&mut self, a: A) -> Info {
    fn kid(&self, k: u32, i: usize) -> u32 { self.kids[self.keys[k as usize].kids as usize + i] }
    fn kids_of(&self, k: u32) -> std::ops::Range<usize> { let k = &self.keys[k as usize]; k.kids as usize..(k.kids + k.n) as usize }
    fn lam_run(&self, k: u32) -> usize {
    fn lams(&mut self, mut k: u32, n: usize, pattern: impl FnOnce(&mut Self, &[Rc<str>])) {
    fn list(&self, l: List) -> &'a [u32] { &self.o.lists[l as usize] }
    fn marked(&self, a: A) -> Option<(A, A)> {
    fn may_bind_head(&self, f: A) -> bool {
    fn meets(&self, mut s: u32, vs: &Set<V>) -> bool {
    fn new(o: &'a Out, opts: &'a Opts<'a>) -> Self {
    fn new_key(&mut self, node: A, home: u32, may_bind: bool) -> u32 {
    fn newline(&mut self) { while self.s.ends_with(' ') { self.s.pop(); } self.s.push('\n'); self.line = self.s.len(); for _ in 0..self.indent { self.s.push(' ') } }
    fn node(&self, k: u32) -> AN { if k & ATOM != 0 { self.o.n(k & !ATOM) } else { self.o.n(self.keys[k as usize].node) } }
    fn paren(&mut self, on: bool, f: impl FnOnce(&mut Self)) { if on { self.s.push('(') } f(self); if on { self.s.push(')') } }
    fn put(&mut self, s: &str) { self.s.push_str(s) }
    fn put_atom(&mut self, a: A, prec: Prec) {
    fn put_lets(&mut self, k: u32) {
    fn put_node(&mut self, k: u32, prec: Prec) {
    fn release(&mut self, mark: usize) {
    fn remove(&mut self, s: u32, v: V) -> u32 {
    fn root(&mut self, a: A, prec: Prec, tree: u32) {
    fn set(&mut self, v: V, s: Rc<str>) -> (V, Option<Rc<str>>) { (v, self.name.insert(v, s)) }
    fn sig(&mut self, s: &Slot, pad: usize, marks: bool) {
    fn sig_head(&mut self, s: &Slot) {
    fn survey(&mut self, s: &'a Slot) {
    fn take(&mut self, stem: Rc<str>, s: Rc<str>) -> Rc<str> {
    fn take_text(&mut self) -> String { self.line = 0; std::mem::take(&mut self.s) }
    fn take_uses(&mut self, own: &[String]) -> Vec<String> {
    fn term(&mut self, k: u32, prec: Prec) {
    fn text(&self, s: Sym) -> &'a str { self.o.text(s) }
    fn typed(&self, t: A) -> bool { !matches!(self.o.n(t), AN::Global(g, _) if self.text(g) == "_") }
    fn under<T>(&mut self, v: V, k: u32, f: impl FnOnce(&mut Self) -> T) -> T {
    fn unfold_names(&mut self, k: u32) -> Rc<Vec<String>> {
    fn union(&mut self, a: u32, b: u32) -> u32 {
    fn unset(&mut self, old: Vec<(V, Option<Rc<str>>)>) { for (v, s) in old.into_iter().rev() { match s { Some(s) => { self.name.insert(v, s); } None => { self.name.remove(&v); } } } }
    fn uses_var(&self, b: A, v: V) -> bool { self.has(self.info[&b].fv, v) }
    fn visit(&mut self, a: A, inline: bool, lams: usize) -> u32 {
    fn visit_both(&mut self, bs: &[(V, A)], r: A, b: A) -> u32 {
    fn walled<T>(&mut self, k: u32, f: impl FnOnce(&mut Self) -> T) -> T {
    for (k, us) in [(",\"uses\":[", &e.uses), (",\"term_uses\":[", &e.term_uses)] {
    for (k, v) in [("{\"name\":", &*e.name), (",\"lean\":", &e.lean), (",\"kind\":", e.kind), (",\"sig\":", &e.sig), (",\"body\":", &e.body)] { o.push_str(k); quote(v, &mut o) }
    for b in &s.binders { match b.mode { Mode::Explicit => write!(o, " {}", b.name), Mode::Implicit => write!(o, " {{{}}}", b.name), Mode::Inst => write!(o, " ⦃{}⦄", b.name) }.unwrap() }
    for c in s.chars() {
    for s in ss {
    globals: Set<&'a str>, unfolded: Set<String>,
    hidden: Set<V>, leaned: Vec<u32>,
    if !e.names.is_empty() { o.push_str(",\"names\":["); for (i, n) in e.names.iter().enumerate() { if i > 0 { o.push(',') } quote(n, &mut o) } o.push(']') }
    if !e.term.is_empty() { o.push_str(",\"term\":"); quote(&e.term, &mut o) }
    if let (Body::Term(b), true) = (&s.body, s.abbrev && s.unfolding.is_empty() && matches!(s.kind, "thm" | "aux")) {
    if let Body::Data { ctors, .. } = &s.body { v.extend(ctors.iter().map(|c| c.0.clone())) }
    if s.abbrev { if s.unfolding.is_empty() { "abbrev " } else { "unfoldable abbrev " } } else if matches!(s.kind, "thm" | "aux" | "opaque") { "" } else { "unfoldable " }
    indent: usize, own: &'a str,
    info: Map<A, Info>,
    inside: Set<&'a str>,
    keys: Vec<Key>, kids: Vec<u32>, post: Vec<u32>, memo: Map<(A, u32), u32>, lets: Map<u32, Vec<u32>>, letname: Map<u32, Rc<str>>,
    kids: u32, n: u32,
    let (mut text, mut uses) = (String::from("mutual"), vec![]);
    let explicit = plain(&s.name).then(|| { let mut s = s.clone(); for b in &mut s.binders { b.mode = Mode::Explicit } s });
    let mut e = Emitted { name: s.name.clone(), lean: s.lean.clone(), kind: s.kind, sig: p.take_text(), ..Default::default() };
    let mut o = s.name.clone();
    let mut o = String::with_capacity(e.sig.len() + e.body.len() + e.term.len() + 300);
    let mut p = Printer::new(o, opts);
    let mut v = vec![s.name.clone()];
    let own = declared(s);
    let own: Vec<String> = ss.iter().flat_map(|s| declared(s)).collect();
    let s = explicit.as_ref().unwrap_or(s);
    match &s.body {
    may_bind: bool, bound: bool,
    name: Map<V, Rc<str>>, live: Map<Rc<str>, u32>, count: Map<Rc<str>, u32>, stems: Map<Sym, Rc<str>>, trail: Vec<(Rc<str>, Rc<str>)>,
    name: String, lean: String, kind: &'static str,
    names: Vec<String>,
    node: A, home: u32,
    o
    o
    o.push('"')
    o.push('"');
    o.push('}');
    o: &'a Out, opts: &'a Opts<'a>,
    p.sig(s, 0, true);
    p.survey(s);
    pub fn new(unfold: &'a dyn Fn(u32) -> Vec<String>) -> Self { Opts { unfold } }
    pub sig: String, body: String, pub term: String,
    s: String, line: usize,
    share: bool,
    stamp: u32, stamps: u32, homes: Vec<(u32, u32, u32)>,
    states: u32,
    typed: bool,
    unfold: &'a dyn Fn(u32) -> Vec<String>,
    unfolds: Map<u32, Rc<Vec<String>>>,
    uses.sort(); uses.dedup();
    uses: Set<String>,
    uses: Vec<String>, term_uses: Vec<String>,
    v
    wanted: f64, written: f64,
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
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
#[derive(Clone, Copy)]
#[derive(Default)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! In a large term, a part that would print several times is bound by a let where that saves text, right under the binder of its innermost variable.
//! The last step: writes out.rs's slots as AnTT text, and each as a line of JSON for the drafts.
/// A body, or a part of a signature, of at most so many characters is printed with nothing shared.
/// A line breaks at the first gap after so many bytes.
/// A mutual block of types, as one slot of kind "text".
/// A node at one place: under `home`, the key of the binder where a let for it would stand. Key 0 is the root, above the term that is printed.
/// A number with this bit set isn't a key. Its other bits are the node of a term without parts.
/// A text longer than this is a failure.
/// antt infers the term's type, or a let can state it.
/// antt infers the term's type.
/// fv is the set of free variables, and size an estimate of the characters with nothing shared.
/// The least size of a shared term, and of one whose let must state its type.
/// The slot's line of JSON. module_of gives the module of a global. Those of Prim need no import, so they are left out.
/// The term has a _ or the slot's own name in it, so it prints where it stands.
/// The theorems whose arguments are all written as explicit.
/// What a let costs, in characters.
const ATOM: u32 = 1 << 31;
const BODY_TREE: u32 = 300;
const COST: f64 = 14.0;
const INFER: u8 = 1;
const LIMIT: f64 = 3e8;
const PINNED: u8 = 4;
const SHARE: u32 = 12;
const SHARE_TYPED: u32 = 60;
const SIG_TREE: u32 = 3000;
const TOP: Prec = 0; const ARROW: Prec = 1; const TIMES: Prec = 14; const APP: Prec = 9000; const ARG: Prec = 9001;
const TYPED: u8 = 2;
const WIDTH: usize = 110;
fn declared(s: &Slot) -> Vec<String> {
fn lhs_of(s: &Slot) -> String {
fn marks_of(s: &Slot) -> &'static str {
fn plain(name: &str) -> bool { PLAIN.get().is_some_and(|p| p.contains(name)) }
fn quote(s: &str, o: &mut String) {
impl<'a> Opts<'a> {
impl<'a> Printer<'a> {
pub fn emit(o: &Out, s: &Slot, opts: &Opts) -> Emitted {
pub fn emit_mutual(o: &Out, ss: &[&Slot], opts: &Opts) -> Emitted {
pub fn json(e: &Emitted, module_of: &dyn Fn(&str) -> String) -> String {
pub static PLAIN: std::sync::OnceLock<Set<String>> = std::sync::OnceLock::new();
pub struct Emitted {
pub struct Opts<'a> {
struct Info { fv: u32, size: u32, flags: u8 }
struct Key {
struct Printer<'a> {
type Prec = u16;
use crate::out::*;
use crate::util::*;
use std::fmt::Write;
use std::rc::Rc;
}
}
}
}
}
}
}
}
}
}
}
}
}
