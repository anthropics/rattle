





                                    let t = self.tele(g).unwrap();
                                    let tys: Vec<Option<A>> = t.places[p.places[i]].doms.iter().map(|d| d.filter(|_| typed).and_then(|j| p.places.iter().position(|&q| q == j as usize)).filter(|&k| xs[k].0 == Mode::Implicit).map(|k| xs[k].2)).collect();
                                    self.lam(x.2, &tys, tells)
                                Do::Blank => { let b = self.o.global("_", ""); self.site(a, b, true) }
                                Do::Check => self.go(x.2, true),
                                Do::Infer => self.go(x.2, false),
                                Do::Lam(tells, typed) => {
                                Do::Omit => { if x.0 == Mode::Inst { let r = self.found(x.2).unwrap(); for n in r.iter() { match n.strip_prefix('\0') { Some(v) => { self.wanted.insert(v.parse().unwrap()); } None => match n.strip_prefix('\u{1}') { Some(l) => self.want(l.parse().unwrap()), None => { self.inst.insert(n.clone()); } } } } } continue }
                                Do::Pinned => self.pinned(x.2),
                                }
                            f = self.o.mk(if x.0 == Mode::Explicit { AN::App(f, y) } else { AN::Named(f, x.0, x.1, y) });
                            if x.0 == Mode::Inst && p.args[i] != Do::Omit { self.written += 1 }
                            let y = match p.args[i] {
                            };
                        "◌≡◌" if xs.len() == 3 && !p.levels => { let ys = [self.go(xs[0].2, false), self.go(xs[1].2, true), self.go(xs[2].2, true)]; Some(self.o.call("Path", "", &ys)) }
                        "⟮◌，◌⟯" | "◌∘ₛₗ◌" | "｛◌｝" => self.o.shown.get(&a).map(|&x| (x, checked)).map(|(x, c)| self.go(x, c)),
                        && matches!(self.o.n(h), AN::Global(g, _) if GIVEN.contains(&self.o.text(g))) && tele("◌+⟬◌⟭◌").is_some() => {
                        // what the goal says need not be found; its road is brought all the same, since a notation may hide it
                        // where that is shorter than what the call would write
                        _ => None,
                        f
                        f
                        f
                        for (i, x) in xs.iter().enumerate() {
                        for (i, x) in xs.iter().enumerate() { let mut below = vec![]; self.occ(x.2, &mut below); if !below.is_empty() { r.push(Occ::Under(g.clone(), i.min(64) as u8, self.parsed, below)) } }
                        for (y, &q) in xs.iter().zip(&places) { if q < n && told >> q & 1 == 1 { let v = self.go(y.2, false); saved += 6 + self.o.text(y.1).len() as u64 + self.size(v) } }
                        for i in [0, 3, 1, 2] { f = self.o.mk(AN::Named(f, ys[i].0, ys[i].1, ys[i].2)) }
                        for x in &xs[i + 1..] { let y = self.go(x.2, true); f = self.o.app(f, y) }
                        for x in xs { let y = self.go(x.2, true); f = self.o.mk(if x.0 == Mode::Explicit { AN::App(f, y) } else { AN::Named(f, x.0, x.1, y) }) }
                        if !said(self.o.text(g), self.o.text(x.1)) { r.extend(f?.iter().cloned()) } else if let Some(f) = f.filter(|f| !f.iter().any(|n| n.starts_with(['\0', '\u{1}']))) { r.extend(f.iter().cloned()) }
                        if t.former || i < 64 && t.abbrev && t.masks().through >> i & 1 == 1 { eval(below) } else { 0 }
                        if through == !0 || i < 64 && through >> i & 1 == 1 { eval(below, open, memo) } else { 0 }
                        if vs.len() == xs.len() && (1..vs.len()).all(|i| !vs[..i].contains(&vs[i])) { r.push(Occ::At(j as u8)) }
                        if x.0 != Mode::Inst { continue }
                        let (a, b) = (self.go(x.2, false), self.go(x.2, true));
                        let (a, b, name) = (self.go(a.2, true), self.go(b.2, true), format!("{}⟬◌⟭◌", self.o.text(g).trim_end_matches('◌')));
                        let (AN::Global(g, _), [i, a, b]) = (self.o.n(h), &xs[xs.len() - 3..]) else { unreachable!() };
                        let (t, x) = (self.tele(g).unwrap(), self.go(xs[i].2, false));
                        let AN::Global(g, _) = self.o.n(h) else { unreachable!() };
                        let AN::Global(g, _) = self.o.n(h) else { unreachable!() };
                        let b = self.o.app(f, xs[2].2);
                        let bare = if let Some(r) = raw { self.o.global(&r, "") } else if p.levels { h } else { let e = self.o.sym(""); self.o.mk(AN::Global(g, e)) };
                        let f = if stopped { None } else { self.found(x.2) };
                        let g: Arc<str> = o.text(g).into();
                        let i = if *explicit { t.places.iter().enumerate().filter(|p| p.1.mode == Some(Mode::Explicit)).nth(*i as usize).map_or(64, |p| p.0) } else { *i as usize };
                        let i = if *explicit { t.places.iter().enumerate().filter(|p| p.1.mode == Some(Mode::Explicit)).nth(*i as usize).map_or(64, |p| p.0) } else { *i as usize };
                        let i = self.go(i.2, false);
                        let mut f = if bare != h || p.args.contains(&Do::Omit) || p.args.contains(&Do::Blank) { self.site(a, bare, p.outside) } else { h };
                        let mut f = if h == a || matches!(self.o.n(h), AN::Global(..)) { h } else if let Some(f) = self.at_object(h, &xs) { f } else { self.go(h, false) };
                        let mut f = self.o.mk(AN::Global(s, l));
                        let mut f = self.o.proj(x, &t.proj.as_ref().unwrap().1);
                        let mut k = 0;
                        let mut saved = 0;
                        let raw = crate::rec::raw(self.o.text(g)).map(|c| crate::note::own(&c).map_or(c, String::from)).filter(|_| !p.levels && (!self.alone || xs.len() < 2) && xs.iter().zip(&p.args).all(|(x, d)| x.0 == Mode::Explicit || *d == Do::Omit));
                        let s = self.o.sym("out_eq");
                        let stopped = !self.stopped.is_empty() && self.tele(g)?.places.iter().any(|p| p.name == self.o.text(x.1) && p.class.as_ref().is_some_and(|k| self.stopped.contains(k)));
                        let through = if t.former && !open.contains(&**g) { !0 } else if !t.former && !t.abbrev { 0 } else if let Some(&x) = memo.get(g) { x } else { memo.insert(g.clone(), 0); let x = eval(&t.body, open, memo); memo.insert(g.clone(), x); x };
                        let told = close(det | m.rigid[p]) & wanted & !det;
                        let vs: Vec<V> = xs.iter().filter_map(|x| match o.n(x.2) { AN::Var(w) if self.local.contains(&w) => Some(w), _ => None }).collect();
                        return self.go(b, false);
                        self.o.call(&name, "", &[a, i, b])
                        self.o.sym(&format!("cunfold {} in{}", vec!["$g"; xs.len() - 1].join(" "), text.split_once(" in").unwrap().1))
                        self.size(a).saturating_sub(self.size(b)) <= saved
                        self.written += 1;
                        self.written += 1;
                        xs.retain(|_| { k += 1; new.get(k - 1) != Some(&false) });
                        }
                    *xs.last_mut().unwrap() = e;
                    // what is open already is not named again
                    _ => (go(o, h, true, seen), None),
                    _ => false }) && (operator || {
                    _ => false,
                    _ => {}
                    AN::Ann(_, e) => matches!(self.o.n(e), AN::Nat(_)),
                    AN::Global(..) => self.plan(h, &xs, true).is_some_and(|p| p.outside),
                    AN::Global(g, _) => (h, tele(o.text(g)).and_then(|t| { let (k, l) = t.proj.as_ref()?; Some((field(o, xs.get(*k)?.2, l)?, k + 1)) })),
                    AN::Global(g, _) => {
                    AN::Global(g, l) if self.o.text(l).is_empty() && (self.o.text(g) == "_" || crate::names::is_ctor(self.o.text(g))) => true,
                    AN::Global(k, l) => self.o.text(k) != "_" && !(self.o.text(l).is_empty() && crate::names::is_ctor(self.o.text(k))) && self.tele(k).is_some(),
                    AN::Proj(x, l) => { let x = go(o, x, true, seen); let f = field(o, x, o.text(l)); (o.mk(AN::Proj(x, l)), f.map(|f| (f, 0))) }
                    AN::Var(v) => if let Some(j) = self.vars.iter().rposition(|&w| w == v) {
                    AN::Var(v) if self.local.contains(&v) => for x in xs { self.occ(x.2, r) },
                    continue;
                    for &i in at { r.extend(self.found(xs.get(i)?.2)?.iter().cloned()) }
                    for x in xs {
                    i += if named { 5 } else { 3 };
                    if !self.tele(g)?.instance || crate::inst::off(self.o.text(g)) { return None }
                    if let (AN::Global(e, l), "dec", 4) = (self.o.n(d), self.o.text(g), ys.len()) { if self.o.text(e) == "≡_encodes" {
                    if let (AN::Global(g, _), false) = (self.o.n(f), self.t[from..self.i].contains(&"=")) { let l = self.o.sym(&self.t[from + 1..self.i - 1].join(" ")); f = self.o.mk(AN::Global(g, l)) }
                    if let Some(b) = s.binders.get(next) { scope.push((x, b.var)) }
                    if let Some(b) = s.binders.iter().find(|b| b.name == ct[i + 1]) { scope.push((ct[if named { i + 3 } else { i + 1 }], b.var)) }
                    if let Some(r) = other { self.done.insert((a, checked), r); return r }
                    if let Some(x) = other { let r = self.go(x, checked && other != Some(xs[i].2)); self.done.insert((a, checked), r); return r }
                    if names.iter().all(|n| self.lined.contains(n)) { return self.go(*e, true) }
                    if xs.iter().enumerate().all(|(i, y)| o.n(y.2) == AN::Var(w.vars[k + 1 + i])) && k + 1 + xs.len() >= s.binders.len() { t.proj = Some((k, o.text(l).into())) }
                    let (d, ys) = spine(self.o, xs[1].2);
                    let (e, names) = xs.split_last().unwrap();
                    let (mark, new): (usize, Vec<bool>) = (self.lined.len(), names.iter().map(|n| !self.lined.contains(n)).collect());
                    let AN::Case(g, sh, mut b) = self.o.n(c) else { unreachable!() };
                    let b = self.o.lams(&vs, b);
                    let b = self.root(b, true);
                    let e = self.unfolded(names, *e);
                    let from = self.i;
                    let mut vs = vec![];
                    let mut xs = self.o.lists[xs as usize].clone();
                    let named = ct[i + 2] == "=";
                    let names: Vec<String> = names.iter().filter_map(|&g| match self.o.n(g) { AN::Global(g, _) => Some(self.o.text(g).to_string()), _ => None }).collect();
                    let other = if matches!(self.o.n(h), AN::Global(g, _) if self.o.text(g).starts_with("⌜◌⌝")) && i + 1 == xs.len() { Some(xs[i].2) } else { self.o.shown.get(&a).copied() };
                    let other = match self.o.text(g) {
                    let r = self.o.mk(AN::Raw(t, xs));
                    let t = if new.len() + 1 == xs.len() && new.contains(&false) {
                    let xs = self.o.list(&xs);
                    next += 1;
                    None => if crate::names::is_ctor(g) || crate::rec::is_raw(g) || matches!(&**g, "suc" | "zero") { eval(below) } else { 0 },
                    None => if crate::names::is_ctor(g) || crate::rec::is_raw(g) || matches!(&**g, "suc" | "zero") { eval(below, open, memo) } else { 0 },
                    None => {
                    r.push(name.into());
                    r.push(self.o.text(g).into());
                    return r;
                    self.done.insert((a, checked), r);
                    self.fields = vs.iter().copied().collect();
                    self.lined.extend(names.iter().cloned());
                    self.lined.truncate(mark);
                    self.o.mk(AN::Case(g, sh, b))
                    self.skip();
                    Some(p) => {
                    Some(p) if xs.len() > 2 && xs[xs.len() - 3].0 == Mode::Inst && matches!(p.args[xs.len() - 3], Do::Check | Do::Infer) && self.o.inferable(xs[xs.len() - 3].2)
                    Some(Plan { field: Some(i), .. }) => {
                    Some(t) => {
                    Some(t) => {
                    while let (AN::Lam(v, x), true) = (self.o.n(b), vs.len() < self.o.text(sh).len()) { vs.push(v); b = x }
                    while next < s.binders.len() && s.binders[next].mode != Mode::Explicit { next += 1 }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    } else { t };
                    } }
                    }) };
                    },
                    };
                "[" => self.skip(),
                "{" | "⦃" => {
                "λ" => { let x = self.term(); f = self.o.app(f, x) }
                // an operator stays between its arguments where a form has a place for what is written
                // what is bound by a let below the λ is gone with it
                // where no type is expected, an equation is read off its code
                _ => (NONE, 0),
                _ => 0,
                _ => { let x = self.atom(); f = self.o.app(f, x) }
                AN::Ann(t, self.go(e, true))
                AN::Coe(v, l) => (o.lists[l as usize][2], v),
                AN::Lam(v, b) | AN::TLam(v, _, b) | AN::Pi(_, v, _, b) | AN::Sigma(v, _, b) | AN::Let(v, _, _, b) => (b, v),
                AN::Let(v, t, e, self.below(v, |e| e.go(b, checked)))
                AN::Proj(self.go(x, false), l)
                AN::Record(l, self.o.list(&ys))
                args[i] = Do::Infer; det = close(det | m.rigid[p]); lv |= t.places[p].shown();
                args[i] = if self.lacks(x) & !pin == 0 { Do::Pinned } else if self.weak(x) { continue } else { Do::Infer };
                det = close(det | m.rigid[p]); lv |= t.places[p].shown()
                e.fields.insert(fs[i].1);
                e.offer(fs[i].1, t);
                e.wanted.clear(); e.done.clear();
                for (j, &q) in places.iter().enumerate() { if q < n && (told & unfound) >> q & 1 == 1 { args[j] = Do::Blank } }
                for f in fs[..i].iter().rev() { r = e.under(f.1, r) }
                fs[i].2 = r;
                i += 1;
                if !self.weak(x.2) { args[i] = Do::Infer; det = close(det | m.rigid[p]); lv |= t.places[p].shown() }
                if !tele(&p)?.instance || crate::inst::off(&p) { return None }
                if (det & unfound) >> p & 1 == 1 { args[i] = Do::Blank; continue }
                if let (AN::Nat(_), Some(_)) = (self.o.n(e), tele("ℕ#")) { if type_head(self.o, t).as_deref() == Some("ℕ") { return self.o.call("ℕ#", "", &[e]) } }
                if let (false, 3, AN::Global(g, _)) = (checked, xs.len(), self.o.n(h)) {
                if let (Some(p), AN::Global(g, _)) = (&plan, self.o.n(h)) { if xs.iter().zip(&p.args).any(|(x, d)| x.0 == Mode::Implicit && *d != Do::Omit) {
                if let Some((name, at)) = alias(self.o.text(g)) {
                if let Some(i) = plan.as_ref().and_then(|p| xs.iter().zip(&p.args).rposition(|(x, d)| x.0 == Mode::Inst && *d != Do::Omit)) {
                if let Some(k) = w.vars.iter().position(|&v| o.n(x) == AN::Var(v)).filter(|&k| bs[k].1 != Mode::Implicit && k + 1 + xs.len() <= bs.len() && bs[k + 1..].iter().all(|b| b.1 == Mode::Explicit)) {
                if m == Mode::Inst { self.bind(v, t); self.cands.insert(v); } else if m == Mode::Explicit { self.offer(v, t) } else { self.bind(v, t) }
                if m.rigid[p] & (wanted | unfound) & !det == 0 && t.places[p].shown() & !(lv | fixed(det)) == 0 { continue }
                if matches!(x, "{" | "⦃") {
                if mode == Mode::Explicit && self.lacks(x.2) != 0 { late.push(i); continue }
                if news == 0 && more == 0 || binds && matches!(self.o.n(x.2), AN::Lam(..)) && (self.o.text(g).starts_with(['∀', '∃']) || self.eta(x.2).is_none()) { continue }
                if ok { args[i] = Do::Infer; det = close(det | m.rigid[p]); lv |= t.places[p].shown() }
                if p >= n || x.0 != mode || matches!(args[i], Do::Omit | Do::Blank) { continue }
                if p >= n || x.0 != Mode::Explicit || args[i] != Do::Check || m.rigid[p] & wanted & !det == 0 && t.places[p].shown() & !lv == 0 { continue }
                if r.iter().any(|n| n.strip_prefix('\0').is_some_and(|w| w.parse() == Ok(v)) || n.strip_prefix('\u{1}').is_some_and(|l| self.free(l.parse().unwrap()).contains(&v))) { return None }
                if self.cands.contains(&v) { return None }
                if text.contains("hcom") || text.contains("com ") { return a }
                if text.starts_with("cunfold ") {
                if x != name && !parts.contains(&x) {
                let (h, at) = match o.n(h) {
                let (h, xs) = spine(o, a);
                let (h, xs) = spine(o, a);
                let (h, xs) = spine(self.o, a);
                let (h, xs) = spine(self.o, a);
                let (news, more) = (m.rigid[p] & (wanted | unfound) & !det, t.places[p].shown() & !lv);
                let (p, x) = (places[i], xs[i].2);
                let AN::Global(f, _) = self.o.n(spine(self.o, x).0) else { unreachable!() };
                let at = |x: A| w.vars.iter().position(|&v| o.n(x) == AN::Var(v));
                let cs = self.o.list(&cs);
                let cs: Vec<A> = self.o.lists[cs as usize].clone().into_iter().map(|c| {
                let e = self.go(e, typed);
                let h = spine(self.o, x.2).0;
                let known = |k: u8| t.places[p].occ.iter().any(|o| matches!(o, Occ::Under(_, j, false, b) if *j == k && matches!(b[..], [Occ::At(q)] if det >> q & 1 == 1)));
                let l = self.o.text(l);
                let listed = text[1..].starts_with("rw ") || text[1..].starts_with("simp ");
                let modes: Vec<(bool, usize)> = text.match_indices('$').map(|(i, _)| (!text[i + 1..].starts_with([',', ';']), text[i + 1..].bytes().take_while(|&b| b == b'.').count())).collect();
                let mut r = e.root(t, false);
                let mut r = self.found(x)?.to_vec();
                let mut r = vec![];
                let mut whole = true;
                let ok = if !last { self.o.alts.contains_key(&x.2) && !self.weak_call(x.2) } else { (match self.o.n(h) {
                let p = lean.and_then(|l| crate::env::find(&format!("{}.{}", s.lean, crate::env::show(l[i])))).map(|c| crate::base::item_name(c, "main"));
                let p = places[i];
                let p = places[i];
                let p = t.fields.iter().find(|f| f.0 == l)?.2.clone()?;
                let pin = self.tele(f).filter(|u| u.res.at_head.as_ref().is_some_and(|r| t.places[p].at_head.as_ref().is_some_and(|h| r.0 == h.0 || *r.0 == *"LargeCategory" && *h.0 == *"Category"))).map_or(0, |u| u.res.shown_below(known));
                let plan = self.plan(h, &xs, checked);
                let r = if let AN::Nat(_) = self.o.n(e) { self.site(a, e, true) } else { self.go(e, true) };
                let r = match plan {
                let r = self.found(b)?;
                let short = at.filter(|at| xs[at.1..].iter().all(|x| x.0 == Mode::Explicit)).and_then(|(f, k)| apply(o, f, &xs[k..].iter().map(|x| x.2).collect::<Vec<_>>())).filter(|&r| !inferred || o.inferable(r) || matches!(o.n(r), AN::Record(..)));
                let t = fs[i].2;
                let t = if typed { self.bind(v, t); self.go(t, false) } else { t };
                let t = self.go(t, false);
                let t = self.go(t, false); AN::Pi(m, v, t, self.below(v, |e| e.go(b, false)))
                let t = tele(&self.head_of(x)?)?;
                let text = self.o.text(t).to_string();
                let typed = t != NONE && !matches!(self.o.n(t), AN::Global(g, _) if self.o.text(g) == "_");
                let x = ct[i];
                let xs: Vec<(Mode, Sym, A)> = xs.into_iter().map(|x| (x.0, x.1, go(o, x.2, false, seen))).collect();
                let xs: Vec<A> = self.o.lists[xs as usize].clone().into_iter().zip(modes).map(|(x, c)| { let r = self.pattern(x, c.1, c.0); if listed && !c.0 { self.entry(x, r) } else { r } }).collect();
                let ys: Vec<A> = self.o.lists[xs as usize].clone().into_iter().enumerate().map(|(i, x)| self.go(x, i > 0)).collect();
                loop { let e = seats.entry(x).or_default(); *e = (e.0.saturating_add(c), e.1 || whole); whole = false; match self.o.n(x) { AN::Proj(y, _) => x = y, _ => break } }
                match crate::dec::once(self.o, &text, &xs) { Some((t, xs)) => AN::Raw(self.o.sym(&t), self.o.list(&xs)), None => AN::Raw(t, self.o.list(&xs)) }
                match o.n(h) {
                match self.o.n(h) {
                match short { Some(r) => go(o, r, inferred, seen), None => xs.iter().fold(h, |f, x| o.mk(if x.0 == Mode::Explicit { AN::App(f, x.2) } else { AN::Named(f, x.0, x.1, x.2) })) }
                Occ::At(j) => 1 << j,
                Occ::At(j) => 1 << j,
                Occ::At(j) => 1 << j,
                Occ::Under(g, i, explicit, below) => match tele(g) {
                Occ::Under(g, i, explicit, below) => match tele(g) {
                Occ::Under(g, i, false, below) => tele(g).map_or(0, |t| if t.former && !t.shut || *i < 64 && t.abbrev && t.masks().plainly >> i & 1 == 1 { strict(below) } else { 0 }),
                r.push(p);
                r.sort(); r.dedup();
                return r;
                return r;
                self.done.insert((a, checked), r);
                self.done.insert((a, checked), r);
                self.o.mk(AN::Elim(x, cons, cs))
                Some(r)
                Some(r)
                Some(r.to_vec())
                t.fields.push((f.0.clone(), type_head(o, f.2), p))
                t.mk = o.lists[ls as usize].iter().zip(&o.lists[xs as usize]).filter_map(|(&l, &x)| Some((o.text(l).to_string(), at(x)?))).collect();
                while let AN::Proj(y, p) = self.o.n(x) { if self.head_of(y).is_some_and(|r| crate::rec::passes_in(&r, self.o.text(p))) { x = y } else { break } }
                }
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
                } }
                }).collect();
                },
                },
                };
                };
            "(" => { let mut xs = vec![self.term()]; while self.peek(0) == "," { self.i += 1; xs.push(self.term()) } self.i += 1; if xs.len() == 1 { xs[0] } else { self.o.tuple(&xs) } }
            "record" => { self.i += 1; let mut xs = vec![]; let mut ls = vec![]; while self.peek(1) == "=" { let l = self.peek(0); ls.push(self.o.sym(l)); self.i += 2; xs.push(self.term()); if self.peek(0) == ";" { self.i += 1 } } self.i += 1; let (l, x) = (self.o.list(&ls), self.o.list(&xs)); self.o.mk(AN::Record(l, x)) }
            "∥" | "⟪" => { let t = self.term(); self.i += 1; self.o.call(if x == "∥" { "∥◌∥₁" } else { "⟪◌⟫" }, "", &[t]) }
            && (levels || xs.iter().zip(&args).any(|(x, &d)| x.0 != Mode::Explicit && d != Do::Omit)));
            (AN::Lam(v, b), None) => { let b = self.below(v, |e| e.lam(b, rest, tells)); self.o.lam(v, b) }
            (AN::Lam(v, b), Some(t)) => { self.offer(v, *t); let t = self.go(*t, false); let b = self.below(v, |e| e.lam(b, rest, tells)); self.o.mk(AN::TLam(v, t, b)) }
            (AN::TLam(v, t, b), _) => { self.offer(v, t); let t = self.go(t, false); let b = self.below(v, |e| e.lam(b, rest, tells)); self.o.mk(AN::TLam(v, t, b)) }
            (e.open, e.stopped) = opened(&s.unfolding);
            (self.bold, self.done) = (was, done);
            // An argument that would write its levels comes last: the parts of its type that are known by then may show them.
            // An entry of a tactic's list is inferred, and what else a tactic takes is checked.
            // The instance of this name would stop the look-up; and a family has to show its arguments.
            _ => !self.o.inferable(a),
            _ => false,
            _ => match self.scope.iter().rfind(|s| s.0 == x) { Some(s) => { let v = s.1; self.o.var(v) } None => self.o.global(x, "") },
            _ => mix(6),
            _ => None,
            _ => None,
            _ => None,
            _ => self.go(a, !tells),
            _ => self.root(t, true),
            _ => unreachable!(),
            _ => {}
            _ => {}
            all.insert(a, whole);
            AN::Ann(_, e) => !self.o.inferable(e),
            AN::Ann(_, e) => self.occ(e, r),
            AN::Ann(_, e) if checked && !self.o.is_optional(a) => {
            AN::Ann(_, e) if xs.is_empty() => field(o, e, l),
            AN::Ann(t, _) => type_head(self.o, t),
            AN::Ann(t, e) => {
            AN::App(..) | AN::Named(..) | AN::Proj(..) => {
            AN::Case(c, s, b) => { let n = self.o.text(s).len(); AN::Case(c, s, self.pattern(b, n, true)) }
            AN::Coe(v, l) => { let mut xs = self.o.lists[l as usize].clone(); let t = xs[2]; xs[2] = self.below(v, |e| e.go(t, false)); xs[3] = self.go(xs[3], true); AN::Coe(v, self.o.list(&xs)) }
            AN::Elim(..) | AN::Let(..) | AN::Coe(..) | AN::Mark(..) => { let m = o.map(n, &mut |o, x| go(o, x, true, seen)); o.mk(m) }
            AN::Elim(x, cons, cs) if clauses(self.o, t) => {
            AN::Elim(x, ms, cs) => { let x = self.go(x, false); let ms = self.list(ms, true); let cs: Vec<A> = self.o.lists[cs as usize].clone().into_iter().map(|c| self.go(c, true)).collect(); AN::Elim(x, ms, self.o.list(&cs)) }
            AN::Global(..) | AN::App(..) | AN::Named(..) => {
            AN::Global(..) | AN::App(..) | AN::Named(..) => {
            AN::Global(a, b) => { mix(text(self.o.text(a))); mix(text(self.o.text(b))) }
            AN::Global(g, _) => self.tele(g)?.head.clone(),
            AN::Global(g, _) => {
            AN::Global(g, _) => { let name = self.o.text(g); if name == "⟦◌⟧" { n >= 3 } else { !name.contains('◌') && !crate::names::is_ctor(name) && self.tele(g).is_some_and(|t| t.places.len() >= xs.len() && t.proj.is_none() && !t.former) } }
            AN::Global(g, _) => { let t = tele(o.text(g))?; if xs.len() != t.places.len() { return None } Some(xs[t.mk.iter().find(|m| m.0 == l)?.1].2) }
            AN::Inst(v, b) => { self.cands.insert(v); AN::Inst(v, self.go(b, checked)) }
            AN::Lam(..) => mix(1), AN::Pi(..) => mix(2), AN::Sigma(..) => mix(3), AN::Let(..) => mix(4), AN::Tuple(_) => mix(5),
            AN::Lam(..) if self.eta(a).is_some() => false,
            AN::Lam(..) if self.eta(a).is_some() => { let f = self.eta(a).unwrap(); return self.go(f, checked) }
            AN::Lam(..) | AN::Tuple(_) | AN::Record(..) | AN::Nat(_) | AN::Dim(_) | AN::Hole | AN::Unfold(..) => true,
            AN::Lam(v, b) => AN::Lam(v, self.below(v, |e| e.go(b, true))),
            AN::Lam(v, b) => { self.local.push(v); self.occ(b, r); self.local.pop(); }
            AN::Lam(v, b) if xs.is_empty() => {
            AN::Let(_, _, _, b) | AN::TLam(_, _, b) | AN::Mark(_, b) => self.weak(b),
            AN::Let(v, t, e, b) => {
            AN::Let(v, ty, h, b) if clauses(self.o, h) => { self.bind(v, ty); let (ty, h, b) = (self.root(ty, false), self.whole(h), self.whole(b)); self.o.mk(AN::Let(v, ty, h, b)) }
            AN::Mark(k, x) => AN::Mark(k, self.go(x, checked)),
            AN::Named(_, _, s, _) | AN::Proj(_, s) | AN::Univ(s) | AN::Raw(s, _) => mix(text(self.o.text(s))),
            AN::Nat(k) => mix(text(&self.o.nats[k as usize].to_string())),
            AN::Pi(_, v, t, b) | AN::Sigma(v, t, b) | AN::TLam(v, t, b) => { self.occ(t, r); self.local.push(v); self.occ(b, r); self.local.pop(); }
            AN::Pi(m, v, t, b) => {
            AN::Proj(mut x, l) => {
            AN::Proj(x, l) => { let t = tele(&self.head_of(x)?)?; let l = self.o.text(l); t.fields.iter().find(|f| f.0 == l)?.1.clone() }
            AN::Proj(x, l) if xs.is_empty() => {
            AN::Raw(t, xs) => {
            AN::Record(_, xs) | AN::Tuple(xs) => for &x in &o.lists[xs as usize] { self.occ(x, r) },
            AN::Record(l, xs) => AN::Record(l, self.list(xs, true)),
            AN::Record(l, xs) if self.o.lists[l as usize].first().is_some_and(|&k| self.o.text(k) == "\u{1}") => {
            AN::Record(ls, vs) if xs.is_empty() => Some(o.lists[vs as usize][o.lists[ls as usize].iter().position(|&k| o.text(k) == l)?]),
            AN::Sigma(v, t, b) => { self.offer(v, t); let t = self.go(t, false); AN::Sigma(v, t, self.below(v, |e| e.go(b, false))) }
            AN::TLam(v, t, b) => { self.offer(v, t); let t = self.go(t, false); AN::TLam(v, t, self.below(v, |e| e.go(b, checked))) }
            AN::Tuple(xs) => AN::Tuple(self.list(xs, true)),
            AN::Unfold(k, e) => match UNFOLDS.with_borrow(|u| u.get(&k).cloned()) { Some(names) => AN::Unfold(k, self.unfolded(names, e)), None => AN::Unfold(k, self.go(e, true)) },
            AN::Var(_) | AN::App(..) | AN::Named(..) => {
            AN::Var(f) => !vs.contains(&f) && self.funs.get(&f).is_some_and(|&k| k >= xs.len()),
            AN::Var(v) => if self.cands.contains(&v) { Some(vec![]) } else if self.local.contains(&v) { Some(vec![format!("\0{v}")]) } else { None },
            AN::Var(v) => mix(if self.outer.contains(&v) { text(self.o.text(self.o.vars[v as usize].hint)) } else { 7 }),
            AN::Var(v) => self.heads.get(&v).cloned().flatten(),
            args[i] = Do::Lam(true, doms & wanted & !det != 0);
            b = self.o.mk(AN::Let(v, t, e, b));
            Body::Data { ctors, .. } => for c in ctors { c.1 = e.go(c.1, false) },
            Body::Record(fs) => for i in 0..fs.len() {
            Body::Term(t) => if body { *t = e.whole(*t) },
            bs.iter().rev().fold(b, |b, x| self.o.mk(if sigma { AN::Sigma(x.var, x.ty, b) } else { AN::Pi(x.mode, x.var, x.ty, b) }))
            det = close(det | doms | m.cod[p]);
            e.bind(x.var, x.ty);
            else if m.rigid[p] & wanted & !det != 0 && !self.weak(x.2) { args[i] = Do::Infer; det = close(det | m.rigid[p]) }
            else if self.known(&format!("◌{x}")) { self.i += 1; a = self.o.call(&format!("◌{x}"), "", &[a]) }
            else if self.known(&format!("◌{x}◌")) { self.i += 1; let b = self.ops(); a = self.o.call(&format!("◌{x}◌"), "", &[a, b]) }
            else { return a }
            f = o.subst(f, &by, 0, &mut Map::default());
            for &w in &rest[vs.len()..] { let x = r.o.var(w); b = r.o.app(b, x) }
            for &x in &r.t[from + 1..r.i - 1] { match x { "(" => {} ")" => skip = false, "≥" => skip = true, x => if !skip { levels.push(x.into()) } } }
            for (&v, &w) in vs.iter().zip(&rest) { let v = r.o.var(v); r.o.nodes[v as usize] = AN::Var(w) }
            for (i, &x) in xs.iter().enumerate() { let f = go(o, x, memo); r.extend(f.iter().filter(|&&w| Some(i) != last || w != v)) }
            for (i, f) in fs.iter().enumerate() {
            for (i, x) in xs.iter().enumerate() {
            for (i, x) in xs.iter().enumerate().rev().filter(|_| mode == Mode::Inst).chain(xs.iter().enumerate().filter(|_| mode == Mode::Explicit)) {
            for (y, &q) in xs.iter().zip(&places) { if q < n && (more & wanted & !det) >> q & 1 == 1 { let v = self.go(y.2, false); saved += 6 + self.o.text(y.1).len() as u64 + self.size(v) } }
            for (y, &q) in xs.iter().zip(&places) { if q < n && told >> q & 1 == 1 { let v = self.go(y.2, y.0 == Mode::Inst); saved += if y.0 == Mode::Inst { 0 } else { 6 + self.o.text(y.1).len() as u64 } + self.size(v) } }
            for i in std::mem::take(&mut late) {
            for p in &t.places { t.shows |= p.sort }
            for x in names { let var = self.o.new_var(x, 0); self.scope.push((x, var)); r.push(Binder { mode, name: x.into(), var, ty }) }
            found: Map::default(), keys: Map::default(), sites: Map::default(), inst: Set::default(), local: Set::default(), wanted: Set::default(), outer: s.binders.iter().map(|b| b.var).collect(), funs: Map::default(), etas: Map::default(), sizes: Map::default(), again: Set::default(), fields: Set::default(),
            had.push(leaf);
            if !body { b.ty = e.root(x.ty, false) }
            if !coded && !CLASSES.read().unwrap().contains(&*self.head_of(a)?) { return None }
            if !free.iter().all(|v| !self.again.contains(v) || !self.outer.contains(v)) { continue }
            if !given && !matches!(self.o.n(a), AN::Proj(..) | AN::App(..) | AN::Named(..) | AN::Global(..)) || !self.o.inferable(a) || self.size(a) > 3000 { continue }
            if !matches!(s.kind, "thm" | "aux") { e.stopped.clear() }
            if !self.o.text(l).is_empty() { let e = self.o.sym(""); let bare = self.o.mk(AN::Global(g, e)); f = self.site(a, bare, true) }
            if !self.stopped.is_empty() && t.instance && !crate::inst::off(self.o.text(g)) { return None }
            if (xs.len()..t.places.len()).any(|j| t.masks().res >> j & 1 == 0) { return None }
            if a == NONE || !seen.insert(a) { continue }
            if a == NONE || count.insert(a, 0).is_some() { continue }
            if at.is_some() { self.scope.pop(); }
            if c == 0 { continue }
            if c == 0 || c != t.places[p].arrows || t.places[p].doms.iter().any(|d| d.is_none_or(|j| (wanted & !det) >> j & 1 == 1 && !binds)) || self.weak(b) { continue }
            if c > 1 && (c as u64 - 1) * (self.size(a) + 12) >= 24 { often.insert(a, whole); }
            if done { order.push(a); continue }
            if k < t.places.len() && t.places[k].mode != Some(x.0) { return None }
            if let (Some(&x), true) = (self.o.alts.get(&a), r != a) { self.o.alts.insert(r, x); }
            if let (Some(v), false) = (e.o.parts(n, |x| todo.push(x)), matches!(n, AN::Var(_) | AN::Inst(..))) { again.insert(v); }
            if let AN::Named(_, Mode::Inst, _, mut x) = n {
            if let AN::Proj(x, l) = o.n(h) {
            if let AN::Record(ls, xs) = o.n(b) {
            if let Some(&t) = typed.get(&a) { r = self.o.optional(t, r) }
            if let Some(r) = memo.get(&a) { return r.clone() }
            if let Some(w) = at { self.scope.push(w) }
            if lv & all == all || p >= n || args[i] != Do::Omit || x.0 != Mode::Inst || t.places[p].shown() & !lv == 0 || !self.o.inferable(x.2) { continue }
            if matches!(self.o.n(x.2), AN::Raw(s, _) if self.o.text(s) == "ikeep$") { continue }
            if outside { for (i, &p) in places.iter().enumerate() { if p < n && (res & unfound) >> p & 1 == 1 && args[i] == Do::Check { args[i] = Do::Blank } } }
            if p < n && x.0 == Mode::Implicit && matches!(args[i], Do::Check | Do::Infer) && t.places[p].shown() & !lv != 0 && !self.weak(x.2) { args[i] = Do::Infer; lv |= t.places[p].shown() }
            if p >= n || args[i] != Do::Omit || !self.o.inferable(x.2) { continue }
            if p >= n || x.0 != Mode::Explicit || args[i] == Do::Infer || m.cod[p] & wanted & !det == 0 { continue }
            if p >= n || x.0 != Mode::Explicit || wanted & !det == 0 && !binds || args[i] != Do::Check { continue }
            if p >= n || x.0 != Mode::Implicit { continue }
            if parsed { t.shows = !0 }
            if res & wanted & !det != 0 { outside = true; det = close(det | res) }
            if rest & all == all && self.size(a) + self.o.text(x.1).chars().count() as u64 + self.dear(&t.places[p], x.2) <= saved { args[i] = Do::Infer; det = more; lv |= t.places[p].shown() | fixed(more) }
            if self.bold || det >> p & 1 == 1 { args[i] = Do::Omit }
            if self.bringing.last().is_some_and(|&l| leaf >= l) { continue }
            if self.found(x.2).is_some() { args[i] = Do::Omit }
            if self.free(leaf).iter().any(|v| Some(*v) != at && !self.scope.contains(v) && !self.outer.contains(v) && !self.fields.contains(v)) { continue }
            if self.peek(0) == "→" { self.i += 1; let v = self.o.new_var("_", 0); let b = self.term(); self.o.mk(AN::Pi(Mode::Explicit, v, a, b)) } else { a }
            if self.size(a) + 8 + (self.o.text(x.1).len() as u64) + self.dear(&t.places[p], x.2) < saved {
            if t.places[places[i]].class.as_ref().is_some_and(|k| self.stopped.contains(k)) { continue }
            if t.res.shown() & !lv != 0 { outside = true; lv |= t.res.shown() }
            if t.res.shown_below(|k| k == 0) & !lv != 0 && !self.weak(xs[i].2) && self.o.inferable(xs[i].2) { args[i] = Do::Infer; lv |= t.res.shown_below(|k| k == 0) }
            if tells { det = close(det | m.cod[p]) }
            if told == 0 { continue }
            if typed { det = close(det | doms) }
            if typed || tells || binds { args[i] = Do::Lam(tells, typed) }
            if x == "×" { self.i += 1; let v = self.o.new_var("_", 0); let b = if self.group().is_some() { self.term() } else { self.ops() }; a = self.o.mk(AN::Sigma(v, a, b)) }
            if x.0 != Mode::Inst || places[i] >= n { continue }
            if x.mode == Mode::Inst && !again.contains(&x.var) { e.cands.insert(x.var); }
            let (c, b) = self.lams(x.2, t.places[p].arrows);
            let (c, b) = self.lams(x.2, t.places[p].arrows);
            let (c, n) = (count[&a], self.o.n(a));
            let (h, xs) = spine(o, b);
            let (mut b, mut k) = (*b, s.binders.len());
            let (mut b, mut k) = (*b, s.binders.len());
            let (mut todo, mut seen) = (vec![b], Set::default());
            let (mut todo, mut seen) = (vec![f], Set::default());
            let (parts, mut next, mut i): (Vec<&str>, usize, usize) = (name.split('◌').collect(), 0, 0);
            let (under, v) = match n {
            let (v, t) = (self.o.new_var(&format!("{}{}", if coded { "c" } else { "i" }, if x.starts_with("inst") { "" } else { &x }), 0), self.o.global("instance", ""));
            let (was, done) = (std::mem::replace(&mut self.bold, true), std::mem::take(&mut self.done));
            let a = self.go(x.2, false);
            let a = self.go(x.2, false);
            let a = self.ops();
            let b = self.term();
            let b = self.term();
            let bs = self.binders();
            let coded = matches!(self.o.n(a), AN::Proj(_, l) if self.o.text(l) == "coded");
            let coded = matches!(self.o.n(leaf), AN::Proj(_, l) if self.o.text(l) == "coded") || self.head_of(leaf).as_deref() == Some("Coded");
            let doms = t.places[p].doms.iter().flatten().fold(0u64, |d, &j| d | 1 << j);
            let doms = t.places[p].doms[..c as usize].iter().flatten().fold(0u64, |d, &j| d | 1 << j);
            let e = self.go(leaf, false);
            let free = o.variables(&xs[..k]);
            let free = self.free(a);
            let from = r.i;
            let given = matches!(self.o.n(a), AN::Var(v) if self.outer.contains(&v) && !self.cands.contains(&v) && self.heads.contains_key(&v));
            let last = xs.iter().rposition(|&x| x == under).filter(|_| !matches!(n, AN::Coe(..))).or(if let AN::Coe(..) = n { Some(2) } else { None });
            let lean = crate::env::find(&s.lean).and_then(|c| match &crate::env::decl(c).kind { crate::env::Kind::Ind(i) => i.fields.as_ref().filter(|f| f.len() == fs.len()), _ => None });
            let mode = match self.peek(0) { "(" => Mode::Explicit, "{" => Mode::Implicit, _ => Mode::Inst };
            let more = close(det | m.rigid[p]);
            let mut b = q.term();
            let mut c = result;
            let mut h = b;
            let mut q = Read { o: std::mem::take(&mut r.o), t: ct, i: eq + 1, scope, me: &name };
            let mut r = if self.o.is_optional(a) { to[&inner(self.o, a).1] } else { let m = self.o.map(n, &mut |_, x| to[&x]); self.o.mk(m) };
            let mut r: Vec<V> = if let AN::Var(v) | AN::Inst(v, _) = n { vec![v] } else { vec![] };
            let mut saved = 0;
            let mut saved = self.o.text(l).chars().count() as u64 + 3;
            let mut scope: Vec<(&str, V)> = r.scope.clone();
            let mut skip = false;
            let mut vs = vec![];
            let mut vs = vec![];
            let mut xs = vec![];
            let n = e.o.n(a);
            let n = o.n(a);
            let n = self.o.n(a);
            let names: Vec<&str> = (1..=n).map(|k| self.peek(k)).collect();
            let open = places.iter().zip(&args).filter(|(&q, &d)| q < n && d != Do::Blank).fold(wanted & !det, |o, (&q, _)| o | unfound & 1 << q);
            let p = places[i];
            let p = places[i];
            let p = places[i];
            let p = places[i];
            let p = places[i];
            let p = places[i];
            let r = Arc::new(r);
            let r = self.go(x, false);
            let res = (k..n).fold(m.res, |r, j| r | m.rigid[j]);
            let rest = xs.iter().zip(&places).filter(|(y, &q)| q < n && y.0 != Mode::Explicit).fold(lv | fixed(more), |s, (_, &q)| s | t.places[q].shown());
            let rest: Vec<V> = s.binders.iter().skip(next).filter(|b| b.mode == Mode::Explicit).map(|b| b.var).collect();
            let sigma = self.peek(0) == "×";
            let Some(leaf) = self.leaves.iter().filter(|x| *x.1 == at && !had.contains(x.0)).map(|x| *x.0).max() else { return b };
            let tells = c == t.places[p].arrows && m.cod[p] & wanted & !det != 0 && !self.weak(b);
            let told = close(det | m.rigid[p]) & open;
            let ty = self.term();
            let typed = doms & wanted & !det != 0;
            let x = self.free(leaf).last().map_or(String::new(), |&v| self.o.text(self.o.vars[v as usize].hint).to_string());
            let x = self.o.lists[l as usize][0];
            let x = self.peek(0);
            loop { h = spine(o, h).0; match o.n(h) { AN::Proj(x, _) => h = x, _ => break } }
            m |= match o {
            match self.peek(0) {
            memo.insert(a, r.clone());
            n => { let m = o.map(n, &mut |o, x| go(o, x, inferred, seen)); o.mk(m) }
            o.parts(n, |x| if x != NONE { xs.push(x) });
            often: Map::default(), leaves: Map::default(), scope: vec![], written: 0, flat: matches!(s.body, Body::Data { .. }), floor: 0, unwrapped: false, alone: body && ALONE.get(), bringing: vec![], frees: Default::default(), lined: if body { s.unfolding.clone() } else { vec![] }, open: Set::default(), stopped: Set::default(), under: Map::default(), through: Map::default(), bold: false, proof: body && matches!(s.kind, "thm" | "aux") };
            os.iter().fold(0, |m, o| m | match o {
            os.iter().fold(0, |m, o| m | match o {
            p.arrows = p.arrows.saturating_add(1); self.local.push(v); c = b
            p.doms.push(match o.n(d) { AN::Var(w) => self.vars.iter().rposition(|&x| x == w).map(|j| j as u8), _ => None });
            places.push(k); k += 1
            r
            r.o = q.o;
            r.skip();
            r.sort(); r.dedup();
            return r
            return Some(Plan { args, places, levels: false, lacks: 0, outside: false, field: Some(i) });
            rigid: self.places.iter().map(|p| eval(&p.occ)).collect(), cod: self.places.iter().map(|p| eval(&p.cod)).collect(), res: eval(&self.res.occ),
            s.body = Body::Term(b);
            s.result = c;
            said: if self.instance { strict(&self.res.occ) } else { 0 }, plainly: if self.abbrev { strict(&self.body) } else { 0 },
            self.bringing.pop();
            self.bringing.push(leaf);
            self.i += 1;
            self.i += 1;
            self.i += 1;
            self.i += 1;
            self.i += n + 2;
            self.o.lams(&vs, b)
            self.o.parts(n, |x| if let Some(e) = count.get_mut(&x) { *e = e.saturating_add(c) });
            self.o.parts(self.o.n(a), |x| todo.push((x, false)));
            t.flex = matches!(o.n(h), AN::Var(_) | AN::Elim(..)) && h != b;
            t.former = true;
            through: if self.former { !0 } else if self.abbrev { eval(&self.body) } else { 0 },
            to.insert(a, r);
            todo.push((a, true));
            w.fuel = 300; let mut r = vec![]; w.occ(b, &mut r); t.body = r
            w.fuel = 300; let mut r = vec![]; w.occ(b, &mut r); t.body = r
            while !matches!(self.peek(0), "." | "") { if self.group().is_some() { vs.extend(self.binders().iter().map(|b| b.var)) } else { let x = self.peek(0); let v = self.o.new_var(x, 0); self.scope.push((x, v)); vs.push(v); self.i += 1 } }
            while i < eq {
            while k < t.places.len() && t.places[k].mode != Some(Mode::Explicit) && (x.0 == Mode::Explicit || t.places[k].name != self.o.text(x.1)) { k += 1 }
            while let (AN::Lam(v, x), true) = (o.n(b), k < w.vars.len()) { w.vars[k] = v; k += 1; b = x }
            while let (AN::Lam(v, x), true) = (o.n(b), k < w.vars.len()) { w.vars[k] = v; k += 1; b = x }
            while let (AN::Lam(v, x), true) = (r.o.n(b), vs.len() < rest.len()) { vs.push(v); b = x }
            while let (Some(a), true) = (todo.pop(), seen.len() < 400) { if a != NONE && seen.insert(a) { let n = o.n(a); if let AN::Global(_, l) | AN::Univ(l) = n { t.shows |= o.text(l).split(',').fold(0, |m, x| m | w.level(x)) } o.parts(n, |x| todo.push(x)); } }
            while let AN::Pi(mode, var, ty, b) = r.o.n(c) { s.binders.push(Binder { mode, name: r.o.text(r.o.vars[var as usize].hint).into(), var, ty }); c = b }
            while let Some(a) = todo.pop() { if a != NONE && seen.insert(a) { let n = o.n(a); if o.parts(n, |x| todo.push(x)).is_some_and(|v| !matches!(n, AN::Var(_)) && free.contains(&v)) { return None } } }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            })
            })
            },
            };
        (e, more)
        (self.inst, self.wanted) = (inst, wanted);
        (self.leaves, self.floor) = more;
        (self.open, self.stopped, self.under, self.through, self.done, self.weak, self.found) = was;
        // A family over the objects of its type's first argument, at such an object
        // a function whose call the goal shows
        // a let below a binder is a wall to sharing
        // A type in a tactic's entry, which the match finds unless an instance is written.
        // An abbrev for a type, or for a value of a record, shows its explicit arguments.
        // An argument can tell its type if more is written in it: so an operator stays between its arguments.
        // An instance of the signature whose variable is bound again inside is always written.
        // An instance that is found may be the shortest way to tell the parameters of its class.
        // Arguments that tell their types; they may tell an instance that no look-up finds.
        // Binding what stands once may free the text above it.
        // how often, and whether as the argument itself
        // One type serves for all places of a term.
        // The place of each argument; one that the text has left out already has none.
        // The type that is expected
        // What the term has left out already has to be told as well.
        // What unification fixes shows the levels of its type; and a short instance may spare the list.
        // λs whose binders' types are known, and whose bodies tell
        // λs: their binders take types, and their bodies tell
        8 + match self.o.n(a) { AN::Var(v) => self.o.text(self.o.vars[v as usize].hint).chars().count() as u64, _ => 0 }
        _ => {}
        _ => {}
        a
        ALONE.set(false);
        ALONE.set(true);
        Body::Data { .. } => t.former = true,
        Body::Data { ctors, .. } => for c in ctors { c.1 = go(o, c.1, true, &mut seen) },
        Body::Record(fs) => for f in fs { f.2 = go(o, f.2, true, &mut seen) },
        Body::Record(fs) => {
        Body::Term(b) if t.abbrev => {
        Body::Term(b) if t.shut => {
        Body::Term(t) => *t = go(o, *t, false, &mut seen),
        BUSY.with(|b| b.borrow_mut().pop());
        BUSY.with(|b| b.borrow_mut().push(me));
        cell.get_or_init(|| m)
        count.insert(t, 1);
        count.insert(t, 1);
        e
        e.again = again.clone();
        f
        fn eval(os: &[Occ]) -> u64 {
        fn go(o: &Out, a: A, memo: &mut Map<A, Arc<Vec<V>>>) -> Arc<Vec<V>> {
        fn strict(os: &[Occ]) -> u64 {
        for &a in order {
        for &a in order { if self.o.is_optional(a) { let (t, e) = inner(self.o, a); if count[&e] > 1 && { let f = self.free(e); self.free(t).iter().all(|v| f.contains(v) || self.outer.contains(v) && !self.again.contains(v)) } { typed.entry(e).or_insert(t); } } }
        for &a in order.iter().rev() {
        for &a in order.iter().rev() { let c = count[&a]; self.o.parts(self.o.n(a), |x| if let Some(e) = count.get_mut(&x) { *e = e.saturating_add(c) }); }
        for &v in vs.iter().rev() { self.scope.pop(); r = self.under(v, r) }
        for (a, (c, whole)) in seats {
        for (b, x) in r.binders.iter_mut().zip(&s.binders) {
        for (i, x) in spine(o, c).1.into_iter().enumerate() { if let AN::Global(g, l) = o.n(spine(o, x.2).0) { if !o.text(l).is_empty() { p.below.push((i as u8, o.text(g).into(), o.text(l).split(',').map(|x| self.level(x)).collect())) } } }
        for (i, x) in xs.iter().enumerate() {
        for (i, x) in xs.iter().enumerate() {
        for (i, x) in xs.iter().enumerate() {
        for (i, x) in xs.iter().enumerate() {
        for (i, x) in xs.iter().enumerate() {
        for (i, x) in xs.iter().enumerate() { if !written && places[i] < n && matches!(self.o.n(x.2), AN::Raw(s, _) if self.o.text(s) == "i$") { det |= 1 << places[i] } }
        for (i, x) in xs.iter().enumerate() { if x.0 == Mode::Inst && places[i] < n && args[i] != Do::Omit && self.size(x.2) > 12 { unfound |= 1 << places[i] } }
        for (i, x) in xs.iter().enumerate().rev() {
        for (i, x) in xs.iter().enumerate().rev() {
        for _ in 0..idle { if xs.last().is_some_and(|x| x.0 == Mode::Explicit && blank(self.o, x.2)) { xs.pop(); } }
        for last in [false, true] {
        for mode in [Mode::Explicit, Mode::Inst] {
        for o in os {
        for p in &t.places { lv |= p.sort }
        for p in 0..n { if det >> p & 1 == 1 && t.places[p].mode == Some(Mode::Implicit) { lv |= t.places[p].shown() } }
        for x in xs {
        for x in xs { let k = self.key(x); h = (h.rotate_left(7) ^ k).wrapping_mul(0x9e3779b97f4a7c15) }
        for x in xs { s = s.saturating_add(self.size(x)) }
        go(self.o, a, &mut self.frees.borrow_mut()).to_vec()
        if !*self.often.get(&a)? {
        if !body { r.result = e.root(r.result, false) }
        if !both || self.written == 0 { return r }
        if !matches!(self.o.n(h), AN::Global(_, l) if !self.o.text(l).is_empty()) || self.o.alts.contains_key(&a) { return 0 }
        if !matches!(self.o.text(l), "obj" | "map") || self.lacks(x) == 0 || self.weak(xs.first()?.2) || !self.o.inferable(xs[0].2) { return None }
        if !matches!(self.peek(0), "(" | "{" | "⦃") { return None }
        if !more.is_empty() { r.i += 1; binders.extend(more) }
        if !order.iter().any(|&a| self.o.is_optional(a)) { return None }
        if !self.alone && !self.flat && !self.outer.contains(&v) && self.heads[&v].as_ref().is_some_and(|h| CLASSES.read().unwrap().contains(&**h)) { self.local.insert(v); }
        if !self.leaves.is_empty() { b = self.bring(Some(v), b) }
        if !std::mem::take(&mut self.unwrapped) { if let Some(t) = self.unwrap(t, &order) { self.unwrapped = true; return self.root(t, checked) } }
        if a == NONE { return 0 }
        if body && !matches!(s.body, Body::Term(_)) { continue }
        if body && !s.unfolding.is_empty() {
        if BUSY.with(|b| b.borrow().contains(&me)) { return &NONE }
        if c.is_whitespace() || mark { if let Some(f) = from.take() { r.push(&s[f..i]) } if mark { r.push(&s[i..i + c.len_utf8()]) } } else if from.is_none() { from = Some(i) }
        if checked && !self.alone && k <= n {
        if eq.is_none() { t.shows = !0 }
        if former { s.body = Body::Data { params: 0, ctors: vec![] } }
        if k < xs.len() && !o.inferable(f) { return None }
        if k > 0 {
        if len(&b) < len(&a) { a = b }
        if let ("Category", Some((Some(v), Some(u))), Some(c)) = (o.text(g), o.text(l).split_once(", ").map(|x| (at(x.1), at(x.0))), w.vars.iter().position(|&x| x == c)) { t.cats.push((i, v, u, c)) }
        if let (AN::Global(g, l), true) = (self.o.n(match self.o.n(h) { AN::Site(_, y) => y, _ => h }), xs.is_empty() && !was.is_empty()) {
        if let (AN::Mark(_, x), AN::Mark(k, y)) = (self.o.n(a), self.o.n(r)) { let y = self.entry(x, y); return self.o.mk(AN::Mark(k, y)) }
        if let (Body::Term(b), "def") = (&r.body, s.kind) { let [_, bad] = crate::rec::standing(o, *b); o.refused.extend(bad) }
        if let (true, Some(&x)) = (checked && !self.alone, self.o.alts.get(&a)) { return self.go(x, true) }
        if let AN::Global(g, _) = self.o.n(h) { if let Some(t) = self.tele(g) {
        if let AN::Global(k, _) = o.n(h) { for x in xs { if let Some(d) = type_head(o, x.2) { ABOUT.write().unwrap().entry(d).or_default().insert(o.text(k).into()); } } }
        if let AN::Raw(s, l) = n { if matches!(self.o.text(s), "i$" | "i $") { let x = self.o.lists[l as usize][0]; return self.go(x, checked) } }
        if let AN::Raw(s, l) = n { if self.o.text(s) == "ibold$" {
        if let AN::Raw(s, l) = self.o.n(a) { if matches!(self.o.text(s), "i$" | "i $") { let x = self.o.lists[l as usize][0]; return self.find(x).map(Arc::new) } }
        if let Some(&k) = self.keys.get(&a) { return k }
        if let Some(&r) = seen.get(&(a, inferred)) { return r }
        if let Some(&r) = self.done.get(&(a, checked)) { return r }
        if let Some(&r) = self.etas.get(&a) { return r }
        if let Some(&r) = self.lacking.get(&a) { return r }
        if let Some(&s) = self.sizes.get(&a) { return s }
        if let Some(&w) = self.weak.get(&a) { return w }
        if let Some(&x) = self.o.written.get(&a) { return self.go(x, checked) }
        if let Some(eq) = eq {
        if let Some(i) = places.iter().position(|&p| p == n) {
        if let Some(i) = t.proj.as_ref().and_then(|p| places.iter().position(|&q| q == p.0)).filter(|&i| xs[i].0 == Mode::Inst && args[i] != Do::Omit && !self.o.text(g).contains('◌') && self.o.text(g).contains('-')) {
        if let Some(m) = cell.get() { return m }
        if let Some(r) = self.found.get(&a) { return r.clone() }
        if m == 0 || t[m - 1] != "pub" || t.len() < m + 3 || matches!(t[m], "from" | "use" | "mod" | "open" | "ruleset") { continue }
        if matches!(n, AN::Var(_) | AN::Global(..) | AN::Univ(_) | AN::Nat(_) | AN::Dim(_) | AN::Hole | AN::Raw(..)) { return a }
        if matches!(n, AN::Var(_) | AN::Univ(_) | AN::Nat(_) | AN::Dim(_) | AN::Hole | AN::Site(..)) { return a }
        if n > 0 && self.peek(n + 1) == ":" { Some(n) } else { None }
        if n > 0 { self.funs.insert(v, n); }
        if often != self.often { self.often = often; self.weak.clear(); self.lacking.clear(); self.found.clear() }
        if p.arrows > 0 { self.fuel = 300; self.occ(c, &mut p.cod); self.local.clear() }
        if r.peek(0) == "{" && r.group().is_none() {
        if self.alone && self.free(a).iter().any(|v| !self.outer.contains(v)) { return None }
        if self.flat { return None }
        if self.fuel == 0 { return }
        if self.head_of(a).as_deref() == Some("Enc") { return None }
        if self.known(&format!("{x}◌")) { self.i += 1; let a = self.ops(); return self.o.call(&format!("{x}◌"), "", &[a]) }
        if self.lacks(x) & !t.res.shown_below(|k| k == 0) != 0 { return None }
        if self.leaves.contains_key(&a) { return }
        if self.peek(0) == "Type" { self.i += 1; let from = self.i; self.skip(); let l = self.t[from..self.i].join(" "); return self.o.univ(&l) }
        if self.proof || self.found(a).is_some_and(|r| r.iter().any(|n| n.starts_with(['\0', '\u{1}']))) || p.class.as_deref().is_some_and(|k| matches!(k, "Category" | "Bicategory" | "CategoryStruct" | "Quiver" | "ReflQuiver" | "Groupoid")) { return 0 }
        if self.size(s) < self.size(r) { return s }
        if self.wanted.contains(&v) { self.o.mk(AN::Inst(v, b)) } else { b }
        if t.abbrev && eq.is_none() && matches!(r.o.n(c), AN::Univ(_)) { t.body = t.places.iter().enumerate().filter(|p| p.1.mode != Some(Mode::Inst)).map(|p| Occ::At(p.0 as u8)).collect() }
        if word == "record" { for l in sig.lines().skip(1) { let w = tokens(l); if w.len() > 3 && w[0] == "pub" && w[2] == ":" { t.fields.push((w[1].into(), Some(w[3].into()), None)) } } }
        inst.sort();
        insts[body as usize] = inst;
        k
        k = next;
        let ((open, stopped), floor) = (opened(&line), self.scope.len());
        let (abbrev, instance) = (t[..m].contains(&"abbrev"), t[0] == "instance");
        let (AN::Global(g, l), AN::Var(c)) = (o.n(g), o.n(c)) else { continue };
        let (h, xs) = spine(o, r);
        let (h, xs) = spine(o, x);
        let (h, xs) = spine(self.o, a);
        let (h, xs) = spine(self.o, a);
        let (h, xs) = spine(self.o, b);
        let (h, xs) = spine(self.o, r);
        let (h, xs) = spine(self.o, root);
        let (inst, wanted) = (std::mem::replace(&mut self.inst, inst), std::mem::replace(&mut self.wanted, wanted));
        let (inst, wanted) = if both { (self.inst.clone(), self.wanted.clone()) } else { Default::default() };
        let (Mode::Explicit, AN::App(g, c)) = (b.1, o.n(b.3)) else { continue };
        let (mut by, mut k): (Map<V, A>, usize) = (Map::default(), 0);
        let (mut count, mut order, mut todo): (Map<A, u32>, Vec<A>, Vec<(A, bool)>) = (Map::default(), vec![], vec![(t, false)]);
        let (mut det, mut lv) = (0u64, 0u64);
        let (mut often, mut all): (Map<A, bool>, Map<A, bool>) = Default::default();
        let (mut places, mut k) = (vec![], 0);
        let (mut r, [a, b]) = elide(o, s);
        let (mut todo, mut seen): (Vec<A>, Set<A>) = (if let (true, Body::Term(t)) = (body, &s.body) { vec![*t] } else { s.binders.iter().map(|b| b.ty).chain([s.result]).collect() }, Set::default());
        let (mut u, mut n) = (t, 0);
        let (mut vs, mut b) = (vec![], a);
        let (sig, next) = block(k);
        let (was, (h, mut xs)) = (spine(self.o, a).1, spine(self.o, r));
        let all = (1u64 << t.levels) - 1;
        let AN::Global(g, _) = self.o.n(if let AN::Site(_, x) = self.o.n(h) { x } else { h }) else { return r };
        let AN::Global(g, _) = self.o.n(spine(self.o, x).0) else { return None };
        let AN::Global(g, l) = self.o.n(h) else { return None };
        let AN::Proj(x, l) = self.o.n(h) else { return None };
        let at = self.scope[self.floor..].iter().rev().find(|v| free.contains(v)).copied();
        let at = |x: &str| s.levels.iter().position(|y| y == x);
        let b = fields_once(o, s, unfold, module_of, false);
        let bare = self.o.mk(AN::Global(g, e));
        let binds = self.o.text(g).starts_with(['∀', '∃', '∑', '∏', '⋃', '⋂', '⨆', '⨅', '∫', '⨁']) && (quantifier || !xs.iter().any(|x| matches!(self.o.n(x.2), AN::Lam(..)) && self.eta(x.2).is_some()));
        let blank = |o: &Out, x: A| matches!(o.n(x), AN::Global(g, _) if o.text(g) == "_");
        let both = order.len() < 20_000 && all.len() > often.len();
        let cell = &self.masks[REGISTERED.load(std::sync::atomic::Ordering::Relaxed) as usize];
        let checked = checked && self.weak(a);
        let clause = if abbrev && !lined && k < lines.len() && !lines[k].is_empty() && !std::ptr::eq(text, PRIM) { block(k).0 } else { String::new() };
        let clauses = |o: &Out, a: A| matches!(o.n(a), AN::Elim(x, ..) if matches!(o.n(x), AN::Global(g, _) if o.text(g) == crate::clauses::CLAUSES));
        let close = |mut det: u64| { for j in (0..n).rev() { if det >> j & 1 == 1 && t.places[j].mode == Some(Mode::Implicit) { det |= m.rigid[j] } } det };
        let ct = tokens(&clause);
        let e = crate::print::emit(o, &r, &crate::print::Opts { loose, limit: if loose { 2e5 } else { 1e7 }, ..crate::print::Opts::readable(unfold, fixity) });
        let e = self.bring(None, e);
        let e = self.go(e, true);
        let e = self.o.sym("");
        let eq = (0..ct.len()).find(|&i| ct[i] == "=" && ct[..i].iter().filter(|x| matches!(**x, "{" | "⦃" | "(")).count() == ct[..i].iter().filter(|x| matches!(**x, "}" | "⦄" | ")")).count());
        let f = self.site(a, bare, true);
        let field = t.proj.as_ref().and_then(|p| places.iter().position(|&q| q == p.0)).filter(|&i| xs[i].0 == Mode::Explicit && self.o.inferable(xs[i].2) && !self.o.text(g).contains('◌')
        let fixed = |det: u64| (0..n).filter(|&j| det >> j & 1 == 1 && t.places[j].mode != Some(Mode::Explicit)).fold(0, |l, j| l | t.places[j].shown());
        let former = matches!(word, "data" | "record");
        let free = self.free(a);
        let h = if matches!(self.o.n(h), AN::Global(..)) && xs.iter().any(|x| x.0 == Mode::Inst && loose.contains(&x.1)) { self.site(a, h, true) } else { h };
        let h = spine(self.o, a).0;
        let h = type_head(self.o, t);
        let i = *self.sites.entry((k, outside)).or_insert_with(|| { o.sites.push((k, outside)); o.sites.len() as u32 - 1 });
        let idle = was.iter().rev().filter(|x| x.0 == Mode::Explicit).take_while(|x| matches!(self.o.n(x.2), AN::Raw(s, _) if self.o.text(s) == "i$")).count();
        let inner = |o: &Out, a: A| { let AN::Ann(t, e) = o.n(a) else { unreachable!() }; let AN::Unfold(_, e) = o.n(e) else { unreachable!() }; (t, e) };
        let k = h >> 16;
        let k = self.key(exact);
        let lacks = if levels && field.is_none() { all & !lv } else { 0 };
        let levels = !self.o.text(l).is_empty() && lv & all != all && !(self.bold && !xs.is_empty());
        let lined = k < lines.len() && lines[k].starts_with("unfolding");
        let loose: Vec<Sym> = was.iter().filter(|x| x.0 == Mode::Inst && matches!(self.o.n(x.2), AN::Raw(s, _) if matches!(self.o.text(s), "i$" | "i $"))).map(|x| x.1).collect();
        let m = Masks {
        let m = match n {
        let m = t.iter().take_while(|x| matches!(**x, "instance" | "pattern" | "unfoldable" | "abbrev" | "axiom" | "pub")).count();
        let m = under.as_deref().unwrap_or_else(|| t.masks());
        let mark = "(){}⦃⦄.;,".contains(c);
        let mark = self.scope.len();
        let me = self as *const Tele as usize;
        let more = (take(&mut self.leaves), replace(&mut self.floor, floor));
        let more = if e.term.is_empty() { let mut a = [a, b].concat(); a.sort(); a.dedup(); crate::print::readable(&e, &a, &[], module_of) } else { crate::print::readable(&e, &a, &b, module_of) };
        let more = r.binders();
        let mut a = match x {
        let mut a = self.app();
        let mut again: Set<V> = Set::default();
        let mut args = vec![Do::Check; xs.len()];
        let mut binders = r.binders();
        let mut c = result;
        let mut c = t;
        let mut count: Map<A, u32> = order.iter().map(|&a| (a, 0)).collect();
        let mut e = Elide { o, teles: Map::default(), heads: Map::default(), cands: Set::default(), done: Map::default(), weak: Map::default(), lacking: Map::default(),
        let mut f = h;
        let mut f = self.atom();
        let mut h = 0xcbf29ce484222325u64;
        let mut had: Vec<A> = vec![];
        let mut inst: Vec<String> = e.inst.into_iter().filter(|x| *x != s.name).collect();
        let mut late = vec![];
        let mut levels: Vec<String> = vec![];
        let mut m = 0;
        let mut mix = |x: u64| h = (h.rotate_left(7) ^ x).wrapping_mul(0x9e3779b97f4a7c15);
        let mut outside = false;
        let mut p = Place { name: name.into(), mode, class: if mode == Some(Mode::Inst) { type_head(o, t) } else { None }, ..Default::default() };
        let mut r = Read { o: Out::default(), t, i: m + former as usize, scope: vec![], me: "" };
        let mut r = s.result;
        let mut r = self.go(a, checked);
        let mut r = vec![];
        let mut root = a;
        let mut s = match n { AN::Global(g, l) => self.o.text(g).chars().count() + self.o.text(l).len(), AN::Named(_, _, l, _) => 6 + self.o.text(l).len(), AN::Proj(_, l) => 1 + self.o.text(l).len(), AN::TLam(..) => 9, AN::Ann(..) => 16, AN::Let(..) => 14, AN::Inst(..) => 26, AN::Site(..) => 0, _ => 2 } as u64;
        let mut s = Slot { name: name.clone(), lean: String::new(), kind: "def", levels, binders, result, body: Body::Hole, abbrev, instance, unfolding: if lined { vec![String::new()] } else { vec![] }, mutual: 0 };
        let mut seats: Map<A, (u32, bool)> = Map::default();
        let mut to: Map<A, A> = Map::default();
        let mut typed: Map<A, A> = Map::default();
        let mut unfound = 0u64;
        let mut vs = vec![];
        let mut xs = vec![];
        let mut xs = vec![];
        let n = (1..).take_while(|&k| !matches!(self.peek(k), ":" | "(" | ")" | "{" | "}" | "⦃" | "⦄" | "" | "=" | "." | "," | "→" | "λ")).count();
        let n = o.n(a);
        let n = self.o.n(a);
        let n = self.o.n(a);
        let n = self.o.n(a);
        let n = t.places.len();
        let n = xs.len().wrapping_sub(vs.len());
        let name = r.peek(0).to_string();
        let o = &mut *self.o;
        let o = self.o;
        let o = self.o;
        let operator = self.o.text(g).contains('◌') || self.o.text(g) == "⇓";
        let quantifier = self.o.text(g).starts_with(['∀', '∃']) && !self.o.text(g).contains('ᶠ');
        let r = (n <= xs.len() && xs[n..].iter().zip(&vs).all(|(x, &v)| x.0 == Mode::Explicit && self.o.n(x.2) == AN::Var(v)) && (1..vs.len()).all(|i| !vs[..i].contains(&vs[i])) && match self.o.n(h) {
        let r = if self.peek(0) == "λ" {
        let r = match n {
        let r = self.find(a).or_else(|| self.leaf(a)).map(Arc::new);
        let r = self.go(a, false);
        let r = self.go(t, checked);
        let r = self.o.mk(m);
        let r = self.plan(h, &xs, false).map_or(0, |p| p.lacks);
        let r = self.with(often, t, checked);
        let result = r.term();
        let s = self.with(all, t, checked);
        let shows = tele(g).filter(|t| t.abbrev && !t.former).map_or(!0, |t| t.shows);
        let Some((g, ls)) = &self.at_head else { return 0 };
        let Some((t, rest)) = tys.split_first() else { return self.go(a, !tells) };
        let Some(mut t) = make(&r.o, &s, true) else { continue };
        let t = self.tele(g).filter(|t| t.head.as_deref() == Some("Functor"))?;
        let t = self.tele(g)?;
        let t = tokens(&sig);
        let text = |s: &str| s.bytes().fold(0xcbf29ce484222325u64, |h, b| (h ^ b as u64).wrapping_mul(0x100000001b3));
        let under = if self.open.is_empty() { None } else { let (open, memo) = (&self.open, &mut self.through); Some(self.under.entry(g).or_insert_with(|| Arc::new(masks_under(&t, open, memo))).clone()) };
        let w = match self.o.n(a) {
        let wanted = (0..k.min(n)).filter(|j| t.places[*j].mode == Some(Mode::Implicit) && !places.contains(j)).fold(written, |w, j| w | 1 << j);
        let was = (replace(&mut self.open, open), replace(&mut self.stopped, stopped), take(&mut self.under), take(&mut self.through), take(&mut self.done), take(&mut self.weak), take(&mut self.found));
        let word = t[m];
        let written = xs.iter().zip(&args).any(|(x, a)| x.0 == Mode::Inst && *a != Do::Omit && !matches!(self.o.n(x.2), AN::Raw(s, _) if matches!(self.o.text(s), "i$" | "i $")));
        let written: u64 = xs.iter().zip(&places).filter(|(x, _)| x.0 == Mode::Implicit).fold(0, |w, (_, &p)| w | 1 << p);
        let x = self.peek(0);
        let x = self.peek(0);
        let x = self.pinned(x);
        line.extend(self.open.iter().cloned());
        loop {
        loop {
        ls.iter().enumerate().fold(0, |m, (i, l)| if shows >> i.min(63) & 1 == 1 { m | l } else { m })
        lv |= fixed(det);
        lv |= fixed(det);
        m
        match &mut r.body {
        match (self.o.n(a), t) {
        match n {
        match o.n(a) {
        match o.n(h) {
        match o.n(spine(o, c).0) { AN::Univ(l) => p.sort = self.level(o.text(l)), AN::Global(g, l) if !o.text(l).is_empty() => p.at_head = Some((o.text(g).into(), o.text(l).split(',').map(|x| self.level(x)).collect())), _ => {} }
        match self.o.n(h) {
        match self.o.n(h) {
        match self.o.n(t) {
        p
        r
        r
        r
        r
        r
        r
        r
        r
        r.i += 1;
        r.i += 1;
        r.unfolding = short_line(&r.unfolding);
        reg(&name).write().unwrap().insert(name.as_str().into(), Arc::new(t));
        return register(o, &Slot { body: Body::Data { params: s.binders.len(), ctors: vec![] }, ..s.clone() })
        s
        seen.insert((a, inferred), r);
        self.below.iter().filter(|b| at(b.0)).fold(0, |m, b| { let shows = tele(&b.1).map_or(0, |t| if t.former { !0 } else if t.abbrev { t.shows } else { 0 }); b.2.iter().enumerate().fold(m, |m, (i, l)| if shows >> i.min(63) & 1 == 1 { m | l } else { m }) })
        self.bind(v, t);
        self.bring(None, r)
        self.done.clear(); self.leaves.clear();
        self.done.insert((a, checked), r);
        self.etas.insert(a, r);
        self.found.insert(a, r.clone());
        self.fuel -= 1;
        self.fuel = 300; self.occ(t, &mut p.occ);
        self.heads.insert(v, h);
        self.i += 1;
        self.keys.insert(a, k);
        self.lacking.insert(a, r);
        self.leaves.insert(a, at);
        self.o.lams(&vs, r)
        self.o.mk(AN::Site(i, x))
        self.o.parts(n, |x| if x != NONE { xs.push(x) });
        self.o.parts(n, |x| xs.push(x));
        self.scope.extend(&vs);
        self.scope.truncate(mark);
        self.sizes.insert(a, s);
        self.weak.insert(a, w);
        self.written = 0;
        Some(o.apps(f, &xs[k..]))
        Some(Plan { args, places, levels, lacks, outside: outside && field.is_none(), field })
        Some(self.o.mk(AN::Proj(x, l)))
        Some(to[&t]).filter(|&r| r != t)
        Some(vec![format!("\u{1}{a}")])
        static NONE: Masks = Masks { rigid: vec![], cod: vec![], res: 0, through: 0, said: 0, plainly: 0 };
        thread_local!(static BUSY: std::cell::RefCell<Vec<usize>> = Default::default());
        UNFOLDS.set(o.nodes.iter().filter_map(|n| match *n { AN::Unfold(k, _) if k < crate::out::INLINE => Some((k, unfold(k))), _ => None }).filter(|x| !x.1.is_empty()).collect());
        use std::mem::{replace, take};
        w
        while !self.ends() {
        while let (AN::Lam(v, b), true) = (o.n(f), k < xs.len()) { by.insert(v, xs[k]); f = b; k += 1 }
        while let (AN::Lam(v, b), true) = (self.o.n(a), vs.len() < n) { vs.push(v); a = b }
        while let AN::Lam(v, x) = self.o.n(b) { vs.push(v); b = x }
        while let AN::Pi(_, _, _, b) = o.n(r) { r = b }
        while let AN::Pi(_, _, _, b) = r.o.n(c) { c = b }
        while let AN::Pi(_, _, d, b) = self.o.n(u) { if matches!(self.o.n(d), AN::Global(g, _) if self.o.text(g) == "𝕀") { break } n += 1; u = b }
        while let AN::Pi(_, v, d, b) = o.n(c) {
        while let AN::Proj(x, _) = self.o.n(root) { root = x }
        while let Some((a, done)) = todo.pop() {
        while let Some(a) = todo.pop() {
        while let Some(n) = self.group() {
        while self.peek(0) == "." { let l = self.peek(1); self.i += 2; a = match self.o.n(a) { AN::Global(..) => self.o.global(if l == self.me { "⋆" } else { l }, ""), _ => self.o.proj(a, l) } }
        xs.iter().fold(f, |f, x| self.o.mk(if x.0 == Mode::Explicit { AN::App(f, x.2) } else { AN::Named(f, x.0, x.1, x.2) }))
        xs.iter().fold(f, |f, x| self.o.mk(if x.0 == Mode::Explicit { AN::App(f, x.2) } else { AN::Named(f, x.0, x.1, x.2) }))
        xs.retain(|x| x.0 != Mode::Inst || !loose.contains(&x.1));
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        } else if self.group().is_some() {
        } else {
        } }
        } }
        }).then(|| { for _ in &vs { let AN::App(f, _) = self.o.n(b) else { unreachable!() }; b = f } b }).filter(|&f| n == 0 || { let free = self.o.variables(&[f]); !vs.iter().any(|v| free.contains(v)) });
        };
        };
        };
        };
        };
        };
    (a, xs)
    (open, stopped)
    (r, insts)
    /** nothing implicit is written */ bold: bool, proof: bool,
    // a folder's own files come last: their names win
    // antt compares the calls of a shut definition by their arguments
    // inferred: the place gives it no type
    // not where the statement would come to t ≡ t
    // What a goal shows stays unshared, if that costs less than half as much again.
    /// A binder's type, the result or the body.
    /// A connective: unfolded too it shows its arguments.
    /// A right side: helpers under where, and each clause, by themselves.
    /// A term that stands often as an instance, and that no look-up finds, is bound once.
    /// A variable of a class, bound inside a term or as a field, can be an instance.
    /// About the length of the text.
    /// e under unfold … in: nothing is bound outside.
    /// f at xs, if no variable is caught and a head is left.
    /// f for λ x y. f x y, where f is a function by its written type.
    /// F.obj at an object that shows the levels of F.
    /// Fields of variables that can be instances behind a let, and those that a look-up has to find
    /// for each arrow: the binder that is its domain
    /// in the whole type, and behind its arrows
    /// It is the field of this name of the argument at this place.
    /// It makes a record: the labels, each with the place of its argument.
    /// label, the head of its type, and the projection function
    /// r, the text of an entry a of a tactic's list: blanks that only led to an instance go, and the match finds the levels of a bare lemma.
    /// t without the optional types of what stands once.
    /// The instances from which a look-up makes the term again.
    /// The leaf is wanted below the innermost binder of its variables.
    /// The levels for whose sake a writes those of its head.
    /// the levels that its body shows
    /// the levels that the type shows: as its universe, and at its head
    /// The name at the head of a term's type.
    /// the same at the heads of the head's arguments
    /// Types and levels read better than an instance of the same length, but for a category, or where a let would have to bring it.
    /// Unfolded, it is stuck on an argument.
    /// Variables that are instances behind a let, and those of them that a look-up has to find
    /// What the line and the unfolds around open.
    /// while names are still registered, and after
    attempt(|| {
    below: Vec<(u8, Arc<str>, Vec<u64>)>,
    cats: Vec<(usize, usize, usize, usize)>,
    class: Option<Arc<str>>,
    classes.insert("Coded".into());
    doms: Vec<Option<u8>>,
    done: Map<(A, bool), A>, weak: Map<A, bool>, lacking: Map<A, u64>, found: Map<A, Option<Arc<Vec<String>>>>, keys: Map<A, u64>, sites: Map<(u64, bool), u32>,
    fields: Vec<(String, Option<Arc<str>>, Option<String>)>,
    fixed: bool,
    flex: bool, proof: bool,
    fn app(&mut self) -> A {
    fn apply(o: &mut Out, mut f: A, xs: &[A]) -> Option<A> {
    fn at_object(&mut self, h: A, xs: &[(Mode, Sym, A)]) -> Option<A> {
    fn atom(&mut self) -> A {
    fn below(&mut self, v: V, f: impl FnOnce(&mut Self) -> A) -> A { self.scope.push(v); let b = f(self); self.scope.pop(); self.under(v, b) }
    fn bind(&mut self, v: V, t: A) {
    fn binders(&mut self) -> Vec<Binder> {
    fn bring(&mut self, at: Option<V>, mut b: A) -> A {
    fn dear(&mut self, p: &Place, a: A) -> u64 {
    fn ends(&self) -> bool { let x = self.peek(0); matches!(x, ")" | "}" | "⦄" | "" | "→" | "×" | "," | ";" | "=" | "where" | ":" | "]" | "|" | "∥₁" | "⟫" | "∣₁" | "in") || self.known(&format!("◌{x}◌")) || self.known(&format!("◌{x}")) }
    fn entry(&mut self, a: A, r: A) -> A {
    fn eta(&mut self, a: A) -> Option<A> {
    fn eval(os: &[Occ], open: &Set<String>, memo: &mut Map<Arc<str>, u64>) -> u64 {
    fn field(o: &Out, x: A, l: &str) -> Option<A> {
    fn find(&mut self, a: A) -> Option<Vec<String>> {
    fn found(&mut self, a: A) -> Option<Arc<Vec<String>>> {
    fn free(&self, a: A) -> Vec<V> {
    fn go(&mut self, a: A, checked: bool) -> A {
    fn go(o: &mut Out, a: A, inferred: bool, seen: &mut Map<(A, bool), A>) -> A {
    fn group(&self) -> Option<usize> {
    fn head_of(&mut self, a: A) -> Option<Arc<str>> {
    fn key(&mut self, a: A) -> u64 {
    fn known(&self, s: &str) -> bool { reg(s).read().unwrap().contains_key(s) }
    fn lacks(&mut self, a: A) -> u64 {
    fn lam(&mut self, a: A, tys: &[Option<A>], tells: bool) -> A {
    fn lams(&self, mut a: A, most: u8) -> (u8, A) { let mut n = 0; while let (AN::Lam(_, b) | AN::TLam(_, _, b), true) = (self.o.n(a), n < most) { a = b; n += 1 } (n, a) }
    fn leaf(&mut self, a: A) -> Option<Vec<String>> {
    fn level(&self, l: &str) -> u64 { self.levels.iter().position(|x| x == l.trim_matches(['(', ')', ' ']).trim_end_matches(" + 1")).map_or(0, |i| 1 << i) }
    fn list(&mut self, l: List, checked: bool) -> List { let xs: Vec<A> = self.o.lists[l as usize].clone().into_iter().map(|x| self.go(x, checked)).collect(); self.o.list(&xs) }
    fn masks(&self) -> &Masks {
    fn occ(&mut self, a: A, r: &mut Vec<Occ>) {
    fn offer(&mut self, v: V, t: A) {
    fn ops(&mut self) -> A {
    fn pattern(&mut self, mut a: A, n: usize, checked: bool) -> A {
    fn peek(&self, k: usize) -> &'a str { self.t.get(self.i + k).copied().unwrap_or("") }
    fn pinned(&mut self, a: A) -> A {
    fn place(&mut self, name: &str, mode: Option<Mode>, t: A) -> Place {
    fn plan(&mut self, h: A, xs: &[(Mode, Sym, A)], checked: bool) -> Option<Plan> {
    fn root(&mut self, t: A, checked: bool) -> A {
    fn shown(&self) -> u64 {
    fn shown_below(&self, at: impl Fn(u8) -> bool) -> u64 {
    fn site(&mut self, exact: A, x: A, outside: bool) -> A {
    fn size(&mut self, a: A) -> u64 {
    fn skip(&mut self) { let mut d = 0; loop { match self.peek(0) { "(" | "{" | "⦃" | "[" => d += 1, ")" | "}" | "⦄" | "]" => d -= 1, "" => return, _ => {} } self.i += 1; if d <= 0 { return } } }
    fn tele(&mut self, g: Sym) -> Option<Arc<Tele>> { let o = &*self.o; self.teles.entry(g).or_insert_with(|| tele(o.text(g))).clone() }
    fn term(&mut self) -> A {
    fn under(&mut self, v: V, mut b: A) -> A {
    fn unfolded(&mut self, mut line: Vec<String>, e: A) -> A {
    fn unwrap(&mut self, t: A, order: &[A]) -> Option<A> {
    fn walk(d: &std::path::Path, r: &mut Vec<String>) { let Ok(l) = std::fs::read_dir(d) else { return }; let mut l: Vec<_> = l.flatten().map(|e| e.path()).collect(); l.sort_by_key(|p| (!p.is_dir(), p.clone())); for p in l { if ["SolverAdapter", "src/Link"].iter().any(|x| p.to_string_lossy().contains(x)) { continue } if p.is_dir() { walk(&p, r) } else if p.extension().is_some_and(|x| x == "antt") { r.push(std::fs::read_to_string(p).unwrap()) } } }
    fn want(&mut self, a: A) {
    fn weak(&mut self, a: A) -> bool { !self.alone && self.o.alts.contains_key(&a) || self.weak_call(a) }
    fn weak_call(&mut self, a: A) -> bool {
    fn whole(&mut self, t: A) -> A {
    fn with(&mut self, often: Map<A, bool>, t: A, checked: bool) -> A {
    for (i, b) in bs.iter().enumerate() {
    for (i, c) in s.char_indices() {
    for _ in 0..2 { read_text(PRIM); read_text(crate::dec::SIGS); for t in &texts { read_text(t) } read_text(crate::dec_arith::SIGS) }
    for b in &bs { let p = w.place(&b.0, Some(b.1), b.3); t.places.push(p); w.vars.push(b.2) }
    for b in &mut s.binders { b.ty = go(o, b.ty, true, &mut seen) }
    for body in [false, true] {
    for c in crate::items::all_constants() { if crate::env::decl(c).class { for r in crate::base::all(c) { if r.open == "data" { classes.insert(r.antt.clone()); } } } }
    for d in dirs { walk(std::path::Path::new(d), &mut texts) }
    if !a.as_ref().is_ok_and(|x| x.0.term.contains("let ")) { return a }
    if !parsed && !s.abbrev && s.kind == "def" && !s.name.ends_with("-coded") { (t.former, t.shut) = (true, true) }
    if b.is_ok() && len(&b) <= len(&a) + len(&a) / 2 { b } else { a }
    if bs.len() > 60 || s.levels.len() > 60 { return None }
    if len(&a) >= 5000 {
    if let (Body::Record(_), true) = (&s.body, crate::env::find(&s.lean).and_then(crate::base::made).is_some() && crate::base::twin_home(&s.name).is_some()) {
    if let Some(f) = from { r.push(&s[f..]) }
    if let Some(op) = s.strip_suffix("⟬◌⟭◌").map(|x| format!("{x}◌")).filter(|x| GIVEN.contains(&&**x)) { return fixity(&op) }
    if let Some(t) = make(o, s, false) { reg(&s.name).write().unwrap().insert(s.name.as_str().into(), Arc::new(t)); }
    if let Some(x) = crate::note::fixity(s) { return Some(x) }
    if matches!(s.body, Body::Record(_) | Body::Data { .. }) && crate::env::find(&s.lean).is_some_and(|c| crate::env::decl(c).class) { CLASSES.write().unwrap().insert(s.name.clone()); }
    if parsed && !s.abbrev && matches!(&*s.name, "◌≤ᵖ◌" | "◌<ᵖ◌" | "◌∣ᵖ◌" | "◌∈ᵖ◌" | "◌⊆ₗᵖ◌" | "◌⊂ₗᵖ◌") { (t.former, t.shut) = (true, true) }
    if parsed && matches!(&*s.name, "∀ᵖ" | "∃ᵖ" | "◌∧ᵖ◌" | "◌∨ᵖ◌" | "◌↔ᵖ◌" | "◌≡ᵖ◌" | "Nonemptyᵖ") { (t.former, t.shut, t.fixed) = (true, true, true) }
    if s == "◌&◌" { return Some(('r', 35)) }
    if s.instance {
    if s.kind != "thm" || !idle(o, short) { s.result = short }
    if s.kind == "def" && s.mutual == 0 && !s.unfolding.is_empty() { LINES.write().unwrap().insert(s.name.clone(), (s.unfolding.clone(), s.abbrev)); }
    inst: Set<String>,
    let (lines, about) = (LINES.read().unwrap(), ABOUT.read().unwrap());
    let (mut below, mut todo): (Set<&String>, Vec<&String>) = (Set::default(), r.iter().flat_map(|n| t.get(n)).flat_map(|l| &l.0).collect());
    let (mut open, mut todo): (Set<String>, Vec<&String>) = (Set::default(), line.iter().collect());
    let (mut r, mut from) = (vec![], None);
    let (mut r, mut todo): (Vec<String>, Vec<&String>) = (vec![], line.iter().collect());
    let b = fields_once(o, s, unfold, module_of, true);
    let block = |k: usize| { let n = lines[k + 1..].iter().take_while(|l| l.starts_with(' ')).count(); (lines[k..=k + n].join("\n"), k + n + 1) };
    let idle = |o: &Out, mut a: A| { while let AN::Pi(_, _, _, b) = o.n(a) { a = b } let eta = |mut x: A| { while let AN::Lam(v, b) | AN::TLam(v, _, b) = o.n(x) { match o.n(b) { AN::App(f, y) if o.n(y) == AN::Var(v) => x = f, _ => break } } x }; matches!(spine(o, a).1[..], [.., l, r] if eta(l.2) == eta(r.2)) };
    let len = |r: &Result<(crate::print::Emitted, String), Fail>| r.as_ref().map_or(usize::MAX, |x| x.0.term.len() + x.0.body.len());
    let lines: Vec<&str> = text.lines().map(|l| if l.trim_start().starts_with("--") { "" } else { l.split(" -- ").next().unwrap() }).collect();
    let mut a = fields_once(o, s, unfold, module_of, false);
    let mut bs: Vec<(String, Mode, V, A)> = s.binders.iter().map(|b| (b.name.clone(), b.mode, b.var, b.ty)).collect();
    let mut classes = CLASSES.write().unwrap();
    let mut insts = [vec![], vec![]];
    let mut k = 0;
    let mut r = s.clone();
    let mut r = s.result;
    let mut r: Vec<String> = r.iter().filter(|n| !below.contains(n)).cloned().collect();
    let mut seen = Map::default();
    let mut t = Tele { levels: s.levels.len(), instance: s.instance, abbrev: s.abbrev && s.unfolding.is_empty(), head: type_head(o, r), ..Default::default() };
    let mut texts = vec![];
    let mut w = Walk { o, vars: vec![], levels: &s.levels, local: vec![], fuel: 0, parsed };
    let mut xs = vec![];
    let short = go(o, s.result, true, &mut seen);
    let stopped = open.iter().filter(|n| tele(n).is_some_and(|t| t.flex)).flat_map(|n| about.get(n.as_str())).flatten().cloned().collect();
    let t = LINES.read().unwrap();
    levels: usize, former: bool, /** a former by being shut */ shut: bool, abbrev: bool, pub instance: bool,
    lined: Vec<String>,
    local: Set<V>, wanted: Set<V>, outer: Set<V>, funs: Map<V, usize>, etas: Map<A, Option<A>>, sizes: Map<A, u64>, again: Set<V>, fields: Set<V>,
    loop { match o.n(a) { AN::App(f, x) => { xs.push((Mode::Explicit, 0, x)); a = f } AN::Named(f, m, l, x) => { xs.push((m, l, x)); a = f } _ => break } }
    Masks { rigid: t.places.iter().map(|p| eval(&p.occ, open, memo)).collect(), cod: t.places.iter().map(|p| eval(&p.cod, open, memo)).collect(), res: eval(&t.res.occ, open, memo), through: 0, said: 0, plainly: 0 }
    masks: [OnceLock<Masks>; 2],
    match &mut s.body {
    match &s.body {
    match o.n(spine(o, t).0) { AN::Global(g, _) => Some(o.text(g).into()), _ => None }
    match s { "◌⨾◌" => return Some(('l', 20)), "◌✕◌" => return Some(('l', 70)), _ => {} }
    mk: Vec<(String, usize)>,
    name: String, mode: Option<Mode>,
    o: &'a mut Out,
    occ: Vec<Occ>, cod: Vec<Occ>, arrows: u8,
    often: Map<A, bool>, leaves: Map<A, Option<V>>, scope: Vec<V>, written: u32, /** a constructor's type, which takes no let */ flat: bool, floor: usize, unwrapped: bool, /** every term tells its own type, so that it can be shared */ alone: bool, bringing: Vec<A>, frees: std::cell::RefCell<Map<A, Arc<Vec<V>>>>,
    open.retain(|n| tele(n).is_some_and(|t| t.shut && !t.fixed));
    open: Set<String>, stopped: Set<Arc<str>>, under: Map<Sym, Arc<Masks>>, through: Map<Arc<str>, u64>,
    places: Vec<Place>, res: Place, body: Vec<Occ>, head: Option<Arc<str>>,
    proj: Option<(usize, String)>,
    r
    r
    r.sort();
    shows: u64,
    Some(match g { "Π_coded'" => ("Π_coded", &[2, 3]), "Σ_coded'" => ("Σ_coded", &[2, 3]), "El-coded'" => ("El-coded", &[]), "Prod-coded" => ("Σ_coded", &[1, 3]), _ => return None })
    Some(match s { "◌⬝◌" | "◌⬝₀" | "◌⬝₁" => ('l', 200), "◌≡◌" | "◌≢◌" => ('n', 4), "◌∙◌" => ('r', 30), "◌∎" | "◌≤∎⟨◌⟩" | "◌<∎⟨◌⟩" => ('n', 3), "◌≡⟨◌⟩◌" | "◌≡≤⟨◌⟩◌" | "◌≡<⟨◌⟩◌" | "◌≤≡⟨◌⟩◌" | "◌<≡⟨◌⟩◌" => ('r', 2), "¬◌" => ('n', 3), "◌∨₁◌" | "◌⊎◌" => ('r', 1), "◌↔◌" => ('n', 0), "◌≤◌" | "◌<◌" | "◌≥◌" | "◌>◌" | "◌∈◌" | "◌⊆◌" | "◌⊂◌" | "◌∣◌" => ('n', 50), _ => return None })
    Some(t)
    sort: u64, at_head: Option<(Arc<str>, Vec<u64>)>,
    t.proof = matches!(s.kind, "thm" | "aux") || parsed && matches!(t.head.as_deref(), Some("El" | "◌≡◌" | "◌≐◌" | "◌↔◌" | "Path" | "∥◌∥₁" | "¬◌" | "⊥"));
    t.res = w.place("", None, r);
    tele(name).is_some_and(|t| { let n = t.places.iter().filter(|p| p.mode == Some(Mode::Explicit)).count(); explicit < n && (named < t.places.len() - n || !levels && t.levels > 0) })
    teles: Map<Sym, Option<Arc<Tele>>>, heads: Map<V, Option<Arc<str>>>, cands: Set<V>,
    while k < lines.len() {
    while let AN::Pi(_, _, _, b) = o.n(t) { t = b }
    while let AN::Pi(m, v, t, b) = o.n(r) { bs.push((o.text(o.vars[v as usize].hint).into(), m, v, t)); r = b }
    while let Some(n) = todo.pop() { if below.insert(n) { todo.extend(t.get(n).iter().flat_map(|l| &l.0)) } }
    while let Some(n) = todo.pop() { if open.insert(n.clone()) { todo.extend(lines.get(n).iter().flat_map(|l| &l.0)) } }
    while let Some(n) = todo.pop() { match t.get(n) { Some((l, true)) => todo.extend(l), _ => if !r.contains(n) { r.push(n.clone()) } } }
    xs.reverse();
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    })
#[derive(Clone, Copy, PartialEq)]
#[derive(Default)]
#[derive(Default)]
#[derive(Default)]
#[repr(align(64))]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
// The signatures that are written by hand. A rough reading: operators have one precedence.
//! The readable text: levels, implicit arguments and instances that antt finds again are left out.
/// A call that lacks explicit arguments and has left something out means another thing at each use.
/// A field of a record that is written out is what it holds.
/// A shut type that hides its arguments once it unfolds.
/// An explicit form of an instance of the base.
/// Every slot, with its final marks, before any is made readable.
/// For a name, the classes that have an instance at it.
/// Registers the pub declarations at the top level of a text.
/// The base's files; twice, so that operators are known.
/// The explicit places for a category: the place, those of its two levels, and the place of its objects.
/// The fixity of the operators that the text names.
/// The instance takes this premise from the goal.
/// The masks where these definitions unfold.
/// The operators that Base.Given has with a place for the instance.
/// The readable fields of a slot, for print::json.
/// The same line in fewer names: an abbrev with a line unfolds where that line does, and a definition brings its own line.
/// The slot with what can be left out left out, and the instances that must be in scope for its signature and for its body.
/// What a body's line opens, and the classes whose look-ups an instance stops there, since it fits anything.
/// What a call of this name gives: p a proof, t a type, proposition or instance, d data.
/// Where a binder stands in a type: bare, or under an argument of a name (the flag: counted among the explicit places).
const GIVEN: [&str; 19] = ["◌+◌", "◌*◌", "◌-◌", "◌/◌", "◌⊔◌", "◌⊓◌", "◌∪◌", "◌∩◌", "◌≤◌", "◌<◌", "◌∣◌", "◌≤ᵖ◌", "◌<ᵖ◌", "◌∣ᵖ◌", "◌•◌", "◌+ᵥ◌", "◌^◌", "◌∈◌", "◌∈ᵖ◌"];
enum Do { Omit, /** an instance that the types tell */ Blank, Check, Infer, /** inferred, but for the levels at its head */ Pinned, /** a λ whose body tells, and whose binders are typed by these arguments */ Lam(bool, bool) }
enum Occ { At(u8), Under(Arc<str>, u8, bool, Vec<Occ>) }
fn alias(g: &str) -> Option<(&'static str, &'static [usize])> {
fn elide(o: &mut Out, s: &Slot) -> (Slot, [Vec<String>; 2]) {
fn fields_once(o: &mut Out, s: &Slot, unfold: &dyn Fn(u32) -> Vec<String>, module_of: &dyn Fn(&str) -> String, loose: bool) -> Result<(crate::print::Emitted, String), Fail> {
fn make(o: &Out, s: &Slot, parsed: bool) -> Option<Tele> {
fn masks_under(t: &Tele, open: &Set<String>, memo: &mut Map<Arc<str>, u64>) -> Masks {
fn opened(line: &[String]) -> (Set<String>, Set<Arc<str>>) {
fn reg(name: &str) -> &'static RwLock<Map<Arc<str>, Arc<Tele>>> { &REG[name.bytes().fold(7usize, |h, b| h.wrapping_mul(131).wrapping_add(b as usize)) % 1021].0 }
fn spine(o: &Out, mut a: A) -> (A, Vec<(Mode, Sym, A)>) {
fn tokens(s: &str) -> Vec<&str> {
fn type_head(o: &Out, mut t: A) -> Option<Arc<str>> {
impl Elide<'_> {
impl Place {
impl Tele {
impl Walk<'_> {
impl<'a> Read<'a> {
pub fn categories(name: &str) -> Vec<(usize, usize, usize, usize)> { tele(name).map_or(vec![], |t| t.cats.clone()) }
pub fn fields(o: &mut Out, s: &Slot, unfold: &dyn Fn(u32) -> Vec<String>, module_of: &dyn Fn(&str) -> String) -> Result<(crate::print::Emitted, String), Fail> {
pub fn fixity(s: &str) -> Option<(char, u16)> {
pub fn flex(name: &str) -> bool { tele(name).is_some_and(|t| t.flex && t.head.is_none()) }
pub fn gives(name: &str) -> char { tele(name).map_or('d', |t| if t.instance || t.head.as_deref().is_none_or(|h| h == "Ω") && !t.proof { 't' } else if t.proof { 'p' } else { 'd' }) }
pub fn open_call(name: &str, levels: bool, named: usize, explicit: usize) -> bool {
pub fn read_base(dirs: &[String]) {
pub fn read_text(text: &str) {
pub fn reduce(o: &mut Out, s: &mut Slot) {
pub fn register(o: &Out, s: &Slot) {
pub fn said(name: &str, binder: &str) -> bool { crate::inst::said_proof(name, binder) || tele(name).is_some_and(|t| t.places.iter().position(|p| p.name == binder).is_some_and(|i| t.masks().said >> i & 1 == 1)) }
pub fn short_line(line: &[String]) -> Vec<String> {
pub fn tele(name: &str) -> Option<Arc<Tele>> { reg(name).read().unwrap().get(name).cloned() }
pub static REGISTERED: std::sync::atomic::AtomicBool = std::sync::atomic::AtomicBool::new(false);
pub struct Tele {
static ABOUT: LazyLock<RwLock<Map<Arc<str>, Set<Arc<str>>>>> = LazyLock::new(Default::default);
static CLASSES: LazyLock<RwLock<Set<String>>> = LazyLock::new(Default::default);
static LINES: LazyLock<RwLock<Map<String, (Vec<String>, bool)>>> = LazyLock::new(Default::default);
static PRIM: &str = "pub record Unit {ℓ} : Type ℓ where\nabbrev pub tt {ℓ} : Unit {ℓ}\npub data ⋆ : Type 0 where\npub data ⊥ : Type 0 where\nabbrev pub absurd {ℓ} : {A : Type ℓ} → ⊥ → A\nabbrev pub ¬◌ {ℓ} : Type ℓ → Type ℓ\npub data ∥◌∥₁ {ℓ} (A : Type ℓ) : Type ℓ where\nabbrev pub Path {ℓ} : (A : Type ℓ) → A → A → Type ℓ\nabbrev pub IsProp {ℓ} : Type ℓ → Type ℓ\nabbrev pub IsSet {ℓ} : Type ℓ → Type ℓ\nabbrev pub ◌≡◌ {ℓ} : {A : Type ℓ} → A → A → Type ℓ\nabbrev pub ◌≢◌ {ℓ} : {A : Type ℓ} → A → A → Type ℓ\nabbrev pub ◌↔◌ {ℓ κ} : Type ℓ → Type κ → Type (ℓ ⊔ κ)\nabbrev pub ◌≃◌ {ℓ κ} : Type ℓ → Type κ → Type (ℓ ⊔ κ)\nabbrev pub ◌&&◌ : Bool → Bool → Bool\nabbrev pub ◌||◌ : Bool → Bool → Bool\nabbrev pub ◌∨₁◌ {ℓ κ} : Type ℓ → Type κ → Type (ℓ ⊔ κ)\npub data ◌⊎◌ {ℓ κ} (A : Type ℓ) (B : Type κ) : Type (ℓ ⊔ κ) where\npub data ℕ : Type 0 where\npub data Bool : Type 0 where\npub data List {ℓ} (A : Type ℓ) : Type ℓ where\npub data Option {ℓ} (A : Type ℓ) : Type ℓ where\npub refl {ℓ} : {A : Type ℓ} {a : A} → a ≡ a\npub sym {ℓ} : {A : Type ℓ} {a b : A} → a ≡ b → b ≡ a\n";
static REG: LazyLock<Vec<Shard>> = LazyLock::new(|| (0..1024).map(|_| Shard::default()).collect());
struct Elide<'a> {
struct Masks { rigid: Vec<u64>, cod: Vec<u64>, res: u64, through: u64, /** under record and data types alone */ said: u64, plainly: u64 }
struct Place {
struct Plan { args: Vec<Do>, places: Vec<usize>, levels: bool, /** the levels that nothing shows */ lacks: u64, outside: bool, /** written x.label, x being this argument */ field: Option<usize> }
struct Read<'a> { o: Out, t: Vec<&'a str>, i: usize, scope: Vec<(&'a str, V)>, me: &'a str }
struct Shard(RwLock<Map<Arc<str>, Arc<Tele>>>);
struct Walk<'a> { o: &'a Out, vars: Vec<V>, levels: &'a [String], local: Vec<V>, fuel: u32, parsed: bool }
thread_local!(static ALONE: std::cell::Cell<bool> = const { std::cell::Cell::new(false) });
thread_local!(static UNFOLDS: std::cell::RefCell<Map<u32, Vec<String>>> = Default::default());
use crate::out::*;
use crate::util::*;
use std::sync::{Arc, LazyLock, OnceLock, RwLock};
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
