














                            continue;
                            if &**x != "_" { let (l, r) = Self::brackets(*m); p.put(" "); p.put(l); p.put(n); if **x != **n { p.put(" = "); p.put(x) } p.put(r) }
                        continue;
                        field += 1;
                        for w in t.chars() { match w { '$' => u.push_str(xs.next().unwrap()), w => u.push(w) } }
                        if i > 0 { if let Some(w) = parts.next().filter(|w| !w.is_empty()) { p.put(w); p.put(" ") } }
                        if i > 0 { p.gap() }
                        if i > 0 || !name.starts_with('◌') { p.put(" ") }
                        if let Some((m, n)) = ms.as_ref().and_then(|m| m.get(field - 1)).filter(|m| m.0 != Mode::Explicit) {
                        if sh[i] == b'h' { continue }
                        let (l, r) = if x.mode == Mode::Explicit { ("", "") } else if p.opts.readable && !p.uses_var(b, x.var) && !p.called(b).iter().any(|h| p.uses_var(h.1, x.var) || p.uses_var(h.2, x.var)) { continue } else { Self::brackets(x.mode) };
                        let (m, x) = (&ms[i], p.kid(k, i + 1));
                        let (mut xs, mut u) = (xs.iter(), String::new());
                        let i = order.as_ref().map_or(i, |o| o[i]);
                        let u = if u.starts_with('(') { crate::rec::braces(&u) } else { let b = crate::rec::braces(&format!("({u})")); b.strip_prefix('(').and_then(|b| b.strip_suffix(')')).map_or(b.clone(), String::from) };
                        let x = &s.binders[k.parse::<usize>().unwrap()];
                        match *m { None => p.term(x, if i + 1 == ms.len() && p.trailing(x, if end { TOP } else { prec }) { TOP } else { ARG }), Some((m, l)) => { let (a, b) = Self::brackets(m); p.put(a); p.put(p.text(l)); p.put(" = "); p.term(x, TOP); p.put(b) } }
                        match p.node(p.kid(j, 1)) { AN::TLam(w, u, c) if u == t && !group.iter().any(|g| p.uses_var(t, g.0)) => { group.push((w, c)); j = p.kid(j, 1) } _ => break }
                        match xs.get(i + 1) { Some(h) if sh[i + 1] == b'h' && &**h != "_" => { p.put("("); p.put(x); p.put(" → "); p.put(h); p.put(")") } _ => p.put(x) }
                        p.gap();
                        p.put(&u);
                        p.put(parts[i]); p.put(" ")
                        return p.put(" ↦ ");
                        words.push((format!("{l}{}{r}", x.name), Some(x.name.clone()).filter(|_| !l.is_empty())));
                        }
                    // Lean reads 𝓝 f x and f x ⁻¹ the other way
                    _ => {}
                    AN::Ann(..) if i == 0 && !typed && self.o.is_optional(key.node) => continue,
                    AN::Lam(..) if i == 0 && typed => self.keys[x as usize].typed = true,
                    AN::Lam(..) if i == 1 && !typed => continue,
                    AN::Let(..) if i == 1 && typed => self.keys[x as usize].typed = true,
                    else if let (Some(r), AN::Global(g, _)) = (rest.strip_prefix('g'), match p.node(x) { AN::Site(_, y) => p.o.n(y), n => n }) { rest = r; p.global(g) }
                    else if let Some(r) = rest.strip_prefix(';') { rest = r; p.term(x, ARG + 1) }
                    else if let Some(r) = rest.strip_prefix([',', ':']) { rest = r; p.term(x, TOP) }
                    else { p.term(x, ARG + 1) }
                    for &c in p.list(ms) { if let AN::Global(g, _) = p.o.n(c) { p.uses.insert(p.text(g)[1..].into()); } }
                    for (g, s) in group.iter().zip(names) { old.push(p.set(g.0, s)) }
                    for (i, &(v, c)) in group.iter().enumerate() { let s = if p.uses_var(c, v) && !group[i + 1..].iter().any(|g| g.0 == v) { p.fresh_over(v, b, &all) } else { "_".into() }; all.push(s.clone()); names.push(s) }
                    for (i, x) in xs.iter().enumerate() {
                    for c in w.chars() { match c { '$' => t.push_str(xs.next().unwrap()), c => t.push(c) } }
                    for i in 0..ms.len() {
                    for i in 1..=m { p.gap(); p.term(p.kid(k, i), ARG) }
                    h = self.kid(h, 0);
                    i += 1;
                    if !parts[i].is_empty() {
                    if !self.plain(h) || !matches!(self.node(h), AN::App(..)) { break }
                    if a == u32::MAX { a = b }
                    if c != '$' { continue }
                    if c == '↦' { face = true }
                    if dots > 0 { rest = &rest[dots..]; p.lams(x, dots, |p, xs| { p.put(&xs.join(" ")); p.put(". ") }) }
                    if let Some(k) = w.strip_prefix('@') {
                    if let Some(t) = name.strip_prefix('\u{1}') {
                    if m > 0 { p.put(" as") }
                    if name.starts_with('◌') { p.uses.insert(name.into()); } else { p.global(c) }
                    if p.has_lets(j) || !p.plain(x) || !matches!(p.node(x), AN::TLam(..)) { break }
                    if t.ends_with("= _}") || t.ends_with("= _⦄") { continue }
                    j = x;
                    ks.push(if (face || t.starts_with("cunfold ")) && !self.atom(x) { self.visit_wall(x, dots) } else { self.visit(x, dots > 0 || t[at + 1..].starts_with([',', ';', ':']), dots) })
                    let (first, AN::TLam(v, t, b)) = (j, p.node(j)) else { unreachable!() };
                    let (mut a, mut b) = (self.keys[x as usize].up, k);
                    let (sh, ms, mut field) = (sh.as_bytes(), crate::rec::modes(name), 0);
                    let (x, dots) = (p.kid(k, i), rest.bytes().take_while(|&b| b == b'.').count());
                    let (x, dots) = (xs[ks.len()], t[at + 1..].bytes().take_while(|&b| b == b'.').count());
                    let at = if i == 0 && left { if same('l') { own } else { own + 1 } } else if i + 1 == n && right { if same('r') { own } else { own + 1 } } else if { let mut y = x; while p.plain(y) && matches!(p.node(y), AN::Mark(..)) { y = p.kid(y, 0) } p.plain(y) && matches!(p.node(y), AN::Raw(s, _) if ["rw ", "simp "].iter().any(|w| p.text(s)[1..].starts_with(w))) } { TOP } else { op(0) };
                    let at = if n == 1 && own >= op(1000) && at == own + 1 { ARG } else { at };
                    let at = if p.end && p.trailing(x, TOP) { TOP } else { at };
                    let label = t.strip_prefix(['{', '⦃']).map(|x| x.split([' ', '}', '⦄']).next().unwrap().to_string());
                    let mut group = vec![(v, b)];
                    let mut names: Vec<Rc<str>> = vec![];
                    let mut parts = name.split('◌').skip(1).filter(|_| name.starts_with('◌'));
                    let mut t = String::new();
                    let name = p.text(c);
                    let same = |c: char| assoc == c && p.fixity_of(x) == Some((c, own));
                    let t = match t.split_once("\u{2}=\u{2}") { Some((l, r)) if !l.contains('(') => { let end = r.chars().next_back().unwrap(); let p = crate::rec::braces(&r[..r.len() - end.len_utf8()]); format!("{l} = {}{end}", p.strip_prefix('(').and_then(|p| p.strip_suffix(')')).filter(|p| !p.contains(',')).unwrap_or(&p)) } _ => crate::rec::braces(&t) };
                    let x = p.kid(j, 1);
                    p.end = false;
                    p.end = i + 1 == n && right && (par || !more && (end || prec == TOP)) && (at < ARG || p.trailing(x, TOP));
                    p.head(p.kid(k, 0));
                    p.put(" ("); p.put(&names.join(" ")); p.put(" : "); p.term(p.kid(first, 0), TOP); p.put(")");
                    p.put(" ↦ ")
                    p.put("elim "); p.term(p.kid(k, 0), ARG + 1);
                    p.put("elim");
                    p.put_level(&rest[..at]);
                    p.term(x, at);
                    rest = &rest[at + 1..];
                    return self.paren(prec > APP, |p| { p.head(h); for (i, &x) in xs.iter().enumerate() { p.gap(); match ms.get(i) { Some((m, n)) if *m != Mode::Explicit => { let (l, r) = Self::brackets(*m); p.put(l); p.put(n); p.put(" = "); p.term(x, TOP); p.put(r) } _ => p.term(x, ARG) } } });
                    self.keys[x as usize].up = a;
                    while a != b { if self.keys[a as usize].deep > self.keys[b as usize].deep { a = self.keys[a as usize].up } else { b = self.keys[b as usize].up } }
                    while p.opts.readable && !p.has_lets(j) && p.plain(p.kid(j, 1)) {
                    words.push((t, label));
                    xs.push(self.kid(h, 1));
                    }
                    }
                    }
                    }
                    }
                    }
                &binders[..]
                // A term that is checked only has its type at each place only if the type's variables mean the same there.
                _ => return ('d', "s".into()),
                _ => return None,
                AN::App(f, _) | AN::Mark(_, f) | AN::Site(_, f) => a = f,
                AN::App(f, _) | AN::Named(f, ..) | AN::Site(_, f) | AN::Mark(_, f) | AN::Let(_, _, _, f) | AN::TLam(_, _, f) | AN::Lam(_, f) | AN::Inst(_, f) | AN::Unfold(_, f) | AN::Ann(_, f) => a = f,
                AN::Global(g, _) => return Some(self.text(g)),
                AN::Global(g, _) => { let k = crate::pretty::gives(self.text(g)); return (k, if k == 'p' { "h".into() } else { word(self.text(g)) }) }
                AN::Pi(..) | AN::Sigma(..) | AN::Univ(_) => return ('t', "T".into()),
                AN::Proj(x, l) => { let (k, l) = (self.gives(x).0, self.text(l)); return if k == 'p' { ('p', "h".into()) } else if l.starts_with("to_") || l == "coded" || l == "carrier" { ('t', word(l)) } else { ('d', word(l)) } }
                AN::Raw(..) | AN::Coe(..) => return ('p', "h".into()),
                AN::Raw(t, xs) if matches!(self.text(t), "ikeep$" | "i$," | "i$, " | "c$:") => a = self.list(xs)[0],
                AN::Unfold(k, e) if k == INLINE || self.unfolds.get(&k).is_some_and(|u| u.is_empty()) => a = e,
                AN::Var(v) => return if self.text(self.o.vars[v as usize].hint).starts_with('h') { ('p', "h".into()) } else { ('d', "s".into()) },
                else { p.put(". "); p.body(j, x, TOP) }
                for &c in self.list(cs) { ks.push(self.visit(c, true, 0)) }
                for &m in self.list(ms) { ks.push(self.visit(m, false, 0)) }
                for &x in xs.iter().rev() { ks.push(self.visit(x, false, 0)) }
                for (at, c) in t.char_indices() {
                for (i, &l) in p.list(ls).iter().enumerate().skip(from) { if i > from { p.put(";") } p.gap(); p.put(p.text(l)); p.put(" = "); p.term(p.kid(k, i), TOP) }
                for (i, &x) in xs[..n].iter().enumerate() {
                for i in crate::sig::order(&s.name, words.iter().map(|w| w.1.as_deref())).unwrap_or_else(|| (0..words.len()).collect()) { p.put(" "); p.put(&words[i].0) }
                for i in m + 1..key.n as usize { p.gap(); if i > m + 1 { p.put("| ") } p.term(p.kid(k, i), TOP) }
                for w in p.text(g).split(' ').skip(1) {
                for x in p.unfolds[&u].clone().iter() { p.gap(); p.put_global(x); p.uses.insert(x.clone()); }
                if !p.has_lets(j) && p.plain(x) && !p.keys[x as usize].typed && matches!(p.node(x), AN::Lam(..)) { p.beside = all; p.patterns(x, 1, 2, |p, xs| { for x in xs { p.put(" "); p.put(x) } p.put(". ") }) }
                if !right { p.put(" "); p.put(parts[n]) }
                if crate::rec::opened(self.o, s, i, *t) { self.indent = pad + 2; self.newline(); self.put("pub open "); self.put(l); self.put(" use *") }
                if from == 1 { let x = p.kid(k, 0); p.paren(!p.named(x) && !matches!(p.node(x), AN::Var(_)), |p| p.term(x, TOP)); p.put(" ") }
                if g == "_" || g == self.who { pin = PINNED }
                if let (Some(t), 0) = (states, i.flags & INFER) { let fv = self.info[&t].fv; if self.meets(fv, &self.again) { states = None } else { self.leaned.push(fv) } }
                if let Some(&k) = self.memo.get(&(a, home)) { return k }
                if let Some(b) = bar { p.bars[b] += 1 }
                if let Some(b) = bar { p.bars[b] -= 1 }
                if let Some(i) = at { *x = format!("{}{tuple}{}", &x[..i], &x[i + old.len()..]).into(); break }
                if let Some(ms) = match self.node(h) { AN::Global(g, _) if h & ATOM != 0 => crate::rec::modes(self.text(g)), _ => None } {
                if m != Mode::Explicit { crate::fail!("print", "an inner binder in braces") }
                if m > 1.5 && (m - 1.0) * size > self.tune.1 + 4.0 * m { bound = true; typed = true; eff = h }
                if marks { self.put(marks_of(s)) }
                if matches!(p.node(p.kid(k, 0)), AN::Global(g, _) if p.text(g) == crate::wf::FUNCTION) {
                if matches!(self.o.n(h), AN::Global(g, _) if plain(self.text(g))) { ms.fill(None) }
                if p.share && p.s.len() - p.line > p.indent && !p.s.ends_with('(') { p.newline() }
                if p.typed(t) { p.put(" : "); p.term(p.kid(k, 2), TOP) }
                if proof { self.put("λ "); self.put(&names[k]); self.put(".") } else { self.put("("); self.put(&names[k]); self.put(" : "); self.term(self.kid(chain[k], 0), TOP); self.put(") →") }
                if rest == "$g only ($,)" && matches!(p.node(p.kid(k, 1)), AN::Var(_)) { rest = "$g only $" }
                if rest.get(1..5) == Some("elim") { rest = &rest[1..] }
                if s.instance { self.put("instance ") }
                if self.opts.readable && self.operator(h, &xs, prec, end) { return }
                if self.opts.sink && eff > 0.0 {
                if t != 0 { self.put(" : "); self.term(t, TOP) }
                if tactic(g) || l.is_empty() && crate::names::is_ctor(g) || crate::dec_arith::by_goal(g) { 0 } else { both }
                if x & ATOM != 0 { continue }
                let (g, l) = (self.text(g), self.text(l));
                let (m, size) = (key.abs / h, self.info[&key.node].size as f64);
                let (mark, mut old, mut j) = (p.trail.len(), vec![], k);
                let (mark, x) = (p.trail.len(), p.name[&v].clone());
                let (mut h, mut ms) = (key.node, vec![]);
                let (mut h, mut xs) = (a, vec![]);
                let (mut h, mut xs) = (k, vec![]);
                let (mut n, mut j) = (1, self.kid(k, 0));
                let (mut rest, mut i) = (p.text(t)[1..].trim_start(), 0);
                let (r, s) = (self.visit(l[0], false, 0), self.visit(l[1], false, 0));
                let (s, line) = (std::mem::take(&mut self.s), std::mem::take(&mut self.line));
                let (sh, AN::Global(c, _)) = (self.text(sh), self.o.n(c)) else { crate::fail!("print", "a case without a constructor") };
                let (t, xs, mut ks, mut face) = (self.text(t), self.list(xs), vec![], false);
                let at = x.match_indices(&*old).find(|m| x[..m.0].chars().last().is_none_or(|c| "( ".contains(c)) && x[m.0 + old.len()..].chars().next().is_none_or(|c| "),".contains(c))).map(|m| m.0);
                let b = self.kid(k, 0);
                let b = self.under(v, k, |p| p.visit(b, false, 0));
                let b = self.under(v, k, |p| p.visit(b, lams > 1, lams.saturating_sub(1)));
                let bare = self.named(x) || matches!(self.node(x), AN::Var(_) | AN::Proj(..)) || matches!(self.node(x), AN::Global(g, l) if self.text(l).is_empty() && (self.opts.readable || "𝐄𝐍𝐂𝐕𝐋𝐎𝐅𝐆𝐐𝐏".contains(self.text(g))));
                let e = self.visit(e, false, 0);
                let from = p.list(ls).first().is_some_and(|&l| p.text(l) == "\u{1}") as usize;
                let h = self.keys[key.home as usize].eff;
                let i = under!(v, b, 6);
                let l = self.list(l);
                let last = self.trailing(*xs.last().unwrap(), if end { TOP } else { prec });
                let m = p.list(ms).len();
                let mark = p.trail.len();
                let mark = p.trail.len();
                let mark = p.trail.len();
                let mut all: Vec<Rc<str>> = vec![];
                let mut ks = vec![self.visit(h, true, 0)];
                let mut ks = vec![self.visit(x, false, 0)];
                let mut words: Vec<(String, Option<String>)> = vec![];
                let mut x = self.kid(k, 0);
                let mut xs = xs.iter();
                let old = vec![p.set(v, s)];
                let old = vec![p.set(v, s)];
                let order = match self.o.n(match self.o.n(h) { AN::Site(_, g) => g, _ => h }) { AN::Global(g, _) if plain(self.text(g)) => None, AN::Global(g, _) => crate::sig::order(self.text(g), ms.iter().map(|m| m.map(|m| self.text(m.1)))), _ => None };
                let par = prec > APP && matches!(self.o.n(x), AN::Global(_, l) if !self.text(l).is_empty());
                let path = std::mem::replace(&mut self.s, s) + if ua { ".0" } else { ".1" };
                let s = if p.uses_var(p.list(l)[2], v) { p.fresh_var(v) } else { "_".into() };
                let s = if x.chars().count() > 3 { let b = ["i", "j", "k", "l"].into_iter().find(|b| p.free(b)).unwrap_or("i"); p.fresh(b.into(), false) } else { p.fresh(format!("{}'", x.trim_matches(['«', '»'])).into(), false) };
                let s = p.fresh("a".into(), false);
                let s = p.fresh_var(v);
                let t = if self.typed(t) { Some(self.visit(t, false, 0)) } else { None };
                let t = self.keys[l as usize].states;
                let t = self.under(v, k, |p| p.visit(l[2], false, 0));
                let x = if self.free(l) && !l.starts_with(|c: char| c.is_ascii_digit()) { let l: Rc<str> = l.as_str().into(); self.take(l.clone(), l) } else { let x = self.fresh_var(*v); self.put(" as "); self.put(&x); x };
                let x = p.kid(j, 1);
                let x = self.kids[x];
                let x = self.visit(l[3], false, 0);
                loop {
                loop {
                loop { match self.o.n(h) { AN::App(f, _) => { ms.push(None); h = f } AN::Named(f, m, l, _) => { ms.push(Some((m, l))); h = f } _ => break } }
                match n {
                match self.var_ty(v) { Some(t) => if self.info(t).flags & PINNED == 0 { i & TYPED } else { 0 }, None => 0 }
                match t { Some(t) => self.close(k, &[e, b, t]), None => self.close(k, &[e, b]) }
                ms.reverse();
                old.push(self.set(if ua { a } else { b }, path.into()));
                old.push(self.set(x.0, names[k].clone()));
                p.binder(k, v, b, " →", if p.opts.readable { ARROW } else { TIMES }, TOP)
                p.body(k, p.kid(k, 0), TOP)
                p.body(k, p.kid(k, 0), TOP);
                p.body(k, p.kid(k, 1), TOP);
                p.body(k, p.kid(k, 2), TOP);
                p.gap(); p.put("[");
                p.put(" = ")
                p.put(" = "); p.term(p.kid(k, 0), TOP); p.put(" in"); p.gap();
                p.put(" ]")
                p.put(" in"); p.gap();
                p.put(")"); p.gap(); p.term(p.kid(k, 3), ARG + 1)
                p.put("coe "); p.term(p.kid(k, 0), ARG); p.put(" "); p.term(p.kid(k, 1), ARG); p.put(" (");
                p.put("let "); p.put(&s); p.put(" : "); p.term(p.kid(k, 0), TOP); p.put(" = "); p.term(p.kid(k, 1), TOP); p.put(" in "); p.put(&s);
                p.put("let instance "); p.put(&s); p.put(" = "); p.put(&x); p.put(" in"); p.gap();
                p.put("record ");
                p.put("unfold");
                p.put("{");
                p.put("λ");
                p.put(&s); p.put(". ");
                p.put(&s.name);
                p.put(if key.n == 0 { "}" } else { " }" })
                p.put(if p.instance(t) { "let instance " } else { "let " }); p.put(&s);
                p.put_level(rest.split('\u{7}').next().unwrap())
                p.release(mark)
                p.release(mark)
                p.unset(old); p.release(mark)
                p.unset(old); p.release(mark)
                p.unset(old); p.release(mark);
                self.close(k, &[b])
                self.close(k, &[r, s, t, x])
                self.close(k, &ks)
                self.close(k, &ks)
                self.close(k, &ks)
                self.gap();
                self.globals.insert(g);
                self.indent = pad + 2; self.newline(); self.indent = pad + 6;
                self.indent = pad + 2; self.newline(); self.indent = pad + 6;
                self.keys[x as usize].abs += eff;
                self.lams(b, sh.len(), |p, xs| {
                self.line = line;
                self.name.insert(*v, x);
                self.paren(!bare, |p| p.term(x, TOP));
                self.paren(par, |p| p.put_atom(x, TOP))
                self.paren(prec > APP, |p| {
                self.paren(prec > APP, |p| { p.head(h); for (i, &x) in xs.iter().enumerate() { p.gap(); p.term(x, if last && i + 1 == xs.len() { TOP } else { ARG }) } })
                self.paren(prec > TOP, |p| p.patterns(k, n, 2, |p, xs| { p.put("λ"); for x in xs { p.put(" "); p.put(x) } p.put(". ") }))
                self.put(" : "); self.telescope(*t);
                self.put(" = "); self.open(l, TOP)
                self.put("."); self.put(self.text(l))
                self.put("pub "); self.put(&head);
                self.put("pub "); self.put(l);
                self.put(c); self.put(" : "); self.telescope_to(*t, true, false);
                self.put_lets(chain[k]);
                self.term(h, ARG);
                size = (g.len() + if l.is_empty() { 0 } else { l.len() + 3 }) as u32;
                states = mark.filter(|&t| t != NONE && self.info[&t].flags & PINNED == 0 && self.in_scope(self.info[&t].fv, h.0.max(self.wall.0)));
                while let AN::App(f, x) | AN::Named(f, _, _, x) = self.o.n(h) { xs.push(x); h = f }
                while let Some(at) = rest.find('$') {
                while self.opts.readable && self.plain(x) && matches!(self.node(x), AN::Proj(_, p) if crate::rec::passes(self.text(p))) { x = self.kid(x, 0) }
                while self.plain(j) && !self.keys[j as usize].typed && matches!(self.node(j), AN::Lam(..)) { n += 1; j = self.kid(j, 0) }
                while up != key.home && (self.keys[up as usize].tight || self.keys[up as usize].eff > eff * 1.2) { up = self.keys[up as usize].up }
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
                } else {
                })
                })
            && (!self.calls || { let mut x = a; while let AN::Mark(_, y) = self.o.n(x) { x = y } matches!(self.o.n(x), AN::Raw(s, _) if self.text(s).ends_with(" at $;")) });
            && (!self.opts.loose || i.size >= match self.gives(a).0 { 'p' => 40, 'd' => 300, _ => 2000 })
            *self.count.get_mut(&b).unwrap() -= 1;
            // a Raw "cNelim …" takes the last N binders itself
            _ => unreachable!(),
            _ => unreachable!(),
            _ => unreachable!(),
            _ => {}
            _ => {}
            AN::Ann(..) => self.paren(prec > TOP, |p| {
            AN::Ann(..) if !key.typed && self.o.is_optional(key.node) => self.term(self.kid(k, 1), prec),
            AN::Ann(t, e) => { kid!(t, 16); kid!(e, 0); both }
            AN::Ann(t, e) => { let t = self.visit(t, false, 0); let e = self.visit(e, false, 0); self.close(k, &[t, e]) }
            AN::Ann(t, e) if self.o.is_optional(a) => { kid!(t, 0); size = 0; kid!(e, 0); TYPED }
            AN::App(..) => {
            AN::App(f, x) => { let at = matches!(self.o.n(x), AN::Var(v) if { let t = self.o.vars[v as usize].ty; t != NONE && self.is_dim(t) }); let f = self.visit(f, !at && !self.partial(f), 0); if f & ATOM == 0 { self.keys[f as usize].tight = true } let x = self.visit(x, false, 0); self.close(k, &[f, x]) }
            AN::App(f, x) => { let i = kid!(f, 2); kid!(x, 0); if i & INFER != 0 { both } else { 0 } }
            AN::Case(_, sh, b) => { let n = self.text(sh).len(); let b = self.visit(b, n > 0, n); self.close(k, &[b]) }
            AN::Case(c, _, b) => { let i = self.info(c); size = i.size; kid!(b, 2); 0 }
            AN::Case(c, sh, _) => {
            AN::Coe(v, l) => self.paren(prec > APP, |p| {
            AN::Coe(v, l) => {
            AN::Coe(v, l) => { let l = self.list(l); kid!(l[0], 10); kid!(l[1], 0); under!(v, l[2], 0); kid!(l[3], 0); both }
            AN::Dim(d) => self.put(if d == 0 { "0" } else { "1" }),
            AN::Elim(_, ms, _) => self.paren(prec > TOP, |p| {
            AN::Elim(x, ms, cs) => {
            AN::Elim(x, ms, cs) => { kid!(x, 16); for &m in self.list(ms) { kid!(m, 2); } for &c in self.list(cs) { kid!(c, 3); } if self.list(ms).is_empty() || matches!(self.o.n(x), AN::Global(g, _) if self.text(g) == crate::wf::FUNCTION) { 0 } else { both } }
            AN::Global(g, l) => {
            AN::Global(g, l) => { let l = self.text(l); if l.is_empty() || self.inside.contains(self.text(g)) { self.global(g) } else { self.paren(prec > APP, |p| { p.global(g); p.put(" {"); p.put_level(l); p.put("}") }) } }
            AN::Hole => self.put("?h"),
            AN::Hole => { size = 2; pin = PINNED; 0 }
            AN::Inst(v, _) => self.paren(prec > TOP, |p| {
            AN::Inst(v, x) => { let i = kid!(x, 24); let c = self.cell(v, 0); fv = self.union(fv, c); i & !PINNED }
            AN::Lam(..) => {
            AN::Lam(..) if self.opts.readable && self.section(k) => {}
            AN::Lam(v, b) => {
            AN::Lam(v, b) => {
            AN::Let(_, t, e, b) if self.instance(t) => { let e = self.visit(e, true, 0); let b = self.walled(k, |p| p.visit(b, false, 0)); self.close(k, &[e, b]) }
            AN::Let(v, t, ..) => self.paren(prec > TOP, |p| {
            AN::Let(v, t, e, b) => {
            AN::Let(v, t, e, b) => { if self.typed(t) { kid!(t, 3); } kid!(e, 12); under!(v, b, 0) & (both | PRETYPE) }
            AN::Mark(..) => self.term(self.kid(k, 0), prec),
            AN::Mark(_, x) => kid!(x, 0) & !PINNED,
            AN::Mark(_, x) => { let x = self.visit(x, true, 0); self.close(k, &[x]) }
            AN::Named(..) => {
            AN::Named(..) => {
            AN::Named(f, _, l, x) => { let i = kid!(f, 6 + self.text(l).len() as u32); kid!(x, 0); if i & INFER != 0 && !matches!(self.o.n(x), AN::Global(g, _) if self.text(g) == "sealed") { both } else { 0 } }
            AN::Nat(_) | AN::Dim(_) => { size = 2; 0 }
            AN::Nat(n) => { write!(self.s, "{}", self.o.nats[n as usize].to_string()).unwrap() }
            AN::Pi(_, v, t, b) | AN::Sigma(v, t, b) => { let i = kid!(t, 8); let j = under!(v, b, 0); if (i | j) & PRETYPE != 0 || self.is_dim(t) { PRETYPE } else if i & j & INFER != 0 { both } else { 0 } }
            AN::Pi(_, v, t, b) | AN::Sigma(v, t, b) | AN::TLam(v, t, b) => { let t = self.visit(t, false, 0); let b = self.under(v, k, |p| p.visit(b, false, 0)); self.close(k, &[t, b]) }
            AN::Pi(m, v, _, b) => self.paren(prec > ARROW, |p| {
            AN::Proj(_, l) => {
            AN::Proj(x, _) => { let x = self.visit(x, false, 0); self.close(k, &[x]) }
            AN::Proj(x, l) => { kid!(x, 2 + self.text(l).len() as u32); both }
            AN::Raw(t, _) => self.paren(prec > TOP, |p| {
            AN::Raw(t, _) if matches!(self.text(t), "ikeep$" | "i$," | "i$, " | "c$:") => self.term(self.kid(k, 0), prec),
            AN::Raw(t, _) if self.text(t)[1..].starts_with("split ") => self.split(k, prec),
            AN::Raw(t, xs) => {
            AN::Raw(t, xs) => { let t = self.text(t); for &x in self.list(xs) { kid!(x, 1); } if t[1..].starts_with("rw ") || t[1..].starts_with("simp ") || t == "c$:" || t == "i$, " { pin = 0 } if t == "i$," { pin = PINNED } size = size.saturating_add(t.len() as u32); if t.starts_with('i') { both } else { 0 } }
            AN::Record(_, xs) | AN::Tuple(xs) => { let ks: Vec<u32> = self.list(xs).iter().map(|&x| self.visit(x, false, 0)).collect(); self.close(k, &ks) }
            AN::Record(ls, _) if self.list(ls).first().is_none_or(|&l| self.text(l) != "0") => self.paren(prec > APP, |p| {
            AN::Record(ls, xs) => { for (&l, &x) in self.list(ls).iter().zip(self.list(xs)) { kid!(x, 5 + self.text(l).len() as u32); } size = size.saturating_add(10); 0 }
            AN::Sigma(v, _, b) => self.paren(prec > if self.opts.readable && self.uses_var(b, v) { ARROW } else { TIMES }, |p| if p.opts.readable { p.binder(k, v, b, " ×", TIMES, TIMES + 1) } else { p.binder(k, v, b, " ×", APP, APP) }),
            AN::Site(_, x) => {
            AN::Site(k, x) => { let i = kid!(x, 0); pin = 0; if self.o.sites[k as usize].1 { 0 } else { i & both } }
            AN::TLam(..) => self.paren(prec > TOP, |p| {
            AN::TLam(v, t, b) => { kid!(t, 8); under!(v, b, 2) & both }
            AN::Tuple(_) | AN::Record(..) => { self.put("("); for i in 0..key.n as usize { if i > 0 { self.put(","); self.gap() } self.term(self.kid(k, i), TOP) } self.put(")") }
            AN::Tuple(xs) => { for &x in self.list(xs) { kid!(x, 2); } 0 }
            AN::Unfold(_, e) | AN::Inst(_, e) => { let e = self.walled(k, |p| p.visit(e, false, 0)); self.close(k, &[e]) }
            AN::Unfold(k, e) => { let i = kid!(e, 0); if self.unfold_names(k).is_empty() { i & !PINNED } else { size = size.saturating_add(20); 0 } }
            AN::Unfold(u, _) => self.paren(prec > TOP, |p| {
            AN::Univ(l) => { let l = self.text(l); self.paren(prec > APP, |p| { p.put("Type "); p.paren(l.contains(' '), |p| p.put_level(l)) }) }
            AN::Univ(l) => { size = 5 + self.text(l).len() as u32; both }
            AN::Var(v) => { fv = self.cell(v, 0); size = 2; both }
            AN::Var(v) => { let Some(s) = self.name.get(&v).cloned() else { crate::fail!("unbound", "the variable {} is not bound", self.text(self.o.vars[v as usize].hint)) }; self.put(&s) }
            assert!(!self.has_lets(k) || n > 0);
            Body::Data { ctors, .. } => for (c, t) in ctors {
            Body::Data { ctors, .. } => { self.inside.insert(&s.name); for c in ctors { self.info(c.1); self.globals.insert(&c.0); } }
            Body::Record(fs) => for (i, (l, v, t)) in fs.iter().enumerate() {
            Body::Record(fs) => for f in fs { self.info(f.2); },
            Body::Term(t) => { self.info(*t); }
            e.body = p.take_text();
            env: Map::default(), level: 0, wall: (0, 0), stamp: 0, stamps: 0, homes: vec![], share: false, calls: false, again: Set::default(), leaned: vec![],
            for &v in &vs { let s = if self.uses_var(b, v) || vs.len() > 1 && !self.before_iff(b) { self.fresh_over(v, b, &all) } else { self.fresh("h".into(), false) }; all.push(s.clone()); names.push(s) }
            for (i, &x) in xs.iter().enumerate().skip(n) { p.gap(); let last = i + 1 == xs.len() && p.trailing(x, if end { TOP } else { prec }); p.term(x, if last { TOP } else { ARG }) }
            for (i, x) in self.kids_of(k).enumerate() {
            for (k, x) in bs.iter().enumerate() {
            for (v, s) in vs.into_iter().zip(names) { old.push(self.set(v, s)) }
            for (x, s) in bs[i..j].iter().zip(names) { self.name.insert(x.var, s); }
            for x in &mut names {
            home = if h.0 > self.wall.0 { h.1 } else { self.wall.1 };
            i = j;
            if !inline {
            if !s.unfolding.is_empty() { p.put("unfolding"); p.indent = 4; for u in &s.unfolding { p.gap(); p.put(u); p.uses.insert(u.clone()); } p.indent = 0; p.newline() }
            if !self.env.get(&v).map_or(self.name.contains_key(&v), |e| e.0 <= level) { return false }
            if !self.is_split(k) { break }
            if !self.leaned.iter().any(|&s| self.meets(s, &self.again)) { break x }
            if !self.leaned.iter().any(|&s| self.meets(s, &self.again)) { break }
            if *c == 0 { self.live.remove(&s); }
            if bound && key.states != 0 && key.states & ATOM == 0 { self.keys[key.states as usize].abs += eff }
            if bound && self.opts.sink {
            if i == 0 { self.indent = pad + 2; self.newline(); self.put("where") }
            if i > 0 { self.gap() }
            if i > 0 { self.indent = pad; self.newline() }
            if k & ATOM != 0 || !stated.insert(k) { continue }
            if key.bound && key.states != 0 { todo.push(key.states) }
            if key.cand && key.abs > 0.0 {
            if let AN::Ann(..) = self.node(l) { self.put(" : "); self.term(self.kid(l, 0), TOP); self.put(" = "); self.term(self.kid(l, 1), TOP) } else {
            if let Some(x) = left { p.term(x, own + 1); p.put(" ") }
            if let Some(x) = right { p.put(" "); p.term(x, own + 1) }
            if matches!(self.o.n(g), AN::Global(x, l) if crate::pretty::open_call(self.text(x), !self.text(l).is_empty(), n[0], n[1])) { return false }
            if n == 0 { head(self, &[]); self.term(0, TOP) } else { self.beside = s.binders.iter().map(|b| b.name.as_str().into()).collect(); self.lams(0, n, head) }
            if n > 0 { self.binders(&rest[..n]) } else { let x = self.fixed(&rest[0].name); self.name.insert(rest[0].var, x); self.root(rest[0].ty, self.beside_arrow(rest[0].ty, true, ARROW + 1), self.opts.sig_tree) }
            if p.share && p.s.len() - p.line > p.indent && !p.s.ends_with('(') { p.newline() }
            if premise { self.root(a, self.beside_arrow(a, true, TIMES + 1), tree); self.put(" →"); self.gap(); continue }
            if proof && !late.is_empty() { self.lets.insert(last, std::mem::take(&mut late)); self.put_lets(last) }
            if proof { e.term = self.take_text(); e.term_uses = self.take_uses(own) } else { e.sig = self.take_text(); e.uses = self.take_uses(own) }
            if proof { self.indent = 2; self.put(&lhs_of(&head)); self.put(" = ") }
            if self.as_clauses(h).is_none() { break }
            if self.free(&s) && !crate::names::is_global(&s) { return self.take(base, s.into()) }
            if self.s.len() - self.line > self.indent && !self.s.ends_with('(') { self.newline() }
            if self.s.len() as f64 > 4.0 * self.opts.limit { crate::fail!("too-large", "the text has over {} bytes", self.s.len()) }
            if self.uses_var(self.keys[f as usize].node, w) { break }
            if t != NONE { self.info(t); }
            if thm { e.kind = "thm".into() }
            if thm { e.term = p.take_text(); e.term_uses = p.take_uses(&own); return e }
            if thm { e.uses = p.take_uses(&own) }
            if tuples > 1 && self.plain(k) && !self.keys[k as usize].typed && matches!(self.node(k), AN::Lam(..)) { let (s, e) = next(self, k); names.push(s); ks.push(e); k = self.kid(k, 0); continue }
            if ua || ub {
            k = self.kid(k, 0);
            k = self.kid(k, 0);
            k = self.kid(self.kid(f, 0), 0);
            keys: vec![], kids: vec![], post: vec![], memo: Map::default(), lets: Map::default(), letname: Map::default(), lettexts: Set::default(),
            kk.eff = eff; kk.bound = bound; kk.typed = typed; kk.up = up; kk.deep = deep;
            ks.push((k, None));
            ks.push(e);
            ks.push(e);
            let (a, e) = next(self, f);
            let (AN::Global(g, _), n) = (self.o.n(g), self.text(sh).len()) else { unreachable!() };
            let (AN::Var(w), f) = (self.node(self.kid(k, 0)), self.kid(k, 1)) else { break };
            let (b, e) = next(self, self.kid(f, 0));
            let (b, mut j) = (&bs[i], i + 1);
            let (b, s) = self.trail.pop().unwrap();
            let (first, AN::Pi(_, v, t, b)) = (k, self.node(k)) else { unreachable!() };
            let (l, r) = Self::brackets(b.mode);
            let (l, r) = Self::brackets(m);
            let (left, right) = match self.node(k) { AN::Pi(_, _, t, b) => (self.beside_arrow(t, true, left), if self.has_lets(k) { right } else { self.beside_arrow(b, false, right) }), _ => (left, right) };
            let (mark, mut old) = (self.trail.len(), vec![]);
            let (mut bound, mut typed) = (false, key.typed);
            let (mut g, mut n) = (f, [0, 0]);
            let (name, (cons, cases)) = (self.name[&v].clone(), self.as_clauses(h).unwrap());
            let (v, rest) = self.cells[s as usize];
            let AN::Case(g, sh, b) = self.o.n(c) else { unreachable!() };
            let AN::Lam(v, b) = self.node(k) else { crate::fail!("print", "a pattern lacks its λ") };
            let arrow = |b: &Binder| self.opts.readable && b.mode == Mode::Explicit && self.o.anon.contains(&b.var) && !self.uses_var(s.result, b.var) && !rest.iter().any(|x| self.uses_var(x.ty, b.var));
            let base: Rc<str> = if self.opts.readable { self.gives(self.keys[l as usize].node).1.into() } else { "s".into() };
            let c = self.live.get_mut(&s).unwrap(); *c -= 1;
            let deep = if up == u32::MAX { 0 } else { self.keys[up as usize].deep + 1 };
            let fv = self.info(b.ty).fv;
            let h = self.home(i.fv);
            let head = |p: &mut Self, xs: &[Rc<str>]| {
            let i = self.info(e);
            let k = self.new_key(a, 0, false, true);
            let k = self.new_key(NONE, 0, false, true);
            let k = self.post[j];
            let k = w.trim_end_matches([' ', ',', '(', ')', '{', '}']);
            let key = self.keys[k as usize];
            let key = self.keys[k as usize];
            let kk = &mut self.keys[k as usize];
            let l = self.lets[&k][i];
            let last = chain[bs.len()];
            let lhs = if opts.readable { lhs_with(s, |v| p.uses_var(*t, v)) } else { lhs_of(s) };
            let mark = self.trail.len();
            let mut b = *t;
            let mut e = Emitted { name: s.name.clone(), lean: s.lean.clone(), kind: "thm".into(), ..Default::default() };
            let mut eff = key.abs;
            let mut names: Vec<Rc<str>> = vec![];
            let mut old = vec![];
            let mut up = key.up;
            let mut vs = vec![v];
            let n = if key.wall { AN::Hole } else { self.o.n(key.node) };
            let n = if self.before_iff(s.result) && rest.iter().all(|b| arrow(b)) { rest.len() } else { rest.iter().take_while(|b| !arrow(b)).count() };
            let name = self.fresh("go".into(), false);
            let names: Vec<Rc<str>> = bs[i..j].iter().map(|x| self.fixed(&x.name)).collect();
            let next = |p: &mut Self, k: u32| { let AN::Lam(v, b) = p.node(k) else { unreachable!() }; let s: Rc<str> = if p.uses_var(b, v) { p.fresh_var(v) } else { "_".into() }; (s.clone(), (k, Some((v, s)))) };
            let s = &Slot { binders: s.binders[..s.binders.len() - taken as usize].to_vec(), ..s.clone() };
            let s = crate::names::again(&base, n.max(1) as usize, numbered);
            let s = if m == Mode::Explicit { self.fresh_var(v) } else { self.fixed(self.text(self.o.vars[v as usize].hint)) };
            let s = if self.uses_var(b, v) { self.fresh_over(v, b, &[&names[..], &beside[..]].concat()) } else { "_".into() };
            let s = self.fresh(base, true);
            let skip = (!key.typed && self.o.is_optional(key.node)) as usize;
            let Some(old) = ks.iter().rev().find_map(|e| e.1.as_ref().filter(|x| x.0 == w)).map(|x| x.1.clone()) else { break };
            let taken = if let AN::Raw(x, _) = o.n(b) { o.text(x)[1..].chars().next().and_then(|c| c.to_digit(10)).filter(|_| o.text(x)[2..].starts_with("elim")).unwrap_or(0) } else { 0 };
            let thm = matches!(s.kind, "thm" | "aux");
            let tuple = format!("({a}, {b})");
            let x = self.visit(a, lams > 0, lams);
            let x = self.visit_both(bs, r, b);
            loop { match self.o.n(g) { AN::App(x, _) => { n[1] += 1; g = x } AN::Named(x, ..) => { n[0] += 1; g = x } AN::Site(_, x) => g = x, _ => break } }
            match crate::names::path(s) { Some(p) if !self.inside.contains(s) => { self.hidden.insert(s.into(), p); } _ => crate::fail!("name-clash", "the binder {s} hides a global") }
            match next(self, k) { Some(x) => { self.gap(); k = x } None => break }
            match self.levels.iter().find(|p| p.0 == k) { Some(p) => { self.s.push_str(&p.1); self.s.push_str(&w[k.len()..]) } None => self.s.push_str(w) }
            match self.o.n(a) {
            match self.o.n(a) {
            n += 1;
            name: Map::default(), live: Map::default(), count: Map::default(), base: Map::default(), trail: vec![], uses: Set::default(), helpers: vec![], hidden: Map::default(), levels: o.levels.clone(), inside: Set::default(), s: String::new(), line: 0, indent: 4, who: "", tune: (opts.share, opts.cost, opts.partial), beside: vec![], end: false, bars: [0; 2] }
            names.push(s.clone()); ks.push((k, Some((v, s))));
            None => {
            old.push(self.set(v, s));
            p.both(s, *b, &declared(s), &mut e);
            p.clause(s, &lhs, *t, 0);
            p.paren(par, |p| {
            p.put("let ("); p.put(&xs.join(", ")); p.put(") = "); p.term(h, TOP); p.put(" in"); p.gap()
            p.put(if left.is_some() { &name['◌'.len_utf8()..] } else if right.is_some() { &name[..name.len() - '◌'.len_utf8()] } else { name });
            premise = m == Mode::Explicit && !self.uses_var(b, v);
            premise = n == 0;
            rest = &rest[n.max(1)..]
            return e;
            return i;
            return self.paren(true, |p| { p.put(name); p.put(" _") })
            return self.release(mark);
            return self.unset(old);
            s = rest;
            self.clauses(&Slot { name: name.to_string(), binders: vec![], ..s.clone() }, cons, cases, pad + 4)
            self.close(k, &[x]);
            self.close(k, &[x]);
            self.helpers(s, b, pad)
            self.helpers.push((v, ty, h));
            self.indent = pad + 2;
            self.indent = pad + 4; self.newline();
            self.indent = pad + 4; self.newline(); self.indent = pad + 8;
            self.info.insert(a, i);
            self.keys.clear(); self.kids.clear(); self.post.clear(); self.memo.clear(); self.lets.clear(); self.letname.clear(); self.leaned.clear();
            self.keys.clear(); self.kids.clear(); self.post.clear(); self.memo.clear(); self.lets.clear(); self.letname.clear(); self.leaned.clear();
            self.letname.insert(l, s);
            self.lettexts.insert(s.clone());
            self.name.insert(v, name);
            self.paren(prec > TOP, |p| { p.put_lets(k | ATOM); p.bare(k, TOP, false) });
            self.put(" in");
            self.put(" →"); self.gap();
            self.put("("); self.put(&names.join(" ")); self.put(" : "); self.term(self.kid(first, 0), TOP); self.put(")");
            self.put("let "); self.put(&s);
            self.put(&name); self.put(" : "); self.telescope(ty);
            self.put(&names.join(" ")); self.put(" : "); self.root(b.ty, TOP, self.opts.sig_tree); self.put(r);
            self.put(l);
            self.put(l); self.put(&s); self.put(" : "); self.root(a, TOP, tree); self.put(r); self.put(" →"); self.gap();
            self.put_lets(0);
            self.rooted(b, self.opts.body_tree, n);
            self.stamps += 1; self.stamp = self.stamps; self.level = 0; self.wall = (0, 0);
            self.stamps += 1; self.stamp = self.stamps; self.level = 0; self.wall = (0, 0);
            self.term(self.kid(k, 0), left); self.put(op); self.gap(); return self.body(k, self.kid(k, 1), right)
            self.term(self.kid(last, proof as usize), TOP);
            self.term(self.kid(self.kid(f, 0), 0), prec);
            self.unset(old); self.release(mark);
            Some((w, n)) => { self.put("pub "); self.put(w); self.put(" "); self.put(&head); if n > 0 { self.put(" "); self.binders(&binders[..n]) } &binders[n..] }
            t = b
            t = b;
            todo.extend(self.kids_of(k).skip(skip).map(|i| self.kids[i]));
            total += eff * (4 + 4 * key.n) as f64;
            while j < bs.len() && bs[j].mode == b.mode && bs[j].ty == b.ty && !bs[i..j].iter().any(|x| self.has(fv, x.var)) { j += 1 }
            while let AN::Mark(_, x) | AN::Let(_, _, _, x) | AN::Inst(_, x) = o.n(b) { b = x }
            while let Some(x) = next(self, k) { match self.node(x) { AN::Pi(_, w, u, _) if u == t && !vs.iter().any(|&y| self.uses_var(t, y)) => { vs.push(w); k = x } _ => break } }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            } else if bound { up = key.home }
            }),
            }),
            }),
            }),
            }),
            }),
            }),
            }),
            }),
            }),
            });
            },
            },
            };
        !matches!(self.o.n(h), AN::Global(g, _) if matches!(self.text(g), "◌≡◌" | "◌≡ᵖ◌" | "∀ᵖ" | "∃ᵖ"))
        (self.opts.fixity)(self.text(g)).map(|(a, p)| (a, op(p)))
        (self.share, self.calls, self.tune) = (true, false, (self.opts.share, self.opts.cost, self.opts.partial));
        *self.count.entry(base.clone()).or_insert(0) += 1;
        *self.live.entry(s.clone()).or_insert(0) += 1;
        // a blank in a section would stand under its binder
        // A text of this length isn't read, so it may as well be short.
        // A variable that its scope doesn't name gets no name, so no stated type may name it.
        // Operators of levels 5 to 35 bind tighter than × here, and in Lean most bind looser (⟶, ⥤, →r), so they get parentheses.
        // The lets that only the proof needs come after all binders.
        // the same sign opens and closes
        Body::Hole => {}
        Body::Record(_) | Body::Data { .. } => { e.kind = "data".into(); if own.len() > 1 { e.names = own.clone() } }
        Body::Term(t) => {
        c
        else if is(self, xs[0], vs[0]) && free(self, xs[1], vs[0]) { self.put_section(name, own, None, Some(xs[1])) } else { return false }
        false
        false
        first
        for &(m, v, a, b) in &bs[..last] {
        for &c in self.list(cons) { if let AN::Global(g, _) = self.o.n(c) { self.uses.insert(self.text(g)[1..].into()); } }
        for &h in self.helpers.iter().rev() { if self.uses_var(b, h.0) || r.iter().any(|x| self.uses_var(x.2, h.0)) { r.push(h) } }
        for &k in &self.post { let key = &self.keys[k as usize]; if key.bound { self.lets.entry(if key.up == key.home { key.home } else { key.up | ATOM }).or_default().push(k) } }
        for (i, &(v, ty, h)) in hs.iter().enumerate() {
        for (i, &c) in self.list(cases).iter().enumerate() {
        for (j, x) in ks { if let Some((v, s)) = x { old.push(self.set(v, s)) } self.put_lets(j) }
        for _ in &bs { chain.push(self.kid(*chain.last().unwrap(), 1)) }
        for _ in 0..n {
        for b in &s.binders { self.info(b.ty); }
        for h in &homes { if let Some(l) = self.lets.get_mut(h) { late.extend(l.iter().filter(|k| !stated.contains(k))); l.retain(|k| stated.contains(k)); if l.is_empty() { self.lets.remove(h); } } }
        for i in 0..n {
        for j in (0..self.post.len()).rev() {
        for l in &levels { let l: Rc<str> = l.as_str().into(); self.take(l.clone(), l); }
        for l in &levels { let l: Rc<str> = l.as_str().into(); self.take(l.clone(), l); }
        for l in &mut self.levels { while s.binders.iter().any(|b| b.name == l.1) { l.1.push('\'') } }
        for proof in [false, true] {
        for u in &s.unfolding { self.globals.insert(u); }
        for u in us { let m = module_of(u); if m == "Prim" { continue } if !first { o.push(',') } first = false; o.push('['); quote(u, &mut o); o.push(','); quote(&m, &mut o); o.push(']') }
        for u in us { let m = module_of(u); if m == "Prim" { continue } if !first { o.push(',') } first = false; o.push('['); quote(u, &mut o); o.push(','); quote(&m, &mut o); o.push(']') }
        for w in l.split_inclusive([' ', ',', '(', ')', '{', '}']) {
        for x in r.iter() { self.more.insert(x.clone()); }
        for x in ss { p.survey(x) }
        i
        if !(ua && ub) && !lets && (!ua && !ub || matches!(self.node(x), AN::Var(_))) {
        if !key.tight && self.has_lets(k | ATOM) {
        if !levels.is_empty() { self.put(" {"); self.put(&levels.join(" ")); self.put("}") }
        if !numbered && self.free(&base) { return self.take(base.clone(), base) }
        if !s.binders.is_empty() { self.binders(&written(s)); self.put(" →"); self.gap() }
        if !self.has(s, v) { return s }
        if !self.has_lets(k) { return self.term(b, prec) }
        if !self.live.contains_key(&base) || self.globals.contains(&*base) || self.more.contains(&*base) || beside.contains(&base) || self.levels.iter().any(|l| *l.1 == *base) || self.lettexts.contains(&base) { return self.fresh(base, false) }
        if !self.opts.readable { return None }
        if !self.opts.readable { return self.fresh_var(v) }
        if !self.text(l).is_empty() || name.contains('，') || self.hidden.contains_key(name) { return None }
        if !self.uses.contains(name) { self.uses.insert(name.into()); }
        if !self.uses.contains(name) { self.uses.insert(name.into()); }
        if !self.uses_var(b, v) && !(op == " →" && self.before_iff(b)) {
        if a == 0 { return b }
        if a == b || b == 0 { return a }
        if c == n { self.cells.push((v, rest)) }
        if h & ATOM == 0 { return false }
        if h & ATOM == 0 { return None }
        if h.0 == self.stamp { return (h.1, h.2) }
        if if left { g.ends_with('◌') && (loose || p == 25 && (assoc == 'r' || g.starts_with("◌→") || g.starts_with("◌↪"))) } else { g.starts_with('◌') && loose } { prec.max(op(26)) } else { prec }
        if is(self, xs[1], vs[0]) && free(self, xs[0], vs[0]) && name != "◌-◌" { self.put_section(name, own, Some(xs[0]), None) }
        if k & ATOM != 0 { return self.put_atom(k & !ATOM, prec) }
        if k & ATOM == 0 && self.keys[k as usize].wall {
        if key.wall { let x = self.kid(k, 0); return self.body(k, x, prec) }
        if left.is_some_and(|x| matches!(self.node(x), AN::Global(g, _) if self.text(g) == "_")) {
        if let (2, 1, true, Some((name, own))) = (n, xs.len(), name.starts_with('◌') && name.ends_with('◌') && name != "◌-◌", self.infix(h)) { self.put_section(name, own, Some(xs[0]), None); return true }
        if let (Some(t), true) = (states, cand) { self.keys[k as usize].states = self.visit(t, false, 0) }
        if let AN::Unfold(k, e) = n { if self.unfolds[&k].is_empty() { return self.visit(e, inline, lams) } }
        if let Body::Term(t) = s.body { p.indent = 2; p.newline(); p.clause(s, &lhs_of(s), t, 2) }
        if let Some(&i) = self.info.get(&a) { return i }
        if let Some(&r) = self.unions.get(&key) { return r }
        if let Some((cons, cases)) = self.as_clauses(t) { return self.clauses(s, cons, cases, pad) }
        if let Some((t, e)) = self.marked(a) {
        if let Some(r) = self.unfolds.get(&k) { return r.clone() }
        if mode == 0 || mode == 3 && matches!(self.o.n(f), AN::App(..)) { return false }
        if mode == 1 || !matches!(self.o.n(f), AN::App(..) | AN::Named(..)) { return true }
        if n == 0 || xs.len() < n || !self.text(l).is_empty() { return false }
        if name.matches('◌').count() != xs.len() { return false }
        if old.is_some() || self.name.contains_key(&v) { self.again.insert(v); }
        if p.info(*b).size > opts.body_tree / 2 && !matches!(o.n(*b), AN::Raw(..) | AN::Elim(..)) && !matches!(o.n(r), AN::Pi(..)) {
        if params.is_none() { return }
        if s == 0 { return (0, 0) }
        if self.atom(a) { return a | ATOM }
        if self.globals.contains(s) || self.more.contains(s) {
        if self.keys.len() > 200_000_000 { crate::fail!("too-large", "the printer's graph") }
        if self.keys[k as usize].bound { let s = self.letname[&k].clone(); return self.put(&s) }
        if self.levels.is_empty() || !l.contains('ℓ') { return self.put(l) }
        if self.opts.readable && op == " →" { return self.arrows(k) }
        if self.opts.readable {
        if self.plain(h) && matches!(self.node(h), AN::Lam(..) | AN::Tuple(_) | AN::Record(..)) { crate::fail!("print", "an application whose head has no type") }
        if self.share && !inline { self.memo.insert((a, home), k); }
        if self.share {
        if total > self.opts.limit { crate::fail!("too-large", "the text has some {total:.0} characters") }
        if vs.len() != 1 || xs.len() != 2 || !name.starts_with('◌') || !name.ends_with('◌') { return false }
        if vs.len() == xs.len() && xs.iter().zip(&vs).all(|(&x, &v)| is(self, x, v)) && (vs.len() == 1 || vs[0] != vs[1]) { self.put_section(name, own, None, None); return true }
        if w == v { return r }
        k
        key.kids = self.kids.len() as u32; key.n = kids.len() as u32;
        let ((v, x), (w, y)) = (self.cells[a as usize], self.cells[b as usize]);
        let (AN::Lam(a, r), AN::Lam(b, body)) = (self.node(f), self.node(self.kid(f, 0))) else { crate::fail!("print", "a pattern lacks its λ") };
        let (assoc, own) = if left || right { let Some((a, p)) = (self.opts.fixity)(name) else { return false }; (a, op(p)) } else { ('n', if parts[0] == "∣" { APP } else { ARG }) };
        let (bar, par) = (bar.filter(|_| !left), nested || if more { own < ARG } else { prec > own });
        let (bs, r, b) = chain_of(self.o, &s.binders[from..], s.result, b);
        let (h, f) = (self.kid(k, 0), self.kid(k, 1));
        let (homes, mut late): (Vec<u32>, Vec<u32>) = ([0].into_iter().chain(chain[..bs.len()].iter().copied()).collect(), vec![]);
        let (hs, all) = (self.called(b), std::mem::take(&mut self.helpers));
        let (left, right) = (loose(self, 0, left + 1), loose(self, 1, right));
        let (left, right) = (parts[0].is_empty(), parts[n].is_empty());
        let (mark, a) = self.marked(a).map_or((None, a), |(t, e)| (Some(t), e));
        let (mark, mut ks, mut names, beside): (_, _, Vec<Rc<str>>, _) = (self.trail.len(), vec![], vec![], std::mem::take(&mut self.beside));
        let (mark, mut old) = (self.trail.len(), vec![]);
        let (mark, mut old, tree) = (self.trail.len(), vec![], if all { u32::MAX } else { self.opts.sig_tree });
        let (mut bs, mut last, mut u) = (vec![], 0, t);
        let (mut fv, mut size, mut pin) = (0u32, 0u32, 0u8);
        let (mut h, mode) = (f, self.tune.2);
        let (mut home, mut states) = (0, None);
        let (mut rest, mut premise) = (rest, false);
        let (mut stated, mut todo): (Set<u32>, Vec<u32>) = (Set::default(), chain.iter().map(|&k| self.kid(k, 0)).collect());
        let (mut vs, mut j) = (vec![], k);
        let (old, stamp) = (self.env.insert(v, (if named { self.level } else { u32::MAX }, k)), self.stamp);
        let (ua, ub) = (a != b && self.uses_var(r, a), self.uses_var(body, b));
        let (v, rest) = self.cells[s as usize];
        let (w, r) = self.cells[s as usize];
        let AN::Global(g, _) = n else { return None };
        let AN::Global(g, l) = g else { return false };
        let AN::Global(g, l) = g else { return None };
        let bar = if parts[0] == "‖" { Some(0) } else if parts.contains(&"∣") { Some(1) } else { None };
        let base = match self.base.get(&h) { Some(b) => b.clone(), None => { let b: Rc<str> = crate::names::binder(self.text(h)).into(); self.base.insert(h, b.clone()); b } };
        let base = match self.base.get(&h) { Some(b) => b.clone(), None => { let b: Rc<str> = crate::names::binder(self.text(h)).into(); self.base.insert(h, b.clone()); b } };
        let binders = written(s);
        let both = INFER | TYPED;
        let c = *self.celltab.entry((v, rest)).or_insert(n);
        let cand = self.share && !inline && mark != Some(NONE) && (i.flags & TYPED != 0 || states.is_some()) && i.flags & PINNED == 0 && i.size >= if i.flags & INFER != 0 { self.tune.0 } else { 60 }
        let e = self.env.get(&v).copied().unwrap_or((0, 0));
        let end = std::mem::take(&mut self.end);
        let f = self.marked(f).map_or(f, |m| m.1);
        let first = loop {
        let first = self.decide_both(&bs, r, b);
        let flags = match self.o.n(a) {
        let free = |p: &Self, x: u32, v: V| if x & ATOM != 0 { !is(p, x, v) } else { !p.uses_var(p.keys[x as usize].node, v) };
        let from = s.binders.iter().rposition(|b| b.mode != Mode::Explicit).map_or(0, |k| k + 1);
        let g = match self.o.n(h & !ATOM) { AN::Site(_, x) => self.o.n(x), n => n };
        let g = match self.o.n(h & !ATOM) { AN::Site(_, x) => self.o.n(x), n => n };
        let h = self.homes[s as usize];
        let h = self.o.vars[v as usize].hint;
        let h = self.o.vars[v as usize].hint;
        let head = if levels.is_empty() { s.name.clone() } else { format!("{} {{{}}}", s.name, levels.join(" ")) };
        let head = Slot { binders: s.binders[..from].to_vec(), ..s.clone() };
        let i = Info { fv, size, flags: flags | pin };
        let i = self.info[&a];
        let is = |p: &Self, x: u32, v: V| p.node(x) == AN::Var(v);
        let k = self.new_key(a, 0, false, true);
        let k = self.new_key(a, home, cand, false);
        let k = self.new_key(NONE, 0, false, true);
        let key = &mut self.keys[k as usize];
        let key = (a.min(b), a.max(b));
        let key = self.keys[k as usize];
        let key = self.keys[k as usize];
        let lets = self.has_lets(f) || self.has_lets(self.kid(f, 0));
        let levels: Vec<String> = s.levels.iter().map(|l| self.levels.iter().find(|p| p.0 == *l).map_or(l, |p| &p.1).clone()).collect();
        let levels: Vec<String> = s.levels.iter().map(|l| self.levels.iter().find(|p| p.0 == *l).map_or(l, |p| &p.1).clone()).collect();
        let loose = p == 0 || (5..25).contains(&p);
        let loose = |p: &Self, i: usize, at: Prec| if op == " ×" && p.fixity_of(p.kid(k, i)).is_some_and(|f| (self::op(5)..=self::op(35)).contains(&f.1)) { ARG } else { at };
        let mark = self.trail.len();
        let mark = self.trail.len();
        let mark = self.trail.len();
        let more = xs.len() > n;
        let mut all: Vec<Rc<str>> = vec![];
        let mut chain = vec![first];
        let mut first = true;
        let mut first = true;
        let mut i = 0;
        let mut n = self.count.get(&base).copied().unwrap_or(0) + numbered as u32;
        let mut old = vec![];
        let mut p = P::new(o, opts);
        let mut r = s.result;
        let mut r: Vec<(V, A, A)> = vec![];
        let mut s = self.info[&b].fv;
        let mut total = 0.0;
        let mut v: Vec<String> = self.uses.drain().filter(|x| !matches!(x.as_str(), "_" | "𝕀" | "𝔽") && !own.contains(x)).collect();
        let mut x = h;
        let mut xs = vec![];
        let n = match self.node(x) { AN::Site(_, y) => self.o.n(y), n => n };
        let n = name.matches('◌').count();
        let n = self.cells.len() as u32;
        let n = self.o.n(a);
        let name = self.text(g);
        let name = self.text(g);
        let named = match self.keys[k as usize].node { NONE => true, a => match self.o.n(a) { AN::Lam(_, b) | AN::Pi(_, _, _, b) | AN::Sigma(_, _, b) | AN::TLam(_, _, b) => self.uses_var(b, v), AN::Coe(_, l) => self.uses_var(self.list(l)[2], v), _ => true } };
        let names: Vec<Rc<str>> = bs.iter().map(|x| if x.0 == 0 { "_".into() } else { self.fresh_var(x.0) }).collect();
        let nested = bar.is_some_and(|b| self.bars[b] > 0);
        let next = |p: &Self, k: u32| { let x = p.kid(k, 1); if !p.has_lets(k) && p.plain(x) && matches!(p.node(x), AN::Pi(_, v, _, b) if p.uses_var(b, v) || p.before_iff(b)) { Some(x) } else { None } };
        let old = std::mem::replace(&mut self.wall, (self.level, k));
        let old = vec![self.set(v, s)];
        let params = match &s.body { Body::Record(_) => Some(("record", s.binders.len())), Body::Data { params, .. } => Some(("data", *params)), _ => None };
        let parts: Vec<&str> = name.split('◌').collect();
        let r = f(self);
        let r = f(self);
        let r = if e.0 == self.level { e } else { let r = self.home(rest); if r.0 > e.0 { r } else { e } };
        let r = if v == w { let r = self.union(x, y); self.cell(v, r) } else if v > w { let r = self.union(x, b); self.cell(v, r) } else { let r = self.union(a, y); self.cell(w, r) };
        let r = Rc::new(if k == OPT { vec![] } else if k == INT { vec![INT_HANDLE.to_string()] } else { (self.opts.unfold)(k) });
        let r = self.remove(r, v);
        let rest = match params {
        let s = self.fresh_over(v, b, &[]);
        let s = ss[0];
        let s: Rc<str> = s.into();
        let size = self.info(a).size;
        let Some((&(v, t), rest)) = bs.split_first() else { let (r, b) = (self.visit(r, false, 0), self.visit(b, false, 0)); return self.close(k, &[r, b]) };
        let Some((assoc, p)) = (self.opts.fixity)(g) else { return prec };
        let Some((name, own)) = self.infix(j) else { return false };
        let Some(g) = self.head_name(a) else { return prec };
        let Some(n) = self.lets.get(&k).map(|l| l.len()) else { return };
        let t = self.visit(t, false, 0);
        let word = |s: &str| { let w = s.rsplit('-').next().unwrap().trim_end_matches(['\'', 'ᵖ', 'ᶜ']); if w.len() > 1 && w.len() < 16 && w.bytes().all(|b| b.is_ascii_alphabetic() || b == b'_') { crate::names::snake(w) } else { "s".into() } };
        let x = self.under(v, k, |p| p.visit_both(rest, r, b));
        let x = self.walled(k, |p| p.visit(a, lams > 0, lams));
        loop {
        loop {
        loop {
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
        matches!(self.head_name(b), Some("◌↔◌" | "◌⟺◌"))
        o.push(']');
        o.push(']');
        o.push_str(k);
        o.push_str(k);
        Opts { unfold, body_tree: 1500, sig_tree: 3000, share: 40, cost: 60.0, partial: 0, sink: true, limit: 1e7, readable: true, loose: false, fixity }
        Opts { unfold, body_tree: 300, sig_tree: 3000, share: 12, cost: 14.0, partial: 3, sink: false, limit: 3e8, readable: false, loose: false, fixity: |_| None }
        P { o, opts, info: Map::default(), cells: vec![(0, 0)], celltab: Map::default(), unions: Map::default(), unfolds: Map::default(), globals: Set::default(), more: Set::default(),
        p.indent = 2; p.newline();
        p.sig(s, 2, false);
        pattern(self, &names);
        r
        r
        r
        r
        r
        r
        r.reverse();
        return Emitted { name: s.name.clone(), lean: s.lean.clone(), kind: "text".into(), sig: format!("pub ruleset {} = ({})", s.name, s.unfolding.join(", ")), uses: s.unfolding.clone(), names: own, ..Default::default() }
        s
        self.bare(k, prec, end)
        self.body(k, self.kid(k, 1), right);
        self.body(k, self.kid(k, 1), TOP);
        self.calls = size <= tree;
        self.cell(w, r)
        self.close(k, &[t, x])
        self.close(k, &[x])
        self.decide();
        self.decide();
        self.fresh(base, false)
        self.globals.insert(&s.name);
        self.helpers = all
        self.helpers(s, t, pad)
        self.homes.resize(self.cells.len(), (u32::MAX, 0, 0));
        self.homes.resize(self.cells.len(), (u32::MAX, 0, 0));
        self.homes[s as usize] = (self.stamp, r.0, r.1);
        self.indent = 4;
        self.indent = pad + 2;
        self.indent = pad + 4;
        self.info(s.result);
        self.info(t);
        self.info.insert(a, i);
        self.keys.len() as u32 - 1
        self.keys.push(Key { node, home, kids: 0, n: 0, abs: 0.0, eff: 0.0, cand, bound: false, typed: false, wall, tight: wall, up: u32::MAX, deep: 0, states: 0 });
        self.keys[0].abs = 1.0;
        self.keys[k as usize].tight = inline || !matches!(n, AN::App(..) | AN::Named(..) | AN::Proj(..) | AN::Tuple(_) | AN::Record(..) | AN::Let(..) | AN::Elim(..) | AN::Coe(..));
        self.kids.extend_from_slice(kids);
        self.level += 1;
        self.level += 1; self.stamps += 1;
        self.level -= 1; self.stamp = stamp;
        self.line = 0;
        self.newline();
        self.open(k, prec)
        self.paren(left.or(right).is_some(), |p| {
        self.paren(more && prec > APP, |p| {
        self.paren(prec > TOP, |p| p.patterns(f, 2, 1, |p, xs| {
        self.paren(prec > TOP, |p| { p.put_lets(k); p.term(b, TOP) });
        self.post.push(k);
        self.put(" : ");
        self.put(" : ");
        self.put(" where");
        self.put(" →"); self.gap();
        self.put("("); self.put(&s); self.put(" : "); self.term(self.kid(k, 0), TOP); self.put(")"); self.put(op); self.gap();
        self.put(lhs); self.put(" = ");
        self.put(marks_of(s)); self.put("pub "); self.put(&s.name);
        self.release(mark)
        self.release(mark);
        self.root(t, if premise { self.beside_arrow(t, false, TOP) } else { TOP }, tree);
        self.root(t, TOP, self.opts.body_tree);
        self.share = size > tree || self.opts.readable;
        self.sig_head(&head);
        self.stamp = self.stamps;
        self.take(base.clone(), base)
        self.take(s.clone(), s)
        self.telescope_to(s.result, false, premise);
        self.term(h, if matches!(self.node(h), AN::Coe(..)) { ARG } else { APP })
        self.term(k, TOP);
        self.trail.push((base, s.clone()));
        self.tune = if self.opts.readable && size > 12_000 { (12, 14.0, 3) } else { (self.opts.share, self.opts.cost, self.opts.partial) };
        self.unfolds.insert(k, r.clone());
        self.unions.insert(key, r);
        self.unset(old); self.release(mark)
        self.unset(old); self.release(mark)
        self.unset(old); self.release(mark)
        self.unset(old); self.release(mark)
        self.wall = old; self.level -= 1;
        self.who = &s.name;
        self.who = &s.name;
        Some((name, op((self.opts.fixity)(name)?.1)))
        std::mem::take(&mut self.s)
        text.push_str(&p.take_text());
        true
        true
        true
        uses.extend(p.take_uses(&own));
        v
        v.sort();
        while !rest.is_empty() {
        while i < bs.len() {
        while let (AN::Lam(v, _), true) = (self.node(j), vs.len() < 2) { if self.has_lets(j) || j != k && !self.plain(j) { return false } vs.push(v); j = self.kid(j, 0) }
        while let AN::App(g, x) | AN::Named(g, _, _, x) = self.o.n(h) { if matches!(self.o.n(self.marked(x).map_or(x, |m| m.1)), AN::Lam(..) | AN::TLam(..)) { return false } h = g }
        while let AN::Let(v, ty, h, b) = self.o.n(t) {
        while let AN::Pi(m, v, a, b) = self.o.n(u) { bs.push((m, v, a, b)); if all || m != Mode::Explicit { last = bs.len() } u = b }
        while let AN::Pi(Mode::Explicit, _, _, u) = o.n(r) { r = u }
        while let AN::Pi(Mode::Explicit, v, _, c) = self.o.n(b) { if self.uses_var(c, v) { return false } b = c }
        while let Some(k) = todo.pop() {
        while s != 0 {
        while s != 0 { let (v, rest) = self.cells[s as usize]; if vs.contains(&v) { return true } s = rest }
        while s != 0 { let (w, r) = self.cells[s as usize]; if w != v && self.name.get(&w) == Some(&base) { return self.fresh(base, false) } s = r }
        while s != 0 { let (w, r) = self.cells[s as usize]; if w <= v { return w == v } s = r }
        while self.plain(j) && matches!(self.node(j), AN::App(..)) { xs.push(self.kid(j, 1)); j = self.kid(j, 0) }
        while self.plain(x) && match self.node(x) { AN::App(..) | AN::Mark(..) => true, AN::Raw(t, _) => matches!(self.text(t), "i$," | "i$, " | "c$:"), _ => false } { x = self.kid(x, 0) }
        while self.plain(x) && matches!(self.node(x), AN::Proj(..)) { x = self.kid(x, 0) }
        while self.trail.len() > mark {
        while tuples > 0 {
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
        })
        }))
        });
        };
        };
        };
    #[allow(unused_assignments)]
    (bs, r, b)
    // Declarations
    // Names
    // names in scope
    // one root's graph
    // Sets of variables: shared lists, the greatest first. 0 is empty.
    // Text
    // The graph of one root: a key is a node under one binder of its innermost variable.
    /// (x y : A) (z : B) → C
    /// A body, and a part of a signature, shorter than this as a tree is printed as a tree.
    /// A chain of keys. Each has a binder's type and the next key, and the last has the result r and the proof b.
    /// A function with its first arguments may be shared.
    /// A last λ needs no brackets where nothing follows it.
    /// A let stands as near to its uses as it can.
    /// A Let whose type is the word instance
    /// A name that callers write: it stands as it is.
    /// A readable binder may hide a variable that its body does not name. beside: the names of its own λ.
    /// A scope of its own for a: nothing in it is bound outside.
    /// A text longer than this is a failure.
    /// A theorem's signature up to the end of its binders.
    /// A type whose outer binders may be implicit.
    /// All that a data, record or mutual slot declares.
    /// all: no let stands between the binders, as in a constructor's type. premise: it follows an unnamed premise.
    /// An operator between its arguments.
    /// Are the variables of the set s bound at this level or above?
    /// Binders side by side; those of one kind and type share their brackets. Their names stay.
    /// Decides what is bound, parents before children.
    /// Globals that a parameter hides, and their paths
    /// inline: it prints in place. lams: so many λs at its head are a pattern's.
    /// Is b a ↔ behind premises that nothing names? antt fmt drops brackets round it, so the premises take names: (h : P) → a ↔ b.
    /// l, r or n, and the precedence
    /// lams: so many λs at the head are a pattern's.
    /// Lean's → binds tighter than ↔ and ⟶, and takes the right side of a bundled arrow: beside a plain → these stand in brackets.
    /// let (a, b) = h in body
    /// May f, a function with its first arguments, be bound?
    /// n λs from k on: their names, then the lets and the body. pattern writes the names.
    /// Operators between their arguments, a last λ without brackets, and only the implicit binders that the body names.
    /// Prints a theorem so that its statement and proof begin with the same binders and lets, which antt's kernel then reads and types once.
    /// The body of a binder k, behind the lets that stand there.
    /// The data types being declared: they take no levels there.
    /// The helpers that b calls, the first first.
    /// The least size of a shared term.
    /// The lets of a scope. Their names stay until the caller releases them.
    /// The names for Unfold(k, e); none: e alone.
    /// The operator at h, if it can stand between its arguments: its name and precedence.
    /// The printer has bound something by a let.
    /// The signature, or the whole of a data type or record, at this indentation.
    /// The types of proofs
    /// The variables that are bound again in their own scope, and the variables of the types that were given to terms that are checked only.
    /// tuples: 1, a variable that is only taken apart is a pattern; 2, and further λs join.
    /// Types, instances and short data are not shared.
    /// What a let costs, in characters.
    /// What kind of term a is (see pretty::gives), and a name for it.
    /// What sig and body name, and what term names. Sorted; the slot's own names are left out.
    /// λ x y. x * y as ◌*◌, λ x. a * x as (a *◌), λ x. x * a as (◌* a)
    again: Set<V>, leaned: Vec<u32>,
    cells: Vec<(V, u32)>, celltab: Map<(V, u32), u32>, unions: Map<(u32, u32), u32>,
    e
    e.shared = !p.lettexts.is_empty();
    e.uses = p.take_uses(&own);
    Emitted { name: ss[0].name.clone(), lean: ss[0].lean.clone(), kind: "text".into(), sig: text, uses, names: own, ..Default::default() }
    env: Map<V, (u32, u32)>, level: u32, wall: (u32, u32), stamp: u32, stamps: u32, homes: Vec<(u32, u32, u32)>, share: bool, /** only a tactic's calls at a hypothesis are shared */ calls: bool,
    fn arrows(&mut self, mut k: u32) {
    fn as_clauses(&self, t: A) -> Option<(List, List)> { match self.o.n(t) { AN::Elim(x, cons, cases) if matches!(self.o.n(x), AN::Global(g, _) if self.text(g) == crate::clauses::CLAUSES) => Some((cons, cases)), _ => None } }
    fn atom(&self, a: A) -> bool { matches!(self.o.n(a), AN::Var(_) | AN::Global(..) | AN::Univ(_) | AN::Nat(_) | AN::Dim(_) | AN::Hole | AN::Site(..)) }
    fn bare(&mut self, k: u32, prec: Prec, end: bool) {
    fn before_iff(&self, mut b: A) -> bool {
    fn beside_arrow(&self, a: A, left: bool, prec: Prec) -> Prec {
    fn binder(&mut self, k: u32, v: V, b: A, op: &str, left: Prec, right: Prec) {
    fn binders(&mut self, bs: &[Binder]) {
    fn body(&mut self, k: u32, b: u32, prec: Prec) {
    fn both(&mut self, s: &Slot, b: A, own: &[String], e: &mut Emitted) {
    fn brackets(m: Mode) -> (&'static str, &'static str) { match m { Mode::Explicit => ("(", ")"), Mode::Implicit => ("{", "}"), Mode::Inst => ("⦃", "⦄") } }
    fn called(&self, b: A) -> Vec<(V, A, A)> {
    fn cell(&mut self, v: V, rest: u32) -> u32 {
    fn clause(&mut self, s: &Slot, lhs: &str, mut t: A, pad: usize) {
    fn clauses(&mut self, s: &Slot, cons: List, cases: List, pad: usize) {
    fn close(&mut self, k: u32, kids: &[u32]) -> u32 {
    fn decide(&mut self) {
    fn decide_both(&mut self, bs: &[(V, A)], r: A, b: A) -> u32 {
    fn fixed(&mut self, s: &str) -> Rc<str> {
    fn fixity_of(&self, mut x: u32) -> Option<(char, Prec)> {
    fn free(&self, s: &str) -> bool { !self.live.contains_key(s) && !self.globals.contains(s) && !self.more.contains(s) }
    fn fresh(&mut self, base: Rc<str>, numbered: bool) -> Rc<str> {
    fn fresh_over(&mut self, v: V, b: A, beside: &[Rc<str>]) -> Rc<str> {
    fn fresh_var(&mut self, v: V) -> Rc<str> {
    fn gap(&mut self) { if self.s.len() - self.line > WIDTH { self.newline() } else { self.s.push(' ') } }
    fn gives(&self, mut a: A) -> (char, String) {
    fn global(&mut self, g: Sym) { let g = self.text(g); if !self.uses.contains(g) { self.uses.insert(g.into()); } self.put_global(g) }
    fn has(&self, mut s: u32, v: V) -> bool {
    fn has_lets(&self, k: u32) -> bool { self.lets.contains_key(&k) }
    fn head(&mut self, h: u32) {
    fn head_name(&self, mut a: A) -> Option<&'a str> {
    fn helpers(&mut self, s: &Slot, b: A, pad: usize) {
    fn home(&mut self, s: u32) -> (u32, u32) {
    fn in_scope(&self, mut s: u32, level: u32) -> bool {
    fn infix(&self, h: u32) -> Option<(&'a str, Prec)> {
    fn info(&mut self, a: A) -> Info {
    fn instance(&self, t: A) -> bool { t != NONE && matches!(self.o.n(t), AN::Global(g, _) if self.text(g) == "instance") }
    fn is_dim(&self, a: A) -> bool { matches!(self.o.n(a), AN::Global(g, _) if self.text(g) == "𝕀" || self.text(g) == "𝔽") }
    fn is_split(&self, k: u32) -> bool { self.plain(k) && matches!(self.node(k), AN::Raw(t, _) if self.text(t)[1..].starts_with("split ")) }
    fn kid(&self, k: u32, i: usize) -> u32 { self.kids[self.keys[k as usize].kids as usize + i] }
    fn kids_of(&self, k: u32) -> std::ops::Range<usize> { let k = &self.keys[k as usize]; k.kids as usize..(k.kids + k.n) as usize }
    fn lams(&mut self, k: u32, n: usize, pattern: impl FnOnce(&mut Self, &[Rc<str>])) { self.patterns(k, n, 0, pattern) }
    fn list(&self, l: List) -> &'a [u32] { &self.o.lists[l as usize] }
    fn marked(&self, a: A) -> Option<(A, A)> {
    fn meets(&self, mut s: u32, vs: &Set<V>) -> bool {
    fn named(&self, k: u32) -> bool { k & ATOM == 0 && self.keys[k as usize].bound }
    fn new(o: &'a Out, opts: &'a Opts<'a>) -> Self {
    fn new_key(&mut self, node: A, home: u32, cand: bool, wall: bool) -> u32 {
    fn newline(&mut self) { while self.s.ends_with(' ') { self.s.pop(); } self.s.push('\n'); self.line = self.s.len(); for _ in 0..self.indent { self.s.push(' ') } }
    fn node(&self, k: u32) -> AN { if k & ATOM != 0 { self.o.n(k & !ATOM) } else { self.o.n(self.keys[k as usize].node) } }
    fn open(&mut self, k: u32, prec: Prec) {
    fn operator(&mut self, h: u32, xs: &[u32], prec: Prec, end: bool) -> bool {
    fn paren(&mut self, on: bool, f: impl FnOnce(&mut Self)) { if on { self.s.push('(') } f(self); if on { self.s.push(')') } }
    fn partial(&self, f: A) -> bool {
    fn patterns(&mut self, mut k: u32, n: usize, tuples: u8, pattern: impl FnOnce(&mut Self, &[Rc<str>])) {
    fn plain(&self, k: u32) -> bool { k & ATOM == 0 && !self.keys[k as usize].bound && !self.keys[k as usize].wall }
    fn put(&mut self, s: &str) { self.s.push_str(s) }
    fn put_atom(&mut self, a: A, prec: Prec) {
    fn put_global(&mut self, g: &str) { match self.hidden.get(g) { Some(p) => self.s.push_str(p), None => self.s.push_str(g) } }
    fn put_lets(&mut self, k: u32) {
    fn put_level(&mut self, l: &str) {
    fn put_section(&mut self, name: &'a str, own: Prec, left: Option<u32>, right: Option<u32>) {
    fn release(&mut self, mark: usize) {
    fn remove(&mut self, s: u32, v: V) -> u32 {
    fn root(&mut self, a: A, prec: Prec, tree: u32) { self.rooted(a, tree, 0); self.term(0, prec) }
    fn rooted(&mut self, a: A, tree: u32, lams: usize) {
    fn section(&mut self, k: u32) -> bool {
    fn set(&mut self, v: V, s: Rc<str>) -> (V, Option<Rc<str>>) { (v, self.name.insert(v, s)) }
    fn sig(&mut self, s: &Slot, pad: usize, marks: bool) {
    fn sig_head(&mut self, s: &Slot) {
    fn split(&mut self, k: u32, prec: Prec) {
    fn survey(&mut self, s: &'a Slot) {
    fn take(&mut self, base: Rc<str>, s: Rc<str>) -> Rc<str> {
    fn take_text(&mut self) -> String {
    fn take_uses(&mut self, own: &[String]) -> Vec<String> {
    fn telescope(&mut self, t: A) { self.telescope_to(t, false, false) }
    fn telescope_to(&mut self, mut t: A, all: bool, mut premise: bool) {
    fn term(&mut self, k: u32, prec: Prec) {
    fn text(&self, s: Sym) -> &'a str { self.o.text(s) }
    fn trailing(&self, mut x: u32, prec: Prec) -> bool { while self.plain(x) && matches!(self.node(x), AN::Mark(..)) { x = self.kid(x, 0) } self.opts.readable && (prec == TOP || prec > APP) && self.plain(x) && matches!(self.node(x), AN::Lam(..) | AN::TLam(..)) }
    fn typed(&self, t: A) -> bool { t != NONE && !matches!(self.o.n(t), AN::Global(g, _) if matches!(self.text(g), "_" | "instance")) }
    fn under<T>(&mut self, v: V, k: u32, f: impl FnOnce(&mut Self) -> T) -> T {
    fn unfold_names(&mut self, k: u32) -> Rc<Vec<String>> {
    fn union(&mut self, a: u32, b: u32) -> u32 {
    fn unset(&mut self, old: Vec<(V, Option<Rc<str>>)>) { for (v, s) in old.into_iter().rev() { match s { Some(s) => { self.name.insert(v, s); } None => { self.name.remove(&v); } } } }
    fn uses_var(&self, b: A, v: V) -> bool { self.has(self.info[&b].fv, v) }
    fn var_ty(&self, v: V) -> Option<A> { let t = self.o.vars[v as usize].ty; if t == NONE || self.is_dim(t) { None } else { Some(t) } }
    fn visit(&mut self, a: A, inline: bool, lams: usize) -> u32 {
    fn visit_both(&mut self, bs: &[(V, A)], r: A, b: A) -> u32 {
    fn visit_wall(&mut self, a: A, lams: usize) -> u32 {
    fn walled<T>(&mut self, k: u32, f: impl FnOnce(&mut Self) -> T) -> T {
    for &v in vars { p.name.insert(v, "x".into()); }
    for (k, us) in [(",\"ruses\":[", &e.uses[..]), (",\"rterm_uses\":[", &e.term_uses), (",\"rinst\":[", inst), (",\"rterm_inst\":[", term_inst)] {
    for (k, us) in [(",\"uses\":[", &e.uses), (",\"term_uses\":[", &e.term_uses)] {
    for (k, v) in [(",\"rsig\":", &e.sig), (",\"rbody\":", &e.body), (",\"rterm\":", &e.term)] { if !v.is_empty() { o.push_str(k); quote(v, &mut o) } }
    for (k, v) in [("{\"name\":", &e.name), (",\"lean\":", &e.lean), (",\"kind\":", &e.kind), (",\"sig\":", &e.sig), (",\"body\":", &e.body)] { o.push_str(k); quote(v, &mut o) }
    for b in &*written(s) { if b.mode != Mode::Explicit && !named(b.var) { continue } match b.mode { Mode::Explicit => write!(o, " {}", b.name), Mode::Implicit => write!(o, " {{{}}}", b.name), Mode::Inst => write!(o, " ⦃{}⦄", b.name) }.unwrap() }
    for c in s.chars() {
    for s in ss {
    globals: Set<&'a str>, more: Set<String>,
    hidden: Map<String, String>, levels: Vec<(String, String)>,
    if !e.names.is_empty() { o.push_str(",\"names\":["); for (i, n) in e.names.iter().enumerate() { if i > 0 { o.push(',') } quote(n, &mut o) } o.push(']') }
    if !e.term.is_empty() { o.push_str(",\"term\":"); quote(&e.term, &mut o) }
    if !line.is_empty() { text.push_str("\n  unfolding"); for u in line { text.push(' '); text.push_str(u); uses.push(u.clone()) } }
    if let (Body::Term(b), true) = (&s.body, PLAIN.get().is_some() && s.abbrev && s.unfolding.is_empty() && matches!(s.kind, "thm" | "aux") && s.binders.iter().all(|b| b.mode == Mode::Explicit)) {
    if let Body::Data { ctors, .. } = &s.body { v.extend(ctors.iter().map(|c| c.0.clone())) }
    if let Body::Term(_) = ss[0].body { text.push_str(marks_of(ss[0])) }
    if s.abbrev { if s.lean.starts_with("TrNote.") && crate::note::is_pattern(&s.name) { "pattern abbrev " } else if s.unfolding.is_empty() { "abbrev " } else { "unfoldable abbrev " } } else if matches!(s.kind, "thm" | "aux" | "opaque") || !s.lean.contains("wrapped._@.") && crate::env::find(&s.lean).is_some_and(|c| matches!(crate::env::decl(c).kind, crate::env::Kind::Opaque(_))) { "" } else { "unfoldable " }
    if ss[0].kind == "ruleset" {
    info: Map<A, Info>,
    inside: Set<&'a str>,
    keys: Vec<Key>, kids: Vec<u32>, post: Vec<u32>, memo: Map<(A, u32), u32>, lets: Map<u32, Vec<u32>>, letname: Map<u32, Rc<str>>, lettexts: Set<Rc<str>>,
    let (bs, r, b) = chain_of(o, &s.binders, s.result, b);
    let (mut text, mut uses) = (String::new(), vec![]);
    let explicit = plain(&s.name).then(|| { let mut s = s.clone(); for b in &mut s.binders { b.mode = Mode::Explicit } s });
    let mut bs: Vec<(V, A)> = bs.iter().map(|x| (x.var, x.ty)).collect();
    let mut e = Emitted { name: s.name.clone(), lean: s.lean.clone(), kind: s.kind.into(), sig: p.take_text(), ..Default::default() };
    let mut line: Vec<&String> = ss.iter().flat_map(|s| &s.unfolding).collect();
    let mut o = s.name.clone();
    let mut o = String::new();
    let mut o = String::with_capacity(e.sig.len() + e.body.len() + e.term.len() + 300);
    let mut p = P::new(o, opts);
    let mut p = P::new(o, opts);
    let mut p = P::new(o, opts);
    let mut v = vec![s.name.clone()];
    let own = declared(s);
    let own: Vec<String> = ss.iter().flat_map(|s| declared(s)).collect();
    let s = explicit.as_ref().unwrap_or(s);
    line.sort(); line.dedup();
    match &s.body {
    name: Map<V, Rc<str>>, live: Map<Rc<str>, u32>, count: Map<Rc<str>, u32>, base: Map<Sym, Rc<str>>, trail: Vec<(Rc<str>, Rc<str>)>,
    o
    o
    o
    o.push('"')
    o.push('"');
    o: &'a Out, opts: &'a Opts<'a>,
    p.decide_both(&bs, r, b);
    p.keys.iter().filter(|k| k.bound && k.states == 0 && !matches!(o.n(k.node), AN::Ann(..))).map(|k| k.node).collect()
    p.keys.iter().filter(|k| k.bound && k.states == 0 && !matches!(o.n(k.node), AN::Ann(..))).map(|k| k.node).collect()
    p.rooted(a, if body { opts.body_tree } else { opts.sig_tree }, 0);
    p.sig(s, 0, true);
    p.survey(s);
    p.survey(s);
    pub body_tree: u32,
    pub cost: f64,
    pub fixity: fn(&str) -> Option<(char, u16)>,
    pub fn new(unfold: &'a dyn Fn(u32) -> Vec<String>) -> Self {
    pub fn readable(unfold: &'a dyn Fn(u32) -> Vec<String>, fixity: fn(&str) -> Option<(char, u16)>) -> Self {
    pub limit: f64,
    pub loose: bool,
    pub name: String, pub lean: String, pub kind: String,
    pub names: Vec<String>,
    pub partial: u32,
    pub readable: bool,
    pub share: u32,
    pub shared: bool,
    pub sig: String, pub body: String, pub term: String,
    pub sig_tree: u32,
    pub sink: bool,
    pub unfold: &'a dyn Fn(u32) -> Vec<String>,
    pub uses: Vec<String>, pub term_uses: Vec<String>,
    s: String, line: usize, indent: usize, who: &'a str, /** share, cost and partial for this root */ tune: (u32, f64, u32), /** the names that this λ has bound already */ beside: Vec<Rc<str>>, /** nothing follows the term that is opened next */ end: bool, /** how deep in ‖ ‖ and in ∣ ∣ */ bars: [u32; 2],
    text.push_str("mutual");
    unfolds: Map<u32, Rc<Vec<String>>>,
    uses.sort(); uses.dedup();
    uses: Set<String>, helpers: Vec<(V, A, A)>,
    v
    while let (AN::Pi(Mode::Explicit, v, t, u), AN::Lam(w, c)) = (o.n(r), o.n(b)) { if v != w { break } bs.push((v, t)); (r, b) = (u, c) }
    write!(o, ",\"from\":{},\"to\":{}{more}}}", range.0, range.1).unwrap();
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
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
#[derive(Default, Clone, Debug)]
// Copyright 2026 Anthropic PBC
// Precedences
// SPDX-License-Identifier: Apache-2.0
//! AnTT text from out.rs's slots. A subterm that would print more than once under the binder of its innermost variable is bound there by a let.
/// A client's theorems, whose arguments are all explicit.
/// A mutual block, of types or of functions, as one slot of kind "text".
/// The binders in the order in which they are written.
/// The binders, with those that the result and the proof begin with, and what follows them.
/// The parts of a that a let binds with no type, the newest first. vars are bound around a.
/// The readable fields, for json's more: the texts, the names that they use, and the instances that they leave out.
/// The same for a statement and its proof that share their lets.
/// The slot's JSON line. module_of gives a name's whole module; names of Prim are left out. more: further fields, each behind a comma.
const ATOM: u32 = 1 << 31;
const fn op(p: u16) -> Prec { 10 + 2 * p }
const INFER: u8 = 1; // antt infers its type
const PINNED: u8 = 4; // holds a blank or a hole
const PRETYPE: u8 = 8;
const TOP: Prec = 0; const ARROW: Prec = 1; const TIMES: Prec = op(2); const APP: Prec = 9000; const ARG: Prec = 9001;
const TYPED: u8 = 2; // so it does if the λs at its head have types
const WIDTH: usize = 110;
fn chain_of(o: &Out, bs: &[Binder], mut r: A, mut b: A) -> (Vec<(V, A)>, A, A) {
fn declared(s: &Slot) -> Vec<String> {
fn lhs_of(s: &Slot) -> String { lhs_with(s, |_| true) }
fn lhs_with(s: &Slot, named: impl Fn(V) -> bool) -> String {
fn marks_of(s: &Slot) -> &'static str {
fn order_of(s: &Slot) -> Option<Vec<usize>> { if plain(&s.name) { return None } crate::sig::order(&s.name, s.binders.iter().map(|b| Some(&*b.name).filter(|_| b.mode != Mode::Explicit))) }
fn plain(name: &str) -> bool { PLAIN.get().is_some_and(|p| p.contains(name)) }
fn tactic(s: &str) -> bool { matches!(s, "_" | "hlevel" | "assumption" | "omega" | "simp" | "rw" | "rw⁻¹" | "grw" | "cc" | "grind" | "grind_qf" | "search" | "reify" | "first_of" | "vin" | "V" | "vproj" | "cap") }
impl<'a> Opts<'a> {
impl<'a> P<'a> {
pub fn emit(o: &Out, s: &Slot, opts: &Opts) -> Emitted {
pub fn emit_mutual(o: &Out, ss: &[&Slot], opts: &Opts) -> Emitted {
pub fn json(e: &Emitted, range: (u32, u32), module_of: &dyn Fn(&str) -> String, more: &str) -> String {
pub fn quote(s: &str, o: &mut String) {
pub fn readable(e: &Emitted, inst: &[String], term_inst: &[String], module_of: &dyn Fn(&str) -> String) -> String {
pub fn untyped(o: &Out, a: A, opts: &Opts, vars: &[V], body: bool) -> Vec<A> {
pub fn untyped_both(o: &Out, s: &Slot, b: A, opts: &Opts) -> Vec<A> {
pub fn written(s: &Slot) -> std::borrow::Cow<'_, [Binder]> { match order_of(s) { Some(o) => o.into_iter().map(|i| s.binders[i].clone()).collect::<Vec<_>>().into(), None => (&s.binders[..]).into() } }
pub static PLAIN: std::sync::OnceLock<Set<String>> = std::sync::OnceLock::new();
pub struct Emitted {
pub struct Opts<'a> {
struct Info { fv: u32, size: u32, flags: u8 }
struct Key { node: A, home: u32, kids: u32, n: u32, abs: f64, eff: f64, cand: bool, bound: bool, typed: bool, wall: bool, /** no let can stand around it */ tight: bool, /** what stands above all its uses, and how deep */ up: u32, deep: u32, /** the key of the type that its let states, or 0 */ states: u32 }
struct P<'a> {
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
}
}
}
