







                        all: all(&r.all), ind: at(r.ind),
                        if !self.levels.contains(&p) { self.levels.push(p) }
                        let (a, b) = (self.go(a, &[]), self.go(b, prefix.get(1..).unwrap_or(&[])));
                        let (n, k) = prefix.first().or(self.c.binder.get(&e)).copied().unwrap_or((env().ids["x"], Bi::Explicit));
                        let k = self.levels.iter().position(|&x| x == p).unwrap();
                        let l = match self.lists.get(&ls) { Some(&l) => l, None => { let xs: Vec<u32> = self.c.ls(ls).iter().map(|&l| self.level(l)).collect(); let l = self.put(LIST, xs.len() as u32, &xs); self.lists.insert(ls, l); l } };
                        rules: r.rules.iter().map(|u| Rule { ctor: at(u.ctor), fields: u.fields, rhs: cp(u.rhs) }).collect(), ..*r
                        self.put(CONST, c, &[l])
                        self.put(if matches!(self.c.n(e), N::Lam(..)) { LAM } else { PI }, a, &[b, n, k as u32])
                        self.put(LPARAM, if self.rename { env().ids[&format!("u_{}", k + 1)] } else { p }, &[])
                    (self.cells.len() + self.more.len() - f as usize - 1) as Raw
                    _ => crate::fail!("seal", "a local is left"),
                    _ => {}
                    all: r.list(), params: r.n(), indices: r.n(), motives: r.n(), minors: r.n(), k: r.w() == 1, ind: r.w(),
                    at[i] += 1
                    CONST | LPARAM => t[i][0] = tag << 28 | self.id(text(a)),
                    false
                    fields.insert(c, i.fields.iter().flatten().map(|&f| self.ids[&format!("{}.{}", self.names[c as usize], self.names[f as usize])]).collect());
                    for &a in args { let a = push([CONST << 28 | a, own]); f = push([APP << 28 | f, a]) }
                    i += 1 + cells.len() * 2;
                    i = s[i][1] as usize
                    if !cells.is_empty() { *r = self.copy(&Env { more: cells, ..Env::default() }, 0, &map, &[]) }
                    if index.contains_key(&m.name) { continue }
                    if let Kind::Def(v, _) = d.kind { us.extend(self.constants(v)) }
                    if m == u32::MAX { return true }
                    if self.modules[m as usize].name.starts_with("Tr") || !self.modules[from as usize].name.starts_with("Tr") { continue }
                    if self.names_any(e, |k| state[k as usize] == 0) { for u in self.constants(e) { self.place(u, m as u32, m as u32, &mut state, &mut out) } }
                    if self.naming { self.named.entry(r).or_insert(s[i + 1][0]); }
                    if self.naming { self.named.entry(r).or_insert(s[i + 1][1] & 0x7fff_ffff); }
                    if us.iter().any(|&u| self.decls[u as usize].is_none()) { self.decls[c as usize] = None; self.casts.remove(&c); self.vias.remove(&c); return false }
                    index.insert(m.name.clone(), self.modules.len() as u32);
                    Kind::Axiom => Kind::Axiom,
                    Kind::Ctor { ind, index, params, fields } => Kind::Ctor { ind: at(*ind), index: *index, params: *params, fields: *fields },
                    Kind::Def(v, h) => Kind::Def(cp(*v), *h),
                    Kind::Ind(i) => Kind::Ind(Ind { all: all(&i.all), ctors: all(&i.ctors), fields: i.fields.as_ref().map(|x| all(x)), ..*i }),
                    Kind::Ind(Ind { params, indices, all, ctors, nested, recursive: g & 1 != 0, reflexive: g & 2 != 0, fields: (g & 4 != 0).then(|| r.list()) })
                    Kind::Opaque(v) => Kind::Opaque(cp(*v)),
                    Kind::Quot => Kind::Quot,
                    Kind::Rec(r) => Kind::Rec(Rec {
                    Kind::Thm(v) => Kind::Thm(cp(*v)),
                    LAM | PI => t[i + 1][0] = self.id(text(s[i + 1][0])),
                    let (d, ls) = (decl(a), self.ls(m(b)));
                    let (params, indices, all, ctors, nested, g) = (r.n(), r.n(), r.list(), r.list(), r.n(), r.w());
                    LET => t[i + 1][1] = self.id(text(s[i + 1][1] & 0x7fff_ffff)) | s[i + 1][1] & 1 << 31,
                    let at = f as usize;
                    let cells: Vec<Cell> = w[i + 1..i + 1 + 2 * w[i] as usize].chunks(2).map(|c| [c[0], c[1]]).collect();
                    let d = self.decls[c as usize].as_ref().unwrap();
                    let f = push([CONST << 28 | head, one]);
                    let from = self.decls[k as usize].as_ref().unwrap().module;
                    let Kind::Thm(v) = d.kind else { unreachable!() };
                    let m = us.iter().map(|&u| self.decls[u as usize].as_ref().unwrap().module).max().unwrap_or(0);
                    let mut a = split(s[i]).1 as usize;
                    let mut f = push([APP << 28 | f, u32::MAX]);
                    let mut push = |cell: Cell| { s.push(cell); s.len() as u32 - 1 };
                    let mut s = s.clone();
                    let mut us = self.constants(d.ty);
                    let one = push([LIST << 28 | 1, one]);
                    let one = push([LSUCC << 28 | zero, 0]);
                    let own = words.chunks_exact(2).map(|w| push([w[0], w[1]])).min().unwrap();
                    let ps: Vec<u32> = levels.iter().map(|&u| push([LPARAM << 28 | u, 0])).collect();
                    let r = self.import(v, &d.levels, &ls);
                    let r = self.mk(if tag == LAM { N::Lam(m(a), m(b)) } else { N::Pi(m(a), m(b)) });
                    let r = self.mk(N::Let(m(a), m(b), m(s[i + 1][0])));
                    let words: Vec<u32> = std::iter::once(LIST << 28 | ps.len() as u32).chain(ps).chain([0]).collect();
                    let zero = push([LZERO << 28, 0]);
                    listed[k as usize] = true;
                    LN::IMax(a, b) => { let (a, b) = (self.level(a), self.level(b)); self.put(LIMAX, a, &[b]) }
                    LN::Max(a, b) => { let (a, b) = (self.level(a), self.level(b)); self.put(LMAX, a, &[b]) }
                    LN::Param(p) => {
                    LN::Succ(a) => { let a = self.level(a); self.put(LSUCC, a, &[]) }
                    LN::Zero => self.put(LZERO, 0, &[]),
                    matcher: false, aux_rec: false, no_confusion: false, proj: None, range: None, structural: None, wf: false };
                    N::App(f, x) => { let (f, x) = (self.go(f, &[]), self.go(x, &[])); self.put(APP, f, &[x]) }
                    N::Const(c, ls) => {
                    N::Lam(a, b) | N::Pi(a, b) => {
                    N::Let(a, v, b) => { let n = self.c.binder.get(&e).map_or(env().ids["x"], |b| b.0); let (a, v, b) = (self.go(a, &[]), self.go(v, &[]), self.go(b, &[])); self.put(LET, a, &[v, b, n]) }
                    N::Nat(n) => { let mut w: Vec<u32> = match &self.c.nats[n as usize] { crate::big::Big::S(x) => vec![*x], crate::big::Big::L(v) => v.clone() }.iter().flat_map(|&x| [x as u32, (x >> 32) as u32]).collect(); while w.last() == Some(&0) { w.pop(); } self.put(NAT, w.len() as u32, &w) }
                    N::Proj(s, i, x) => { let x = self.go(x, &[]); self.put(PROJ, x, &[s, i]) }
                    N::Sort(l) => { let l = self.level(l); self.put(SORT, l, &[]) }
                    N::Str(s) => { let b = self.c.strs[s as usize].as_bytes(); let w: Vec<u32> = b.chunks(4).map(|c| { let mut x = [0; 4]; x[..c.len()].copy_from_slice(c); u32::from_le_bytes(x) }).collect(); self.put(STR, b.len() as u32, &w) }
                    N::Var(k) => self.put(VAR, k, &[]),
                    name: at(d.name), module: mods[d.module as usize], levels: all(&d.levels), ty, kind,
                    poly |= split(s[a]).0 == SORT && split(s[split(s[a]).1 as usize]).0 != LZERO;
                    PROJ => t[i][1] = self.id(text(s[i][1])),
                    proj: d.proj.map(|p| ProjFn { ctor: at(p.ctor), ..p }), ..*d
                    put[i] = matches!(self.n(r), N::Lam(..));
                    r
                    r
                    r
                    rules: (0..r.n()).map(|_| Rule { ctor: r.w(), fields: r.n(), rhs: r.w() }).collect(),
                    s[0] = [f, s.len() as u32];
                    s[at][1] = s[0][0];
                    self.binder.entry(r).or_insert((s[i + 1][0], bi(s[i + 1][1])));
                    self.binder.entry(r).or_insert((s[i + 1][1] & 0x7fff_ffff, bi(s[i + 1][1] >> 31)));
                    self.decls[c as usize].as_mut().unwrap().module = m;
                    self.decls[k as usize].as_mut().unwrap().module = m;
                    self.modules.push(Module { name: m.name.clone(), imports: m.imports.iter().map(|&j| index[&f.modules[j as usize].name]).collect(), decls: vec![] })
                    self.modules[from as usize].decls.retain(|&x| x != k);
                    self.modules[m as usize].decls.push(c);
                    self.modules[m as usize].decls.push(k)
                    self.more.extend(s);
                    shut.push(x.module);
                    t[n + 1] = [APP << 28 | n as u32, m(a)];
                    t[n] = [CONST << 28 | fields[&s[i][1]][s[i + 1][0] as usize], 1];
                    while split(s[a]).0 == PI { a = s[a][1] as usize }
                    }
                    }
                    }
                    }),
                && !LOOSE_NAMES.split(' ').any(|p| s.starts_with(p)) && (self.heads.contains(&d.name) || !LOOSE.split(' ').any(|p| m.starts_with(p)) || m.starts_with("Mathlib") && !m.starts_with("Mathlib.Tactic") && self.former(d.ty) == Some(false))
                (self.o.len() - w.len() / 2) as u32
                (x.kind, x.red, x.proj, x.aux_rec, x.no_confusion, x.range) = (Kind::Def(v, *h), d.red, None, false, false, x.range.or(Some((0, 0))));
                (x.kind, x.red, x.proj, x.structural, x.wf) = (Kind::Axiom, Red::Irreducible, None, None, false);
                // a library's recursion may be by clauses, which don't convert with Lean's value
                // a new constant with an override takes along what the override names
                // over types: unfolded in place if it is open, else left
                0 => Kind::Axiom,
                1 => Kind::Quot,
                2 => Kind::Thm(r.w()),
                3 => Kind::Opaque(r.w()),
                4 => Kind::Def(r.w(), match r.w() { 0 => Hint::Opaque, 1 => Hint::Abbrev, h => Hint::Regular(h - 2) }),
                5 => {
                6 => Kind::Ctor { ind: r.w(), index: r.n(), params: r.n(), fields: r.n() },
                _ => for c in &s[i..i + width(tag, a)] { mix(c[0] as u64); mix(c[1] as u64) },
                _ => Kind::Rec(Rec {
                _ => mix(&flat(&s[i..i + width(tag, a)]).iter().map(|&w| w as u64).collect::<Vec<_>>()),
                _ => None,
                _ => { let ls: Vec<L> = flat(&s[i..])[1..=a as usize].iter().map(|&k| m(k)).collect(); self.levels(&ls) }
                _ => {}
                _ => {}
                _ => {}
                APP => self.mk(N::App(m(a), m(b))),
                APP => { rest[i] = rest[a as usize] >> 1; if m(a) == PROOF { PROOF } else { mix(&[t, m(a), if rest[a as usize] & 1 == 1 { PROOF } else { m(b) }]) } }
                APP if put[a as usize] => { let r = self.beta(m(a), &[m(b)]); put[i] = matches!(self.n(r), N::Lam(..)); r }
                APP | LAM | PI | LMAX | LIMAX => t[n] = [tag << 28 | m(a), m(s[i][1])],
                APP | PI | LAM | LMAX | LIMAX => { go(s, a as usize, r, fuel, order); go(s, s[i][1] as usize, r, fuel, order) }
                assert!(!self.ids.contains_key(x), "{x}: the name of a law is taken");
                at as Raw
                CONST => self.mk(N::Const(a, m(b))),
                CONST => t[i][0] = tag << 28 | map[a as usize],
                CONST => t[n][1] = m(s[i][1]),
                CONST => { cs.push((a, m(b))); None }
                CONST => { let l = s[i][1] as usize; let ls = &flat(&s[l..])[1..=split(s[l]).1 as usize]; for k in order(a) { go(s, ls[k] as usize, r, fuel, order) } }
                CONST => { rest[i] = mute.get(a as usize).copied().unwrap_or(0); of(a).map_or(PROOF, |c| mix(&[t, c, m(b)])) }
                CONST if alias(a) => {
                CONST | LPARAM => { mix(tag as u64); mix(text(a)); mix(s[i][1] as u64) }
                continue
                ds.insert(at, name)
                else { !changed.contains(&c) && d.range.is_none() && s.rsplit_once('.').is_some_and(|p| [p.0, p.0.split_once(".0.").map_or("", |q| q.1)].iter().any(|x| self.ids.get(*x).is_some_and(|k| changed.contains(k)))) };
                for &p in pis.iter().rev() { let at = s.len() as u32; s.extend([[LAM << 28 | split(s[p]).1, r], s[p + 1]]); r = at }
                for c in public.into_iter().chain(private.get(&*x).into_iter().flatten().copied()) { if !over.iter().any(|o: &(usize, Name, Name)| o.2 == c) { over.push((k, d.name, c)) } }
                for e in parts(self.decls[c as usize].as_ref().unwrap()) {
                for k in uses {
                for m in f.modules.iter().filter(|m| m.name.starts_with("TrOv") == last) {
                for r in &mut raw {
                for x in [xs[2], xs[1]] { s.push([APP << 28 | s.len() as u32 - 1, x]) }
                i += 3 + k;
                i += width(tag, a);
                i += width(tag, a);
                i = split(s[i]).1 as usize
                if !ops.contains(&c) && !self.names_any(v, |k| reach.get(k as usize) == Some(&true)) { continue }
                if (d.instance || hint == Hint::Abbrev || d.proj.is_some()) && !decides && !recursion && !twinned { continue }
                if changed.contains(&c) { self.place(c, m as u32, m as u32, &mut state, &mut out) } else if state[c as usize] == 0 { state[c as usize] = 2; out.push(c) }
                if d.matcher || d.aux_rec || d.no_confusion || stop.contains(&c) || self.former(d.ty).is_some() { continue }
                if d.range.is_some() { laws.push(map[d.name as usize]) }
                if kind == 0 { self.decls[c as usize] = Some(blank(c, u32::MAX, levels, raw[0], raw[1])); self.casts.insert(c); new.push(c); continue }
                if kind == 1 { self.before.entry((c, false)).or_insert(d.ty); d.ty = raw[0] } else if let Kind::Def(v, _) = &mut d.kind { self.before.entry((c, true)).or_insert(*v); *v = raw[1] }
                if kind == 3 { self.decls[c as usize] = Some(open(c, u32::MAX, levels, raw[0], raw[1])); self.vias.insert(c); new.push(c); continue }
                if let Kind::Ind(i) = &x.kind {
                if let Some(&r) = self.ls.get(&l) { return r }
                if poly { reach[c as usize] = marked(d); continue }
                if prefix.is_empty() { if let Some(&r) = self.es.get(&e) { return r } }
                if prefix.is_empty() { self.es.insert(e, r); }
                if self.decls[at(d.name) as usize].is_some() || self.names[at(d.name) as usize] != f.names[d.name as usize] && !named.contains(&at(d.name)) { continue }
                if self.names_any(e, |k| loose[k as usize]) { for u in self.constants(e) { if std::mem::take(&mut loose[u as usize]) { todo.push(u) } } }
                if split(s[i]) != (CONST, eq) || xs.len() != 3 { continue }
                if split(s[x]).0 == CONST { r.insert(split(s[x]).1); }
                if tag == APP && call(a, choice) && call(s[a as usize][1], ty) { hits.push((i, a as usize, s[s[a as usize][1] as usize])) }
                LAM => mix(&[t, m(a), m(b)]),
                LAM if m(b) == PROOF => PROOF,
                LAM | PI => t[i + 1][0] = map[s[i + 1][0] as usize],
                LAM | PI => {
                LAM | PI => { mix(s[i][0] as u64); mix(s[i][1] as u64) }
                let (ety, ev) = (raw(eq, &[c, t]), raw(refl, &[c]));
                let (kind, c, k) = (w[i], map[w[i + 1] as usize], w[i + 2] as usize);
                let (m, uses) = (d.module, if let Kind::Def(v, _) = d.kind { self.constants(v) } else { vec![] });
                let (module, levels, ty, red) = (d.module, d.levels.clone(), d.ty, d.red);
                let (mut i, mut pis) = (s[0][0] as usize, vec![]);
                let (mut i, mut poly) = (s[0][0] as usize, !d.levels.is_empty());
                let (s, mut i) = (self.segment(v), 1);
                let (Some(x), None) = (f.names[d.name as usize].strip_prefix("TrOv."), d.range) else { continue };
                let (Some(x), Some(_)) = (f.names[d.name as usize].strip_prefix("TrOv."), d.range) else { continue };
                let (t, e) = (self.intern(&format!("{}.nat", self.names[c as usize])), self.intern(&format!("{}.nat_eq", self.names[c as usize])));
                let (t, mut j) = (self.segment(wrapped.ty), 1);
                let (tag, a) = split(s[i]);
                let (tag, a) = split(s[i]);
                let (wrapped, from) = (self.decls[split(s[i]).1 as usize].as_ref().unwrap(), self.decls[inner[&split(s[i]).1] as usize].as_ref().unwrap());
                LET => mix(&[t, m(a), m(b), m(s[i + 1][0])]),
                LET => t[i + 1][1] = map[(s[i + 1][1] & 0x7fff_ffff) as usize] | s[i + 1][1] & 1 << 31,
                LET => {
                LET => { mix(s[i][0] as u64); mix(s[i][1] as u64); mix(s[i + 1][0] as u64) }
                LET => { t[n] = [tag << 28 | m(a), m(s[i][1])]; t[n + 1][0] = m(s[i + 1][0]) }
                let at = ds.iter().rposition(|c| blocks.contains(c)).map_or(0, |k| k + 1);
                let at = self.cells.len() + self.more.len();
                let blank = |name, ty, kind, red| Decl { name, module, levels: levels.clone(), ty, kind, red, instance: false, class: false,
                let blocks: Vec<Name> = uses.iter().flat_map(|&c| self.block(c)).collect();
                let cells = self.segment(w).to_vec();
                let d = self.decls[c as usize].as_ref().unwrap();
                let decides = split(s[i]).0 == CONST && self.names[split(s[i]).1 as usize].starts_with("Decidable");
                let ds = &mut self.modules[module as usize].decls;
                let given = params(s, i);
                let kind = match &d.kind {
                let Kind::Def(v, hint) = d.kind else { continue };
                let Kind::Def(w, _) = from.kind else { continue };
                let levels: Vec<(Name, Name)> = from.levels.iter().zip(params(t, j)).map(|(&u, p)| (u, given[wrapped.levels.iter().position(|&q| q == p).unwrap()])).collect();
                let levels: Vec<Name> = w[i + 3..i + 3 + k].iter().map(|&l| map[l as usize]).collect();
                let mut cp = |e: Raw| self.copy(f, e, map, &[]);
                let mut r = s.len() as u32 - 1;
                let mut raw = [0; 2];
                let mut raw = |head: Name, args: &[Name]| {
                let mut s = self.segment(d.ty).to_vec();
                let mut w = vec![tag << 28 | a];
                let mut x = s[i][1] as usize;
                let mut x = x.replace(['«', '»'], "");
                let mut xs = vec![];
                let params = |s: &[Cell], i: usize| -> Vec<Name> { let at = s[i][1] as usize; flat(&s[at..])[1..=split(s[at]).1 as usize].iter().map(|&k| split(s[k as usize]).1).collect() };
                let public = self.ids.get(&x).copied().filter(|&c| known[c as usize]);
                let r = match self.c.ln(l) {
                let r = match self.c.n(e) {
                let recursion = crate::table::on() && d.structural.is_some();
                let s = self.segment(d.ty).to_vec();
                let Some(d) = self.decls[c as usize].as_mut() else { continue };
                let Some(x) = f.names[d.name as usize].strip_prefix("TrLaw.") else { continue };
                let twinned = crate::table::on() && self.names[c as usize] == TWINNED_INSTANCE;
                let ty = cp(d.ty);
                let x = self.decls[c as usize].as_mut().unwrap();
                let x = x.replace(['«', '»'], "");
                LIMAX => self.ijoin(m(a), m(b)),
                LIMAX => Some(self.ijoin(m(a), m(b))),
                LIST => for k in 1..=a as usize { t[n + k / 2][k % 2] = m(s[i + k / 2][k % 2]) },
                LIST => mix(&flat(&s[i..])[1..=a as usize].iter().map(|&k| m(k)).collect::<Vec<_>>()),
                LIST => { let ls: Vec<L> = flat(&s[i..])[1..=a as usize].iter().map(|&k| m(k)).collect(); Some(self.levels(&ls)) }
                LMAX => self.join(m(a), m(b)),
                LMAX => Some(self.join(m(a), m(b))),
                LMAX | LIMAX => mix(&[t, m(a), m(b)]),
                LPARAM => if !r.contains(&a) { r.push(a) },
                LPARAM => match params.iter().position(|&p| p == a) { Some(k) => levels[k], None => self.lmk(LN::Param(a)) },
                LPARAM => mix(&[t, levels.iter().position(|&l| l == a).map_or(99, |k| k as u64)]),
                LPARAM => Some(match params.iter().position(|&p| p == a) { Some(k) => levels[k], None => self.lmk(LN::Param(a)) }),
                LPARAM => t[i][0] = tag << 28 | levels.iter().find(|p| p.0 == a).map_or(map[a as usize], |p| p.1),
                LSUCC => self.lsucc(m(a)),
                LSUCC => Some(self.lsucc(m(a))),
                LZERO => self.lzero(),
                LZERO => Some(self.lzero()),
                map[d.name as usize] = self.intern(&x);
                map[d.name as usize] = self.intern(x);
                match tag {
                name, module, levels, ty, kind, red, instance: on(4), class: on(5), matcher: on(6), aux_rec: on(7), no_confusion: on(8),
                named.insert(map[d.name as usize]);
                named.insert(map[d.name as usize]);
                NAT => self.nat(crate::big::Big::of_words(&flat(&s[i..])[1..=a as usize])),
                new.retain(|&c| {
                out.extend([t, e]);
                out.push(c)
                out.push(c);
                PI => mix(&[t, m(a), m(b), s[i + 1][1] as u64]),
                PROJ => mix(&[t, m(a), s[i + 1][0] as u64]),
                PROJ => self.mk(N::Proj(b, s[i + 1][0], m(a))),
                PROJ => t[i][1] = map[s[i][1] as usize],
                PROJ => { mix(s[i][0] as u64); mix(text(s[i][1])); mix(s[i + 1][0] as u64) }
                PROJ if fields.contains_key(&s[i][1]) => {
                proj, range, structural, wf: on(9),
                r
                r
                reach[c as usize] = true;
                s.push([CONST << 28 | refl, s[i][1]]);
                s[0] = [r, s.len() as u32];
                self.copy(&Env { more: cells, ..Env::default() }, 0, &same, &levels)
                self.decls[at(d.name) as usize] = Some(Decl {
                self.decls[e as usize] = Some(blank(e, ety, Kind::Thm(ev), Red::Semireducible));
                self.decls[t as usize] = Some(blank(t, ty, Kind::Def(v, if hint == Hint::Abbrev { Hint::Regular(1) } else { hint }), red));
                self.ls.insert(l, r);
                self.modules[m as usize].decls.push(c)
                self.more.extend(s);
                self.o.extend(w.chunks(2).map(|c| [c[0], c[1]]));
                self.place(c, m, top, &mut state, &mut vec![]);
                self.twin.insert(c, (t, e)); self.twinned.insert(t, c); self.twinned.insert(e, c);
                SORT => self.mk(N::Sort(m(a))),
                SORT => { sorts.push(m(a)); None }
                SORT | LSUCC => go(s, a as usize, r, fuel, order),
                SORT | LSUCC => mix(&[t, m(a)]),
                SORT | LSUCC | PROJ => t[n][0] = tag << 28 | m(a),
                STR => self.string(std::str::from_utf8(&bytes(&flat(&s[i..])[1..])[..a as usize]).unwrap()),
                VAR => self.mk(N::Var(a)),
                w.extend(rest);
                w.resize(width(tag, a) * 2, 0);
                while !(split(s[i]).0 == CONST && inner.contains_key(&split(s[i]).1)) { i += width(split(s[i]).0, split(s[i]).1) }
                while let Some(k) = heads.iter().position(|h| state[h.0 as usize] == 2) { self.place(heads.remove(k).1, m as u32, m as u32, &mut state, &mut out) }
                while let Some(k) = heads.iter().position(|h| state[h.0 as usize] == 2) { self.place(heads.remove(k).1, m, top, &mut state, &mut vec![]) }
                while self.ids.contains_key(&x) { x += "_1" }
                while split(s[i]).0 == APP { i = split(s[i]).1 as usize }
                while split(s[i]).0 == APP { xs.push(s[i][1]); i = split(s[i]).1 as usize }
                while split(s[i]).0 == PI {
                while split(s[i]).0 == PI { pis.push(i); i = s[i][1] as usize }
                while split(s[x]).0 == APP { x = split(s[x]).1 as usize }
                while split(t[j]) != (CONST, from.name) { j += width(split(t[j]).0, split(t[j]).1) }
                }
                }
                }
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
                });
                });
                };
                };
                };
                };
            && (LOOSE_NAMES.split(' ').any(|p| self.names[c as usize].starts_with(p)) || LOOSE.split(' ').any(|p| self.modules[d.module as usize].name.starts_with(p)))));
            && self.decls[c].as_ref().is_some_and(|d| !self.modules[d.module as usize].name.starts_with("Init."));
            && self.modules[d.module as usize].name.starts_with("Mathlib") && !self.modules[d.module as usize].name.starts_with("Mathlib.Tactic")
            (d.proj, d.red, d.instance) = (None, Red::Semireducible, false);
            (env.cells.len() + env.more.len() - t.len()) as Raw
            (x.structural, x.wf) = (None, false);
            *fuel -= 1;
            *h = last.max(*h)
            .chain((1..=ind(all[0]).nested).map(|k| format!("{}.rec_{k}", self.names[all[0] as usize])));
            .filter(|x| env.decls[x.0 as usize].is_some()).collect();
            // a cast stands in the last module that its type or value names
            // a part of a type that became an axiom is a definition like any other
            // the cell of the choice at its type takes the constant
            _ => return vec![c],
            assert!(d.levels.len() == x.levels.len(), "{}: the override has a different number of universe levels", files[k].names[o as usize]);
            assert!(p as isize != -1, "{path}: mmap failed");
            at[i] = n as u32;
            d.module = home[&s];
            d.ty = ty;
            env.decls[name as usize] = Some(Decl {
            env.ids.insert(s.clone(), i as Name);
            env.modules.push(Module { name, imports: r.list(), decls: vec![] });
            env.modules[m as usize].decls.push(c);
            env.more.extend(t.iter());
            env.names.push(s);
            fn go(&mut self, e: E, prefix: &[(Name, Bi)]) -> u32 {
            fn level(&mut self, l: L) -> u32 {
            fn put(&mut self, tag: u32, a: u32, rest: &[u32]) -> u32 {
            for (i, f, d) in hits { (t[i][1], t[f]) = (d[1], [CONST << 28 | dec, s[split(d).1 as usize][1]]) }
            for c in rest.iter().map(|d| d.name).collect::<Vec<_>>() {
            for c in std::mem::take(&mut self.modules[m].decls) {
            for c in std::mem::take(&mut self.modules[m].decls) {
            for c in std::mem::take(&mut self.modules[m].decls) {
            for d in f.decls.iter().flatten() {
            for d in f.decls.iter().flatten() {
            for d in f.decls.iter().flatten() {
            for d in f.decls.iter().flatten() {
            for e in [Some(d.ty), value].into_iter().flatten() {
            for e in parts(self.decls[c as usize].as_ref().unwrap()) { todo.extend(self.constants(e)) }
            for f in files {
            for k in 0..40_000 { let c = self.intern(&format!("TrSeal.new_{k}")); self.decls[c as usize] = Some(blank(c, 0, vec![], any, any)); self.casts.insert(c); }
            for k in 0..40_000 { let c = self.intern(&format!("TrSeal.open_{k}")); self.decls[c as usize] = Some(open(c, 0, vec![], any, any)); }
            for k in 1..40 { self.intern(&format!("u_{k}")); }
            for k in over { let d = self.decls[k as usize].as_mut().unwrap(); (d.proj, d.red) = (None, Red::Reducible); self.bundled.insert(k); }
            from = to as usize;
            h[i] = match tag {
            i += w;
            i += width(tag, a);
            i += width(tag, a);
            i += width(tag, a);
            i += width(tag, a);
            i += width(tag, a);
            i += width(tag, a);
            i += width(tag, a);
            i += width(tag, a);
            i = s[i][1] as usize;
            if !env.names_any(e, |k| k == choice) { return e }
            if !has.contains(ind) && !any || self.former(d.ty) != Some(true) || self.binders(d.ty).len() != p.params + 1 { continue }
            if !library { r.push(&self.names[d.name as usize]) }
            if !open && matches!(d.kind, Kind::Def(..)) && !marked(d) && !self.sealed[d.name as usize] && !self.clean.contains_key(&d.name) { self.sealed[d.name as usize] = true; self.late.insert(d.name); }
            if !self.modules[d.module as usize].decls.iter().any(|&k| self.decls[k as usize].as_ref().is_some_and(|e| e.instance && e.proj.is_some_and(|q| q.ctor == p.ctor) && self.names_any(e.ty, |k| k == d.name))) && !list { continue }
            if !self.names_any(v, |k| inner.contains_key(&k)) || self.names_any(d.ty, |k| inner.contains_key(&k)) { continue }
            if !std::mem::replace(&mut listed[c as usize], true) {
            if !wanted[c as usize] { continue }
            if *fuel == 0 { return }
            if [".ofDefaults", ".along", ".gcongr", ".gcongr'"].iter().any(|x| self.names[c as usize].ends_with(x)) { d.range = Some((0, 0)) }
            if f.constants(*v).iter().any(|&k| self.decls[map[k as usize] as usize].is_none()) { continue }
            if f.ends_with(".loose") || f.ends_with(".open") { loose += std::str::from_utf8(&b).unwrap(); continue }
            if f.ends_with(".open") { self.own_open.extend(std::str::from_utf8(&b).unwrap().lines().filter_map(|s| self.ids.get(s).copied())) }
            if hits.is_empty() { return e }
            if let (Kind::Def(_, h), true) = (&d.kind, matches!(x.kind, Kind::Ctor { .. } | Kind::Rec(_)) || (x.proj.is_some() || x.aux_rec || x.no_confusion || d.red == Red::Reducible) && shut.contains(&x.module)) {
            if let (Red::Irreducible, Kind::Def(_, h), Kind::Def(_, g)) = (d.red, &d.kind, &mut x.kind) { (*g, x.red, x.instance) = (*h, d.red, false) }
            if let (Some(v), Kind::Thm(w) | Kind::Def(w, _) | Kind::Opaque(w)) = (value, &mut d.kind) { *w = v }
            if let (Some(v), Kind::Thm(w) | Kind::Def(w, _) | Kind::Opaque(w)) = (value, &mut d.kind) { *w = v }
            if let (true, true, Some(k)) = (known[c], s.starts_with("_private."), s.find(".0.")) { private.entry(&s[k + 3..]).or_default().push(c as Name) }
            if let Kind::Axiom = d.kind {
            if let Kind::Def(_, k) = &mut d.kind { *k = Hint::Regular(0) }
            if let Kind::Def(w, _) = x.kind { self.unfolded.push((c, w)) }
            if let Kind::Def(w, _) | Kind::Thm(w) = &mut self.decls[c as usize].as_mut().unwrap().kind { *w = v }
            if let Kind::Thm(v) | Kind::Def(v, _) | Kind::Opaque(v) = d.kind { uses.extend(self.constants(v)) }
            if let Some(Decl { kind: Kind::Ctor { ind, .. }, .. }) = self.decls[p.ctor as usize] { self.direct.insert(c, (ind, p)); }
            if let Some(r) = r { memo.insert(i as u32, r); }
            if let Some(t) = ty { d.ty = t }
            if library && list { println!("carrier {}", self.names[d.name as usize]) }
            if module < top { self.modules[module as usize].decls.push(x) } else { out.push(x) }
            if name == 0 { break }
            if placed {
            if self.casts.contains(&d.name) || self.shut_rec == Some(d.name) || synonyms.contains(&d.name) || shut(d.name) { return true }
            if self.clean.contains_key(&d.name) { return false }
            if self.loose.contains(&d.name) { return false }
            if self.names[c as usize].rsplit_once('.').is_some_and(|p| include_str!("../base/refold/SKIP.txt").lines().any(|l| l == p.0)) { continue }
            if shut.contains(&x.module) { x.proj = None }
            if split(s[f]).0 == CONST && cats.contains(&split(s[f]).1) && split(s[x]).0 == CONST { has.insert(split(s[x]).1); }
            if split(s[i]).0 != APP { continue }
            if std::mem::replace(&mut state[c as usize], 2) == 2 { continue }
            if tag == APP { i += 1; continue }
            if tag == CONST && test(a) { return true }
            if tag == CONST { r.push(a) } else if tag == PROJ { r.push(s[i][1]) }
            if tag == LAM || tag == PI { r.push(s[i + 1][0]) } else if tag == LET { r.push(s[i + 1][1] & 0x7fff_ffff) }
            if uses.iter().any(|&c| self.decls[c as usize].is_none() || !listed.contains(&c) && !self.names[c as usize].starts_with("Tr")) { continue }
            Kind::Ctor { ind: i, .. } => &ind(*i).all,
            Kind::Ind(i) => &i.all,
            Kind::Rec(r) => &r.all,
            let ((tag, a), b) = (split(s[i]), s[i][1]);
            let (d, s) = (self.decls[c as usize].as_ref().unwrap(), &self.names[c as usize]);
            let (d, x) = (files[k].decls[o as usize].as_ref().unwrap(), self.decls[c as usize].as_ref().unwrap());
            let (f, mut x) = (split(s[i]).1 as usize, s[i][1] as usize);
            let (Kind::Def(v, _) | Kind::Thm(v)) = d.kind else { continue };
            let (Kind::Thm(v) | Kind::Def(v, _) | Kind::Opaque(v)) = d.kind else { panic!("{} has no value", files[k].names[o as usize]) };
            let (Kind::Thm(v) | Kind::Def(v, _)) = d.kind else { continue };
            let (Kind::Thm(v) | Kind::Def(v, _)) = d.kind else { continue };
            let (m, top) = (self.decls[t as usize].as_ref().unwrap().module, self.modules.len() as u32);
            let (module, levels, ty, f) = (r.w(), r.list(), r.w(), r.w());
            let (mut i, mut new) = (0, vec![]);
            let (mut t, mut i) = (s.to_vec(), 1);
            let (n, w) = (t.len(), width(tag, a));
            let (s, d) = (part(&self.names[c as usize]), self.decls[c as usize].as_mut().unwrap());
            let (s, m) = (&self.names[d.name as usize], &self.modules[d.module as usize].name);
            let (s, mut i, mut hits) = (env.segment(e), 1, vec![]);
            let (Some(&c), Kind::Def(v, _) | Kind::Thm(v)) = (f.names[d.name as usize].strip_prefix("TrOv.").and_then(|x| self.ids.get(x)), &d.kind) else { continue };
            let (t, m) = (tag as u64, |k: u32| h[k as usize]);
            let (tag, a) = split(s[i]);
            let (tag, a) = split(s[i]);
            let (tag, a) = split(s[i]);
            let (tag, a) = split(s[i]);
            let (tag, a) = split(s[i]);
            let (tag, a) = split(s[i]);
            let (tag, a) = split(s[i]);
            let (tag, a) = split(s[i]);
            let (tag, a) = split(s[i]);
            let (ty, value) = (d.ty, if let Kind::Thm(v) | Kind::Def(v, _) | Kind::Opaque(v) = d.kind { Some(v) } else { None });
            let (ty, value) = (fold(self, ty), value.map(|v| fold(self, v)));
            let (ty, w, name) = (self.copy(&f, d.ty, &map, &[]), self.copy(&f, v, &map, &[]), map[d.name as usize]);
            let [ty, value] = [Some(d.ty), value].map(|e| self.unprojected(e?, fields));
            let all = |ns: &[Name]| ns.iter().map(|&n| at(n)).collect::<Vec<_>>();
            let any = !list && !library;
            let any = self.decls[self.ids["id"] as usize].as_ref().unwrap().ty;
            let at = |n: Name| map[n as usize];
            let b = s[i][1];
            let b = s[i][1];
            let b = std::fs::read(f).unwrap_or_else(|e| panic!("{f}: {e}"));
            let c = self.ids[plain(*c)];
            let call = |k: u32, c: Name| { let (tag, f) = split(s[k as usize]); tag == APP && s[f as usize][0] == CONST << 28 | c };
            let d = self.decls[c as usize].as_ref().unwrap();
            let d = self.decls[c as usize].as_ref().unwrap();
            let d = self.decls[c].as_mut().unwrap();
            let d = self.decls[c].as_mut().unwrap();
            let d = self.decls[x as usize].as_ref().unwrap();
            let h = home.entry(part(&self.names[c as usize])).or_default();
            let kind = if let Kind::Def(_, h) = d.kind { Kind::Def(w, h) } else { Kind::Thm(w) };
            let kind = match r.w() {
            let last = self.constants(d.ty).into_iter().chain(self.constants(v)).map(|k| self.decls[k as usize].as_ref().unwrap().module).filter(|&m| m != from as u32).max().unwrap_or(0);
            let levels: Vec<_> = d.levels.iter().copied().zip(x.levels.iter().copied()).collect();
            let levels: Vec<_> = d.levels.iter().copied().zip(x.levels.iter().copied()).collect();
            let library = LIBRARIES.split(' ').any(|l| self.modules[d.module as usize].name.split('.').next() == Some(l));
            let m = env.decls[c as usize].as_ref().unwrap().module;
            let m = |k: u32| at[k as usize];
            let m = |k: u32| memo[&k];
            let m = |k: u32| memo[k as usize];
            let map: Vec<Name> = std::str::from_utf8(&b[8..8 + n]).unwrap().split('\n').map(|s| self.intern(s)).collect();
            let mods: Vec<u32> = f.modules.iter().map(|m| index[&m.name]).collect();
            let module = uses.iter().map(|&c| self.decls[c as usize].as_ref().unwrap().module).max().unwrap_or(0);
            let mut i = s[0][0] as usize;
            let mut i = s[0][0] as usize;
            let mut out = vec![];
            let mut out = vec![];
            let mut out = vec![];
            let mut rest: Vec<&Decl> = over.iter().filter_map(|o| self.decls[o.2 as usize].as_ref()).filter(|d| d.module == m).collect();
            let mut t = s.to_vec();
            let n = u64::from_le_bytes(b[..8].try_into().unwrap()) as usize;
            let name = env.names[r.n()].clone();
            let name = r.w();
            let new = if let Kind::Thm(_) = d.kind {
            let on = |k: u32| f >> k & 1 == 1;
            let over: Vec<Name> = self.decls.iter().flatten().filter(|d| d.proj.is_some_and(|q| q.ctor == p.ctor) && self.names_any(d.ty, |k| k == c)).map(|d| d.name).collect();
            let p = mmap(std::ptr::null_mut(), len, 1, 1, file.as_raw_fd(), 0);
            let proj = on(10).then(|| ProjFn { ctor: r.w(), params: r.n(), index: r.n(), class: r.w() == 1 });
            let r = match tag {
            let r = match tag {
            let range = on(11).then(|| (r.w(), r.w()));
            let red = [Red::Reducible, Red::InstanceReducible, Red::ImplicitReducible, Red::Semireducible, Red::Irreducible][(f & 15) as usize];
            let s = self.segment(d.ty);
            let s = self.segment(d.ty);
            let s = String::from_utf8_lossy(&text[from..to as usize]).into_owned();
            let Some((c, p)) = self.ids.get(h).and_then(|&c| Some((c, self.decls[c as usize].as_ref()?.proj?))) else { continue };
            let Some((c, p)) = self.ids.get(h).and_then(|&c| Some((c, self.decls[c as usize].as_ref()?.proj?))) else { continue };
            let Some(d) = &self.decls[c] else { continue };
            let Some(d) = &self.decls[c] else { continue };
            let Some(d) = &self.decls[c] else { continue };
            let Some(d) = f.ids.get(n).and_then(|&c| f.decls[c as usize].as_ref()) else { eprintln!("note {n}: not in the dump"); continue };
            let Some(d) = self.decls[c as usize].as_ref().filter(|_| !listed[c as usize] && !wanted[c as usize]) else { continue };
            let Some(d) = self.decls[c as usize].as_ref().filter(|_| !self.names[c as usize].starts_with("TrOv.")) else { continue };
            let Some(d) = self.ids.get(h).and_then(|&c| self.decls[c as usize].as_mut()) else { continue };
            let Some(d) = self.ids.get(s).and_then(|&c| self.decls[c as usize].as_ref()) else { continue };
            let Some(Decl { kind: Kind::Ctor { ind, .. }, .. }) = &self.decls[p.ctor as usize] else { continue };
            let Some(p) = d.proj.filter(|p| (p.index == 0 || any) && !p.class) else { continue };
            let Some(x) = self.decls[c as usize].as_ref() else { continue };
            let structural = on(12).then(|| r.w());
            let uses: Vec<Name> = f.constants(d.ty).into_iter().chain(f.constants(v)).map(|c| map[c as usize]).collect();
            let v = self.copy(&f, *v, &map, &levels);
            let v = self.copy(&files[k], v, &maps[k], &levels);
            let value = if let Kind::Thm(v) | Kind::Def(v, _) | Kind::Opaque(v) = d.kind { Some(v) } else { None };
            let value = if let Kind::Thm(v) | Kind::Def(v, _) | Kind::Opaque(v) = d.kind { Some(v) } else { None };
            let w: Vec<u32> = b[8 + n..].chunks(4).map(|c| u32::from_le_bytes(c.try_into().unwrap())).collect();
            let x = self.decls[c as usize].as_mut().unwrap();
            let x = self.decls[c as usize].as_ref().unwrap();
            loose[c as usize] = if ms.contains(&d.module) { s.starts_with("_private.") || !changed.contains(&c) && (s.contains("._@.") || s.ends_with(".noConfusion") || d.range.is_none() || d.aux_rec || d.no_confusion || d.matcher) }
            match &d.kind { Kind::Thm(v) | Kind::Def(v, _) | Kind::Opaque(v) => todo.extend(self.constants(*v)), Kind::Rec(r) => for u in &r.rules { todo.extend(self.constants(u.rhs)) }, _ => {} }
            match &mut self.decls[c].as_mut().unwrap().kind { Kind::Def(v, _) | Kind::Thm(v) => *v = new, _ => {} }
            match &mut x.kind { Kind::Thm(w) | Kind::Def(w, _) | Kind::Opaque(w) => *w = v, _ => panic!("{} cannot be overridden", self.names[c as usize]) }
            match tag {
            match tag {
            match tag {
            match tag {
            matcher: false, aux_rec: false, no_confusion: false, proj: None, range: None, structural: None, wf: false };
            matches!(d.kind, Kind::Def(..)) && !marked(d) && d.range.is_some() && !s.rsplit('.').next().unwrap().starts_with('_')
            memo[i] = r;
            r.push((s[i + 1][0], bi(s[i + 1][1])));
            rest.sort_by_key(|d| (d.name != t, d.range));
            s.find("wrapped._@.")?;
            self.bundled.insert(c);
            self.decls[name as usize] = Some(Decl { name, module, levels: d.levels.iter().map(|&l| map[l as usize]).collect(), ty, kind, proj: None, ..*d });
            self.decls[x as usize].as_mut().unwrap().module = module;
            self.heads.insert(d.name);
            self.modules[home[&s] as usize].decls.push(c)
            self.modules[m].decls = out;
            self.modules[m].decls.extend(out);
            self.modules[m].decls.extend(out);
            self.words.extend(flat(&t));
            self.words.push(t.len() as u32);
            Some((w as Name, self.constants(self.decls[w].as_ref()?.ty).into_iter().find(|&k| self.names[k as usize].contains("definition._@."))?))
            state[x as usize] = 1;
            state[x as usize] = 2;
            std::slice::from_raw_parts(p, len)
            t.extend_from_slice(&s[i..i + w]);
            todo.extend(self.block(c));
            todo.extend(self.block(c)); todo.extend(self.constants(d.ty));
            uses.extend(self.constants(d.ty));
            wanted[c as usize] = true;
            while !new.is_empty() {
            while i < s.len() {
            while i < s.len() {
            while i < w.len() {
            while let Some(k) = laws.iter().position(|l| state[l.0 as usize] == 2 && self.decls[l.0 as usize].as_ref().unwrap().module <= m as u32) { self.place(laws.remove(k).1, m as u32, m as u32, &mut state, &mut out) }
            while split(s[i]).0 == APP {
            while split(s[i]).0 == PI { i = s[i][1] as usize }
            while split(s[i]).0 == PI { i = s[i][1] as usize }
            while split(s[x]).0 == APP { x = split(s[x]).1 as usize }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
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
            });
            };
            };
            };
            };
            };
        &s[..s[0][1] as usize]
        (cs, sorts)
        (self.cells.len() + at) as Raw
        (split(s[i]).0 == CONST).then(|| split(s[i]).1)
        (split(s[i]).0 == SORT).then(|| split(s[split(s[i]).1 as usize]).0 != LZERO)
        (thm(t) && self.decls[t as usize].as_ref()?.range.is_some() && self.constants(v).iter().all(|&k| k == t || own.contains(&k) || !thm(k) && !matches!(self.decls[k as usize].as_ref().map(|d| &d.kind), Some(Kind::Ctor { .. })))).then_some(t)
        // (file, override, target); an auxiliary declaration has no range
        // a name for dot notation speaks of what its theorem speaks of
        // an auxiliary declaration of TrOv.X takes a free name under X
        // cell 1 is the empty list of levels; the two cells of a projection hold the function and the call
        // for a client, all that the library keeps shut
        // the fields over a carrier are definitions, at the types that Lean writes for them
        // the modules of overrides come last
        // what is replaced in the module of such a type comes along, though the dump lacks it
        all.iter().copied().chain(all.iter().flat_map(|&i| ind(i).ctors.clone())).chain(recs.map(|s| self.ids[&s])).collect()
        assert!(len > 32 && at(0) == 0x31504d55444e4c, "{path}: not a complete dump");
        assert!(state[c as usize] == 0, "an override makes {} use itself", self.names[c as usize]);
        c
        const PROOF: u64 = 1;
        cs.sort_unstable(); cs.dedup();
        else if eta { self.views.insert(c, thm); } else { self.laws.insert(c, Law { thm, args: xs.len(), major }); }
        env
        env
        env
        env.clean = env.names.iter().filter_map(|s| { let (k, x) = s.strip_prefix("TrSoft.")?.split_once('.')?; Some((*env.ids.get(x)?, 1 + ["always", "atConstructor", "atNumerals"].iter().position(|&w| w == k)? as u8)) })
        env.decided();
        env.decls.resize_with(count, || None);
        env.ids.reserve(count);
        env.names.reserve(count);
        env.twins();
        false
        false
        fields.extend(std::mem::take(&mut self.fields));
        fn go(s: &[Cell], i: usize, r: &mut Vec<Name>, fuel: &mut u32, order: &dyn Fn(Name) -> Vec<usize>) {
        for &(k, o, c) in &over {
        for &(n, placed) in want {
        for &c in &all {
        for &c in &r { println!("synonym {}", self.names[c as usize]) }
        for &c in self.modules[first..].iter().flat_map(|x| &x.decls) {
        for &l in levels { let l = self.id(text(l)); self.words.push(l) }
        for &x in &block {
        for (c, _) in loose.iter().enumerate().filter(|p| *p.1) { self.decls[c] = None }
        for (c, s) in self.names.iter().enumerate() {
        for (f, map) in files.iter().zip(&maps) {
        for (f, map) in files.iter().zip(&maps) { for d in f.decls.iter().flatten() { known[map[d.name as usize] as usize] = true } }
        for (f, map) in files.iter().zip(&mut maps) {
        for (f, map) in files.iter().zip(&mut maps) {
        for (i, &to) in ends.iter().enumerate() {
        for (k, f) in files.iter().enumerate() {
        for (s, open) in crate::table::constants() {
        for _ in 0..r.n() {
        for c in 0..self.decls.len() {
        for c in 0..self.decls.len() {
        for c in 0..self.decls.len() {
        for c in 0..self.decls.len() { if !listed[c] && !had.get(c).is_some_and(|&h| h) { self.decls[c] = None } }
        for c in 0..self.decls.len() { if state[c] != 2 { self.decls[c] = None } }
        for c in all {
        for c in f.modules.iter().flat_map(|m| &m.decls) {
        for c in strays { self.decls[c as usize] = None }
        for c in Words(flat(&cells[at(2)..at(3)])).list() {
        for d in f.decls.iter().flatten() {
        for d in self.decls.iter().flatten() {
        for d in self.decls.iter().flatten().filter(|d| d.instance) {
        for d in self.decls.iter().flatten().filter(|d| d.instance) {
        for f in files {
        for h in carriers.split(' ') {
        for h in FIELDS.split(' ') {
        for h in HEADS.split(' ').chain(FIELDS.split(' ')).chain(carriers.split(' ')) {
        for k in 0..self.unfolded.len() { self.unfolded[k].1 = fold(self, self.unfolded[k].1) }
        for last in [false, true] {
        for m in &mut self.modules[first..] { m.decls.retain(|&c| !loose[c as usize]) }
        for m in &self.modules { for &c in &m.decls { listed[c as usize] = true } }
        for m in &self.modules { for &c in &m.decls { state[c as usize] = 2 } }
        for m in 0..self.modules.len() {
        for m in 0..self.modules.len() {
        for m in 0..self.modules.len() {
        for m in f.modules.iter_mut().filter(|m| m.name == "TrDefaults") { m.decls.retain(|&c| owner(&f.names[c as usize]).and_then(|s| self.ids.get(&s)).is_some_and(|&s| self.decls[s as usize].is_some())) }
        for map in &mut maps { for n in map { if let Some(&c) = gone.get(n) { *n = c } } }
        for n in ["Int.add", "Int.mul", "Int.neg", "Int.sub", "Int.pow"] { if let Some(d) = self.ids.get(n).and_then(|&c| self.decls[c as usize].as_mut()) { d.red = Red::Semireducible } }
        for p in std::env::var("TR_EXT").unwrap_or_default().split(':').filter(|p| !p.is_empty()) { env.extend(Env::read(p)) }
        for s in [ty, val] {
        for t in types {
        for u in uses { if block.len() == 1 || !block.contains(&u) { self.place(u, module, top, state, out) } }
        for x in block {
        go(s, i, &mut r, &mut 300, order);
        h
        h[s[0][0] as usize]
        i = 1;
        if !fields.is_empty() { self.unproject(&fields) }
        if !hit { return None }
        if !overrides.is_empty() { env.join(&overrides.iter().map(|p| Env::read(p)).collect::<Vec<_>>()) }
        if !shut.is_empty() { self.sweep(&shut, &changed) }
        if a == b || self.ln(b) == LN::Zero { return a }
        if a == b || self.ln(b) == LN::Zero || self.ln(a) == LN::Zero { return b }
        if env.ids.contains_key("TrSoft.sealedInt") { env.shut_rec = env.ids.get("Int.rec").copied() }
        if k.starts_with("Lean.") && !k.ends_with(".LawfulOfScientific") && !k.ends_with(".PowIdentity") || k.starts_with("Mathlib.Tactic.") || k.starts_with("Mathlib.Meta.") || matches!(k, "Trans" | "Coe" | "CoeTC" | "CoeHTCT" | "CoeOut" | "CoeOTC" | "CoeHead" | "CoeTail" | "CoeDep" | "CoeT" | "CoeFun" | "CoeSort" | "CanLift") { return true }
        if let LN::Max(x, y) = self.ln(a) { if x == b || y == b { return a } }
        if let LN::Max(x, y) = self.ln(b) { if x == a || y == a { return b } }
        if let LN::Succ(z) = self.ln(a) { if self.ln(z) == LN::Zero { return b } }
        if let Ok(p) = std::env::var("TR_MADE") { env.adopt(Env::read(&p)) }
        if let Ok(s) = std::env::var("TR_SEAL") { env.seal(&s.split(':').filter(|p| !p.is_empty()).collect::<Vec<_>>()); env.find_aliases() }
        if let Some(&n) = self.ids.get(s) { return n }
        if list.split(':').filter(|p| !p.is_empty()).count() > 1 { env.settle() }
        if major.is_some() && self.ids.contains_key(&format!("TrSoft.atNumerals.{}", self.names[c as usize])) { self.cases.entry(c).or_default().push((thm, at)) }
        if s.len() > 120 { return None }
        if self.binders(v).len() > self.binders(self.decls[c as usize].as_ref()?.ty).len() { return None }
        if self.ln(a) == LN::Zero { return b }
        if self.names_any(*v, |k| k == choice) { return }
        if self.never_zero(b) { return self.join(a, b) }
        if state[c as usize] == 2 { return }
        if std::env::args().nth(1).as_deref() == Some("seal") {
        if std::env::var("TR_LIST").as_deref() != Ok("synonyms") { return include_str!("../base/SYNONYMS.txt").lines().filter_map(|s| self.ids.get(s).copied()).collect() }
        if std::env::var_os("TR_SEAL").is_some() { env.unwrap(); if let Ok(p) = std::env::var("TR_REFOLD") { env.refold(&p) } }
        if x == y { return if i > j { a } else { b } }
        impl X<'_> {
        laws.sort();
        let ((_, c), xs) = spine(sides[1]);
        let ((x, i), (y, j)) = (self.offset(a), self.offset(b));
        let (all, mut home): (Vec<Name>, Map<String, u32>) = (std::mem::take(&mut self.modules[from].decls), Map::default());
        let (CONST, t) = split(s[i]) else { return None };
        let (eta, major) = (split(s[sides[2] as usize]).0 == VAR && xs.len() > 1, xs.iter().position(|&x| split(s[x as usize]).0 != VAR).map(|p| (p, spine(xs[p]).0.1)));
        let (first, mut loose) = (*ms.iter().min().unwrap() as usize, vec![false; self.names.len()]);
        let (mut cs, mut sorts, mut i) = (vec![], vec![], 1);
        let (mut h, mut i) = (0xcbf29ce484222325u64, 1);
        let (mut h, mut rest, mut i) = (vec![0u64; s.len()], vec![0u64; s.len()], 1);
        let (mut memo, mut put) = (vec![0u32; s.len()], vec![false; s.len()]);
        let (mut r, mut i) = (vec![], 1);
        let (mut r, mut i) = (vec![], 1);
        let (mut r, mut i) = (vec![], s[0][0] as usize);
        let (mut shut, mut fields) = (vec![], Map::<Name, Vec<Name>>::default());
        let (mut t, mut at) = (vec![[0, s.len() as u32 + 1], [LIST << 28, 0]], vec![0u32; s.len()]);
        let (s, at, mut i) = (from.segment(e), self.more.len(), 1);
        let (s, mut i) = (self.segment(e), 1);
        let (s, mut i) = (self.segment(e), 1);
        let (s, mut i, mut hit) = (self.segment(e), 1, false);
        let (s, mut r) = (self.segment(e), vec![]);
        let (Some(&eq), Some(&refl)) = (self.ids.get("Eq"), self.ids.get("Eq.refl")) else { return };
        let (Some(&eq), Some(&refl)) = (self.ids.get("Eq"), self.ids.get("Eq.refl")) else { return };
        let [Some(&dec), Some(&ty), Some(&choice)] = ["Classical.propDecidable", "Decidable", "Classical.choice"].map(|s| self.ids.get(s)) else { return };
        let _ = SHUT.set(include_str!("../base/SHUT.txt").lines().filter_map(|s| self.ids.get(s).copied()).collect());
        let all = match &self.decls[c as usize].as_ref().unwrap().kind {
        let all: &'static [u8] = unsafe {
        let at = |i: usize| cells[i][0] as usize | (cells[i][1] as usize) << 32;
        let at: Vec<(usize, Name)> = (0..xs.len()).filter(|&p| split(s[xs[p] as usize]).0 != VAR).map(|p| (p, spine(xs[p]).0.1)).collect();
        let blank = |name, module, levels, ty, v| Decl { name, module, levels, ty, kind: Kind::Def(v, Hint::Regular(100_000)), red: Red::Semireducible, instance: false, class: false,
        let block = self.block(c);
        let carriers = self.carriers();
        let cats: Vec<Name> = ["Category", "LargeCategory", "SmallCategory"].iter().filter_map(|s| self.ids.get(&format!("CategoryTheory.{s}")).copied()).collect();
        let cells: &'static [Cell] = unsafe { std::slice::from_raw_parts(all.as_ptr() as *const Cell, len / 8) };
        let changed: Set<Name> = over.iter().map(|o| o.2).chain(laws).collect();
        let complex = self.ids.get("Complex.instInv").is_some_and(|&c| self.decls[c as usize].as_ref().is_some_and(|d| self.modules[d.module as usize].decls.contains(&c)));
        let count = cells[at(3)][0] as usize;
        let dot = |c: usize| ["LE.le.", "LT.lt.", "GE.ge.", "GT.gt.", "Eq.", "Ne."].iter().any(|p| self.names[c].starts_with(p))
        let ends = &flat(&cells[at(3)..])[1..=count];
        let f = Env::read(path);
        let f = Env::read(path);
        let file = std::fs::File::open(path).unwrap_or_else(|e| panic!("{path}: {e}"));
        let first = split(s[i]).0;
        let fold = |env: &mut Env, e: Raw| {
        let gone: Map<Name, Name> = over.iter().rev().map(|&(k, o, c)| (maps[k][o as usize], c)).collect();
        let had: Vec<bool> = self.decls.iter().map(|d| d.is_some()).collect();
        let ind = |n: Name| match &self.decls[n as usize].as_ref().unwrap().kind { Kind::Ind(i) => i, _ => unreachable!() };
        let inner: Map<Name, Name> = self.names.iter().enumerate().filter_map(|(w, s)| {
        let k = if split(s[i]).0 == CONST { show(split(s[i]).1) } else { "" };
        let Kind::Thm(v) = self.decls[c as usize].as_ref()?.kind else { return None };
        let len = file.metadata().unwrap().len() as usize;
        let list = std::env::var("TR_LIST").as_deref() == Ok("carriers");
        let list = std::env::var("TR_OV").unwrap_or_default();
        let listed: Set<Name> = ms.iter().flat_map(|&m| &self.modules[m as usize].decls).copied().collect();
        let listed: Set<Name> = self.modules.iter().flat_map(|m| &m.decls).copied().collect();
        let map: Vec<Name> = f.names.iter().map(|s| self.intern(s)).collect();
        let map: Vec<Name> = f.names.iter().map(|s| self.intern(s)).collect();
        let mix = |xs: &[u64]| xs.iter().fold(0xcbf29ce484222325u64, |h, &x| ((h ^ x).wrapping_mul(0x9e3779b97f4a7c15)).rotate_left(29)) | 2;
        let module = module.min(self.decls[c as usize].as_ref().unwrap().module);
        let mut env = Env { cells, ..Env::default() };
        let mut env = Env::load_with(path, &list.split(':').filter(|p| !p.is_empty()).collect::<Vec<_>>());
        let mut env = Env::read(path);
        let mut from = 0;
        let mut has: Set<Name> = Set::default();
        let mut heads: Vec<(Name, Name)> = laws.iter().map(|&t| (self.law(t), t)).collect();
        let mut i = 1;
        let mut i = s[0][0] as usize;
        let mut i = s[0][0] as usize;
        let mut i = s[0][0] as usize;
        let mut i = s[0][0] as usize;
        let mut i = s[0][0] as usize;
        let mut i = s[0][0];
        let mut index: Map<String, u32> = self.modules.iter().enumerate().map(|(i, m)| (m.name.clone(), i as u32)).collect();
        let mut known: Vec<bool> = self.decls.iter().map(|d| d.is_some()).collect();
        let mut laws = vec![];
        let mut laws: Vec<(Name, Name)> = self.laws.iter().map(|(&c, l)| (c, l.thm)).chain(self.views.iter().map(|(&c, &t)| (c, t))).filter(|l| state[l.1 as usize] == 0).collect();
        let mut listed = vec![false; self.names.len()];
        let mut loose = include_str!("../base/LOOSE.txt").to_string();
        let mut maps: Vec<Vec<Name>> = files.iter().map(|f| f.names.iter().map(|s| self.intern(s)).collect()).collect();
        let mut memo: Map<u32, u32> = Map::default();
        let mut mix = |x: u64| h = (h ^ x).wrapping_mul(0x100000001b3).rotate_left(23);
        let mut named = Set::default();
        let mut o = (text.len() as u64).to_le_bytes().to_vec();
        let mut over = vec![];
        let mut private: Map<&str, Vec<Name>> = Map::default();
        let mut r = Set::default();
        let mut r = Words(flat(&cells[at(1)..at(2)]));
        let mut r: Vec<&str> = include_str!("../base/CARRIERS.txt").lines().collect();
        let mut reach = vec![false; self.names.len()];
        let mut state = vec![0u8; self.names.len()];
        let mut state = vec![0u8; self.names.len()];
        let mut todo: Vec<Name> = f.modules.iter().filter(|m| m.name.starts_with("Link") || m.name.starts_with("Tr") && (complex || m.name != "TrComplex")).flat_map(|m| &m.decls).map(|&c| self.ids[plain(c)]).collect();
        let mut todo: Vec<Name> = self.decls.iter().flatten().filter(|d| ["TrBase.", "TrSoft."].iter().any(|p| self.names[d.name as usize].starts_with(p))).map(|d| d.name).collect();
        let mut todo: Vec<Name> = self.modules[first..].iter().flat_map(|x| &x.decls).copied().filter(|&c| !loose[c as usize]).collect();
        let mut types: Vec<Name> = fields.keys().copied().collect();
        let mut uses = vec![];
        let mut wanted = vec![false; self.names.len()];
        let mut x = X { c: self, o: vec![[0, 0]], es: Map::default(), ls: Map::default(), lists: Map::default(), levels, rename };
        let n = self.id(name.into());
        let old: Set<&str> = include_str!("../base/UNUSED.txt").lines().chain(include_str!("../base/DEPRECATED.txt").lines()).collect();
        let open = |name, module, levels, ty, v| Decl { kind: Kind::Def(v, Hint::Abbrev), red: Red::Reducible, ..blank(name, module, levels, ty, v) };
        let ops: Set<Name> = crate::twin::OPS.iter().filter_map(|s| self.ids.get(*s).copied()).collect();
        let own = self.constants(self.decls[c as usize].as_ref()?.ty);
        let owner = |s: &str| s.split_once(".ofDefaults").or(s.split_once(".along")).or(s.rsplit_once(".gcongr")).map(|x| x.0.to_string());
        let part = |s: &str| format!("{}{}", owner(s).unwrap_or_default(), s.contains(".along"));
        let parts = |d: &Decl| [Some(d.ty), if let Kind::Thm(v) | Kind::Def(v, _) | Kind::Opaque(v) = d.kind { Some(v) } else { None }].into_iter().flatten();
        let plain = |c: Name| { let s = &f.names[c as usize][..]; s.strip_prefix("TrLaw.").unwrap_or(s) };
        let r = (self.cells.len() + self.more.len()) as Raw;
        let r = x.go(e, prefix);
        let recs = all.iter().map(|&i| format!("{}.rec", self.names[i as usize]))
        let s = env().segment(d.ty);
        let s = env().segment(e);
        let s = env().segment(e);
        let s = if (e as usize) < self.cells.len() { &self.cells[e as usize..] } else { &self.more[e as usize - self.cells.len()..] };
        let s = self.segment(e);
        let s = self.segment(e);
        let s = self.segment(e);
        let s = self.segment(e);
        let s = self.segment(e);
        let s = self.segment(e);
        let s = self.segment(self.decls[thm as usize].as_ref().unwrap().ty);
        let s = self.segment(v);
        let said = |c: Name| self.constants(self.decls[c as usize].as_ref().unwrap().ty).into_iter().collect::<Set<Name>>();
        let same: Vec<Name> = (0..self.names.len() as Name).collect();
        let sides = spine(i).1;
        let Some(from) = self.modules.iter().position(|m| m.name == "TrDefaults") else { return };
        let Some(Kind::Def(v, _)) = self.decls[dec as usize].as_ref().map(|d| &d.kind) else { return };
        let spine = |mut i: u32| { let mut xs = vec![]; while split(s[i as usize]).0 == APP { xs.push(s[i as usize][1]); i = split(s[i as usize]).1 } xs.reverse(); (split(s[i as usize]), xs) };
        let stop: Set<Name> = ["Nat.div", "Nat.modCore"].iter().filter_map(|s| self.ids.get(*s).copied()).chain(self.clean.keys().copied()).collect();
        let strays: Vec<Name> = self.decls.iter().flatten().filter(|d| ms.contains(&d.module) && !listed.contains(&d.name) && !changed.contains(&d.name) && (d.no_confusion || self.names[d.name as usize].ends_with(".noConfusion"))).map(|d| d.name).collect();
        let synonyms = self.synonyms();
        let t = &mut self.more[at..];
        let text = &all[at(3) * 8 + 4 + 4 * count..];
        let text = self.names.join("\n");
        let text = |n: Name| show(n).bytes().fold(7u64, |h, b| (h ^ b as u64).wrapping_mul(0x100000001b3));
        let thm = |k: Name| matches!(&self.decls[k as usize], Some(Decl { kind: Kind::Thm(_), .. }));
        loop {
        memo[s[0][0] as usize]
        o.extend(bytes(&self.words));
        o.extend(text.bytes());
        over.sort_by_key(|&(_, _, c)| !matches!(self.decls[c as usize].as_ref().unwrap().kind, Kind::Ind(_)));
        r
        r
        r
        r
        r
        r.dedup();
        r.dedup();
        r.join(" ")
        r.retain(|&c| self.decls[c as usize].as_ref().is_some_and(|d| matches!(d.kind, Kind::Def(..)) && !marked(d) && d.range.is_some() && self.former(d.ty) == Some(true) && !self.loose.contains(&c) && !self.clean.contains_key(&c)
        r.sort_unstable();
        r.sort_unstable();
        reach.resize(self.names.len(), false);
        self.aliases = (0..self.names.len()).map(|c| (dot(c) || old.contains(&*self.names[c])) && self.target(c as Name).is_some_and(|t| old.contains(&*self.names[c]) || said(t) == said(c as Name))).collect();
        self.decls.push(None);
        self.extend(f);
        self.fields = fields;
        self.ids.insert(s.into(), self.names.len() as Name - 1);
        self.join(std::slice::from_ref(&f));
        self.laws.retain(|_, l| state[l.thm as usize] == 2);
        self.lmk(LN::IMax(a, b))
        self.lmk(LN::Max(a, b))
        self.loose = loose.lines().filter_map(|s| self.ids.get(s).copied()).collect();
        self.more.extend(t);
        self.more.extend_from_slice(s);
        self.names.len() as Name - 1
        self.names.push(s.into());
        self.reach = reach;
        self.sealed = self.decls.iter().map(|d| d.as_ref().is_some_and(|d| {
        self.views.retain(|_, t| state[*t as usize] == 2);
        self.words.extend([kind, n, levels.len() as u32]);
        Some(r)
        sorts.sort_unstable(); sorts.dedup();
        std::fs::write(path, o).unwrap()
        struct X<'a> { c: &'a Cx, o: Vec<Cell>, es: Map<E, u32>, ls: Map<L, u32>, lists: Map<Ls, u32>, levels: &'a mut Vec<Name>, rename: bool }
        t[0][0] = at[s[0][0] as usize];
        types.sort_by_key(|&t| self.decls[t as usize].as_ref().unwrap().module);
        use std::os::fd::AsRawFd;
        while i < s.len() {
        while i < s.len() {
        while i < s.len() {
        while i < s.len() {
        while i < s.len() {
        while i < s.len() {
        while i < s.len() {
        while i < s.len() {
        while i < s.len() {
        while i < s.len() { let (tag, a) = split(s[i]); hit |= tag == PROJ && fields.contains_key(&s[i][1]); i += width(tag, a) }
        while i < s.len() { let (tag, a) = split(s[i]); if tag == LET { return true } i += width(tag, a) }
        while let Some(c) = todo.pop() {
        while let Some(c) = todo.pop() {
        while let Some(c) = todo.pop() {
        while matches!(first, LAM | PI) && split(s[i]).0 == first {
        while split(s[i as usize]).0 == PI { i = s[i as usize][1] }
        while split(s[i]).0 == APP { i = split(s[i]).1 as usize }
        while split(s[i]).0 == APP { i = split(s[i]).1 as usize }
        while split(s[i]).0 == APP { i = split(s[i]).1 as usize }
        while split(s[i]).0 == LAM { i = s[i][1] as usize }
        while split(s[i]).0 == PI { go(s, split(s[i]).1 as usize, &mut r, &mut 300, order); i = s[i][1] as usize }
        while split(s[i]).0 == PI { i = s[i][1] as usize }
        while split(s[i]).0 == PI { i = s[i][1] as usize }
        while split(s[i]).0 == PI { i = s[i][1] as usize }
        x.o
        x.o[0] = [r, x.o.len() as u32];
        || d.instance && env().constants(d.ty).iter().any(|&k| matches!(show(k), "Repr" | "ToString" | "Hashable" | "Lean.ToExpr" | "Lean.ToJson" | "Lean.FromJson" | "Std.ToFormat" | "Lean.ToMessageData" | "SizeOf" | "Lean.Quote" | "ReprAtom" | "Plausible.SampleableExt" | "Plausible.Shrinkable" | "Plausible.Arbitrary" | "Plausible.Testable"))
        || d.instance || d.matcher || d.aux_rec || d.no_confusion || d.proj.is_some())
        || matches!(last, "wrapped" | "definition" | "eq_def" | "eq_unfold" | "congr_simp" | "noConfusionType" | "ctorIdx" | "toCtorIdx" | "ctorElim" | "ctorElimType" | "sizeOf_spec" | "splitter" | "go" | "repr" | "hash" | "induct" | "fun_cases" | "elim" | "inj" | "injEq" | "eq") && d.range.is_none()
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        })).collect();
        }).collect();
        };
        };
        };
    #[inline] fn segment(&self, e: Raw) -> &[Cell] {
    (under("Init") || under("Batteries")) && (!PLAIN.split(' ').any(under) || NOT.split(' ').any(|p| m.split('.').any(|x| x == p)))
    /// (TR_LIST=carriers prints them), so that they don't depend on what the dump holds. Outside the libraries any field, and no category is asked for.
    /// A client's definitions that unfold everywhere (a file .open in TR_SEAL, which TR_OWN_OUT writes).
    /// A closed term as cells. prefix names its first binders. rename: level parameters become u_1, u_2, … in the order of levels, which grows.
    /// A constructor that is a definition now: its law of η.
    /// A hash of a raw term that names of bound variables and levels don't move. of: what stands for a constant, or None for a theorem: a proof counts as one mark.
    /// A hash of cells that goes by the constants' texts and not by binders' names.
    /// A projection out of a structure that is one no longer becomes a call of the field's function.
    /// A raw term with its level parameters replaced (one that params lacks stays). mdata, optParam, autoParam, outParam and semiOutParam
    /// A structure that is an axiom now: the functions of its fields.
    /// About the number of nodes of a raw term. O(1).
    /// An irreducible_def becomes a plain definition, and its equation holds by refl.
    /// And Int.rec, if it declares TrSoft.sealedInt.
    /// are gone already. Records each binder's name in self.binder, where none is recorded; a 'have' is a Let of kind Implicit.
    /// Base's own operations on ℤ, by where antt takes Lean's step (CI in kernel.rs): a file of overrides declares TrSoft.always.X, atConstructor.X or atNumerals.X.
    /// By name; None for a name that is no constant of the dump.
    /// Copies a term of another dump; levels renames level parameters.
    /// Declared by 'structure' or 'class': the fields' names, in the constructor's order.
    /// Declares c.nat and c.nat_eq : c = c.nat. The kernel makes the twin's value, and the level of the equation.
    /// Drops what nothing else uses among the private and auxiliary declarations of the modules ms, and the auxiliary ones of what changed.
    /// First and last line of the command, if Lean records one.
    /// For a structural recursion: the argument. wf: by well-founded recursion.
    /// For an operation that computes at numerals: its law at constructors, with their places.
    /// imax, with the simplifications of Lean's mk_imax.
    /// In import order.
    /// Joins a dump of further modules (TR_EXT): what is new comes last in its module.
    /// Joins the constants of base/notation whose terms the dump can read; placed: it stands behind the last constant that it names.
    /// Joins the constructors that fill defaults (TR_MADE: the dump of lean/TrDefaults.lean) of the structures at hand, each with its proofs last in the latest module that it needs.
    /// max, with the simplifications of Lean's mk_max.
    /// mute: for each constant, a bit for each argument that counts as one mark too.
    /// One constructor, no index, not recursive: Lean has η for it.
    /// Open definitions that read an instance at another type, field by field.
    /// or, with TR_LIST=synonyms, each that has one, which is printed.
    /// Puts c's block after what it uses. state: 1 on the way, 2 placed.
    /// Records the law that thm states; gives the head of its left side.
    /// Sealed for a client alone.
    /// The carriers among the sealed definitions, and the fields over these.
    /// The constant at the head of a type, behind its arrows.
    /// The constants that a raw term names, each once.
    /// The distinct constants at their levels and the distinct levels of Sorts in a raw term, which is not imported.
    /// The dump, joined with dumps of overrides (base/TrOv.lean): X, and each private X, has the value of TrOv.X (« » dropped), and a use of TrOv.X is a use of X.
    /// The dump, joined with the overrides that TR_OV lists (paths, with : between).
    /// The first field of a structure, if it is a type, a field is an instance, and the structure has a category. The libraries' stand in base/CARRIERS.txt
    /// The functions of FIELDS, each with its class and its place there.
    /// The laws (TrLaw.X in a file of overrides) of constants that base defines in its own way: Lean's step is a hard step along the law.
    /// The level parameters as the text names them from the left, a constant's levels in the order that it has.
    /// The names and kinds of the written Π (or λ) prefix of a raw term.
    /// The names of all binders in a raw term.
    /// The operations of a copied instance and its laws as projections of the first one (TR_REFOLD: the dump of base/refold/TrAux.lean), where the dump has all that they name.
    /// The terms of the joined dumps, numbered after cells.
    /// The theorem that c passes its arguments to.
    /// The type and the value as they were before TR_SEAL.
    /// The type of the major premise.
    /// The types, constructors and recursors that are declared with c; c alone if it is none of these.
    /// The values that TR_REFOLD may have replaced.
    /// The written type ends in a Sort: Some(true) if that is not Prop.
    /// twin.rs: what reaches the operations on ℕ; a definition's twin and the theorem between them; the way back from both.
    /// Types of the loose modules and names that are shut all the same, since they have instances of their own: those of base/SYNONYMS.txt,
    /// What an override uses comes before X: a constant of a later module moves to X's module. An axiom in place of a type shuts it.
    /// What the overrides' dumps brought and no module lists takes a place if something listed uses it, and goes if not. Base's axioms stay.
    /// Where Lean had unfolded Classical.propDecidable to its choice, the override stands again.
    /// Whether a raw term names a constant that passes the test.
    /// With TR_SEAL: the definitions that no need opens, and the casts among them.
    /// Written definitions that stay open by need, since only a cast of a whole type could keep them shut.
    aliases: Vec<bool>,
    Axiom, Quot,
    cells: &'static [Cell],
    const NOT: &str = "Linear Internal Simproc Control ControlImpl Impl ToString Repr Monadic ToArray ToArrayImpl UInt SInt BitVec String Array Vector Package Cooper OfNat";
    const PLAIN: &str = "Init.Prelude Init.Core Init.SimpLemmas Init.PropLemmas Init.Classical Init.ByCases Init.WF Init.Ext Init.Data.Nat Init.Data.Int Init.Data.List Init.Data.Fin Init.Data.Option Init.Data.Function Init.Data.Ord Init.Data.Order Init.Data.Prod Init.Data.Sum Init.Data.Bool Init.Data.Subtype Init.Data.Rat Init.Data.Zero Init.Data.NeZero Init.Data.Cast Init.Data.ULift Init.Data.PLift Init.Data.BEq Batteries.Logic Batteries.Data.List Batteries.Data.Nat Batteries.Data.Fin Batteries.Data.Int Batteries.Data.Rat Batteries.Classes";
    Ctor { ind: Name, index: usize, params: usize, fields: usize },
    fields: Map<Name, Vec<Name>>,
    fn adopt(&mut self, mut f: Env) {
    fn carriers(&self) -> String {
    fn copy(&mut self, from: &Env, e: Raw, map: &[Name], levels: &[(Name, Name)]) -> Raw {
    fn decided(&mut self) {
    fn extend(&mut self, f: Env) {
    fn id(&mut self, s: String) -> u32 { let n = self.names.len() as u32; let i = *self.ids.entry(s.clone()).or_insert(n); if i == n { self.names.push(s) } i }
    fn intern(&mut self, s: &str) -> Name {
    fn join(&mut self, files: &[Env]) {
    fn law(&mut self, thm: Name) -> Name {
    fn list(&mut self) -> Vec<u32> { let n = self.n(); let (a, b) = self.0.split_at(n); self.0 = b; a.to_vec() }
    fn n(&mut self) -> usize { self.w() as usize }
    fn offset(&self, mut l: L) -> (L, u32) { let mut k = 0; while let LN::Succ(a) = self.ln(l) { l = a; k += 1 } (l, k) }
    fn place(&mut self, c: Name, module: u32, top: u32, state: &mut [u8], out: &mut Vec<Name>) {
    fn read(path: &str) -> Env {
    fn refold(&mut self, path: &str) {
    fn seal(&mut self, files: &[&str]) {
    fn settle(&mut self) {
    fn sweep(&mut self, ms: &[u32], changed: &Set<Name>) {
    fn synonyms(&self) -> Set<Name> {
    fn twins(&mut self) {
    fn unproject(&mut self, fields: &Map<Name, Vec<Name>>) {
    fn unprojected(&mut self, e: Raw, fields: &Map<Name, Vec<Name>>) -> Option<Raw> {
    fn unwrap(&mut self) {
    fn w(&mut self) -> u32 { let x = self.0[0]; self.0 = &self.0[1..]; x }
    if "Mathlib.Tactic Mathlib.Util Mathlib.Lean Mathlib.Testing Lean Std Aesop Qq Plausible ProofWidgets ImportGraph LeanSearchClient".split(' ').any(under) { return true }
    if alias(c) { return true }
    if d.instance || matches!(d.kind, Kind::Def(..)) && d.red != Red::Semireducible {
    if matches!(d.kind, Kind::Ind(_) | Kind::Ctor { .. } | Kind::Rec(_)) { return false }
    if UNUSED.contains(&c) || show(c).contains(".Simps.") || show(c).contains(".simps.") { return true }
    Ind(Ind),
    last.starts_with('_') || crate::derive::element(c) || matches!(last, "ofNat" | "ofNat_ctorIdx") && d.range.is_none() || s.contains("._@.") && d.range.is_none() || d.matcher || d.aux_rec || d.no_confusion || numbered("eq_") || numbered("match_") || numbered("hcongr_") || numbered("congr_eq_")
    let (mut r, mut i) = (vec![], 1);
    let (s, d) = (show(c), decl(c));
    let d = decl(c);
    let Kind::Def(v, _) = decl(c).kind else { return false };
    let last = s.split("._@.").next().unwrap().rsplit('.').next().unwrap();
    let m = &env().modules[decl(c).module as usize].name;
    let mut i = s[0][0] as usize;
    let numbered = |p: &str| last.strip_prefix(p).is_some_and(|n| n.bytes().all(|b| b.is_ascii_digit() || b == b'_'));
    let s = env().segment(v);
    let under = |p: &str| m.strip_prefix(p).is_some_and(|r| r.is_empty() || r.starts_with('.'));
    match tag { LAM | PI | LET | PROJ => 2, NAT | LIST => a as usize / 2 + 1, STR => (a as usize + 3) / 4 / 2 + 1, _ => 1 }
    matches!(d.kind, Kind::Def(..)) && !shut(d.name) && (matches!(d.red, Red::Reducible | Red::InstanceReducible | Red::ImplicitReducible) || matches!(d.kind, Kind::Def(_, Hint::Abbrev))
    more: Vec<Cell>,
    pub all: Vec<Name>, pub params: usize, pub indices: usize, pub motives: usize, pub minors: usize,
    pub before: Map<(Name, bool), Raw>,
    pub bundled: Set<Name>,
    pub cases: Map<Name, Vec<(Name, Vec<(usize, Name)>)>>,
    pub casts: Set<Name>,
    pub clean: Map<Name, u8>,
    pub decls: Vec<Name> }
    pub decls: Vec<Option<Decl>>,
    pub direct: Map<Name, (Name, ProjFn)>,
    pub fields: Option<Vec<Name>>,
    pub fn add(&mut self, kind: u32, name: &str, levels: &[Name], ty: &[Cell], val: &[Cell], text: &dyn Fn(Name) -> String) {
    pub fn binders(&self, e: Raw) -> Vec<(Name, Bi)> {
    pub fn block(&self, c: Name) -> Vec<Name> {
    pub fn bound(&self, e: Raw) -> Vec<Name> {
    pub fn cells(&self, e: Raw) -> &[Cell] { self.segment(e) }
    pub fn constants(&self, e: Raw) -> Vec<Name> {
    pub fn export(&self, e: E, prefix: &[(Name, Bi)], levels: &mut Vec<Name>, rename: bool) -> Vec<Cell> {
    pub fn find_aliases(&mut self) {
    pub fn former(&self, e: Raw) -> Option<bool> {
    pub fn has_let(&self, e: Raw) -> bool {
    pub fn ijoin(&mut self, a: L, b: L) -> L {
    pub fn import(&mut self, e: Raw, params: &[Name], levels: &[L]) -> E {
    pub fn join(&mut self, a: L, b: L) -> L {
    pub fn join_notes(&mut self, path: &str, want: &[(&str, bool)]) {
    pub fn levels_as_read(&self, e: Raw, order: &dyn Fn(Name) -> Vec<usize>) -> Vec<Name> {
    pub fn load(path: &str) -> Env {
    pub fn load_with(path: &str, overrides: &[&str]) -> Env {
    pub fn mark(&self, e: Raw, levels: &[Name], mute: &[u64], of: &mut dyn FnMut(Name) -> Option<u64>) -> u64 {
    pub fn names_any(&self, e: Raw, test: impl Fn(Name) -> bool) -> bool {
    pub fn result_head(&self, e: Raw) -> Option<Name> {
    pub fn shape_hash(&self, s: &[Cell]) -> u64 {
    pub fn size(&self, e: Raw) -> usize { self.segment(e).len() }
    pub fn structure_like(&self) -> bool { self.ctors.len() == 1 && self.indices == 0 && !self.recursive }
    pub fn target(&self, c: Name) -> Option<Name> {
    pub fn uses(&mut self, e: Raw, params: &[Name], levels: &[L]) -> (Vec<(Name, Ls)>, Vec<L>) {
    pub fn write(&self, path: &str) {
    pub heads: Set<Name>,
    pub ids: Map<String, Name>,
    pub ind: Name,
    pub k: bool, pub rules: Vec<Rule>,
    pub late: Set<Name>,
    pub laws: Map<Name, Law>,
    pub loose: Set<Name>,
    pub modules: Vec<Module>,
    pub name: Name, pub module: u32, pub levels: Vec<Name>, pub ty: Raw, pub kind: Kind,
    pub names: Vec<String>,
    pub nested: usize, pub recursive: bool, pub reflexive: bool,
    pub own_open: Set<Name>,
    pub params: usize, pub indices: usize, pub all: Vec<Name>, pub ctors: Vec<Name>,
    pub proj: Option<ProjFn>,
    pub range: Option<(u32, u32)>,
    pub reach: Vec<bool>,
    pub red: Red, pub instance: bool, pub class: bool, pub matcher: bool, pub aux_rec: bool, pub no_confusion: bool,
    pub sealed: Vec<bool>,
    pub shut_rec: Option<Name>,
    pub structural: Option<u32>, pub wf: bool,
    pub twin: Map<Name, (Name, Name)>,
    pub twinned: Map<Name, Name>,
    pub unfolded: Vec<(Name, Raw)>,
    pub vias: Set<Name>,
    pub views: Map<Name, Name>,
    r
    Rec(Rec),
    split(s[i]).0 == CONST && { let k = split(s[i]).1; decl(k).class || marked(decl(k)) && class_alias(k) }
    static UNUSED: std::sync::LazyLock<Set<Name>> = std::sync::LazyLock::new(|| include_str!("../base/UNUSED.txt").lines().filter_map(find).collect());
    Thm(Raw), Opaque(Raw), Def(Raw, Hint),
    while i < s.len() { let (tag, a) = split(s[i]); if tag == CONST { r.push(a) } i += width(tag, a) }
    while matches!(split(s[i]).0, LAM | PI) { i = s[i][1] as usize }
    while split(s[i]).0 == APP { i = split(s[i]).1 as usize }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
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
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[derive(Clone, Copy, PartialEq, Eq, Debug, Hash)]
#[derive(Default)]
#[derive(Default)]
#[inline] fn split(c: Cell) -> (u32, u32) { (c[0] >> 28, c[0] & 0xfff_ffff) }
#[inline] fn width(tag: u32, a: u32) -> usize {
#[inline] pub fn alias(c: Name) -> bool { env().aliases.get(c as usize).copied().unwrap_or(false) }
#[inline] pub fn sealed(c: Name) -> bool { env().sealed.get(c as usize).copied().unwrap_or(false) && !crate::base::all(c).iter().any(|r| r.part == "main" && r.open == "abbrev" && !env().heads.contains(&c)) }
// and the names start. A Raw is the first cell of a term's own segment: (root, number of cells), then its nodes and levels, each after
// Copyright 2026 Anthropic PBC
// its parts, which it names by their cell in the segment. A node's first word has its tag in the top four bits.
// Parts follow Lean, Mathlib or other projects, whose authors NOTICE.md names.
// SPDX-License-Identifier: Apache-2.0
// The dump (../translate/lean/dump.c) is cells of two u32. The header has four u64: a magic number and the cells where the declarations, their order
//! Lean's declarations, as the dump has them. Immutable and shared by all threads.
/// A projection function of a structure.
/// A term of the dump. Cx::import makes it a term of a thread.
/// An interned name. Names compare by number.
/// Another name of a theorem, for dot notation or deprecated: in the library a use of it is a use of that theorem.
/// c x₁ … xₙ = r, where one argument may be a constructor at variables; the variables are bound in the order in which they stand.
/// It abbreviates a class, perhaps behind arrows.
/// It stands in a module for tactics or programs, or is deprecated and unused (base/UNUSED.txt): the library has it only where something names it.
/// Lean or a deriving handler made it for programs, printing or tactics: the library has it only where something names it.
/// Lean's reducibility attribute.
/// New casts (0), types (1), values (2) and new open definitions (3), with a table of names.
/// Projection functions that are definitions like any other.
/// Shut like HEADS, but a definition that Lean marks reducible reads their fields directly (Cx::read_direct).
/// Shut whatever Lean's marks say.
/// The one instance that gets a twin, in a client: for proofs by decide over all of its elements.
/// Where data that holds types stays open by need: modules, then names.
const APP: u32 = 0; const VAR: u32 = 1; const CONST: u32 = 2; const SORT: u32 = 3; const LAM: u32 = 4; const PI: u32 = 5; const LET: u32 = 6;
const FIELDS: &str = "Norm.norm NNNorm.nnnorm ENorm.enorm Dist.dist NNDist.nndist EDist.edist Inner.inner";
const HEADS: &str = "Membership.mem LE.le LT.lt Dvd.dvd HasSubset.Subset HasSSubset.SSubset DFunLike.coe SetLike.coe HasQuotient.Quotient Quiver.Hom CategoryTheory.CategoryStruct.comp CategoryTheory.CategoryStruct.id";
const LIMAX: u32 = 13; const LPARAM: u32 = 14; const LIST: u32 = 15;
const LOOSE: &str = "Mathlib.CategoryTheory Mathlib.AlgebraicGeometry Mathlib.Algebra.Category Mathlib.Algebra.Homology Mathlib.Topology.Sheaves Mathlib.Topology.Category Mathlib.Geometry.RingedSpace Mathlib.RepresentationTheory Mathlib.AlgebraicTopology Mathlib.Condensed Mathlib.Combinatorics.Quiver Mathlib.Order.Category Mathlib.RingTheory.Extension Mathlib.Algebra.Module.Presentation Mathlib.Tactic Init.Grind Init.Omega Init.Data.Int.Linear Init.Data.Nat.Linear Init.Data.Nat.Internal Init.Data.RArray Lean Std";
const LOOSE_NAMES: &str = "Algebra.Extension Algebra.Generators Algebra.Presentation Algebra.PreSubmersive Algebra.Submersive ProfiniteGrp finGaloisGroup FiniteGaloisIntermediateField exteriorPower.presentation AbstractCompletion RelSeries OrderedFinpartition Composition Nat.beq Nat.ble Nat.mod TrBase. TrOv. _private.";
const PROJ: u32 = 7; const NAT: u32 = 8; const STR: u32 = 9; const LZERO: u32 = 10; const LSUCC: u32 = 11; const LMAX: u32 = 12;
extern "C" { fn mmap(addr: *mut u8, len: usize, prot: i32, flags: i32, fd: i32, off: i64) -> *mut u8; }
fn bi(k: u32) -> Bi { [Bi::Explicit, Bi::Implicit, Bi::Strict, Bi::Inst][k as usize] }
fn bytes(words: &[u32]) -> &[u8] { unsafe { std::slice::from_raw_parts(words.as_ptr() as *const u8, words.len() * 4) } }
fn flat(cells: &[Cell]) -> &[u32] { unsafe { std::slice::from_raw_parts(cells.as_ptr() as *const u32, cells.len() * 2) } }
impl Cx {
impl Env {
impl Env {
impl Ind {
impl Rec { pub fn major(&self) -> usize { self.params + self.motives + self.minors + self.indices } }
impl SealFile {
impl Words {
pub const LIBRARIES: &str = "Mathlib Init Std Lean Batteries Aesop Qq Plausible ProofWidgets ImportGraph LeanSearchClient";
pub const TWINNED_INSTANCE: &str = "ZMod.commRing";
pub enum Bi { Explicit, Implicit, Strict, Inst }
pub enum Hint { Opaque, Abbrev, Regular(u32) }
pub enum Kind {
pub enum Red { Reducible, InstanceReducible, ImplicitReducible, Semireducible, Irreducible }
pub fn class_alias(c: Name) -> bool {
pub fn decl(c: Name) -> &'static Decl { env().decls[c as usize].as_ref().unwrap_or_else(|| crate::fail!("missing", "{}", show(c))) }
pub fn env() -> &'static Env { ENV.get().unwrap() }
pub fn find(s: &str) -> Option<Name> { env().ids.get(s).copied().filter(|&c| env().decls[c as usize].is_some()) }
pub fn incidental(c: Name) -> bool {
pub fn marked(d: &Decl) -> bool {
pub fn named(s: &str) -> Name { find(s).unwrap_or_else(|| crate::fail!("missing", "{s}")) }
pub fn named_in(s: &[Cell]) -> Vec<Name> {
pub fn show(c: Name) -> &'static str { &env().names[c as usize] }
pub fn shut(c: Name) -> bool { SHUT.get().is_some_and(|s| s.contains(&c)) }
pub fn support(c: Name) -> bool {
pub static ENV: OnceLock<Env> = OnceLock::new();
pub struct Decl {
pub struct Env {
pub struct Ind {
pub struct Law { pub thm: Name, pub args: usize, pub major: Option<(usize, Name)> }
pub struct Module { pub name: String, pub imports: Vec<u32>, /// each after those that it uses; an inductive block together: types, constructors, recursors
pub struct ProjFn { pub ctor: Name, pub params: usize, pub index: usize, pub class: bool }
pub struct Rec {
pub struct Rule { pub ctor: Name, pub fields: usize, pub rhs: Raw }
pub struct SealFile { names: Vec<String>, ids: Map<String, u32>, words: Vec<u32> }
pub type Cell = [u32; 2];
pub type Name = u32;
pub type Raw = u32;
static SHUT: OnceLock<Set<Name>> = OnceLock::new();
struct Words(&'static [u32]);
use crate::term::*;
use crate::util::*;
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
}
}
}
}
}
}
