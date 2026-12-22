







                        all: all(&r.all), ind: at(r.ind),
                        rules: r.rules.iter().map(|u| Rule { ctor: at(u.ctor), fields: u.fields, rhs: cp(u.rhs) }).collect(), ..*r
                    (self.cells.len() + self.more.len() - f as usize - 1) as Raw
                    all: r.list(), params: r.n(), indices: r.n(), motives: r.n(), minors: r.n(), k: r.w() == 1, ind: r.w(),
                    assert!(!ops.contains(&c), "the dump declares a name that the base has for the twin of {}", self.names[c as usize]);
                    continue;
                    for &a in args { let a = push([CONST << 28 | a, no_levels]); f = push([APP << 28 | f, a]) }
                    i = s[i][1] as usize
                    Kind::Axiom => Kind::Axiom,
                    Kind::Ctor { ind, params, fields } => Kind::Ctor { ind: at(*ind), params: *params, fields: *fields },
                    Kind::Def(v, h) => Kind::Def(cp(*v), *h),
                    Kind::Ind(i) => Kind::Ind(Ind { all: all(&i.all), ctors: all(&i.ctors), fields: i.fields.as_ref().map(|x| all(x)), ..*i }),
                    Kind::Ind(Ind { params, indices, all, ctors, nested, recursive: g & 1 != 0, reflexive: g & 2 != 0, fields: (g & 4 != 0).then(|| r.list()) })
                    Kind::Opaque(v) => Kind::Opaque(cp(*v)),
                    Kind::Quot => Kind::Quot,
                    Kind::Rec(r) => Kind::Rec(Rec {
                    Kind::Thm(v) => Kind::Thm(cp(*v)),
                    let (mut s, root) = (s.clone(), s[0][0]);
                    let (params, indices, all, ctors, nested, g) = (r.n(), r.n(), r.list(), r.list(), r.n(), r.w());
                    let f = push([CONST << 28 | head, one]);
                    let mut a = split(s[i]).1 as usize;
                    let mut f = push([APP << 28 | f, root]);
                    let mut push = |cell: Cell| { s.push(cell); s.len() as u32 - 1 };
                    let no_levels = push([LIST << 28, 0]);
                    let one = push([LIST << 28 | 1, one]);
                    let one = push([LSUCC << 28 | zero, 0]);
                    let r = self.mk(if tag == LAM { N::Lam(m(a), m(b)) } else { N::Pi(m(a), m(b)) });
                    let r = self.mk(N::Let(m(a), m(b), m(s[i + 1][0])));
                    let zero = push([LZERO << 28, 0]);
                    matcher: false, aux_rec: false, no_confusion: false, proj: None, range: None };
                    name: at(d.name), module: mods[d.module as usize], levels: all(&d.levels), ty, kind,
                    poly |= split(s[a]).0 == SORT && split(s[split(s[a]).1 as usize]).0 != LZERO;
                    proj: d.proj.map(|p| ProjFn { ctor: at(p.ctor), ..p }), ..*d
                    r
                    r
                    rules: (0..r.n()).map(|_| Rule { ctor: r.w(), fields: r.n(), rhs: r.w() }).collect(),
                    s[0] = [f, s.len() as u32];
                    self.binder.entry(r).or_insert((s[i + 1][0], bi(s[i + 1][1])));
                    self.binder.entry(r).or_insert((s[i + 1][1] & 0x7fff_ffff, bi(s[i + 1][1] >> 31)));
                    self.more.extend(s);
                    while split(s[a]).0 == PI { a = s[a][1] as usize }
                    }),
                // A definition over types or levels gets no twin. It is unfolded in place if it is open, and else left as it is.
                // These are unfolded in place too, but a decision procedure gets a twin.
                0 => Kind::Axiom,
                1 => Kind::Quot,
                2 => Kind::Thm(r.w()),
                3 => Kind::Opaque(r.w()),
                4 => Kind::Def(r.w(), match r.w() { 0 => Hint::Opaque, 1 => Hint::Abbrev, h => Hint::Regular(h - 2) }),
                5 => {
                6 => { let (ind, _index) = (r.w(), r.w()); Kind::Ctor { ind, params: r.n(), fields: r.n() } }
                _ => Kind::Rec(Rec {
                _ => None,
                _ => { let ls: Vec<L> = flat(&s[i..])[1..=a as usize].iter().map(|&k| m(k)).collect(); self.levels(&ls) }
                _ => {}
                APP => self.mk(N::App(m(a), m(b))),
                CONST => self.mk(N::Const(a, m(b))),
                CONST => t[i][0] = tag << 28 | map[a as usize],
                CONST => { cs.push((a, m(b))); None }
                else if state[c as usize] == 0 { state[c as usize] = 2; out.push(c) }
                for c in public.into_iter().chain(private.get(&*x).into_iter().flatten().copied()) { if !over.iter().any(|o: &(usize, Name, Name)| o.2 == c) { over.push((k, d.name, c)) } }
                if !ops.contains(&c) && !self.names_any(v, |k| reach.get(k as usize) == Some(&true)) { continue }
                if (d.instance || hint == Hint::Abbrev || d.proj.is_some()) && !decides && self.names[c as usize] != TWINNED_INSTANCE { continue }
                if [".nat", ".nat_eq"].iter().any(|s| self.ids.get(&format!("{}{s}", self.names[c as usize])).is_some_and(|&n| self.decls[n as usize].is_some())) {
                if changed.contains(&c) { self.place(c, m as u32, m as u32, &mut state, &mut out) }
                if d.matcher || d.aux_rec || d.no_confusion || replaced.contains(&c) || self.ends_in_sort(d.ty) { continue }
                if i == n { self.modules.push(Module { name: m.name.clone(), decls: vec![] }) }
                if poly { reach[c as usize] = d.open_by_mark(); continue }
                if self.decls[at(d.name) as usize].is_some() || self.names[at(d.name) as usize] != f.names[d.name as usize] && !renamed.contains(&at(d.name)) { continue }
                LAM | PI => t[i + 1][0] = map[s[i + 1][0] as usize],
                LAM | PI => {
                let (ety, ev) = (raw(eq, &[c, t]), raw(refl, &[c]));
                let (module, ty, red) = (d.module, d.ty, d.red);
                let (mut i, mut poly) = (s[0][0] as usize, !d.levels.is_empty());
                let (Some(x), None) = (f.names[d.name as usize].strip_prefix("TrOv."), d.range) else { continue };
                let (Some(x), Some(_)) = (f.names[d.name as usize].strip_prefix("TrOv."), d.range) else { continue };
                let (t, e) = (self.intern(&format!("{}.nat", self.names[c as usize])), self.intern(&format!("{}.nat_eq", self.names[c as usize])));
                LET => t[i + 1][1] = map[(s[i + 1][1] & 0x7fff_ffff) as usize] | s[i + 1][1] & 1 << 31,
                LET => {
                let blank = |name, ty, kind, red| Decl { name, module, levels: vec![], ty, kind, red, instance: false, class: false,
                let d = self.decls[c as usize].as_ref().unwrap();
                let decides = split(s[i]).0 == CONST && self.names[split(s[i]).1 as usize].starts_with("Decidable");
                let i = *index.entry(m.name.clone()).or_insert(n);
                let kind = match &d.kind {
                let Kind::Def(v, hint) = d.kind else { continue };
                let mut cp = |e: Raw| self.copy(f, e, map, &[]);
                let mut raw = |head: Name, args: &[Name]| {
                let mut x = x.replace(['«', '»'], "");
                let n = self.modules.len() as u32;
                let public = self.ids.get(&x).copied().filter(|&c| known[c as usize]);
                let s = self.segment(d.ty).to_vec();
                let ty = cp(d.ty);
                let x = x.replace(['«', '»'], "");
                LIMAX => self.ijoin(m(a), m(b)),
                LIMAX => Some(self.ijoin(m(a), m(b))),
                LIST => { let ls: Vec<L> = flat(&s[i..])[1..=a as usize].iter().map(|&k| m(k)).collect(); Some(self.levels(&ls)) }
                LMAX => self.join(m(a), m(b)),
                LMAX => Some(self.join(m(a), m(b))),
                LPARAM => match params.iter().position(|&p| p == a) { Some(k) => levels[k], None => self.lmk(LN::Param(a)) },
                LPARAM => Some(match params.iter().position(|&p| p == a) { Some(k) => levels[k], None => self.lmk(LN::Param(a)) }),
                LPARAM => t[i][0] = tag << 28 | levels.iter().find(|p| p.0 == a).map_or(map[a as usize], |p| p.1),
                LSUCC => self.lsucc(m(a)),
                LSUCC => Some(self.lsucc(m(a))),
                LZERO => self.lzero(),
                LZERO => Some(self.lzero()),
                map[d.name as usize] = self.intern(&x);
                mods.push(i);
                name, module, levels, ty, kind, red, instance: on(4), class: on(5), matcher: on(6), aux_rec: on(7), no_confusion: on(8),
                NAT => self.nat(crate::big::Big::of_words(&flat(&s[i..])[1..=a as usize])),
                out.extend([t, e]);
                out.push(c);
                PROJ => self.mk(N::Proj(b, s[i + 1][0], m(a))),
                PROJ => t[i][1] = map[s[i][1] as usize],
                proj, range,
                reach[c as usize] = true;
                renamed.insert(map[d.name as usize]);
                self.decls[at(d.name) as usize] = Some(Decl {
                self.decls[e as usize] = Some(blank(e, ety, Kind::Thm(ev), Red::Semireducible));
                self.decls[t as usize] = Some(blank(t, ty, Kind::Def(v, if hint == Hint::Abbrev { Hint::Regular(1) } else { hint }), red));
                self.twin.insert(c, (t, e)); self.twinned.insert(t, c); self.twinned.insert(e, c);
                SORT => self.mk(N::Sort(m(a))),
                SORT => { sorts.push(m(a)); None }
                STR => self.string(std::str::from_utf8(&bytes(&flat(&s[i..])[1..])[..a as usize]).unwrap()),
                VAR => self.mk(N::Var(a)),
                while self.ids.contains_key(&x) { x += "_1" }
                while split(s[i]).0 == APP { i = split(s[i]).1 as usize }
                while split(s[i]).0 == PI {
                }
                }
                }
                }
                }
                }),
                });
                };
                };
            .chain((1..=ind(all[0]).nested).map(|k| format!("{}.rec_{k}", self.names[all[0] as usize])));
            _ => return vec![c],
            assert!(d.levels.len() == x.levels.len(), "the override {} has another number of universe levels than its target", files[k].names[o as usize]);
            assert!(p as isize != -1, "{path}: can't map the file into memory");
            env.decls[name as usize] = Some(Decl {
            env.ids.insert(s.clone(), i as Name);
            env.modules.push(Module { name, decls: vec![] });
            env.modules[m as usize].decls.push(c);
            env.names.push(s);
            for c in std::mem::take(&mut self.modules[m].decls) {
            for c in std::mem::take(&mut self.modules[m].decls) {
            for d in f.decls.iter().flatten() {
            for d in f.decls.iter().flatten() {
            for d in f.decls.iter().flatten() {
            for m in &f.modules {
            from = to as usize;
            i += width(tag, a);
            i += width(tag, a);
            i += width(tag, a);
            i += width(tag, a);
            i += width(tag, a);
            i = s[i][1] as usize;
            if let (true, true, Some(k)) = (known[c], s.starts_with("_private."), s.find(".0.")) { private.entry(&s[k + 3..]).or_default().push(c as Name) }
            if let Kind::Thm(v) | Kind::Def(v, _) | Kind::Opaque(v) = d.kind { uses.extend(self.constants(v)) }
            if let Some(r) = r { memo.insert(i as u32, r); }
            if module < current { self.modules[module as usize].decls.push(x) } else { out.push(x) }
            if name == 0 { break }
            if on(12) { r.w(); } // the argument of a structural recursion, not used
            if tag == APP { i += 1; continue }
            if tag == CONST && test(a) { return true }
            if tag == CONST { r.push(a) } else if tag == PROJ { r.push(s[i][1]) }
            Kind::Ctor { ind: i, .. } => &ind(*i).all,
            Kind::Ind(i) => &i.all,
            Kind::Rec(r) => &r.all,
            let (d, x) = (files[k].decls[o as usize].as_ref().unwrap(), self.decls[c as usize].as_ref().unwrap());
            let (Kind::Thm(v) | Kind::Def(v, _) | Kind::Opaque(v)) = d.kind else { panic!("the override {} doesn't have a value", files[k].names[o as usize]) };
            let (module, levels, ty, f) = (r.w(), r.list(), r.w(), r.w());
            let (tag, a) = split(s[i]);
            let (tag, a) = split(s[i]);
            let (tag, a) = split(s[i]);
            let (tag, a) = split(s[i]);
            let (tag, a) = split(s[i]);
            let all = |ns: &[Name]| ns.iter().map(|&n| at(n)).collect::<Vec<_>>();
            let at = |n: Name| map[n as usize];
            let b = s[i][1];
            let b = s[i][1];
            let d = self.decls[x as usize].as_ref().unwrap();
            let kind = match r.w() {
            let levels: Vec<_> = d.levels.iter().copied().zip(x.levels.iter().copied()).collect();
            let m = env.decls[c as usize].as_ref().unwrap().module;
            let m = |k: u32| memo[&k];
            let m = |k: u32| memo[k as usize];
            let mut mods: Vec<u32> = vec![];
            let mut out = vec![];
            let mut out = vec![];
            let name = env.names[r.n()].clone();
            let name = r.w();
            let on = |k: u32| f >> k & 1 == 1;
            let p = mmap(std::ptr::null_mut(), len, PROT_READ, MAP_SHARED, file.as_raw_fd(), 0);
            let proj = on(10).then(|| ProjFn { ctor: r.w(), params: r.n(), index: r.n(), class: r.w() == 1 });
            let r = match tag {
            let r = match tag {
            let range = on(11).then(|| (r.w(), r.w()));
            let red = [Red::Reducible, Red::InstanceReducible, Red::ImplicitReducible, Red::Semireducible, Red::Irreducible][(f & 15) as usize];
            let s = String::from_utf8_lossy(&text[from..to as usize]).into_owned();
            let v = self.copy(&files[k], v, &maps[k], &levels);
            let x = self.decls[c as usize].as_mut().unwrap();
            match &mut x.kind { Kind::Thm(w) | Kind::Def(w, _) | Kind::Opaque(w) => *w = v, _ => panic!("{} can't be overridden because it doesn't have a value", self.names[c as usize]) }
            match tag {
            memo[i] = r;
            r.list(); // its imports, not used
            r.push((s[i + 1][0], bi(s[i + 1][1])));
            self.decls[x as usize].as_mut().unwrap().module = module;
            self.modules[m].decls = out;
            self.modules[m].decls.extend(out);
            state[x as usize] = 1;
            state[x as usize] = 2;
            std::slice::from_raw_parts(p, len)
            uses.extend(self.constants(d.ty));
            || self.instance || self.matcher || self.aux_rec || self.no_confusion || self.proj.is_some())
            }
            }
            }
            }
            }
            }
            }
            });
            };
            };
            };
        &s[..s[0][1] as usize]
        (cs, sorts)
        (self.cells.len() + at) as Raw
        // (file, override, target). Only a declaration with a range is an override; one without is auxiliary.
        // An auxiliary declaration of TrOv.X takes a free name under X.
        // The base replaces the bodies of these two, so what Lean's bodies use doesn't count.
        all.iter().copied().chain(all.iter().flat_map(|&i| ind(i).ctors.clone())).chain(recs.map(|s| self.ids[&s])).collect()
        assert!(len > 32 && at(0) == MAGIC, "{path} isn't a complete dump");
        assert!(state[c as usize] == 0, "an override makes {} use itself", self.names[c as usize]);
        cs.sort_unstable(); cs.dedup();
        env
        env
        env.declare_twins();
        env.decls.resize_with(count, || None);
        env.ids.reserve(count);
        env.names.reserve(count);
        false
        for &(k, o, c) in &over {
        for &x in &block {
        for (c, s) in self.names.iter().enumerate() {
        for (f, map) in files.iter().zip(&maps) {
        for (f, map) in files.iter().zip(&maps) { for d in f.decls.iter().flatten() { known[map[d.name as usize] as usize] = true } }
        for (f, map) in files.iter().zip(&mut maps) {
        for (i, &to) in ends.iter().enumerate() {
        for (k, f) in files.iter().enumerate() {
        for _ in 0..r.n() {
        for c in Words(flat(&cells[at(2)..at(3)])).list() {
        for m in 0..self.modules.len() {
        for m in 0..self.modules.len() {
        for map in &mut maps { for n in map { if let Some(&c) = gone.get(n) { *n = c } } }
        for u in uses { if block.len() == 1 || !block.contains(&u) { self.place(u, module, current, state, out) } }
        for x in block {
        if !overrides.is_empty() { env.add_overrides(&overrides) }
        if a == b || self.ln(b) == LN::Zero { return a }
        if a == b || self.ln(b) == LN::Zero || self.ln(a) == LN::Zero { return b }
        if let LN::Max(x, y) = self.ln(a) { if x == b || y == b { return a } }
        if let LN::Max(x, y) = self.ln(b) { if x == a || y == a { return b } }
        if let LN::Succ(z) = self.ln(a) { if self.ln(z) == LN::Zero { return b } }
        if let Some(&n) = self.ids.get(s) { return n }
        if self.ln(a) == LN::Zero { return b }
        if self.never_zero(b) { return self.join(a, b) }
        if state[c as usize] == 2 { return }
        if x == y { return if i > j { a } else { b } }
        let ((x, i), (y, j)) = (self.offset(a), self.offset(b));
        let (mut cs, mut sorts, mut i) = (vec![], vec![], 1);
        let (mut r, mut i) = (vec![], 1);
        let (mut r, mut i) = (vec![], s[0][0] as usize);
        let (s, at, mut i) = (from.segment(e), self.more.len(), 1);
        let (s, mut i) = (self.segment(e), 1);
        let (Some(&eq), Some(&refl)) = (self.ids.get("Eq"), self.ids.get("Eq.refl")) else { return };
        let all = match &self.decls[c as usize].as_ref().unwrap().kind {
        let all: &'static [u8] = unsafe {
        let at = |i: usize| cells[i][0] as usize | (cells[i][1] as usize) << 32;
        let block = self.block(c);
        let cells: &'static [Cell] = unsafe { std::slice::from_raw_parts(all.as_ptr() as *const Cell, len / 8) };
        let changed: Set<Name> = over.iter().map(|o| o.2).collect();
        let count = cells[at(3)][0] as usize;
        let ends = &flat(&cells[at(3)..])[1..=count];
        let file = std::fs::File::open(path).unwrap_or_else(|e| panic!("{path}: {e}"));
        let first = split(s[i]).0;
        let gone: Map<Name, Name> = over.iter().rev().map(|&(k, o, c)| (maps[k][o as usize], c)).collect();
        let ind = |n: Name| match &self.decls[n as usize].as_ref().unwrap().kind { Kind::Ind(i) => i, _ => unreachable!() };
        let len = file.metadata().unwrap().len() as usize;
        let module = module.min(self.decls[c as usize].as_ref().unwrap().module);
        let mut env = Env { cells, ..Env::default() };
        let mut env = Env::read(path);
        let mut from = 0;
        let mut i = 1;
        let mut i = s[0][0] as usize;
        let mut index: Map<String, u32> = self.modules.iter().enumerate().map(|(i, m)| (m.name.clone(), i as u32)).collect();
        let mut known: Vec<bool> = self.decls.iter().map(|d| d.is_some()).collect();
        let mut maps: Vec<Vec<Name>> = files.iter().map(|f| f.names.iter().map(|s| self.intern(s)).collect()).collect();
        let mut memo = vec![0u32; s.len()];
        let mut memo: Map<u32, u32> = Map::default();
        let mut over = vec![];
        let mut private: Map<&str, Vec<Name>> = Map::default();
        let mut r = Words(flat(&cells[at(1)..at(2)]));
        let mut reach = vec![false; self.names.len()];
        let mut renamed = Set::default();
        let mut state = vec![0u8; self.names.len()];
        let mut uses = vec![];
        let ops: Set<Name> = crate::twin::OPS.iter().filter_map(|s| self.ids.get(*s).copied()).collect();
        let overrides: Vec<Env> = std::env::var("TR_OV").unwrap_or_default().split(':').filter(|p| !p.is_empty()).map(Env::read).collect();
        let recs = all.iter().map(|&i| format!("{}.rec", self.names[i as usize]))
        let replaced: Set<Name> = ["Nat.div", "Nat.modCore"].iter().filter_map(|s| self.ids.get(*s).copied()).collect();
        let s = env().segment(e);
        let s = env().segment(e);
        let s = if (e as usize) < self.cells.len() { &self.cells[e as usize..] } else { &self.more[e as usize - self.cells.len()..] };
        let s = self.segment(e);
        let s = self.segment(e);
        let s = self.segment(e);
        let t = &mut self.more[at..];
        let text = &all[at(3) * 8 + 4 + 4 * count..];
        loop {
        matches!(self.kind, Kind::Def(..)) && (matches!(self.red, Red::Reducible | Red::InstanceReducible | Red::ImplicitReducible) || matches!(self.kind, Kind::Def(_, Hint::Abbrev))
        memo[s[0][0] as usize]
        r
        r
        r.dedup();
        r.sort_unstable();
        reach.resize(self.names.len(), false);
        self.decls.push(None);
        self.ids.insert(s.into(), self.names.len() as Name - 1);
        self.lmk(LN::IMax(a, b))
        self.lmk(LN::Max(a, b))
        self.more.extend_from_slice(s);
        self.names.len() as Name - 1
        self.names.push(s.into());
        self.reach = reach;
        sorts.sort_unstable(); sorts.dedup();
        split(s[i]).0 == SORT
        use std::os::fd::AsRawFd;
        while i < s.len() {
        while i < s.len() {
        while i < s.len() {
        while i < s.len() {
        while i < s.len() {
        while matches!(first, LAM | PI) && split(s[i]).0 == first {
        while split(s[i]).0 == PI { i = s[i][1] as usize }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        };
        };
    #[inline] fn segment(&self, e: Raw) -> &[Cell] {
    /// `optParam a b` and its kin as `a`. A binder's name goes to self.binder unless one is there, and a `have` is a Let of kind Implicit.
    /// A definition that unfolds everywhere because of how Lean marks it.
    /// A raw term as a term of this arena, with levels for params; a parameter that params lacks stays. The dump has no mdata, and gives
    /// About the number of nodes of a raw term.
    /// By name: the definition leads to twin::OPS, through definitions that get twins or are unfolded in place.
    /// By name; None for a name that is no constant of the dump.
    /// Copies a term of another dump. map gives this dump's number for each name of the other, and levels renames level parameters.
    /// Declared by 'structure' or 'class': the fields' names, in the constructor's order.
    /// Each comes after those that it uses. An inductive block stands together: types, constructors, recursors.
    /// First and last line of the command, if Lean records one.
    /// From a definition to its twin and the theorem that the two are equal.
    /// From a twin or its theorem back to the definition.
    /// imax, simplified as by mk_imax in Lean's kernel.
    /// In import order.
    /// max, simplified as by mk_max in Lean's kernel.
    /// One constructor, no index, not recursive: Lean has η for it.
    /// Puts c's block after what it uses, in module or an earlier one. out collects the constants of the module current.
    /// Sets reach, and declares the twin c.nat and c.nat_eq : c = c.nat for the definitions c that have it and aren't unfolded in place.
    /// state is 1 for a constant whose uses are being placed, and 2 for one that is placed.
    /// The constants at their levels, and the levels of Sorts, in a raw term, each once. This is cheaper than to import the term.
    /// The constants that a raw term names, each once, with the structures of its projections.
    /// The dump, with the overrides of the dumps that TR_OV lists (paths, with : between).
    /// The names and kinds of the written Π (or λ) prefix of a raw term.
    /// The position of the major premise.
    /// The terms of overrides and twins, numbered after cells.
    /// The terms stored here only tell which constants these use. Cx::const_type and Cx::value make the real ones.
    /// The type of the major premise.
    /// The types, constructors and recursors that are declared with c; c alone if it is none of these.
    /// What an override uses comes before X, so a constant of a later module moves to X's module.
    /// Whether a raw term names a constant that passes the test.
    /// Whether the type, as written, ends in a Sort.
    /// X, and each private X, gets the value of TrOv.X (with « » dropped), and a use of TrOv.X becomes a use of X.
    Axiom, Quot,
    cells: &'static [Cell],
    Ctor { ind: Name, params: usize, fields: usize },
    fn add_overrides(&mut self, files: &[Env]) {
    fn block(&self, c: Name) -> Vec<Name> {
    fn constants(&self, e: Raw) -> Vec<Name> {
    fn copy(&mut self, from: &Env, e: Raw, map: &[Name], levels: &[(Name, Name)]) -> Raw {
    fn declare_twins(&mut self) {
    fn ends_in_sort(&self, e: Raw) -> bool {
    fn intern(&mut self, s: &str) -> Name {
    fn join(&mut self, a: L, b: L) -> L {
    fn list(&mut self) -> Vec<u32> { let n = self.n(); let (a, b) = self.0.split_at(n); self.0 = b; a.to_vec() }
    fn n(&mut self) -> usize { self.w() as usize }
    fn offset(&self, mut l: L) -> (L, u32) { let mut k = 0; while let LN::Succ(a) = self.ln(l) { l = a; k += 1 } (l, k) }
    fn place(&mut self, c: Name, module: u32, current: u32, state: &mut [u8], out: &mut Vec<Name>) {
    fn read(path: &str) -> Env {
    fn w(&mut self) -> u32 { let x = self.0[0]; self.0 = &self.0[1..]; x }
    ids: Map<String, Name>,
    Ind(Ind),
    match tag { LAM | PI | LET | PROJ => 2, NAT | LIST => a as usize / 2 + 1, STR => (a as usize + 3) / 4 / 2 + 1, _ => 1 }
    more: Vec<Cell>,
    nested: usize, recursive: bool, pub reflexive: bool,
    pub all: Vec<Name>, pub params: usize, pub indices: usize, pub motives: usize, pub minors: usize,
    pub decls: Vec<Name>,
    pub decls: Vec<Option<Decl>>,
    pub fields: Option<Vec<Name>>,
    pub fn binders(&self, e: Raw) -> Vec<(Name, Bi)> {
    pub fn ijoin(&mut self, a: L, b: L) -> L {
    pub fn import(&mut self, e: Raw, params: &[Name], levels: &[L]) -> E {
    pub fn load(path: &str) -> Env {
    pub fn major(&self) -> usize { self.params + self.motives + self.minors + self.indices }
    pub fn names_any(&self, e: Raw, test: impl Fn(Name) -> bool) -> bool {
    pub fn open_by_mark(&self) -> bool {
    pub fn size(&self, e: Raw) -> usize { self.segment(e).len() }
    pub fn structure_like(&self) -> bool { self.ctors.len() == 1 && self.indices == 0 && !self.recursive }
    pub fn uses(&mut self, e: Raw, params: &[Name], levels: &[L]) -> (Vec<(Name, Ls)>, Vec<L>) {
    pub ind: Name,
    pub k: bool, pub rules: Vec<Rule>,
    pub modules: Vec<Module>,
    pub name: Name, pub module: u32, pub levels: Vec<Name>, pub ty: Raw, pub kind: Kind,
    pub name: String,
    pub names: Vec<String>,
    pub params: usize, pub indices: usize, pub all: Vec<Name>, pub ctors: Vec<Name>,
    pub proj: Option<ProjFn>,
    pub range: Option<(u32, u32)>,
    pub reach: Vec<bool>,
    pub red: Red, pub instance: bool, pub class: bool, pub matcher: bool, pub aux_rec: bool, pub no_confusion: bool,
    pub twin: Map<Name, (Name, Name)>,
    pub twinned: Map<Name, Name>,
    Rec(Rec),
    Thm(Raw), Opaque(Raw), Def(Raw, Hint),
    }
    }
    }
    }
    }
    }
    }
    }
    }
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
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[derive(Clone, Copy, PartialEq, Eq, Debug, Hash)]
#[derive(Default)]
#[inline] fn split(c: Cell) -> (u32, u32) { (c[0] >> 28, c[0] & 0xfff_ffff) }
#[inline] fn width(tag: u32, a: u32) -> usize {
// A node's first word has its tag in the top four bits.
// Copyright 2026 Anthropic PBC
// declarations, their order and the names start. Each term has a segment of its own, and a Raw is the segment's first cell, which has
// Parts follow Lean, Mathlib or other projects, whose authors NOTICE.md names.
// SPDX-License-Identifier: Apache-2.0
// The dump (lean/dump.c) is a list of cells, each of two u32 words. The header has four u64: a magic number, and the cells where the
// the root and the number of cells. The nodes and levels follow, each after its parts, which it refers to by their cell in the segment.
//! base/TrOv.lean and declares the twins (twin.rs). After that the declarations don't change, and all threads share them.
//! Lean's declarations, read from the dump that lean/Dump.lean writes. This is the first step: it also puts in the overrides of
//! Terms stay in the dump's format until a thread imports one into its own arena (term.rs).
/// A projection function of a structure.
/// A term of the dump. Cx::import makes it a term of a thread.
/// An interned name. Names compare by number.
/// Lean's reducibility attribute.
/// Most fields of Ind, Rule and Rec are those of Lean's InductiveVal, RecursorRule and RecursorVal.
/// The hint that tells Lean's kernel which side of a comparison to unfold first. Regular has the definition's height.
/// The kind of a binder: (x), {x}, ⦃x⦄ or [x].
/// The number of cells of a node.
/// The one instance that gets a twin, for proofs by decide over all its elements.
const APP: u32 = 0; const VAR: u32 = 1; const CONST: u32 = 2; const SORT: u32 = 3; const LAM: u32 = 4; const PI: u32 = 5; const LET: u32 = 6;
const LIMAX: u32 = 13; const LPARAM: u32 = 14; const LIST: u32 = 15;
const MAGIC: usize = 0x31504d55444e4c;
const PROJ: u32 = 7; const NAT: u32 = 8; const STR: u32 = 9; const LZERO: u32 = 10; const LSUCC: u32 = 11; const LMAX: u32 = 12;
const PROT_READ: i32 = 1; const MAP_SHARED: i32 = 1;
extern "C" { fn mmap(addr: *mut u8, len: usize, prot: i32, flags: i32, fd: i32, off: i64) -> *mut u8; }
fn bi(k: u32) -> Bi { [Bi::Explicit, Bi::Implicit, Bi::Strict, Bi::Inst][k as usize] }
fn bytes(words: &[u32]) -> &[u8] { unsafe { std::slice::from_raw_parts(words.as_ptr() as *const u8, words.len() * 4) } }
fn flat(cells: &[Cell]) -> &[u32] { unsafe { std::slice::from_raw_parts(cells.as_ptr() as *const u32, cells.len() * 2) } }
impl Cx {
impl Decl {
impl Env {
impl Ind {
impl Rec {
impl Words {
pub const TWINNED_INSTANCE: &str = "ZMod.commRing";
pub enum Bi { Explicit, Implicit, Strict, Inst }
pub enum Hint { Opaque, Abbrev, Regular(u32) }
pub enum Kind {
pub enum Red { Reducible, InstanceReducible, ImplicitReducible, Semireducible, Irreducible }
pub fn decl(c: Name) -> &'static Decl { env().decls[c as usize].as_ref().unwrap_or_else(|| crate::fail!("missing", "{} isn't in the dump", show(c))) }
pub fn env() -> &'static Env { ENV.get().unwrap() }
pub fn find(s: &str) -> Option<Name> { env().ids.get(s).copied().filter(|&c| env().decls[c as usize].is_some()) }
pub fn ind(c: Name) -> &'static Ind { if let Kind::Ind(i) = &decl(c).kind { i } else { crate::fail!("ind", "{} isn't an inductive type", show(c)) } }
pub fn named(s: &str) -> Name { find(s).unwrap_or_else(|| crate::fail!("missing", "{s} isn't in the dump")) }
pub fn show(c: Name) -> &'static str { &env().names[c as usize] }
pub static ENV: OnceLock<Env> = OnceLock::new();
pub struct Decl {
pub struct Env {
pub struct Ind {
pub struct Module {
pub struct ProjFn { pub ctor: Name, pub params: usize, pub index: usize, pub class: bool }
pub struct Rec {
pub struct Rule { pub ctor: Name, pub fields: usize, pub rhs: Raw }
pub type Name = u32;
pub type Raw = u32;
struct Words(&'static [u32]);
type Cell = [u32; 2];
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
