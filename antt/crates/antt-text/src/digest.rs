






































































                        h.u32(0);
                        h.u32(1);
                        h.u32(dim);
                        h.u32(hi);
                        h.u32(lo);
                        h.u32(u32::from(end));
                    10
                    13
                    14
                    9
                    Face::Diag { lo, hi } => {
                    Face::End { dim, end } => {
                    kept.records.at(r.0, || record_hash(terms, names, decl)),
                    let (f, a) = ts.field(fs, k);
                    let s = self.ts.name_str(f);
                    None => todo.push(c),
                    None,
                    self.h.bytes(&lit.bytes);
                    self.h.str(&s);
                    self.h.str(self.names.ext_name(lit.ext));
                    Some(tree) => h.u32(*tree),
                    Tm::Bind(..) => 31,
                    Tm::Box(_) => 47,
                    Tm::Cap(_) => 48,
                    Tm::CLam(..) => 33,
                    Tm::Coe(..) => 42,
                    Tm::CofAnd(..) => 25,
                    Tm::CofBot => 28,
                    Tm::CofEq(..) => 24,
                    Tm::CofOr(..) => 26,
                    Tm::CofTop => 27,
                    Tm::CofType => 23,
                    Tm::Ext(..) => 35,
                    Tm::ExtApp(..) => 37,
                    Tm::ExtBody(..) => 51,
                    Tm::ExtLam(..) => 36,
                    Tm::FCoe(..) => 49,
                    Tm::HCom(_) => 43,
                    Tm::I0 => 21,
                    Tm::I1 => 22,
                    Tm::ILam(..) => 32,
                    Tm::InS(_) => 39,
                    Tm::IType => 20,
                    Tm::LamP(..) => 34,
                    Tm::OutS(..) => 40,
                    Tm::Prf => 30,
                    Tm::PrfType(_) => 29,
                    Tm::Spec(_) => 54,
                    Tm::SubTy(..) => 38,
                    Tm::Sys(_) => 41,
                    Tm::TCoe(_) => 50,
                    Tm::V(..) => 44,
                    Tm::Var(_)
                    Tm::VIn(..) => 45,
                    Tm::VProj(..) => 46,
                    work.extend([Work::Node(a), Work::Name(f)]);
                    | Tm::App(..)
                    | Tm::CofSym(_) => unreachable!("handled above"),
                    | Tm::Con(..)
                    | Tm::DataTy(..)
                    | Tm::Def(..)
                    | Tm::Elim(..)
                    | Tm::Lam(..)
                    | Tm::Let(..)
                    | Tm::Lit(_)
                    | Tm::Meta(_)
                    | Tm::PathCon(..)
                    | Tm::Pi(..)
                    | Tm::Proj(..)
                    | Tm::Rec(_)
                    | Tm::RecordTy(..)
                    | Tm::RecTy(_)
                    | Tm::The(..)
                    | Tm::Type(_)
                    }
                    }
                (
                (iface, Some(body))
                (kept.datas.at(x.0, || data_hash(terms, names, decl)), None)
                )
                // each field: its name, then its term — pushed last field first
                // the field name follows the subterm's whole stream
                count += 1;
                e.insert(ordinal);
                for k in (0..fs.len()).rev() {
                h.update(&self.iface_hash(*d).expect(THERE).0);
                hash_levels(ts, ls, self.h);
                hash_levels(ts, ls, self.h);
                hash_levels(ts, ls, self.h);
                hash_levels(ts, ls, self.h);
                hash_term_into(ts, names, t, &mut h);
                let (sort, con) = self.names.con_key(c);
                let (sort, con) = self.names.con_key(c);
                let body = kept.bodies.at(d.0, || body_hash_of(terms, names, def));
                let decl = self.items.data(x)?;
                let decl = self.items.record(r)?;
                let def = self.items.def(d)?;
                let def = Some(def).filter(|def| def.body != DefBody::Withheld)?;
                let iface = kept.ifaces.at(d.0, || iface_hash_of(terms, names, def));
                let kids = ts.children(t);
                let tag: u8 = match other {
                match f {
                parts.extend([a, b]);
                return;
                self.h.str(&con);
                self.h.str(&con);
                self.h.u32(*e.get());
                self.h.u32(args.len() as u32);
                self.h.u32(fs.len() as u32);
                self.h.u32(i.0);
                self.h.u32(kids.len() as u32);
                self.h.u32(m.0);
                self.h.u8(1);
                self.h.u8(11);
                self.h.u8(12);
                self.h.u8(15);
                self.h.u8(16);
                self.h.u8(17);
                self.h.u8(2);
                self.h.u8(3);
                self.h.u8(4);
                self.h.u8(5);
                self.h.u8(52);
                self.h.u8(53);
                self.h.u8(6);
                self.h.u8(7);
                self.h.u8(8);
                self.h.u8(BACKREF);
                self.h.u8(if matches!(ts.get(t), Tm::DataTy(..)) {
                self.h.u8(if matches!(ts.get(t), Tm::RecTy(_)) {
                self.h.u8(tag);
                self.item(ItemRef::Data(c.data), &sort);
                self.item(ItemRef::Data(c.data), &sort);
                self.item(ItemRef::Data(s.data), &self.names.sort_name(s));
                self.item(ItemRef::Def(d), &self.names.def_name(d));
                self.item(ItemRef::Def(d), &self.names.def_name(d));
                self.item(ItemRef::Record(r), &self.names.record_name(r));
                symbols.push(next);
                todo.extend(self.bound(next)?);
                ts.with_level(l, |l| hash_level(l, self.h));
                ts.with_lit(l, |lit| {
                work.extend((0..args.len()).rev().map(|k| Work::Node(ts.arg(args, k))));
                work.extend([Work::Name(f), Work::Node(u)]);
                work.extend([Work::Node(b), Work::Node(a)]);
                work.extend([Work::Node(u), Work::Node(a)]);
                work.extend([Work::Node(u), Work::Node(a)]);
                work.extend([Work::Node(u), Work::Node(d), Work::Node(a)]);
                work.extend(kids.into_iter().rev().map(Work::Node));
                work.push(Work::Node(b));
                Work::Name(f) => h.str(&ts.name_str(f)),
                Work::Name(f) => {
                Work::Node(c) => match trees.get(&c) {
                Work::Node(t) => self.visit(t, &mut work),
                }
                }
                }
                } else {
                } else {
                });
                });
                });
                },
                };
            "a table of hashes was asked about a session other than its own: a bug in antt, please report it"
            && let Tm::Let(x, ..)
            &bound
            &BoundNamesToo(self),
            &BoundNamesToo(self),
            &BoundNamesToo(self),
            &self.items
            ..Digests::default()
            .clone()
            .clone()
            .expect("a session begins with the kernel's prelude")
            .expect("hashed literal's extension is enabled")
            .expect("hashed reference exists")
            .filter_map(OnceLock::get)
            .flat_map(|block| block.iter());
            .name
            .name
            .name(x)
            .name;
            // `Terms::children` order (a binder's name is written below, where it counts). No wildcard: a new
            // a native literal: its extension by NAME (the index is this binary's accident), then
            // a symbol: like a reference, by the NAME of its definition
            // form must be given its tag here or this stops compiling.
            // its canonical payload bytes — equal literals, equal digests
            // the cubical fragment: a tag per form (20 + its position below), then its children in
            0
            _ => None,
            Arc::ptr_eq(self.session.get_or_init(|| Arc::clone(first)), first),
            bound_names: false,
            bound_names: true,
            continue;
            datas: g.datas(),
            DefBody::Symbol(bound) => self.terms.symbols_alone(bound),
            defs: g.defs(),
            false => make(&self.items),
            for &(f, t) in &p.boundary {
            for d in &all.symbols {
            h.finish()
            h.str(&ts.name_str(f));
            h.u32(p.boundary.len() as u32);
            h.update(b"antt entailed");
            h: &mut h,
            hash: HashWhenAsked::default(),
            hash_term_into(ts, names, a, &mut h);
            if let Tm::CofAnd(a, b) = self.terms.get(next) {
            if met.insert(next) {
            ItemRef::Data(x) => self.data(x).map(|it| it.home),
            ItemRef::Data(x) => self.data(x).map(|it| it.home),
            ItemRef::Data(x) => {
            ItemRef::Def(d) => self.def(d).map(|it| it.home),
            ItemRef::Def(d) => self.def(d).map(|it| it.home),
            ItemRef::Def(d) => {
            ItemRef::Record(r) => self.record(r).map(|it| it.home),
            ItemRef::Record(r) => self.record(r).map(|it| it.home),
            ItemRef::Record(r) => {
            items,
            items: Installed::of(g),
            kept: self,
            kept: self.of(g).kept,
            let (f, a) = ts.field(run, k);
            let _ = self.0.set(make());
            let mut h = Sha256::new();
            let next = records.len() as u32;
            match w {
            match w {
            names,
            natives: g.native_bindings(),
            other => {
            part = parts.pop();
            records: g.records(),
            return make();
            return None;
            return None;
            return Some(Arc::clone(known));
            seen: HashMap::default(),
            self.0[block].get_or_init(|| (0..first).map(|_| HashWhenAsked::default()).collect());
            self.def(d)?,
            self.def(d)?,
            self.h.str(&ts.name_str(x));
            self.names.home(it)
            self.record(r)?,
            self.terms(),
            self.terms(),
            self.terms(),
            shared: g.terms().shared(),
            std::collections::hash_map::Entry::Occupied(e) => {
            std::collections::hash_map::Entry::Vacant(e) => {
            symbols: symbols.into(),
            terms,
            Tm::App(a, u) => {
            Tm::CofSym(d) => {
            Tm::Con(c, args) => {
            Tm::DataTy(s, ls) | Tm::Elim(s, ls) => {
            Tm::Def(d, ls) => {
            Tm::Lam(_, b) => {
            Tm::Let(_, a, d, u) => {
            Tm::Lit(l) => {
            Tm::Meta(m) => {
            Tm::PathCon(c, ls) => {
            Tm::Pi(_, a, b) => {
            Tm::Proj(u, f) => {
            Tm::RecordTy(r, ls) => {
            Tm::RecTy(fs) | Tm::Rec(fs) => {
            Tm::The(a, u) => {
            Tm::Type(l) => {
            Tm::Var(i) => {
            todo.pop();
            trees.insert(t, *records.entry(h.finish()).or_insert(next));
            trees: None,
            true => make(&BoundNamesToo(&self.items)),
            ts,
            | Tm::Bind(x, _)
            | Tm::CLam(x, _)
            | Tm::Ext(x, _)
            | Tm::ExtLam(x, _) = ts.get(t)
            | Tm::ILam(x, _)
            | Tm::Lam(x, _)
            | Tm::Pi(x, ..)
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
        (d.sorts[con.sort as usize].name.clone(), con.name.clone())
        (data.sorts[con.sort as usize].name.clone(), con.name.clone())
        (id < 1 << 31).then(|| ((id + 1).ilog2() as usize, 1 << (id + 1).ilog2()))
        (self.items.def(d)).is_some_and(|it| matches!(it.body, DefBody::Symbol(_)))
        (self.natives.name(x)).expect("hashed literal's extension is enabled")
        ))
        ))
        ))
        );
        *self.0.get().expect("the cell was set")
        // are the back-reference and the end marker)
        // its record, with a number in the place of each child's stream, once every child has one
        // NAME GOES HERE TOO: nothing stops the build if it does not. A field's name is hashed above in every hash.)
        // one tag byte per form (part of the encoding: never renumber, only append; 0 and 255
        // Where bound names count, the name closes the node's own record: the tag says whether one follows. (A NEW FORM THAT BINDS A
        0
        Ahead {
        all.hash.or_made_by(|| {
        Arc::clone(&data.sorts[s.sort as usize].name)
        Arc::clone(&self.def(d).expect(THERE).name)
        Arc::clone(&self.record(r).expect(THERE).name)
        assert!(
        bound_names: names.bound_names_too(),
        cells.filter(|cell| cell.0.get().is_some()).count()
        cells[(id + 1 - first) as usize].0.get().copied()
        cells[(id + 1 - first) as usize].or_made_by(make)
        DefBody::Assumed => no_body_hash(b"antt def assumed"),
        DefBody::Checked(_) | DefBody::Assumed | DefBody::Withheld => b"antt def iface",
        DefBody::Checked(body) => body_hash(terms, names, body),
        DefBody::Sealed => b"antt sealed iface".as_slice(),
        DefBody::Sealed => no_body_hash(b"antt def sealed"),
        DefBody::Symbol(_) => b"antt symbol iface",
        DefBody::Symbol(_) => no_body_hash(b"antt def symbol"),
        DefBody::Withheld => unreachable!("{:?}: it unwinds", def.body.term()),
        Digests {
        DigestsOf {
        false
        for k in 0..run.len() {
        for w in after.drain(..) {
        g.terms().settle();
        h,
        h.str(&c.name);
        h.str(&s.name);
        h.u32(c.dims);
        h.u32(c.sort);
        h.u32(home);
        h.u32(run.len() as u32);
        h.u32(s.nindices);
        hash_term_into(terms, names, bound, &mut h);
        hash_term_into(ts, names, c.ctor_tm, &mut h);
        hash_term_into(ts, names, c.ctor_ty, &mut h);
        hash_term_into(ts, names, c.iota.lhs, &mut h);
        hash_term_into(ts, names, c.iota.rhs, &mut h);
        hash_term_into(ts, names, s.elim_ty, &mut h);
        hash_term_into(ts, names, s.formation_ty, &mut h);
        home.expect(THERE)
        home.expect(THERE)
        if count < A_LONG_BOUND || Cells::block_of(d.0).is_none() {
        if let Some(known) = kept().get(&d.0) {
        if let Some(p) = &c.path {
        if self.0.get().is_none() {
        if self.bound_names
        if todo.len() == before {
        if trees.contains_key(&t) {
        Installed {
        let (block, first) = Cells::block_of(id)?;
        let (kept, bound) = (self.kept, BoundNamesToo(&self.items));
        let (mut parts, mut count) = (Vec::new(), 1);
        let before = todo.len();
        let blocks = rows.into_iter().flat_map(|row| row.0.iter());
        let cells =
        let cells = blocks
        let cells = self.0[block].get()?;
        let con = &d.cons[c.con as usize];
        let con = &data.cons[c.con as usize];
        let d = self.data(c.data).expect("hashed reference exists");
        let data = self.data(c.data).expect(THERE);
        let data = self.data(s.data).expect(THERE);
        let decl = self.items.data(x)?;
        let decl = self.items.record(r)?;
        let def = self.items.def(d)?;
        let def = self.items.def(d)?;
        let DefBody::Symbol(written) = self.items.def(d)?.body else {
        let first = &first
        let first = items.def(DefId(0));
        let home = if self.bound_names {
        let home = match it {
        let home = match it {
        let kept = || (self.kept.entailed.lock()).unwrap_or_else(PoisonError::into_inner);
        let key = self.trees.as_ref().map(|trees| trees[&t]).ok_or(t);
        let made = Arc::new(Entailed {
        let make = || self.made(|names| body_hash_of(self.terms, names, def));
        let make = || self.made(|names| data_hash(self.terms, names, decl));
        let make = || self.made(|names| iface_hash_of(self.terms, names, def));
        let make = || self.made(|names| record_hash(self.terms, names, decl));
        let mut h = Sha256::new();
        let mut met = HashSet::<_, BuildHasherDefault<FixedHasher>>::default();
        let mut one = TermEncoder {
        let mut part = Some(written);
        let mut symbols = vec![d];
        let mut todo = self.bound(d)?;
        let mut work = vec![Work::Node(root)];
        let names: &dyn RefNames = if kept.bound_names {
        let ordinal = self.seen.len() as u32;
        let rows = [&self.ifaces, &self.bodies, &self.datas, &self.records];
        let Some((block, first)) = Cells::block_of(id) else {
        let ts = self.ts;
        match self.items.def(d)?.body {
        match self.kept.bound_names {
        match self.seen.entry(key) {
        match ts.get(t) {
        names,
        one.record(t, &mut after);
        out(&n.to_le_bytes());
        out(&p.0.to_le_bytes());
        seen: HashMap::default(),
        self.0.con_key(c)
        self.0.def_name(d)
        self.0.ext_name(x)
        self.0.home(it)
        self.0.record_name(r)
        self.0.sort_name(s)
        self.data(s.data).expect("hashed reference exists").sorts[s.sort as usize]
        self.datas.get(x.0 as usize)
        self.def(d).expect("hashed reference exists").name.clone()
        self.defs.get(d.0 as usize)
        self.h.u64(whole.len() as u64 | u64::from(home) << 32);
        self.h.update(whole.as_bytes());
        self.items
        self.items().con_key(c)
        self.items().def_name(d)
        self.items().ext_name(x)
        self.items().home(it)
        self.items().record_name(r)
        self.items().sort_name(s)
        self.items.name_of(item)
        self.natives()
        self.over(ev.terms(), ev.items())
        self.over(g.terms(), g.items())
        self.record(r)
        self.record(t, work);
        self.records.get(r.0 as usize)
        Some(Arc::clone(kept().entry(d.0).or_insert(made)))
        Some(body_hash_of(
        Some(body_hash_of(self.terms(), self, self.def(d)?))
        Some(data_hash(self.terms(), &BoundNamesToo(self), self.data(x)?))
        Some(data_hash(self.terms(), self, self.data(x)?))
        Some(iface_hash_of(
        Some(iface_hash_of(self.terms(), self, self.def(d)?))
        Some(match item {
        Some(record_hash(
        Some(record_hash(self.terms(), self, self.record(r)?))
        Some(self.items.def(d)?.unfold_rank)
        Some(self.kept.bodies.at(d.0, make))
        Some(self.kept.datas.at(x.0, make))
        Some(self.kept.ifaces.at(d.0, make))
        Some(self.kept.records.at(r.0, make))
        Terms::over(self.shared)
        trees: (!names.bound_names_too()).then(|| trees_under(ts, names, t)),
        true
        ts,
        ts.with_level(ts.level_arg_id(ls, k), |l| hash_level(l, h));
        while let Some(next) = part.filter(|_| count < A_LONG_BOUND) {
        while let Some(next) = todo.pop() {
        while let Some(w) = work.pop() {
        {
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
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
        } else {
        })
        })
        });
        };
        };
        };
        };
        };
        };
        };
    (home, level_params): (u32, u32),
    // (what a symbol entails is its interface: whoever assumed it leaned on that)
    // prefix-free even if a form added later were given a record that is not
    // the records are self-delimiting already; the end byte is a guard, so that the stream stays
    ///
    ///
    ///
    /// # Panics
    /// # Panics
    /// # Panics
    /// (`docs/kernel/signatures.md`, "Names").
    /// [`RefNames::bound_names_too`]
    /// `d` with all that it entails, if it is a symbol with a long bound that is no entry of a task's layer.
    /// A constructor's stable name is the pair (its sort's name, its own name): definition, sort
    /// A native extension's stable name (`nat`): a literal hashes by it and its payload bytes,
    /// a symbol's bound. `None`: there is no definition at `d`.
    /// A table for a cache. A kept result holds bound names that came out of the items that it read: in the terms that it
    /// allocation is held here, so no other session's name can have its address.
    /// An arena in which one thread reads the session's terms. What it adds there is dropped with the arena.
    /// An item's name, as [`Sha256::str`] writes it; in a cache's hash with [`RefNames::home`] beside its length.
    /// and record names are unique among all names, a constructor's only within its declaration
    /// As [`Digests::of`].
    /// As [`Digests::of`].
    /// As [`DigestsOf::body_hash`].
    /// As [`DigestsOf::data_hash`].
    /// As [`DigestsOf::iface_hash`].
    /// As [`DigestsOf::record_hash`].
    /// cell: `make` is called every time.
    /// Definition `d`'s rank (`antt_terms::globals::Def::unfold_rank`): no hash, but what a read of
    /// entries of the task's own layer, which are gone when the task ends.
    /// For questions about what `g` has published.
    /// For questions about what the task of `ev` can read: what its session has published, and the
    /// gives the bytes that a check from scratch gives.
    /// How many hashes have been made and kept.
    /// If this table has been asked about another session's items.
    /// is exactly the recursive pre-order encoding's: each node's record is written when it is
    /// never by the extension's index in this binary's registry.
    /// once both make it, and the first to store it is believed. One can wait for the moment in which the other stores.
    /// One hash of the interfaces of those symbols. Each names the symbols of its bound, so two sessions give the same hash for a symbol of one name exactly if
    /// or after them — is pushed in reverse so that it pops in order.
    /// Ordinal of each node already written, in first-visit order: by its number in `trees`, or else by its handle.
    /// popped, and whatever the encoding places after it — its children in order, a name between
    /// Publishes what `g` has closed, so that other threads can read it. Call it outside any call of the kernel's.
    /// stores, and in the words of a note or a goal. So it is held to those names as well, and a run over the cache
    /// term is as deep as the program's nesting (a binder group `(y0 … yN : A)` alone is N nested
    /// The block that has the cell of `id`, and its size.
    /// The hash of data declaration `x`. `None`: there is none at `x`.
    /// The hash of definition `d`'s body, or of its having none. As [`DigestsOf::iface_hash`].
    /// The hash of definition `d`'s interface: its level arity, its type, whether it is sealed or a symbol, and
    /// The hash of record declaration `r`. `None`: there is none at `r`.
    /// The hash, made by `make` if nobody has made it yet. No thread waits while another MAKES a hash: two that ask at
    /// The hashes of `item`: of a definition's interface and body, or a declaration's one. `None`: there is no such item, or its body is withheld and may yet be given.
    /// the kind `antt_terms::trace::ReadKind::Rank` saw.
    /// The name of the session's first definition, from the first question on. A share of the
    /// The name under which a cache keeps a hash of `item`. `None`: there is no such item.
    /// the symbol first, then the others in the order of a walk from bound to bound, each once
    /// The symbols of `d`'s bound, if it is a symbol.
    /// they give each of these names the same interface.
    /// What `make` gives. It is handed the names by which references are hashed, and with them whether this table's hashes cover bound names.
    /// What the cell of `id` holds, or else what `make` gives, which is then kept there. From `2^31` up there is no
    /// What the cell of `id` holds.
    /// Where the name of the item's module ends (`Globals::set_home`). It is hashed where bound names are.
    /// whether its hashes cover the names of bound variables
    /// Whether the names of BOUND variables are hashed too. In a content hash they are not.
    /// which nodes are one tree ([`trees_under`]); `None` in a cache's hash
    /// Write `t`'s record in full, never as a back-reference, and push what follows it onto `work`.
    /// Write `t`: a back-reference, or its record ([`Self::record`]).
    /// Write the stream of the term rooted at `root`. An explicit work stack, not recursion: a
    /// Π from flat source) and this runs with no stack probe in reach (`stack.rs`). The byte stream
    bodies: Cells,
    body: DefBody,
    bound_names: bool,
    bound_names: bool,
    clippy::disallowed_types,
    datas: Cells,
    Digest(read)
    Digest(read)
    enc.h.u8(END);
    enc.run(t);
    encode_level(l, &mut |b| h.update(b));
    entailed: Mutex<HashMap<u32, Arc<Entailed>, BuildHasherDefault<FixedHasher>>>,
    fn block_of(id: u32) -> Option<(usize, u32)> {
    fn body_hash(&self, d: DefId) -> Option<Digest> {
    fn body_hash(&self, d: DefId) -> Option<Digest> {
    fn body_hash(&self, d: DefId) -> Option<Digest>;
    fn body_hash(&self, d: DefId) -> Option<Digest>;
    fn bound_names_too(&self) -> bool {
    fn bound_names_too(&self) -> bool {
    fn con_key(&self, c: antt_terms::syntax::ConRef) -> (Arc<str>, Arc<str>) {
    fn con_key(&self, c: antt_terms::syntax::ConRef) -> (Arc<str>, Arc<str>);
    fn con_key(&self, c: ConRef) -> (Arc<str>, Arc<str>) {
    fn con_key(&self, c: ConRef) -> (Arc<str>, Arc<str>) {
    fn con_key(&self, c: ConRef) -> (Arc<str>, Arc<str>) {
    fn data_hash(&self, x: DataId) -> Option<Digest> {
    fn data_hash(&self, x: DataId) -> Option<Digest> {
    fn data_hash(&self, x: DataId) -> Option<Digest>;
    fn data_hash(&self, x: DataId) -> Option<Digest>;
    fn def_name(&self, d: DefId) -> Arc<str> {
    fn def_name(&self, d: DefId) -> Arc<str> {
    fn def_name(&self, d: DefId) -> Arc<str> {
    fn def_name(&self, d: DefId) -> Arc<str> {
    fn def_name(&self, d: DefId) -> Arc<str>;
    fn ext_name(&self, x: antt_terms::native::ExtIx) -> &'static str {
    fn ext_name(&self, x: antt_terms::native::ExtIx) -> &'static str {
    fn ext_name(&self, x: antt_terms::native::ExtIx) -> &'static str {
    fn ext_name(&self, x: antt_terms::native::ExtIx) -> &'static str {
    fn ext_name(&self, x: antt_terms::native::ExtIx) -> &'static str;
    fn home(&self, _: ItemRef) -> u32 {
    fn home(&self, it: ItemRef) -> u32 {
    fn home(&self, it: ItemRef) -> u32 {
    fn home(&self, it: ItemRef) -> u32 {
    fn home(&self, it: ItemRef) -> u32 {
    fn iface_hash(&self, d: DefId) -> Option<Digest> {
    fn iface_hash(&self, d: DefId) -> Option<Digest> {
    fn iface_hash(&self, d: DefId) -> Option<Digest>;
    fn iface_hash(&self, d: DefId) -> Option<Digest>;
    fn item(&mut self, it: ItemRef, whole: &str) {
    fn made(&self, make: impl FnOnce(&dyn RefNames) -> Digest) -> Digest {
    fn or_made_by(&self, make: impl FnOnce() -> Digest) -> Digest {
    fn over<'a>(&'a self, terms: &'a Terms, items: Items<'a>) -> DigestsOf<'a> {
    fn record(&mut self, t: TmId, work: &mut Vec<Work>) {
    fn record_hash(&self, r: RecordId) -> Option<Digest> {
    fn record_hash(&self, r: RecordId) -> Option<Digest> {
    fn record_hash(&self, r: RecordId) -> Option<Digest>;
    fn record_hash(&self, r: RecordId) -> Option<Digest>;
    fn record_name(&self, r: antt_terms::syntax::RecordId) -> Arc<str>;
    fn record_name(&self, r: RecordId) -> Arc<str> {
    fn record_name(&self, r: RecordId) -> Arc<str> {
    fn record_name(&self, r: RecordId) -> Arc<str> {
    fn record_name(&self, r: RecordId) -> Arc<str> {
    fn run(&mut self, root: TmId) {
    fn sort_name(&self, s: antt_terms::syntax::SortRef) -> Arc<str> {
    fn sort_name(&self, s: antt_terms::syntax::SortRef) -> Arc<str>;
    fn sort_name(&self, s: SortRef) -> Arc<str> {
    fn sort_name(&self, s: SortRef) -> Arc<str> {
    fn sort_name(&self, s: SortRef) -> Arc<str> {
    fn visit(&mut self, t: TmId, work: &mut Vec<Work>) {
    for (p, n) in params {
    for c in &d.cons {
    for k in 0..ls.len() {
    for run in [d.params, d.fields] {
    for s in &d.sorts {
    h.bytes(b"antt data decl");
    h.bytes(b"antt def body");
    h.bytes(b"antt record decl");
    h.bytes(kind);
    h.bytes(match body {
    h.finish()
    h.finish()
    h.finish()
    h.finish()
    h.finish()
    h.finish()
    h.str(&d.name);
    h.u32(d.cons.len() as u32);
    h.u32(d.level_params);
    h.u32(d.level_params);
    h.u32(d.sorts.len() as u32);
    h.u32(level_params);
    h.u32(ls.len() as u32);
    h: &'a mut Sha256,
    hash: HashWhenAsked,
    hash_level(&d.level, &mut h);
    hash_level(&d.level, &mut h);
    hash_term_into(terms, names, body, &mut h);
    hash_term_into(terms, names, ty, &mut h);
    hash_term_into(ts, names, d.formation_ty, &mut h);
    hash_term_into(ts, names, t, &mut h);
    if let DefBody::Symbol(bound) = body {
    if names.bound_names_too() {
    iface_hash(terms, names, (def.home, def.level_params), def.ty, def.body)
    ifaces: Cells,
    items: Installed<'a>,
    items: Items<'a>,
    kept: &'a Digests,
    kept: &'a Digests,
    let (constant, params) = l.summands();
    let (mut todo, mut after) = (vec![root], Vec::new());
    let (mut trees, mut records) = (Table::<TmId>::default(), Table::<Digest>::default());
    let mut enc = TermEncoder {
    let mut h = Sha256::new();
    let mut h = Sha256::new();
    let mut h = Sha256::new();
    let mut h = Sha256::new();
    let mut h = Sha256::new();
    let mut h = Sha256::new();
    let mut read = [0; 32];
    let mut read = [0; 32];
    match def.body {
    Name(antt_terms::syntax::Name),
    names: &'a dyn RefNames,
    names: &dyn RefNames,
    Node(TmId),
    out(&(params.len() as u32).to_le_bytes());
    out(&constant.to_le_bytes());
    own_home(names, d.home, &mut h);
    own_home(names, d.home, &mut h);
    own_home(names, home, &mut h);
    pub fn ahead<'a>(&'a self, g: &'a Globals) -> Ahead<'a> {
    pub fn at(&self, id: u32, make: impl FnOnce() -> Digest) -> Digest {
    pub fn body_hash(&self, d: DefId) -> Option<Digest> {
    pub fn bound(&self, d: DefId) -> Option<Vec<DefId>> {
    pub fn data(&self, x: DataId) -> Option<&'a DataDecl> {
    pub fn data_hash(&self, x: DataId) -> Option<Digest> {
    pub fn def(&self, d: DefId) -> Option<&'a Def> {
    pub fn entailed(&self, d: DefId) -> Option<Arc<Entailed>> {
    pub fn entailed_hash(&self, all: &Entailed) -> Digest {
    pub fn get(&self, id: u32) -> Option<Digest> {
    pub fn iface_hash(&self, d: DefId) -> Option<Digest> {
    pub fn in_task<'a, 'g: 'a>(&'a self, ev: &antt_terms::eval::Ev<'g, '_>) -> DigestsOf<'a> {
    pub fn is_a_symbol(&self, d: DefId) -> bool {
    pub fn items(&self) -> Installed<'a> {
    pub fn name_of(&self, item: ItemRef) -> Option<&'a Arc<str>> {
    pub fn of(&self, terms: &Terms, item: ItemRef) -> Option<(Digest, Option<Digest>)> {
    pub fn of(g: &'a Globals) -> Installed<'a> {
    pub fn of<'a>(&'a self, g: &'a Globals) -> DigestsOf<'a> {
    pub fn rank(&self, d: DefId) -> Option<u128> {
    pub fn record(&self, r: RecordId) -> Option<&'a RecordDecl> {
    pub fn record_hash(&self, r: RecordId) -> Option<Digest> {
    pub fn terms(&self) -> Terms {
    pub fn with_bound_names() -> Digests {
    pub symbols: Box<[DefId]>,
    pub(crate) fn kept(&self) -> usize {
    pub(super) datas: Rows<'a, DataDecl>,
    pub(super) defs: Rows<'a, Def>,
    pub(super) natives: &'a antt_terms::native::NativeBindings,
    pub(super) records: Rows<'a, RecordDecl>,
    read[..16].copy_from_slice(&rank.to_be_bytes());
    read[..8].copy_from_slice(&rank.to_be_bytes());
    reason = "the encoder's table of nodes met is never walked, and this file cannot name this crate's `hashed::Map`"
    records: Cells,
    seen: Table<Result<u32, TmId>>,
    session: OnceLock<Arc<str>>,
    shared: &'a Arc<antt_terms::syntax::SharedTerms>,
    terms: &'a Terms,
    terms: &Terms,
    trees
    trees: Option<Table<TmId>>,
    ts: &'a Terms,
    ty: TmId,
    while let Some(&t) = todo.last() {
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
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
    };
#![allow(
#[cfg(test)]
#[derive(Clone, Copy)]
#[derive(Clone, Copy)]
#[derive(Debug)]
#[derive(Debug, Default)]
#[derive(Debug, Default)]
#[derive(Debug, Default)]
) -> Digest {
)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//!
//!
//!
//! (`antt_terms::trace`), and this module hashes an item from the kernel's public API when somebody
//! **What hangs on this code.** No verdict of the kernel's. A run that uses the cache takes a kept
//! `antt_terms`, SHA-256 as `super::hash`, and nothing else of this crate.
//! asks. A definition has two hashes, of its interface and of its body. A data or record
//! declaration has one. `docs/export-format.md` gives the bytes under each.
//! elaborator also takes two auxiliary definitions for one where digests made of these records say
//! reads, so they compile this file by its path, and antt-bytes' `hash.rs`. That is why it names the kernel as
//! result again while every hash kept with it still matches, so a fault here can make such a run say
//! that their types and bodies are the same trees. On threads it takes a body only if the type that came
//! The code is outside the kernel crate.
//! The hashes of a session's items: content hashes, for `antt-export` and for reports, and a cache's, which cover the names of bound
//! The kernel makes no hash. It records what a check read as (item, kind of read)
//! The kernel's tests need it, to hold the read recorder to what a cache does with its
//! variables too.
//! with it has the promised type's hash. The kernel judges what is then submitted.
//! yes where a check would say no. A run with `--no-cache` asks for no kept result. In every run the
///
///
///
/// ([`hash_term`]): they are what `antt-export` lists and what a report shows. [`Digests::with_bound_names`] keeps hashes that cover those
/// ([`RefNames::con_key`]) —, children written in line, and a node that is the same tree as one
/// [`Hashed`], with a cache's hashes, which see binders' names and sharing: for whoever holds two sessions, or two readings of one item, to the same nodes.
/// [`RefNames::home`] of the item that is hashed.
/// `DefBody::Sealed`): one fixed, domain-separated digest for each kind — it has no content, and a
/// A cache's hash goes by handles instead: a node reached a second time is the back-reference. That
/// a field. The level parameters' names do not count.
/// A hash is kept under its item's id. The kernel issues an id once, and an item never changes, so a
/// A hash that is made when it is first asked for, or ahead of that.
/// A number for each node under `root`, the same for two nodes exactly if they are one tree up to binders' names.
/// A proposition symbol with a long bound and all that it entails ([`DigestsOf::entailed`]).
/// A session as several threads can read it, with the table that keeps its hashes ([`Digests::ahead`]).
/// A session's installed items, as any thread can read them.
/// A session's items and the table that keeps their hashes ([`Digests::of`]).
/// A structural content hash of the term rooted at `t`: SHA-256 (`hash.rs`) over an explicit
/// are printing hints, irrelevant to conversion, and are left out: α-equivalent terms hash
/// As [`rank_read`], for a definition's rank (`antt_terms::trace::ReadKind::Rank`), which has sixteen bytes.
/// begin. The cells stand in blocks, and a block is made when one of its cells is
/// collision would be a wrong cached verdict, hence the cryptographic width.
/// contain terms).
/// Content hash of a record declaration. It tells apart two declarations that differ in name, in the
/// count, then each (parameter, offset) — fixed-width little-endian; injective because the
/// declaration (`docs/kernel/signatures.md`, "Names").
/// documents): pre-order, one record per node, and what was written before as a back-reference.
/// encoding of the term's DAG as ONE byte stream — pre-order, one record per node: a tag byte
/// equally; a cache's hash has them, [`RefNames::bound_names_too`]), levels by their normal-form structure, references by the stable NAME of what they
/// everything below it; names do not move) — a constructor by two names, its sort's and its own,
/// faces, both sides of each ι-rule. The terms it leaves out occur in those as `antt_terms::data::derive` builds
/// first asked for. It never moves after that, so a reader takes no lock. Block `k` holds `2^k` cells,
/// From how many conjuncts on a bound is long.
/// Hashes references by the names that the wrapped value gives, and the names of bound variables too ([`Digests::with_bound_names`]).
/// How references inside a term are hashed: by the stable name of what they refer to.
/// if they are one tree up to α-equivalence, however they share their subterms.
/// in `ctor_ty`, of which `sort_tm` and `fn_ty` are respellings.
/// into an ongoing hash (for hashing larger structures, an interface or a declaration, that
/// kept hash stays true for as long as the session lives. The table may be shared between threads.
/// made under a domain string of its own, because a reference to it has another type than a reference
/// names too: they are what a cache holds a kept result to.
/// names, universe, the formation and eliminator types, each constructor's type and term, the
/// needs one SHA-256 state per root, where one per node measured at half of a small file's admission
/// normal form is canonical (structural equality is level equality).
/// number of level parameters, in the universe, or in the name, order or type of a parameter or
/// number, in the first eight bytes.
/// Numbers by key. Never iterated.
/// One cell for each number below `2^31`, where the ids of the session's tables end and those of a task's layer
/// One pending piece of a term's byte stream: a node still to be written (pre-order: its record,
/// per term form, fixed-width little-endian integers, length-prefixed FIELD names (binder names
/// projection's field name; a record field's name before its type/value).
/// refer to (never the positional `DefId`/`DataId`: an insertion higher up a file renumbers
/// References hash by name ([`RefNames`]).
/// References hash by name: a constructor by its sort's name AND its own, the pair
/// since constructors of different declarations may share a name and only the pair is unique
/// so the room made is at most twice the highest number asked for.
/// Tag closing one term's stream inside a larger hash.
/// Tag of a back-reference to a node already written in this term's stream (by ordinal).
/// that is unique — sort names are unique among all names, a constructor's within its
/// That is why this is private, and other modules ask by id.
/// The content hash of `def`'s body, or of there being none. As [`iface_hash_of`].
/// The content hash of `def`'s interface. `terms` and `names` must be those of the session that holds the definition.
/// The content hash of a declaration's derived content:
/// The content hash of a definition's body (domain-separated from interfaces and declarations).
/// The content hash of a definition's interface: its level arity and its type. A sealed constant's is
/// The explicit byte encoding of a level: the constant, the entry
/// The four CONTENT hashes of what a session has published, each made anew at every call: for whoever asks once.
/// The hashes of an entry of a task's layer are not kept: the entry goes with its task.
/// The hashes of ONE session's items, each made when it is first asked for and kept.
/// The names that [`Items`] gives: a hash made here is kept beside those made there.
/// them, so declarations that differ there differ here: the parameter types in each formation
/// then its children's streams), or a name that the encoding places AFTER a child's stream (a
/// There are two kinds of table. [`Digests::default`] keeps CONTENT hashes, which leave the names of bound variables out
/// time linear in its nodes. The stream is self-delimiting, and two terms give one stream exactly
/// time. So it sees sharing too, and the elaborator builds the same DAG from the same source. A
/// to a definition that declares the same type.
/// trace that found the definition opaque holds exactly as long as it stays of that kind.
/// type; a constructor's field types (a recursive field's index terms in them) and target indices
/// What a cache keeps in place of a hash for a number that was read, such as a definition's place among its module's definitions: the
/// What stands in for the body hash of a definition with no body (`DefBody::Assumed`,
/// Whoever asks again and again keeps a table ([`Digests`]).
/// Whoever owns the session owns its table, and asks through [`Digests::of`] or [`Digests::in_task`].
/// Write the term rooted at `t` — its whole encoding ([`hash_term`]), closed by an end byte —
/// Writes one term as a byte stream into a running SHA-256 (the encoding [`hash_term`]
/// written before as a back-reference to that one (tag 0 and its ordinal), so a DAG is hashed in
const A_LONG_BOUND: usize = 64;
const BACKREF: u8 = 0;
const END: u8 = 255;
const THERE: &str = "hashed reference exists";
enum Work {
fn body_hash(terms: &Terms, names: &dyn RefNames, body: TmId) -> Digest {
fn body_hash_of(terms: &Terms, names: &dyn RefNames, def: &Def) -> Digest {
fn data_hash(ts: &Terms, names: &dyn RefNames, d: &DataDecl) -> Digest {
fn hash_level(l: &antt_terms::level::Level, h: &mut Sha256) {
fn hash_levels(ts: &Terms, ls: antt_terms::syntax::LevelArgs, h: &mut Sha256) {
fn iface_hash(
fn iface_hash_of(terms: &Terms, names: &dyn RefNames, def: &Def) -> Digest {
fn no_body_hash(kind: &[u8]) -> Digest {
fn own_home(names: &dyn RefNames, home: u32, h: &mut Sha256) {
fn record_hash(ts: &Terms, names: &dyn RefNames, d: &RecordDecl) -> Digest {
fn trees_under(ts: &Terms, names: &dyn RefNames, root: TmId) -> Table<TmId> {
impl Cells {
impl Digests {
impl Digests {
impl Digests {
impl Hashed for Globals {
impl HashedAsStored for Globals {
impl HashWhenAsked {
impl RefNames for BoundNamesToo<'_> {
impl RefNames for Globals {
impl RefNames for Installed<'_> {
impl RefNames for Items<'_> {
impl TermEncoder<'_> {
impl<'a> Ahead<'a> {
impl<'a> DigestsOf<'a> {
impl<'a> Installed<'a> {
pub fn encode_level(l: &antt_terms::level::Level, out: &mut dyn FnMut(&[u8])) {
pub fn hash_term(ts: &Terms, names: &dyn RefNames, t: TmId) -> Digest {
pub fn rank_read(rank: u64) -> Digest {
pub fn unfold_rank_read(rank: u128) -> Digest {
pub struct Ahead<'a> {
pub struct Cells([OnceLock<Box<[HashWhenAsked]>>; 32]);
pub struct Digests {
pub struct DigestsOf<'a> {
pub struct Entailed {
pub struct Installed<'a> {
pub trait Hashed {
pub trait HashedAsStored {
pub trait RefNames {
pub(crate) fn hash_term_into(ts: &Terms, names: &dyn RefNames, t: TmId, h: &mut Sha256) {
pub(crate) struct BoundNamesToo<'a>(pub(crate) &'a dyn RefNames);
struct HashWhenAsked(OnceLock<Digest>);
struct TermEncoder<'a> {
type Table<K> = HashMap<K, u32, BuildHasherDefault<FixedHasher>>;
use antt_terms::data::{DataDecl, Face};
use antt_terms::globals::{Def, DefBody, ItemRef};
use antt_terms::Globals;
use antt_terms::published::Items;
use antt_terms::published::Table as Rows;
use antt_terms::record::RecordDecl;
use antt_terms::store::FixedHasher;
use antt_terms::syntax::{ConRef, DataId, DefId, RecordId, SortRef, Terms, Tm, TmId};
use std::collections::{HashMap, HashSet};
use std::hash::BuildHasherDefault;
use std::sync::{Arc, Mutex, OnceLock, PoisonError};
use super::hash::{Digest, Sha256};
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
