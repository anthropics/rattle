




























































































                                self.constructor_written(home, &con.name);
                                self.written(home, &d.sorts[con.sort as usize].name);
                            for con in &d.cons {
                            self.written(home, &d.name);
                            self.written(home, member);
                            }
                        && asked_so()
                        && let Some(con) = d.cons.get(c.con as usize)
                        && let Some(sort) = d.sorts.get(s.sort as usize)
                        &r.name,
                        .collect()
                        .map(|con| antt_terms::syntax::ConRef { data, con })
                        // (Over a `mutual` block the cases of every type are printed, and a constructor whose name others share is written behind its OWN
                        // type's name.)
                        brought,
                        for member in &members {
                        hash: taken_or_free(*yes),
                        if let Tm::Elim(..) = ts.get(t) {
                        if members.is_empty() {
                        kind,
                        let members = antt_text::names::symbol_members(&d.name);
                        module: false,
                        name: Arc::clone(name),
                        node: "L.d".into(),
                        None => *hash,
                        self.constructor_written(home, &con.name);
                        self.written(home, &d.name);
                        self.written(home, &d.sorts[con.sort as usize].name);
                        self.written(home, &r.name);
                        self.written(home, &sort.name);
                        Some(way) => with_what_lies_out_of_reach(*hash, name, way.as_ref()),
                        table.out_of_reach_again(&r.name).as_ref(),
                        text: (*text).into(),
                        }
                        }
                        }
                    (0..cons)
                    ) == r.hash
                    .collect(),
                    .collect();
                    .collect::<Vec<_>>()
                    .filter(|r| r.kind == ReadKind::Brought)
                    .map(|r| (r.name.to_string(), r.hash == crate::records::NAME_TAKEN))
                    .map(|r| (r.name.to_string(), r.kind))
                    .map(|text| antt_text::show::Start {
                    // (no declared name holds a `.`: what follows the last is the field's own)
                    continue;
                    format!("{prefix}{} .{field}", table.get(record).name).into()
                    format!("{prefix}{} {}", table.get(sort).name, gl.name).into()
                    hash: match reach_probes.get(name) {
                    if let Some(d) = globals.data(c.data)
                    if let Some(d) = globals.data(s.data)
                    if let Some(d) = globals.def(d) {
                    if let Some(d) = globals.def(d) {
                    if let Some(r) = globals.record(r) {
                    kind: ReadKind::Brought,
                    let all = long.iter().flat_map(|it| &it.symbols);
                    let bound = hashes.bound(d).into_iter().flatten().map(ItemRef::Def);
                    let cons = globals.data(s.data).map_or(0, |d| d.cons.len() as u32);
                    let data = s.data;
                    let field = gl.name.rsplit('.').next().unwrap_or(&gl.name);
                    let hash = || hashes.data_hash(c.data).expect(SEEN);
                    let l = ts.level(antt_terms::level::Level::constant(n));
                    let mut ranks = self.ranks.borrow_mut();
                    let rank = hashes.rank(d).expect(SEEN);
                    long.symbols[1..].iter().for_each(|d| _ = below.mark(*d));
                    module: false,
                    name: Arc::clone(name),
                    node: "L.d".into(),
                    out.push(Read {
                    ranks.entry(rank).or_default().insert(Arc::clone(name));
                    self.bound(hashes, &mut symbols, d)
                    self.interface(hashes, &mut symbols, d)
                    self.item(&d.sorts[0].name, ReadKind::Iface, hash);
                    self.item(name, ReadKind::Body, || hashes.body_hash(d).expect(SEEN));
                    self.item(name, ReadKind::Iface, || hashes.data_hash(x).expect(SEEN));
                    self.item(name, ReadKind::Iface, || hashes.record_hash(r).expect(SEEN));
                    singly.extend(name.map(|name| (name, d)));
                    text: "d".into(),
                    todo.extend(all.filter(|d| self.read.has(**d)).copied());
                    todo.extend(bound.map(|it| antt_terms::trace::Read::of(it, kind)));
                    ts.add(antt_terms::syntax::Tm::Type(l))
                    unreachable!("{of_a_definition}")
                    whole.push((name, long));
                    {
                    {
                    || with_what_lies_out_of_reach(
                    }
                    }
                    }
                    }
                    }
                    })
                    });
                    },
                "data N : Type 0 where\n  z : N\n\nrecord R : Type 0 where\n  f : N\n\n\"L.d\" : N\n\"L.d\" = z\n\n\"M.own\" : N\n\"M.own\" = z\n",
                "{kinds:?}"
                &antt_text::show::Home::default(),
                (&*r.name, r.hash == crate::records::NAME_TAKEN)
                (_, item) if !own(item) => reads.push(it),
                (KernelReadKind::Answer, _) => {}
                (KernelReadKind::Body | KernelReadKind::Rank, _) => {
                (KernelReadKind::Body, ItemRef::Def(d)) => {
                (KernelReadKind::Body, ItemRef::Def(d)) if hashes.is_a_symbol(d) => {
                (KernelReadKind::Interface, ItemRef::Data(x)) => {
                (KernelReadKind::Interface, ItemRef::Def(d)) => {
                (KernelReadKind::Interface, ItemRef::Record(r)) => {
                (KernelReadKind::Rank, ItemRef::Def(d)) => {
                (kind @ KernelReadKind::Body, ItemRef::Def(d)) if met.insert(d) => {
                (name, long) => {
                (rec.seal(&[], &Default::default(), globals).iter())
                (rec.seal(&[], &Default::default(), globals).iter())
                (Some(name), Some(long)) if long.symbols.iter().all(|d| self.read.has(*d)) => {
                (texts.iter())
                (ty_of(1), ty_of(0))
                ..Default::default()
                ..Default::default()
                ..Default::default()
                ..HeaderSays::default()
                ..HeaderSays::default()
                ..NameIndex::default()
                ..Recorder::default()
                .add_definition("Nat.x", &[], ty, body)
                .and_then(|d| hashes.body_hash(d))
                .collect();
                .collect();
                .collect();
                .entry(table.stable_name(globals, g))
                .expect("a block of two types");
                .expect("Nat.x : Type 1 admitted");
                .filter(|d| !own.contains(d))
                .filter(|d| globals.def(*d).is_some_and(|d| d.body != DefBody::Withheld))
                .filter(|r| r.kind == ReadKind::Brought)
                .filter(|s| !own.contains(s))
                .is_some_and(|long| hashes.entailed_hash(&long) == r.hash),
                .is_some_and(|now| now == r.hash),
                .iter()
                .lookup(&r.name)
                .map(|it| OfTheHeader::asked_by(it))
                .map(|r| r.name.to_string())
                .map(|s| &**s)
                .or_insert(g);
                .partition(|it| it.0 != Brings);
                // (A belt beside braces. The kernel's trace of a group that types such a term can list the
                // (a body that a part left out reads as nothing)
                // (A symbol is written by the definitions that unfold under it, so the question is put of each of them and not of the symbol, whose own
                // (the ordinary read of the same item is recorded beside it)
                // `a_number_that_a_report_shows_goes_by_the_shape_of_its_declaration`, passes without this
                // declaration too: the test of a whole check in crates/antt/tests/incr_rule_parts.rs,
                // is listed here because the text hangs on the declaration's shape, whoever else reads it.)
                // line, and the unit test `a_printed_constructor_is_a_read_of_its_declaration` does not. It
                // name no header brings. One whose name is not so made is written by that name.)
                _ => format!("{prefix}{}", gl.name).into(),
                _ => Vec::new(),
                _ => {}
                _ => {}
                _ => {}
                antt_terms::StackBudget::UNLIMITED,
                antt_text::digest::Digests::default().of(globals),
                antt_text::Item::Data(data),
                antt_text::Item::Def(def),
                antt_text::Item::Def(own),
                antt_text::Item::Record(record),
                asked.insert(Arc::from(word), says);
                assert_eq!(r.kind, ReadKind::HeaderBrings);
                below: Some((Arc::clone(&table.common), first)),
                brought == r.hash
                clippy::disallowed_methods,
                clippy::disallowed_methods,
                cons.entry(name).or_default().extend(others);
                continue;
                continue;
                continue;
                continue;
                continue;
                continue;
                crate::scope::GlobalKind::Con { sort } => {
                crate::scope::GlobalKind::Field { record, .. } => {
                crate::session::kernel::core_session(antt_terms::StackBudget::UNLIMITED);
                crate::session::kernel::core_session(antt_terms::StackBudget::UNLIMITED);
                crate::session::kernel::core_session(antt_terms::StackBudget::UNLIMITED);
                enabled: self.may_keep_a_refusal.get(),
                globals,
                hash,
                hash: con_shared_hash(&others),
                hash: crate::records::NAME_FREE,
                hash: crate::records::NAME_TAKEN,
                if !own.contains(name) {
                if let Some(d) = globals.data(c.data) {
                is_for_words: true,
                kind,
                kind: ReadKind::ConShared,
                kind: ReadKind::ModuleNamed,
                kind: ReadKind::Standing,
                kinds.contains(&("N z".into(), ReadKind::ConShared)),
                let (of, word) = OfTheHeader::asked_by(&r.name);
                let asked_so = || table.as_asked(globals, r.name.trim_end_matches('.')) == *r.name;
                let brought = brought_hash(&r.name, &table.home);
                let kept = antt_text::digest::Digests::default();
                let mut rec = Recorder::keeping_a_refusal(true);
                let mut stop = antt_terms::Error::new(antt_terms::ErrorKind::ResourceLimit, "");
                let name = hashes.name_of(ItemRef::Def(d)).expect(SEEN);
                let rec = Recorder::enabled();
                let Some((name, others)) = con_shared_fact(globals, c) else {
                let ts = globals.terms();
                let ty_of = |n: u32| {
                name: "Nat".into(),
                name: Arc::clone(con),
                name: Arc::clone(name),
                name: standing.join(" ").into(),
                names: owned(bound).into_iter().collect(),
                out.push(Read {
                panic!("a data type, a record, two definitions")
                panic!("one data type")
                panic!("one declaration")
                prefix: "M.".into(),
                prefix: "M.".into(),
                reads.iter().map(|r| (r.name.to_string(), r.kind)).collect();
                reason = "the cache's own code: it puts a recorded question again"
                reason = "the cache's own code: it puts a recorded question again"
                rec.printed(kept.of(globals), globals, &home, ts.add(t));
                rec.refused(digests.of(&globals), &stop, std::iter::empty(), |_| false);
                rec.take_for_words().is_some()
                self.hidden.push(g);
                self.item(name, ReadKind::Iface, || hashes.iface_hash(d).expect(SEEN));
                spellings: plain.iter().map(|it| it.1.to_string()).collect(),
                spellings: spellings.iter().map(|s| s.to_string()).collect(),
                stop.limit = Some(limit);
                symbols.read.mark(*below);
                symbols.whole.mark(*below);
                table.module_named(globals, &r.name) == (r.hash == crate::records::NAME_TAKEN)
                table.name_taken(globals, &r.name) == (r.hash == crate::records::NAME_TAKEN)
                taken_or_free(table.header_says(of, word)) == r.hash
                Tm::CofSym(d) => {
                Tm::Con(c, _) if !met.insert(c) => continue,
                Tm::Con(c, _) | Tm::PathCon(c, _) => vec![c],
                Tm::Con(c, _) | Tm::PathCon(c, _) => {
                Tm::DataTy(s, _) | Tm::Elim(s, _) => {
                Tm::Def(d, _) => {
                Tm::Elim(s, _) => {
                Tm::Elim(s, _) if !eliminated.insert(s) => continue,
                Tm::RecordTy(r, _) => {
                todo.extend(hashes.bound(d).expect(SEEN));
                ts.add(Tm::Con(ConRef { data, con: 0 }, ts.args(&[]))),
                upto: first as usize,
                ways: antt_text::show::Ways::new(vec![antt_text::show::Start {
                words: names.iter().map(|it| (it.0, it.1.to_string())).collect(),
                |n: &str| (n.to_string(), false),
                |n: &str| (n.to_string(), true),
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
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
                };
                }]),
            #[expect(
            #[expect(
            && !self.brought_probes.borrow().contains_key(name)
            && self.below.as_ref().is_none_or(|it| it.1 != first)
            && self.keeps_reads()
            ("c", false, true),
            ("h", true, true),
            ("Q", false, false),
            ("x", false, false),
            (asked.into_iter()).map(move |(word, says)| (of.read_of(&word).into(), says))
            (hashes.iface_hash(d) == Some(r.hash)).then_some(d)
            (of_the_header.collect(), ReadKind::HeaderBrings),
            (self.brought_probes.borrow_mut()).insert(Arc::from(name), hash);
            (self.name_probes.take(), ReadKind::NameTaken),
            (self.project_probes.borrow_mut()).insert(Arc::from(word), begins);
            (self.project_probes.take(), ReadKind::BeginsAPath),
            (self.reach_probes.borrow_mut()).insert(Arc::from(name), way.cloned());
            (session.load(
            (session.load("data N : Type 0 where\n  z : N\n  s : N → N\n")).expect("a data type");
            (session.load("data T : Type 0 | F : Type 0 where\n  leaf : T\n  nil : F\n"))
            ))
            ));
            ),
            );
            );
            );
            )]
            )]
            *found = (*found).max(g);
            *self = NameIndex {
            ..Default::default()
            ..Recorder::default()
            ..Recorder::enabled()
            ..self
            .collect();
            .collect();
            .data(c.data)
            .data(sr.data)
            .def(d)
            .expect("four items");
            .expect(SEEN);
            .filter(|long| hashes.entailed_hash(long) == r.hash)
            .for_words
            .into_iter()
            .long
            .map(|d| d.sorts[sr.sort as usize].name.to_string())
            .map(|d| format!("{} {}", d.sorts[0].name, d.cons[c.con as usize].name))
            .map(|it| (it.symbols[0], it))
            .map(|r| {
            .map(|x| x.name.to_string())
            .map(|x| x.name.to_string())
            .map_or_else(Recorder::default, |it| *it);
            .or_else(|| self.all.as_ref()?.shelved(name))
            .or_else(|| self.below.as_ref()?.0.named(name))
            .record(r)
            .take()
            .unwrap_or_else(|| gl.name.clone()),
            .unwrap_or_else(|| gl.name.clone()),
            .unwrap_or_else(|| gl.name.clone()),
            .unwrap_or_else(|| gl.name.clone()),
            // (a constructor's own name, and its sort's, behind which it is written if others share its name)
            // (a datum names a few constructors many times, and compiled cases a few types)
            // (an eliminator is printed with a case for each constructor of its declaration)
            // (an eliminator is printed with a case for each constructor)
            // (every node that holds an item; a constructor whose name others share is written behind its sort's)
            // (likewise: the checking loop judges it, which keeps what each item rests on)
            // (marked once it is hashed: hashing can stop at a body that is not loaded, and a later call must still list the read)
            // (Of another module's table, which is not to be had here: whoever holds the tables judges such a read, and hands none
            // (the row's own memo: see WHEN IT MAY BE CALLED. Both callers look names up among
            // (The second question is put only if it was put when the read was made. Whether it is put goes by the ways that the first hash holds,
            // (with no module set nothing can be brought, and nothing is asked)
            // a module `Nat` arrives: an item `Nat.x`
            // and by the names in view at the place, which are the text's.)
            // FILLED rows. One runs before a module is loaded. The other runs before a group is admitted)
            // in. One that came this far is taken for stale, which costs time and no verdict.)
            [("Q", true), ("h", true), ("k", false), ("x", false)]
            ] = *session.items()
            Arc::clone(&def.name)
            asked.sort();
            assert!(
            assert!(!rec.name_taken((&table, &globals), "Nat"));
            assert!(asked(Tm::Def(own, none)).is_empty());
            assert!(distinct[i + 1..].iter().all(|b| a != b), "{i}");
            assert!(first_stale_read(&reads, &lookup, &table, &globals).is_none());
            assert!(kinds.contains(&("N".into(), ReadKind::Iface)), "{kinds:?}");
            assert!(kinds.iter().all(|k| k.1 != ReadKind::Brought), "{kinds:?}");
            assert_eq!((&*stale.name, stale.kind), ("Nat", ReadKind::ModuleNamed));
            assert_eq!((plain, pattern), (plainly, as_a_pattern), "{spelling}");
            assert_eq!(asked(Tm::CofSym(def)), [yes("L.d")]);
            assert_eq!(asked(Tm::Con(con, ts.args(&[]))), [no("N"), no("z")]);
            assert_eq!(asked(Tm::DataTy(sort, none)), [no("N")]);
            assert_eq!(asked(Tm::Def(def, none)), [yes("L.d")]);
            assert_eq!(asked(Tm::Elim(sort, none)), [no("N"), no("z")]);
            assert_eq!(asked(Tm::PathCon(con, none)), [no("N"), no("z")]);
            assert_eq!(asked(Tm::RecordTy(record, none)), [no("R")]);
            assert_eq!(asked, ["F", "T", "leaf", "nil"]);
            assert_eq!(keeps, [false, true]);
            assert_eq!(kinds, [("Nat".to_string(), ReadKind::NameTaken)]);
            Box::new(Recorder {
            clippy::disallowed_methods,
            clippy::disallowed_methods,
            continue;
            DataName::Record(r) => hashes.record_hash(r),
            DataName::Sort(s) => hashes.data_hash(s.data),
            else {
            enabled: true,
            false => Default::default(),
            first_stale_read(&reads, &|_| None, table, globals).map(|r| r.name.to_string())
            first_stale_read(&reads, &|_| None, table, globals).map(|r| r.name.to_string())
            first_stale_read(&reads, &|_| None, table, globals).map(|r| r.name.to_string())
            for (name, yes) in &probes {
            for below in &long.symbols {
            for c in named {
            format!("{}{}", gl.home.as_deref().unwrap_or(""), gl.name)
            globals
            hash(&["d", "Q.d", "R.d"]),
            hash(&["d", "Q.d"]),
            hash(&["d"]),
            hash(&["L.d", "d"]),
            hash(&["Q.d"]),
            hash(&[]),
            hash: hashes.entailed_hash(&long),
            hash: hashes.iface_hash(*d).expect(SEEN),
            hash: hashes.iface_hash(d).expect(SEEN),
            hash: rhash,
            if !asked.contains_key(word) {
            if !own.contains(name) {
            if !seen.insert(t) {
            if !self.unfilled.contains(&g) {
            if below.has(d) || !met.mark(d) {
            if let Some(def) = globals.def(d) =>
            if symbols.whole.has(d) || !symbols.assumed.insert(d) {
            if table.filled(g).is_none() {
            kept.set(Some(which));
            kind: ReadKind::Entails,
            kind: ReadKind::Iface,
            kind: ReadKind::Iface,
            kind: ReadKind::Scope,
            let (globals, rec) = (session.globals(), Recorder::enabled());
            let (names, plain): (Vec<_>, Vec<_>) = (spellings.iter())
            let (ty, body) = {
            let (yes, no) = (
            let [
            let [antt_text::Item::Data(data)] = *session.items() else {
            let [antt_text::Item::Data(data)] = *session.items() else {
            let all = crate::elab::Binds {
            let asked = probes.entry(of).or_default();
            let asked = |t| {
            let con = ConRef { data, con: 0 };
            let d = (r.kind == ReadKind::Iface).then(|| globals.lookup(&r.name))??;
            let digests = antt_text::digest::Digests::default();
            let found = (self.by_name)
            let globals = antt_terms::Globals::on(antt_terms::StackBudget::UNLIMITED);
            let globals = session.globals();
            let globals = session.globals();
            let hash = brought_hash(name, home);
            let hash = hash();
            let home = antt_text::show::Home {
            let home = antt_text::show::Home {
            let keeps = [Stack, StoreBytes].map(|limit| {
            let kept = antt_text::digest::Digests::default();
            let kinds: Vec<(String, ReadKind)> =
            let kinds: Vec<(String, ReadKind)> =
            let long = known.remove(&d).or_else(|| hashes.entailed(d));
            let lookup = |_: &str| None;
            let met = Some(Limit::of(met.resource)).filter(|it| !it.is_stated_in_a_file());
            let mut asked: Vec<String> = (rec.seal(&[], &Default::default(), globals).iter())
            let mut globals = crate::session::kernel::judged(antt_terms::Globals::on(
            let mut of_one_rank: Vec<&str> = (of_one_rank.iter().map(|d| &**d))
            let mut probes = self.header_probes.borrow_mut();
            let mut reads = rec.seal(&[], &table, &globals).to_vec();
            let mut reads = self.reads.to_vec();
            let mut session =
            let mut session =
            let mut session =
            let mut table = crate::elab::Table::default();
            let mut table = crate::elab::Table::default();
            let name = hashes.name_of(ItemRef::Def(d)).expect(SEEN);
            let name = hashes.name_of(read.item()).expect(SEEN);
            let name = Some(name).filter(|name| !own.contains(name));
            let named: Vec<antt_terms::syntax::ConRef> = match ts.get(t) {
            let none = ts.level_args(&[]);
            let of_a_definition = "the kernel reads a body or a rank of definitions alone";
            let others: Vec<&str> = others
            let over_t = Tm::Elim(SortRef { data, sort: 0 }, ts.level_args(&[]));
            let owned = |all: &[&str]| all.iter().map(|s| s.to_string()).collect::<Vec<_>>();
            let pattern = rec.header_says_to_show(&table, InAPattern, spelling);
            let plain = rec.header_says_to_show(&table, Brings, spelling);
            let prefix = gl.home.as_deref().unwrap_or("");
            let rec = Recorder::enabled();
            let rec = Recorder::enabled();
            let Some(long) = hashes.entailed(d) else {
            let sort = SortRef { data, sort: 0 };
            let stale = first_stale_read(&reads, &lookup, &table, &globals).expect("stale now");
            let table = crate::elab::Table::default();
            let ts = globals.terms();
            let ts = globals.terms();
            let ts = globals.terms();
            limits_alone,
            listed,
            match (it.kind, it.item()) {
            match (name, long) {
            match (read.kind, read.item()) {
            match gl.kind {
            match ts.get(t) {
            match ts.get(t) {
            may_keep_a_refusal: Cell::new(may),
            name,
            name: Arc::clone(hashes.name_of(ItemRef::Def(*d)).expect(SEEN)),
            name: Arc::clone(name),
            name: Arc::clone(name),
            None => {
            of_one_rank.sort_by_key(|d| admitted_as(d));
            out.push(Read {
            out.push(Read {
            prefix: "M.".into(),
            put_in_order(&mut reads);
            r.kind,
            ReadKind::BeginsAPath => taken_or_free(table.begins_a_path(&r.name)) == r.hash,
            ReadKind::Body => globals
            ReadKind::Brought => {
            ReadKind::ConShared => con_shared_holds(globals, &r.name, r.hash),
            ReadKind::Entails => (globals.lookup(&r.name).and_then(|d| hashes.entailed(d)))
            ReadKind::HeaderBrings => {
            ReadKind::Iface => iface_now(&r.name) == Some(r.hash),
            ReadKind::Instances => table.instances_in_scope.contains(r),
            ReadKind::ModuleNamed => {
            ReadKind::Named => false,
            ReadKind::NameTaken => {
            ReadKind::RestsOn => false,
            ReadKind::Scope => lookup(&r.name).is_some_and(|g| table.rhash(globals, g) == r.hash),
            ReadKind::Standing => out_of_order(&r.name, standing_in(globals)).is_none(),
            reads.dedup();
            reads.push(crate::records::Read {
            reason = "the raw question, which is recorded here with its answer"
            reason = "the raw question, which is recorded here with its answer"
            rec.printed(
            rec.printed(kept.of(globals), globals, &home, ts.add(over_t));
            return false;
            return hashes.iface_hash(d);
            return self;
            return Some((before.0, b));
            return;
            return;
            return;
            return;
            return;
            return;
            self.0.resize(at + 1, 0);
            self.constructor_written(home, name);
            self.interface(hashes, symbols, d);
            self.keep_no_refusal();
            self.lifted.borrow_mut().push(Arc::clone(name));
            self.limit_felt(met.unwrap_or(Limit::Stack))
            self.name_probes.borrow_mut().insert(Arc::from(name), taken);
            self.read.mark(d);
            self.reads = reads.into();
            self.reads.borrow_mut().push(r);
            self.reads.borrow_mut().push(Read {
            self.rows.borrow_mut().insert(g);
            self.seen.borrow_mut().insert(tag);
            self.unfilled.remove(&g);
            Some(long) => symbols.has_met(long),
            standing.extend(of_one_rank);
            std::sync::Arc::as_ptr(&r.name) as *const u8 as usize,
            table
            table
            table.group_binds(&owned(bound), &all);
            table.header_qualifiers_read(&owned(qualifiers));
            table.header_read(HeaderSays {
            table.header_read(HeaderSays {
            table.home.prefix = "M.".into();
            table.home.prefix = "M.".into();
            table.home.prefix = prefix.into();
            true => (self.fills.0, std::mem::take(&mut self.hidden)),
            ts.each_child(t, &mut |child| stack.push(child));
            use antt_terms::syntax::{ConRef, SortRef, Tm};
            use antt_terms::syntax::{ConRef, Tm};
            use antt_terms::syntax::{SortRef, Tm};
            ways: antt_text::show::Ways::new(
            || home.ways.bear_on_own_items()
            || home.ways.has_blocks()
            || written.contains(antt_text::atoms::HOLE)
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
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
            });
            });
            });
            });
            });
            });
            });
            };
            };
            };
            };
            };
            };
            };
            };
            };
            };
            };
        !holds
        #[expect(
        #[expect(
        && !written.contains('.')
        && one_way
        && plain
        &self,
        &self,
        &self,
        &self,
        &self,
        &self,
        &self,
        (self.0.get(d.0 as usize / 64)).is_some_and(|word| word >> (d.0 % 64) & 1 == 1)
        (self.a_run_stopped_at.all()).for_each(|which| self.limit_felt(which));
        (self.all).get_or_insert_with(|| Arc::clone(&table.common));
        (self.by_name.get(name).copied())
        (self.cons.borrow_mut().entry(name).or_default()).extend(others);
        (self.symbols.into_inner()).listed(&mut out, &own, (table, globals));
        (self.upto, self.fills) = (table.len(), (fills.len(), list));
        (table, globals): (&crate::elab::Table, &antt_terms::Globals),
        (table, globals): (&crate::elab::Table, &antt_terms::Globals),
        (table, globals): (&crate::elab::Table, &antt_terms::Globals),
        );
        );
        )]
        )]
        .collect();
        .collect();
        .cons_named(&con.name)
        .cons_named(con)
        .filter(|k| k.data != c.data)
        .filter(|s| **s != *sort)
        .filter_map(|k| globals.data(k.data).map(|d| Arc::clone(&d.sorts[0].name)))
        .filter_map(|k| globals.data(k.data).map(|d| Arc::clone(&d.sorts[0].name)))
        .is_some_and(|before| before.ends_with('.'))
        .iter()
        .iter()
        .strip_suffix(&*written)
        // (a refused data declaration reads itself, and has no name by now)
        // (a set or a tactic has no kernel name: its own under its module's prefix, as the kernel would have named it)
        // (another qualifier's first segment is still spared under this header)
        // (bound by the group: an item, a qualifier's first segment; not bound; not brought)
        // (docs/parallelism.md, "The third step", says what that keeps apart). It is made here and
        // (nobody learns anything of a row here)
        // (the kernel's own copy of the name)
        // (the newest first, so that what another entails is mostly passed over)
        // (what one module's header was read to bring says nothing of the next module)
        // `c` is now what a qualifier begins with
        // `Prim` is always what a qualifier begins with, and the one word under which a line can bring an item as well: then it counts
        // a constructor's kernel name is not qualified by its sort, and two sorts of one module
        // a global the kernel did not admit: its name under the module that declared it, a
        // constructor's and a field's told apart by their sort and record: `M.x`, `M.D c`, `M.R .f` (not `M.R.f`: a record that is refused may be spelled like a child, which has items so named)
        // kernel refused is such a row, and it is renamed `R.f` after its fill.
        // may share a constructor spelling: qualify it here so the name identifies the row (a
        // not when the row is filled: under an admitted record, a field whose projection the
        // order in which they were admitted
        // space cannot occur in a name, so the pair is unambiguous)
        // the definitions whose ranks were looked at, but for the group's own: least rank first, and of one rank in the
        // the line that brought `c` is gone: only the question that a pattern asks has another answer
        // the line that brought `h` is gone; a line that brings `k` has come
        [self.broke.take(), for_words.unwrap_or_default()].concat()
        ] {
        ] {
        ];
        _ = self.kernel(hashes, &of_others(hashes, standing, own));
        _ => stable_name(table, globals, g).into(),
        all.extend(long.symbols.iter().filter(|d| met.mark(**d)).map(|d| Read {
        all.sort_unstable();
        all: impl IntoIterator<Item = antt_terms::syntax::TmId>,
        antt_terms::store::catch_resource_limit(|| self.lists(hashes, trace)).inspect_err(|met| {
        antt_terms::with_large_stack(|_| {
        antt_terms::with_large_stack(|_| {
        antt_terms::with_large_stack(|_| {
        antt_terms::with_large_stack(|_| {
        antt_terms::with_large_stack(|_| {
        assert!(!rec.header_says_to_show(&qualifier_alone, Brings, prim));
        assert!(!rec.header_says_to_show(&qualifier_alone, InAPattern, prim));
        assert!(!Recorder::enabled().header_says_to_show(&an_item_too, InAPattern, "Q"));
        assert_eq!(
        assert_eq!(answers, [true, true, false, false]);
        assert_eq!(hash(&["d"]), crate::records::NAME_TAKEN);
        assert_eq!(hash(&["Q.d", "d"]), hash(&["d", "Q.d"]));
        assert_eq!(hash(&[]), crate::records::NAME_FREE);
        assert_eq!(stale(&an_item_too), Some(in_a_pattern(prim)));
        assert_eq!(stale(&gone), Some(in_a_pattern("c")));
        assert_eq!(stale(&qualifier), Some(in_a_pattern("c")));
        assert_eq!(stale(&qualifier_alone), None);
        assert_eq!(stale(&table), None);
        assert_eq!(stale(&table), None);
        assert_eq!(stale(&under("M.", &["Q", "h", "k"])).as_deref(), Some("k"));
        assert_eq!(stale(&under("M.", &["Q"])).as_deref(), Some("h"));
        assert_eq!(stale(&under("N.", &["Q", "h"])).as_deref(), Some("Q"));
        before = (b, at);
        before: impl Iterator<Item = &'t Trace>,
        begins
        c: antt_terms::syntax::ConRef,
        entailed
        false => b"antt brought 1",
        false => crate::records::NAME_FREE,
        Few(all)
        for &g in hidden.iter().chain(&fills[read..]) {
        for (con, others) in self.cons.borrow().iter() {
        for (i, a) in distinct.iter().enumerate() {
        for (name, hash) in self.brought_probes.borrow().iter() {
        for (probes, kind) in [
        for (spelling, plainly, as_a_pattern) in [
        for of_one_rank in ranks.values() {
        for read in &trace.reads {
        globals: &antt_terms::Globals,
        globals: &antt_terms::Globals,
        globals: &antt_terms::Globals,
        globals: &antt_terms::Globals,
        h.update(&(name.len() as u64).to_le_bytes());
        h.update(&(o.len() as u64).to_le_bytes());
        h.update(&[0, fixity.assoc as u8]);
        h.update(&[1]);
        h.update(&[2]);
        h.update(&[3]);
        h.update(&[4]);
        h.update(&[4]);
        h.update(&fixity.level.to_le_bytes());
        h.update(&row.0);
        h.update(format!("{} {}", start.text, passes.text(&|_| String::new())).as_bytes());
        h.update(mounted.as_bytes());
        h.update(name.as_bytes());
        h.update(o.as_bytes());
        h.update(text.as_bytes());
        h.update(way.text(name).as_bytes());
        hash: h.finish(),
        hashes: DigestsOf<'_>,
        hashes: DigestsOf<'_>,
        hashes: DigestsOf<'_>,
        hashes: DigestsOf<'_>,
        home: &antt_text::show::Home,
        home: &antt_text::show::Home,
        if !home.prefix.is_empty()
        if !matches!((&before.1, &at), (Some(a), Some(b)) if a < b) {
        if !self.keeps_reads() {
        if !self.keeps_reads() {
        if !self.keeps_reads() {
        if !self.keeps_reads() {
        if !self.seen.borrow().contains(&tag) {
        if (refused.limit).is_some_and(|it| !Limit::of(it).is_stated_in_a_file()) {
        if entailed {
        if home.short(name).len() == name.len()
        if kept.get().is_none_or(|before| which.rank() < before.rank()) {
        if let Some(d) = globals.lookup(name) {
        if let Some(first) = table.names_below_are_indexed(globals)
        if met.has(long.symbols[0]) {
        if self.0.len() <= at {
        if self.is_for_words {
        if self.keeps_reads() && !self.name_probes.borrow().contains_key(name) {
        if self.keeps_reads() && !self.reach_probes.borrow().contains_key(name) {
        if self.keeps_reads() && !table.home.prefix.is_empty() {
        if self.keeps_reads() {
        if self.keeps_reads() {
        if self.keeps_reads() {
        if self.key.is_none() {
        if self.long.is_empty() {
        if self.seen.borrow_mut().insert(tag) {
        if standing.len() > 1 {
        if symbols.marks(d) {
        in_order: bool,
        KernelRef::Con(c) => globals
        KernelRef::Def(d) | KernelRef::Sealed(d) | KernelRef::Field(d)
        KernelRef::Def(d) | KernelRef::Sealed(d) | KernelRef::Field(d) => globals
        KernelRef::Record(r) => globals
        KernelRef::Set | KernelRef::Tactic(_) => {
        KernelRef::Sort(sr) => globals
        KernelRef::Unadmitted => gl.name.clone(),
        KernelRef::Unadmitted => {
        KernelRef::Waiting(n) => table.waiting(n).name.to_string(),
        kind: ReadKind::Instances,
        let (at, new) = (d.0 as usize / 64, !self.has(d));
        let (fills, list) = table.fills();
        let (mut met, mut below, mut whole) = (Marks::default(), Marks::default(), Vec::new());
        let (mut met, mut eliminated) = (crate::hash::Set::new(), crate::hash::Set::new());
        let (read, hidden) = match list == self.fills.1 {
        let admitted_as = |d: &str| globals.lookup(d).map(|id| id.0);
        let all = before.chain([refused.reads()]).flat_map(|it| &it.reads);
        let an_item_too = under(&[prim, "Q", "a name: Prim"], &[prim, "Q"], &[prim, "Q"]);
        let answers = ["h", "Q", "x", "k"].map(|s| rec.header_says_to_show(&table, Brings, s));
        let as_they_came = if in_order { 0 } else { out.len() };
        let at = place(b);
        let begins = table.begins_a_path(word);
        let distinct = [
        let entailed = self.entailed.has(d);
        let for_words = self
        let for_words = self.for_words.get().map(|it| it.broke.take());
        let globals = session.globals();
        let globals = session.globals();
        let gone = under(&["Q", "h"], &["Q"], &["Q", "c"]);
        let hash = |texts: &[&str]| super::brought_hash("L.d", &home(texts));
        let hashes = table.hashes(globals);
        let holds = match r.kind {
        let home = |texts: &[&str]| antt_text::show::Home {
        let id = globals.lookup(d)?;
        let in_a_pattern = |s: &str| InAPattern.read_of(s);
        let kept = &self.0[usize::from(which.is_stated_in_a_file())];
        let listed: Vec<(&str, bool)> = (reads.iter())
        let long = (globals.lookup(&r.name).and_then(|d| hashes.entailed(d)))
        let looks = table.promised_looks();
        let mut all = Vec::from_iter(names.map(|name| (name.len(), name)));
        let mut cons = self.cons.borrow_mut();
        let mut known: crate::hash::Map<_, _> = self
        let mut out: Vec<Read> = self.reads.into_inner();
        let mut seen: crate::hash::Set<antt_terms::syntax::TmId> = crate::hash::Set::default();
        let mut singly = Vec::new();
        let mut stack = Vec::from_iter(all);
        let mut standing: Vec<&str> = Vec::new();
        let mut symbols = self.symbols.borrow_mut();
        let mut todo = std::collections::BinaryHeap::from_iter(reads.iter().filter_map(of));
        let mut todo = vec![d];
        let new = (self.upto..table.len()).map(|i| crate::ast::GlobalId(i as u32));
        let of = |r: &Read| {
        let of_the_header = (self.header_probes.take().into_iter()).flat_map(|(of, asked)| {
        let own = Few::of(own.iter().map(|o| &**o));
        let prim = crate::session::PRIM_MODULE_NAME;
        let qualifier = under(&["Q", "c", "h"], &["Q", "c"], &["Q", "c"]);
        let qualifier_alone = under(&[prim], &[prim], &[prim]);
        let ranks = self.ranks.into_inner();
        let reach_probes = self.reach_probes.borrow();
        let reads = rec.seal(&[], &Default::default(), globals);
        let reads = rec.seal(&[], &Default::default(), globals);
        let reads = rec.seal(&[], &Default::default(), globals);
        let rec = Recorder::enabled();
        let rec = Recorder::enabled();
        let rec = Recorder::enabled();
        let says = table.header_says(of, word);
        let session = antt_text::Session::on_stack(antt_terms::StackBudget::UNLIMITED);
        let session = antt_text::Session::on_stack(antt_terms::StackBudget::UNLIMITED);
        let shared = !others.is_empty();
        let singly = singly.into_iter().filter(|(_, d)| !below.has(*d));
        let Some((name, others)) = con_shared_fact(globals, c) else {
        let stale = |table: &crate::elab::Table| {
        let stale = |table: &crate::elab::Table| {
        let stale = |table: &crate::elab::Table| {
        let standing = all.filter(|it| hashes.name_of(it.item()).is_some());
        let table = under("M.", &["Q", "h"]);
        let table = under(&["Q", "c", "h"], &["Q"], &["Q", "c"]);
        let tag = (
        let tag = (Arc::as_ptr(name) as *const u8 as usize, kind);
        let taken = table.name_taken(globals, name);
        let ts = globals.terms();
        let under = |prefix: &str, spellings: &[&str]| {
        let under = |spellings: &[&str], qualifiers: &[&str], bound: &[&str]| {
        let whole = (whole.into_iter()).filter(|(_, long)| !below.has(long.symbols[0]));
        let written = home.written(name);
        long.symbols.iter().for_each(|d| _ = self.entailed.mark(*d));
        match globals.lookup_data(name)? {
        match hashes.entailed(d) {
        mut self,
        name: &str,
        name: block.map_or(String::new(), |it| it.0.to_string()).into(),
        new
        None => 0,
        of: OfTheHeader,
        out.dedup();
        out.into()
        out.retain(|r| !own.contains(&r.name));
        own: &[Arc<str>],
        own: &[Arc<str>],
        own: &Few<'_>,
        own: impl Fn(ItemRef) -> bool,
        put_in_order(&mut out[as_they_came..]);
        reads.extend(singly.map(|(name, d)| Read {
        reads.extend(whole.map(|(name, long)| Read {
        reads.retain(|r| of(r).is_none());
        reads: &mut Vec<Read>,
        Recorder {
        Recorder {
        Recorder {
        refused: &'t antt_terms::Error,
        return crate::records::NAME_FREE;
        return crate::records::NAME_TAKEN;
        return false;
        return None;
        says
        self
        self,
        self,
        self.0.binary_search(&(name.len(), name)).is_ok()
        self.0.iter().filter_map(Cell::get)
        self.0[at] |= 1 << (d.0 % 64);
        self.a_run_stopped_at.all().next()
        self.a_run_stopped_at.note(which);
        self.broke.borrow_mut().push(what);
        self.by_name.retain(|_, g| (g.0 as usize) < first);
        self.enabled
        self.enabled && !self.limits_alone
        self.for_words.get_or_init(|| {
        self.hidden.clear();
        self.lifted.take()
        self.limit_felt.all().next()
        self.limit_felt.note(which);
        self.limits_alone
        self.long.push(long);
        self.may_keep_a_refusal.get().then_some(for_words)
        self.may_keep_a_refusal.set(false);
        self.printed_all(hashes, globals, home, [t]);
        self.push(Read {
        self.push(read);
        self.read.mark(long.symbols[0]);
        self.rows.borrow().sorted().copied().collect()
        self.seal_so(own, (table, globals), true)
        self.unfilled.extend(new);
        self.unfilled.split_off(&crate::ast::GlobalId(first as u32));
        self.upto = self.upto.min(first);
        shared
        Some((globals.def(id)?.unfold_rank, id.0))
        Some(_) => 2,
        Some(Through(_)) => 1,
        t: antt_terms::syntax::TmId,
        table.promised_looks_are(looks);
        table: &crate::elab::Table,
        table: &crate::elab::Table,
        taken
        todo.extend(self.long.iter().map(|it| it.symbols[0]));
        todo.iter().for_each(|d| _ = self.read.mark(*d));
        todo.push(*it);
        trace: &Trace,
        true => b"antt brought 3",
        true => crate::records::NAME_TAKEN,
        use antt_terms::store::Resource::{Stack, StoreBytes};
        use antt_terms::syntax::Tm;
        while let Some(d) = todo.pop() {
        while let Some(d) = todo.pop() {
        while let Some(it) = todo.pop() {
        while let Some(t) = stack.pop() {
        word: &str,
        written
        {
        {
        {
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
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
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
        }));
        }));
        }));
        });
        });
        });
        });
        });
        });
        });
        };
        };
        };
        };
        };
        };
        };
        };
        };
        };
    #[cfg(test)]
    #[test]
    #[test]
    #[test]
    #[test]
    #[test]
    #[test]
    #[test]
    #[test]
    ) -> Arc<[Read]> {
    ) -> Arc<[Read]> {
    ) -> bool {
    ) -> bool {
    ) -> bool {
    ) -> Result<(), antt_terms::store::ResourceLimitExceeded> {
    ) {
    ) {
    ) {
    ) {
    // (each name's place is asked for once)
    // (named by any of its sorts, as the kernel's trace names it by its first) or a record's
    // (the two short answers say all only where there is no further way)
    // (This read does not know where the item's module ends, so it counts every start at or above the item. That may be more ways than a print
    // (Which of the ways the header gives for the item itself. Whoever asks with the name alone goes by those, [`antt_text::show::Home::texts`]: whether a term can be written at a
    // an item's current interface hash by kernel name: a definition's, else a data declaration's
    // can use, and never fewer.)
    // place, say. A way behind a qualifier is there with or without the item's own: `Q.c`, where `c` means two constructors of `Q`'s module, or one.)
    /// ([`crate::elab::around::Around::way_to`]): `way` is the answer. It is kept in the item's [`ReadKind::Brought`] read, which [`Recorder::written`]
    /// ([`crate::elab::Table::rhash`]). The session hashes the rows noted when the group ends
    /// ([`ReadKind::HeaderBrings`]).
    /// ([`Recorder::felt_the_limit`]): such a group becomes no record either
    /// ([`Recorder::rows_looked_at`]).
    /// (`crate::artifact`, VALIDITY). A group that is admitted and has felt no limit elaborates the
    /// (`tests/edits.rs`, `tests/filled.rs`).
    /// (name pointer, kind) of what is in `reads`: a cheap first deduplication — the elaborator
    /// (the install failing after some items were in) in part. Set by the session where it
    /// (the same list as the group's [`crate::records::Record`] has, if it has one. Without a key: in no order, until [`GroupRecord::in_order`])
    /// [`crate::elab::Table::begins_a_path`], recorded with its answer ([`ReadKind::BeginsAPath`]).
    /// [`crate::elab::Table::header_says`], asked by the display, for example so that a binder which cannot be written where it is shown goes under no spelling that
    /// [`ReadKind::Standing`] read at `seal`
    /// [`Recorder::a_print_broke`]
    /// [`Recorder::a_run_stopped_at`]
    /// [`Recorder::enabled`], for a group whose refusal may be kept if `may`.
    /// [`Recorder::for_words`], if a refusal may be kept.
    /// [`Recorder::lifts`]
    /// [`Recorder::printed`] of each of `all`, in one walk: what they share is gone through once.
    /// [`Recorder::seal`], which sorts all. Without `in_order` the reads of rows, items and instances are left unsorted and may repeat, since the module's list sorts them.
    /// `data`/`record` directly): `name` the item's kernel name, `hash` its interface or
    /// `Err`: hashing stopped, as at a body that is not loaded. That is felt, as a limit that no file states, since reads are missing.
    /// `Globals::name_taken(name)` — whether a kernel item of exactly that name exists —, the
    /// `name` as [`antt_text::show::Home::written`] gives it for a reader of `home`. Of an item of another module the question
    /// `None`: the module has no record pack, so nothing is looked up by key
    /// `reused` cannot: it is decoded from the record, and an `open` has no report.
    /// `X.c` choice rests on (antt-terms print.rs `con_name`, `Items::con_name_shared`). And record a
    /// A `Brought` read keeps every way in which the header lets the item be written, in their order: a saved text may hold a later one, where a
    /// A constructor that is printed is a read of its declaration, besides the fact of who shares its name.
    /// A fault for a test to plant: no read is found stale, so a record or a checked file is used whatever has become of what it read. That is
    /// A kernel term is being PRINTED into text that can reach the group's record (a note, a
    /// A limit stopped one run of the group, or the kernel's check of it. If a later run ends with nothing refused, the group has felt that limit: with more room the first run would have ended, and a tactic that goes by a count of steps
    /// A look-up goes through the instances in scope ([`ReadKind::Instances`]).
    /// A panic was caught where a print computes, and the print went on without that.
    /// A recorder that records ([`Recorder::default`] does not).
    /// A scope-level read of `name` whose interface record hashes to `rhash`.
    /// a tactic refused may become a record
    /// A term shared as a graph is walked once per node. `hashes`: `globals`' ([`crate::elab::Table::hashes`]).
    /// After the kernel has stopped at a limit, a later refusal of the group is kept only if a file states that limit.
    /// An eliminator over a `mutual` block is printed with the cases of every type of the block, and a constructor whose name others share
    /// and asked whether a path leads from the module to the item's
    /// And for every item of another module that it mentions, and every constructor of the file's own, record how the header of the file that the text is about, `home`, lets it
    /// Asked as a pattern reads a spelling, the header counts also where the group in hand binds it, but for a word that is only the first segment of a qualifier.
    /// be written: by its own name, behind a qualifier, or whole ([`Recorder::written`]).
    /// become reads here, the group's own sorts taken out of each "other declarations" set (what
    /// begins.
    /// body hash as `kind` says. `hash` is called only if this recorder records and does not have the read yet.
    /// declarations share the constructor's kernel name now — the fact the printer's `c` versus
    /// deduplicated and in a canonical order (by name, kind, hash). The constructor-sharing facts
    /// definitions', sorts', records', and its constructors' as "<first sort> <constructor>"),
    /// Each kind of node that holds an item of another module is a question how the file's header lets that item be written,
    /// file.
    /// for the rows on the shelves
    /// Forget the rows from `first` on: for a caller that cuts the table back to `first` (a failed
    /// goal): for every constructor it mentions, and every constructor of an eliminator's declaration, record which other data
    /// higher id is found, whichever was filled first.
    /// how much of that list has been read ([`crate::elab::Table::fills`])
    /// how the file's header lets it be written is recorded with its answer ([`ReadKind::Brought`]). The same is recorded for an
    /// install's rollback), so that an id given out again is not found under a dropped row's name.
    /// installs, so it can be relied on to say what came from the cache. A declaration report's
    /// Into `reads`, which holds none of `own`, goes what was marked. A symbol with a long bound that was read with all that it entails gives one read in place of those.
    /// is written behind its own type's name, `F.nil`. So the header is asked about each constructor's type, and not about the eliminated type alone: or a
    /// item's `Trace`, or a refused check's). The kernel says which items were read. `hashes` gives the hash of each, and has to see
    /// likewise, [`Recorder::begins_a_path`]
    /// may have given it another term.
    /// methods return at once and no group is keyed
    /// names of the OTHER data declarations with a constructor of that kernel name when it was
    /// No refusal of the group is kept from here on: for one, the kernel answered "different", which lists no reads, or stopped at a limit that no file states.
    /// Notes that the group's elaboration learned something of the table row of `g`. Only the id is kept:
    /// numeral if that declaration has the shape for it (`antt_text::copy::unary_shape`), and a
    /// of those items, the ones of which the display went on to ask whether a path leads to their modules ([`Recorder::out_of_reach`]), with
    /// of what was admitted for it. Not reads of `own` items, which may be withdrawn. After a stop at a limit that no file states, no refusal is kept.
    /// One kernel item read outside a kernel task (the elaborator reading `Globals::def`/
    /// one, with nothing refused ([`Recorder::limit_felt`])
    /// operator of the module's own, whose operator form hangs on the file's fixity lines, and for any own item in a host's term or in a text with named blocks.
    /// per constructor a printed term mentioned ("<first sort> <constructor>"), the first-sort
    /// per rank that conversion has looked at so far, the definitions of which it read it; become the group's
    /// printed ([`Recorder::printed`]); become [`ReadKind::ConShared`] reads at `seal`
    /// probes of names that are not the group's own, and the ranks that conversion looked at (`globals`: for the order in
    /// qualifier of its header, goes stale the moment an item `Nat.x` exists.
    /// question recorded with its answer ([`ReadKind::NameTaken`]).
    /// read of the constructor's own declaration: the copier shows successors on a zero as a
    /// recorded as [`Recorder::printed`] records it for a constructor in a printed term.
    /// Records how the header lets `name` be written, also for an own constructor: an edit of the header can make it share its name.
    /// reports the same read thousands of times per group from its inner loops, nearly always
    /// same under a larger byte budget or arena. `which`: the limit, so that a module above can be told which limit left this one without a
    /// saved print would go stale when `F` leaves the `use` line.
    /// Says whether `d` is new.
    /// signature ([`reuse::stands_by_its_signature`]). Of the other groups only one that
    /// so of a group's record ([`first_stale_read`]) and, in `session.rs`, of a checked file on both roads on which its reads are judged: in
    /// Take in the rows filled since the last time. Of two rows with one name the one with the
    /// term's hash has the constructor's name alone, which stays when the declaration gains a constructor.
    /// that a path which such a spelling hides is written behind `package.`. Recorded with its answer
    /// the answers
    /// The display would write the item `name` of another module by its whole name, or down from a qualifier for a module above the item's,
    /// The display's probe is recorded with its answer. And a read "is there a module `Nat`" that says NO, as a checked file has of a
    /// the display's questions of this group so far how the file's header lets an item be written ([`Recorder::written`]), with
    /// the display's questions of this group so far to the header ([`Recorder::header_says_to_show`]), with their answers
    /// The elaboration did something that depends on a limit's VALUE (steps, memory, or the stack that
    /// the exact-name probes of this group so far ([`Recorder::name_taken`]) with their answers
    /// The group has ended with nothing refused: it has felt the limits that stopped a run of it, if any did ([`Self::a_run_stopped_at`]).
    /// The group has put `name` into its task's layer. It is the group's own, admitted or not.
    /// the group itself declares is pinned by its key); so do the exact-name and module-name
    /// The group's reads, minus those of its OWN items (`own`: their kernel names — its
    /// the header brings or a declaration above declares, whether or not the text that is printed mentions the item, and so
    /// The kernel has refused a check of the group, or stopped it at a limit, and another run of the group may yet be admitted: what the check had read counts as read, and so does `before`, the traces
    /// The kernel reads of one task (a task's `Store::reads()`, an admitted
    /// The limit that the group has felt since it began, if any.
    /// the limit, if something in the current group's elaboration depended on HOW MUCH was left before
    /// the module gets a file in name only, so of an enabled recorder only the limits count
    /// The one that no file states comes first; it never ranks after the other.
    /// The probes behind them are always sorted: `what_it_read` goes through those of the header in that order.
    /// The question is a read of its own, under its own name, and holds while its answer stands.
    /// The recorder for what is looked at after a task, to word its refusal. Those are reads of a refusal that is kept, and of nothing else.
    /// the row may be the group's own and half made, and a hash taken now would stick
    /// The row with this stable name, among those taken in.
    /// The rows noted by [`Recorder::looked_at`] since the group began, by id.
    /// the rows that were set aside for all threads, and the first id of the table's own part
    /// the session and apart from it. What else a file is held to, such as the hashes of the tables that it took whole, is still asked. A test that holds a cached check to a fresh one must fail under it
    /// The symbol was assumed, so its interface and those of all that it entails were read.
    /// the symbols whose bounds were gone through
    /// the table rows that this group's elaboration has looked at so far ([`Recorder::looked_at`])
    /// the table's cells below this have been looked at
    /// their answers
    /// them all: call this while the task runs ([`antt_text::digest::Digests::in_task`]), or before anything that the
    /// This one, keeping no reads if `limits_alone`.
    /// those of them that were declared and not yet filled: looked at again once the table lists them as filled
    /// those that need not be, since a long bound that entails them was
    /// those that the list has and that were not filled where the table stood
    /// through the same `Arc` — before `seal` deduplicates by value
    /// to a share of the steps left. What such a group elaborates
    /// to is known for this run's limits alone. So it gets no record, and its module a file that serves this value of the limit alone, or none if no file states that limit
    /// trace names is withdrawn. A published symbol is to stand until the reads are sealed.
    /// variable hides the best.
    /// was left) and did not cost the group its admission. For instance, display tidying cut its budget
    /// What comes out does not go by the order of the reads.
    /// Whether a read of `d`'s interface is marked here, and not listed.
    /// whether a refusal of the group may be kept, so that [`Recorder::for_words`] records
    /// Whether another installed data declaration has a constructor of `c`'s kernel name. What a message writes for `c` goes by the answer, which is
    /// Whether the header brings a spelling is a question with its answer, and the read holds while the answer stands.
    /// whether the kernel admitted everything the group declared, or (`--allow-holes`) holds it by its
    /// whether the session did not elaborate the group but INSTALLED it from a record, wholly or
    /// Whether this recorder records, be it limits alone.
    /// whether this session records at all (it does when a cache directory is in use); when not, the recording
    /// whether what it elaborated to depended on how much was left before a limit
    /// which two definitions of one rank were admitted).
    /// with its answer. An item of the reader's own module is none.
    /// With its reads in order and each once, for whoever is handed the record ([`Recorder::seal_so`]).
    a_run_stopped_at: Felt,
    all
    all: impl Iterator<Item = &'t antt_terms::trace::Read>,
    all: Option<Arc<crate::elab::Common>>,
    assumed: crate::hash::Set<DefId>,
    below: Option<(Arc<crate::elab::Common>, u32)>,
    block: Option<crate::scope::ModuleId>,
    broke: RefCell<Vec<String>>,
    brought: Digest,
    brought_probes: RefCell<std::collections::BTreeMap<Arc<str>, Digest>>,
    by_name: crate::hash::Map<Arc<str>, crate::ast::GlobalId>,
    c: antt_terms::syntax::ConRef,
    clippy::disallowed_fields,
    clippy::disallowed_methods,
    con_shared_hash(&others)
    con_shared_now(globals, sort, con) == hash
    cons: RefCell<std::collections::BTreeMap<Arc<str>, std::collections::BTreeSet<Arc<str>>>>,
    enabled: bool,
    entailed: Marks,
    fills: (usize, u64),
    fn a_printed_constructor_is_a_read_of_its_declaration() {
    fn a_printed_eliminator_over_a_block_asks_how_each_constructors_own_type_is_written() {
    fn a_printed_item_of_another_module_is_a_question_to_the_header() {
    fn a_read_of_how_an_item_is_written_keeps_every_way() {
    fn a_read_that_no_module_has_the_name_goes_stale_when_a_module_arrives() {
    fn a_stop_of_the_kernel_at_the_stack_keeps_no_refusal() {
    fn all(&self) -> impl Iterator<Item = Limit> {
    fn as_a_pattern_reads_it_the_header_brings_what_the_group_binds_too() {
    fn bound(&self, hashes: DigestsOf<'_>, symbols: &mut SymbolsRead, d: DefId) {
    fn has_met(&mut self, long: Arc<Entailed>) {
    fn interface(&self, hashes: DigestsOf<'_>, symbols: &mut SymbolsRead, d: DefId) {
    fn keeps_reads(&self) -> bool {
    fn listed(
    fn lists(&self, hashes: DigestsOf<'_>, trace: &Trace) {
    fn marks(&mut self, d: DefId) -> bool {
    fn note(&self, which: Limit) {
    fn push(&self, r: Read) {
    fn whether_the_header_brings_a_spelling_is_a_read_that_holds_while_the_answer_stands() {
    for (name, row) in names {
    for (start, passes) in applied {
    for b in names {
    for it in all {
    for o in others {
    for r in reads.filter(|r| r.kind == ReadKind::Entails) {
    for text in home.texts(name) {
    for way in ways.iter().skip(1) {
    for_words: std::cell::OnceCell<Box<Recorder>>,
    g: crate::ast::GlobalId,
    g: crate::ast::GlobalId,
    globals: &antt_terms::Globals,
    globals: &antt_terms::Globals,
    globals: &antt_terms::Globals,
    globals: &antt_terms::Globals,
    globals: &antt_terms::Globals,
    h.finish()
    h.finish()
    h.finish()
    h.str(&crate::artifact::how_it_is_written(way));
    h.update(&(others.len() as u64).to_le_bytes());
    h.update(&[match way {
    h.update(&brought.0);
    h.update(b"antt brought, and out of reach 1");
    h.update(b"antt con-shared 1");
    h.update(b"antt instances 1");
    h.update(match operator {
    h.update(way.map_or(name.into(), |way| way.text(name)).as_bytes());
    h.update(written.as_bytes());
    hashes: DigestsOf<'_>,
    header_probes: RefCell<BTreeMap<OfTheHeader, BTreeMap<Arc<str>, bool>>>,
    hidden: Vec<crate::ast::GlobalId>,
    if let Some(fixity) = home.fixity(name) {
    if mounted != name {
    if name
    if NO_READ_IS_ASKED.get() {
    if shared {
    if written == name && plain {
    is_for_words: bool,
    let (hashes, mut met, mut all) = (table.hashes(globals), Marks::default(), Vec::new());
    let (mut reads, mut todo, mut met) = (Vec::new(), Vec::new(), crate::hash::Set::new());
    let applied = Vec::from_iter(home.ways.at_levels_to(name));
    let con = decl.cons.get(c.con as usize)?;
    let decl = globals.data(c.data)?;
    let gl = table.whether_it_waits_or_not(g);
    let gl = table.whether_it_waits_or_not(g);
    let hashes = table.hashes(globals);
    let iface_now = |name: &str| -> Option<Digest> {
    let mounted = home.mounts.in_a_mark(name);
    let mut before = names.next().map(|a| (a, place(a)))?;
    let mut h = antt_text::hash::Sha256::new();
    let mut h = antt_text::hash::Sha256::new();
    let mut h = antt_text::hash::Sha256::new();
    let mut h = antt_text::hash::Sha256::new();
    let mut names = names.split(' ');
    let mut others: Vec<Arc<str>> = globals
    let name: Arc<str> = format!("{} {}", decl.sorts[0].name, con.name).into();
    let one_way = ways.len() < 2;
    let operator = home.in_operator_form(name);
    let others = globals
    let others: Vec<&str> = others.iter().map(|s| &**s).collect();
    let plain = !operator && !shared && mounted == name && applied.is_empty();
    let shared = home.shares_with_the_header(name);
    let Some((sort, con)) = name.split_once(' ') else {
    let ways = home.ways_to(name, Some(name.len() as u32));
    let written = ways.first().map_or(name.into(), |way| way.text(name));
    lifted: RefCell<Vec<Arc<str>>>,
    limit_felt: Felt,
    limits_alone: bool,
    long: Vec<Arc<Entailed>>,
    lookup: &dyn Fn(&str) -> Option<crate::ast::GlobalId>,
    match gl.kernel {
    match gl.kernel {
    match yes {
    may_keep_a_refusal: Cell<bool>,
    name: &str,
    name_probes: RefCell<std::collections::BTreeMap<Arc<str>, bool>>,
    names: &str,
    names: impl Iterator<Item = (Arc<str>, Digest)>,
    None
    others.dedup();
    others.sort();
    own: impl Fn(ItemRef) -> bool,
    place: impl Fn(&str) -> Option<K>,
    project_probes: RefCell<std::collections::BTreeMap<Arc<str>, bool>>,
    pub admitted: bool,
    pub felt_the_limit: bool,
    pub fn a_run_stopped_at(&self, which: Limit) {
    pub fn begins_a_path(&self, table: &crate::elab::Table, word: &str) -> bool {
    pub fn catch_up(&mut self, table: &crate::elab::Table, globals: &antt_terms::Globals) {
    pub fn constructor_written(&self, home: &antt_text::show::Home, name: &str) {
    pub fn enabled() -> Recorder {
    pub fn felt_the_limit(&self) -> Option<Limit> {
    pub fn get(&self, name: &str) -> Option<crate::ast::GlobalId> {
    pub fn header_says_to_show(
    pub fn is_enabled(&self) -> bool {
    pub fn item(&self, name: &Arc<str>, kind: ReadKind, hash: impl FnOnce() -> Digest) {
    pub fn kernel(
    pub fn limit_felt(&self, which: Limit) {
    pub fn looked_at(&self, g: crate::ast::GlobalId) {
    pub fn name_taken(
    pub fn nothing_is_refused(&self) {
    pub fn out_of_reach(&self, name: &str, way: Option<&antt_text::show::Spelling>) {
    pub fn printed(
    pub fn rows_looked_at(&self) -> Vec<crate::ast::GlobalId> {
    pub fn scope(&self, name: Arc<str>, rhash: Digest) {
    pub fn seal(
    pub fn shares_its_name(
    pub fn truncate(&mut self, first: usize) {
    pub fn written<'n>(&self, home: &'n antt_text::show::Home, name: &'n str) -> &'n str {
    pub installed: bool,
    pub key: Option<Digest>,
    pub name: String,
    pub reads: Arc<[Read]>,
    pub(crate) fn a_print_broke(&self, what: String) {
    pub(crate) fn contains(&self, name: &str) -> bool {
    pub(crate) fn for_words(&self) -> &Recorder {
    pub(crate) fn has(&self, d: DefId) -> bool {
    pub(crate) fn in_order(mut self) -> GroupRecord {
    pub(crate) fn instances(&self, read: Read) {
    pub(crate) fn keep_no_refusal(&self) {
    pub(crate) fn keeping_a_refusal(may: bool) -> Recorder {
    pub(crate) fn keeps_limits_alone(&self) -> bool {
    pub(crate) fn lifts(&self, name: &Arc<str>) {
    pub(crate) fn mark(&mut self, d: DefId) -> bool {
    pub(crate) fn of(names: impl Iterator<Item = &'n str>) -> Few<'n> {
    pub(crate) fn of_limits_alone(self, limits_alone: bool) -> Recorder {
    pub(crate) fn printed_all(
    pub(crate) fn refused<'t>(
    pub(crate) fn seal_so(
    pub(crate) fn take_for_words(&mut self) -> Option<Recorder> {
    pub(crate) fn take_lifted(&self) -> Vec<Arc<str>> {
    pub(crate) fn take_what_broke(&self) -> Vec<String> {
    pub(crate) fn was_stopped_at(&self) -> Option<Limit> {
    pub(crate) static NO_READ_IS_ASKED: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
    r.kind == ReadKind::Brought && brought_hash(&r.name, home) != r.hash
    ranks: RefCell<std::collections::BTreeMap<u128, std::collections::BTreeSet<Arc<str>>>>,
    reach_probes: RefCell<std::collections::BTreeMap<Arc<str>, Option<antt_text::show::Spelling>>>,
    Read {
    read: Marks,
    reads.iter().find(|r| {
    reads.sort_unstable_by(|a, b| (&a.name, a.kind, a.hash.0).cmp(&(&b.name, b.kind, b.hash.0)));
    reads: &'r [Read],
    reads: impl Iterator<Item = &'r Read>,
    reads: RefCell<Vec<Read>>,
    reason = "the cache's own code: this is where reads are recorded, hashed and judged"
    rows: RefCell<crate::hash::Set<crate::ast::GlobalId>>,
    seen: RefCell<crate::hash::Set<(usize, ReadKind)>>,
    Some((name, others))
    symbols: RefCell<SymbolsRead>,
    table: &crate::elab::Table,
    table: &crate::elab::Table,
    table: &crate::elab::Table,
    table: &crate::elab::Table,
    Trace { reads }
    unfilled: std::collections::BTreeSet<crate::ast::GlobalId>,
    upto: usize,
    use antt_terms::globals::{DataName, DefBody};
    use antt_text::show::Spelling::Through;
    use crate::elab::KernelRef;
    use crate::elab::KernelRef;
    use crate::elab::OfTheHeader::{Brings, InAPattern};
    use crate::elab::{HeaderSays, OfTheHeader};
    use crate::records::ReadKind;
    use super::{Recorder, first_stale_read};
    way: Option<&antt_text::show::Spelling>,
    whole: Marks,
    {
    |d| {
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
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
    });
    };
    };
    }]);
#![allow(
#[cfg(test)]
#[cfg(test)]
#[derive(Clone, Debug)]
#[derive(Debug, Default)]
#[derive(Default, Debug)]
#[derive(Default, Debug)]
#[derive(Default, Debug)]
#[derive(Default, Debug)]
) -> Arc<str> {
) -> Digest {
) -> Option<&'r Read> {
) -> Option<(&str, &str)> {
) -> Option<(Arc<str>, std::collections::BTreeSet<Arc<str>>)> {
) -> Read {
) -> String {
) -> Trace {
) -> Vec<Read> {
)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//!
//!
//!
//!
//!    ([`crate::elab::seen::Seen::row`]: also one reached from a kernel id in a value or a term, or
//!    ([`Recorder::header_says_to_show`],
//!    (only those have records) every kernel name carries a dotted prefix, so for a binder with a bare name
//!    (What the group's report PRINTS hangs on the fixities too, also of an operator that the group does
//!    [`ReadKind::ConShared`]): the printer writes a constructor by its sort, `X.c`, exactly
//!    [`ReadKind::HeaderBrings`]), asked by the display rule that a binder which cannot be written where it is shown goes under no spelling that the
//!    [`ReadKind::NameTaken`]), asked by the display rule that no binder prints as a global's
//!    `derived_read` for a sort's derived-definition table, whose sort may come from an inferred
//!    changed fixity re-associates the group's uses, which changes its scoped tree and so its key.
//!    declaration is shaped like the natural numbers (`antt_text::copy::unary_shape`);
//!    declaration too ([`ReadKind::Iface`]): a closed term is shown as a numeral exactly when that
//!    evaluator's recorded accessors ([`crate::elab::seen::Seen::data_read`] and its siblings, and
//!    exact name and by the search for a free auxiliary name, with its answer — in a named module
//!    from another row), and kernel items read through `Globals::def/data/record` rather than the
//!    global's interface-record hash ([`ReadKind::Scope`]) — a constructor spelling's candidate
//!    has no name. The display's other questions to the header ([`OfTheHeader`]) are recorded in the same way;
//!    header brings, printed beside it or not, with its answer: a `use` line can come or go above a group
//!    line brought, in the key.);
//!    listed: the head of `elab/seen.rs`.
//!    module's checked file still has reads of that kind, of its header's qualifiers: `session/admit.rs`, `qualifier_like_a_module`);
//!    not write: those are kept in the [`ReadKind::Brought`] read's hash and, for a name that an `open`
//!    question that the kernel is asked beside them (`session/refining.rs`, `ask`);
//!    report's text depends on that set of other declarations. It depends on the constructor's own
//!    set needs no read of its own: the candidates' stable names are in the group's KEY; for how
//!    spells with a dot the display asks only if a binder in view has that very name: `LiveScope::concerns_a_binder`);
//!    that writes nothing of what the line brings, so that its key stays. So can a declaration that is not admitted, of which the kernel
//!    the answer is "no" and stays "no"; recorded so that the rule does not lean on that. (About a name that a print
//!    the group's own text is READ an operator's fixity needs no read of its own: a
//!    type rather than a name the group wrote). What can still read a row or an item with no read
//!    when another data declaration in view has a constructor of the same kernel name, so the
//!    which admitted items' interfaces and bodies they went through ([`ReadKind::Iface`], [`ReadKind::Body`]; [`ReadKind::Entails`] for many symbols at once);
//! 1. the names its SCOPING resolved (globals of this file or an import), each with that
//! 2. what the core's evaluator read (`Looks::has_read`), and the tasks that word what it found:
//! 3. the kernel traces of its items' ADMISSION tasks (each admitted item's `Trace`), and of each
//! 4. the elaborator's reads that bypass both of those: every table row that it looks at
//! 5. the constructors a term PRINTED into the group's report mentions ([`Recorder::printed`],
//! 6. each question "is there a kernel item named exactly N" ([`Recorder::name_taken`],
//! 7. (no group has one now: the display's question whether a module is named `N`, [`ReadKind::ModuleNamed`]. A
//! 8. each question "does a `use` line of the file's header bring `N`, or a declaration at or above the group declare it, admitted or not"
//! 9. each question "does the project let a path begin with `N`" ([`Recorder::begins_a_path`], [`ReadKind::BeginsAPath`]), with its answer.
//! [`key`], the group KEY. The reuse rule that consumes them is `reuse` and [`crate::session`]'s `Elaborating::admit`.
//! A group's read list is the union of eight sources, all funneled here:
//! A known gap: a derived `ap_c` is tidied out of a shown value with no read. The recorder only collects; `reuse` and the
//! afresh for every group before its record is consulted, and they are part of the scoped group
//! candidate set, whether a clause pattern is a variable or a constructor, how an operator
//! checks read of other declarations, with the hash of what was read — and, in
//! has the greater number, and of two of one module the newer; a solved implicit's term can depend on which).
//! key, or shows in one of its reads, or changes nothing its elaboration sees. One input is in
//! mention (the kernel's trace covers what a firing goes through); the rules that tidy a shown
//! neither as a hash: the ORDER of the definitions a group compares (of two, conversion unfolds first the one whose module
//! Per-declaration incrementality (docs/parallelism.md, the "Incrementality: content-addressed verifying traces" paragraph): the READ RECORDER — what one declaration group's scoping, elaboration and kernel
//! read when built: the clause simplifier's rules fire only on definitions the group's own terms
//! Reads of the group's OWN items are filtered out when the list is sealed (its later tasks read
//! sequence associates, what an `open`ed name projects from — the scope checker decides these
//! session decide, and crates/antt/tests/incremental_oracle.rs holds cached = fresh.
//! that they took from what the group read (`antt_text::digest::Digests::with_bound_names`).
//! The group has a read of the order of the definitions that conversion chose between ([`ReadKind::Standing`]),
//! The hashes of the items read are the cache's own, which cover the names of bound variables: a group's items and report hold names
//! the KEY hashes, so a declaration inserted, removed or renamed above a group either changes its
//! value record a read where they fire, except those for `ap_c` (a known gap, below).
//! What is NOT a read: which declaration a written name denotes, a constructor spelling's
//! what it just admitted or lifted). Directories the elaborator builds over EVERY derived family record no
//! whichever modules they are of. Its own definitions stand above all that it can read.
///
///
///
/// ([`crate::elab::Table::stable_name`] keeps the answer.)
/// ([`NameIndex::get`], after [`NameIndex::catch_up`]). Returns the
/// ([`Recorder::out_of_reach`]): `brought` ([`brought_hash`]), and the answer `way`; `None`: one does, and the item is written as it would be.
/// ([`with_what_lies_out_of_reach`]), or what the header said while a group bound one of its names anew.
/// (A test can switch it off, to see whether it would notice: [`NO_READ_IS_ASKED`].)
/// <constructor>", as [`stable_name`] names constructors) and the first-sort names of every
/// `BTreeSet`, so it iterates sorted, which [`con_shared_hash`] relies on). `None` for a
/// A [`ReadKind::Standing`] read holds while the definitions that it names still stand in its order: by rank, and within one
/// a deduplicated list when the group is done. The session makes one as each recorded group
/// A global's name that stays the same from run to run (ids do not): the kernel's,
/// a rejected `x` would hash there as the admitted `M.x` does.
/// A set of names, ordered by length first: a look-up compares text only with names of the same length.
/// A set of published definitions.
/// admit, the table's own, BARE. Cache keys and recorded reads go by [`row_name`], which
/// begins ([`Recorder::enabled`]) and takes it out whole at the group's end ([`Recorder::seal`]).
/// by name. The session's: carried across the modules of an import graph with the table (the checked
/// carries now.
/// constructor whose declaration is not installed (nothing printable then).
/// declarations share the constructor's name; a `NameTaken` read when a kernel item of that
/// differs for such a row. This one is for the export hash, where the bare name is meant: qualified,
/// exact name exists, or not, as recorded; a `ModuleNamed` read when some item's name begins
/// file and an entry begin an empty one, and take every row in again). Brought up to date when a
/// first read that fails, for the cache-debug line, or `None` when all hold.
/// form everywhere in the file, and with which fixity if it has one: the parentheses around an operand hang on the levels. And of which of the ways are the
/// groups or between modules, not while a group is being admitted.
/// hash to `hash`.
/// higher by this.
/// interface record is still to change: call it once the prelude is done, between top-level
/// is visible with the same interface-record hash; an `Iface`/`Body` read when the kernel has an
/// it was admitted, its reads.
/// item of that name with the same interface/body hash; a `ConShared` read when the same other
/// item's own. And of the path for its whole name, if its library is mounted at one.
/// kernel's item.
/// look-up is about to be made ([`NameIndex::catch_up`]), never from inside a task.
/// module-qualified (a constructor's with its declaration's first sort); for one the kernel did not
/// of one name nothing is asked.)
/// Of the definitions `names` (with a space between: a [`ReadKind::Standing`] read's), the first two neighbors that do not
/// OTHER installed data declaration that declares a constructor of the same kernel name (a
/// rank in the order of admission ([`out_of_order`]).
/// reuse rule: a `Scope` read holds when a global of that stable name
/// since a text may hold a later one where a variable hides the best. And of whether `home` lets it be used in operator
/// sort> <constructor>") still holds: the data declarations sharing its kernel name now, except
/// Stable name → row, over the whole table: the reuse rule's validity check looks recorded reads up
/// stand in that order by `place`, or of which one has no place. `None`: the read holds. (Such a read names two or more:
/// that answer is kept, for the recorder too. So no row that `lookup` can find may be one whose
/// The [`ReadKind::Instances`] read, in the parameters of `block` or elsewhere, of the instances that have these stable names and hashes of rows.
/// the constructor's own (which need not be installed: it may be the very group being judged),
/// The constructor-sharing fact for constructor `c` NOW: its stable name ("<first sort>
/// The hash a [`ReadKind::ConShared`] read carries for this (sorted) set of other declarations.
/// The hash of a read that holds the answer to a yes-or-no question.
/// The hash that a [`ReadKind::ConShared`] read of the constructor `con` of the declaration whose first sort is `sort`
/// the kernel did not admit, whose name is made here. A function of the table's rows and the
/// The name by which cache keys and recorded reads refer to a row: [`stable_name`], except for a row
/// The persisted vocabulary of reads is the record store's ([`crate::records`]).
/// The reads for which the [`ReadKind::Entails`] reads among `reads` stand. Each must still hold, or it panics.
/// The reads of items that are not `own` (those may be withdrawn). To assume an own symbol is to assume those of its bound.
/// The reads of ONE group, accumulated from every source above while it is elaborated; sealed into
/// The symbols with long bounds whose interfaces were read. The reads of what they entail are only marked, until it is known whether all of it was read ([`ReadKind::Entails`]).
/// Two limits: one that no checked file states, and one that a file states ([`Limit::is_stated_in_a_file`]). Of several, each is the one that a verdict goes by ([`Limit::rank`]).
/// What a [`ReadKind::Brought`] read of the item `name` keeps of the ways in which `home`'s header lets it be written, all of them in their order,
/// What a [`ReadKind::Brought`] read of the item `name` keeps where the display went on to ask whether a path leads to the item's module
/// What a panic says if a trace names an item that the hashes handed in with it cannot see ([`Recorder::kernel`]).
/// What one elaborated group leaves for the reuse rule: its name (for reports), its key, whether
/// WHEN IT MAY BE CALLED. It asks [`crate::elab::Table::rhash`] of every row that `lookup` finds, and
/// Where a definition stands in the session, for [`out_of_order`]: conversion unfolds first, of two, the one that stands
/// Whether `r` is a [`ReadKind::Brought`] read that holds more than `home`'s header says now: the answer to the second question
/// Whether a [`ReadKind::ConShared`] read of the constructor with stable name `name` ("<first
/// Whether every recorded read still reads the same in THIS session — the validity half of the
/// with that name and a dot, or not, as recorded. `lookup` finds a global by stable name
const SEEN: &str = "internal error: a kernel read was listed for the cache after what it read had gone; this is a bug in antt, not in the file being checked: please report it";
fn brought_hash(name: &str, home: &antt_text::show::Home) -> Digest {
fn con_shared_fact(
fn con_shared_hash(others: &[&str]) -> Digest {
fn con_shared_holds(globals: &antt_terms::Globals, name: &str, hash: Digest) -> bool {
fn put_in_order(reads: &mut [Read]) {
fn taken_or_free(yes: bool) -> Digest {
fn with_what_lies_out_of_reach(
impl Felt {
impl GroupRecord {
impl Marks {
impl NameIndex {
impl Recorder {
impl SymbolsRead {
impl<'n> Few<'n> {
mod probe_tests {
pub fn first_stale_read<'r>(
pub fn out_of_order<K: PartialOrd>(
pub fn stable_name(
pub fn standing_in(globals: &antt_terms::Globals) -> impl Fn(&str) -> Option<(u128, u32)> + '_ {
pub mod key;
pub mod reuse;
pub mod row;
pub struct GroupRecord {
pub struct NameIndex {
pub struct Recorder {
pub use crate::records::{Read, ReadKind};
pub(crate) fn asked_what_lies_out_of_reach(r: &Read, home: &antt_text::show::Home) -> bool {
pub(crate) fn con_shared_now(globals: &antt_terms::Globals, sort: &str, con: &str) -> Digest {
pub(crate) fn instances_read(
pub(crate) fn of_others<'t>(
pub(crate) fn one_by_one<'r>(
pub(crate) fn row_name(
pub(crate) struct Few<'n>(Vec<(usize, &'n str)>);
pub(crate) struct Marks(Vec<u64>);
struct Felt([Cell<Option<Limit>>; 2]);
struct SymbolsRead {
thread_local! {
use antt_terms::globals::ItemRef;
use antt_terms::syntax::DefId;
use antt_terms::trace::{ReadKind as KernelReadKind, Trace};
use antt_text::digest::{DigestsOf, Entailed};
use antt_text::hash::Digest;
use crate::elab::error::Limit;
use crate::elab::OfTheHeader;
use std::cell::{Cell, RefCell};
use std::collections::BTreeMap;
use std::sync::Arc;
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
