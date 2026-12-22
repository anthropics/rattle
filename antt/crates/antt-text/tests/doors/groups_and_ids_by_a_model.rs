

































                                    m.on_trust.insert(id);
                                .add_data(&plain(&format!("{name}·s"), vec![constant(&con)]))
                                .is_ok();
                                admitted += 1;
                                fresh().admit_trusted(TrustedAdmission::granted_by_the_user(), p)
                                if trusted {
                                live.last_mut().unwrap().push(con.clone());
                                live.last_mut().unwrap().push(format!("{name}·s"));
                                m.live.insert(id, s);
                                }
                            "  load item {s:?} -> {:?}",
                            (false, false) => break,
                            (g_, w) => self.fail(format!("load {s:?}: got {g_}, model said {w}")),
                            (true, true) => {
                            false
                            false => fresh().check(p).verdict,
                            got.as_ref().map_err(|e| e.kind)
                            if ok {
                            let con = format!("{name}{}", alphabet[r.below(alphabet.len())]);
                            let ok = g
                            queries.insert(con);
                            self.count("withdrawals that took items");
                            self.fail(format!("constructor {c} of {d:?} not found"));
                            true => {
                            }
                            }
                            }
                         tables (nodes, fields, level arguments, arguments), which only grow: \
                         {before:?} before the call, {after:?} after it"
                        "a one-shot call whose preparation panicked cut one of the arena's \
                        "groups kept"
                        "groups withdrawn"
                        "one-shot {s:?}: got {:?}, model said {want}",
                        ));
                        0 => g.add_definition(&name, &[], t1, t0).is_ok(),
                        1 => {
                        _ => g.add_record(&empty_record(&name)).is_ok(),
                        assert_eq!(id, foretold);
                        cons.push(b);
                        got.map_err(|e| e.kind)
                        if !g.cons_named(c).iter().any(|k| k.data == *d) {
                        if snap.live.len() < self.m.live.len() {
                        let got = match trusted {
                        let id = p.item();
                        let want = self.predict(&m, &s, trusted);
                        live.last_mut().unwrap().extend(top);
                        live.last_mut().unwrap().push(name.clone());
                        match (got.is_ok(), want) {
                        self.count("one-shot admitted");
                        self.fail("begin_group with an item outstanding was not refused".into());
                        self.fail("end_group was not refused".into());
                        self.fail(format!("data {d:?} {name} not found by its name"));
                        self.fail(format!("def {d:?} {s:?} not found by its name"));
                        self.fail(format!("record {x:?} not found by its name"));
                        self.log.push(format!(
                        self.m = snap;
                        self.m.live.insert(id, s);
                        self.m.live.insert(id, s);
                        || g.def(*d).map(|x| x.name.to_string()) != Some(s.name().into())
                        }
                        }
                        }
                        }
                        };
                    "cons_named({n}): {} vs model {cons_model}",
                    "judge of spent {i:?}: {:?}",
                    "load (trusted: {trusted}) of {} items",
                    "load checked"
                    "load on trust"
                    "name_heads_an_item({q:?}) = {}, model {model}",
                    "name_taken({n}) = {}, model {taken}",
                    "one-shot {s:?} -> {:?}",
                    "seed {seed}: {q:?} among {all:?}"
                    "submit {s:?} -> {:?}",
                    (Err(_), false) => self.count("one-shot refused"),
                    (got, want) => self.fail(format!(
                    (Ok(id), true) => {
                    )),
                    ));
                    .extend(dropped.map(|ty| FieldSig::Ext { name, ty }));
                    .fields
                    // (its id is spent: `check` holds that it names nothing from here on)
                    // a driver bug: refused, and nothing changes
                    assert_eq!(self.g.finish_checking(checking), usize::from(want));
                    assert_eq!(self.g.item_refs().collect::<Vec<_>>(), before);
                    drop(checking);
                    drop(f.g.begin_checking(&[&p]))
                    drop(f.one_shot(&s, handed))
                    false => self.pending.push((p, s)),
                    for (p, s) in items {
                    for c in cons {
                    g.begin_group();
                    g.cons_named(n).len()
                    g.end_group(keep);
                    g.name_heads_an_item(q)
                    g.name_heads_an_item(q),
                    g.name_taken(n)
                    got.as_ref().map_err(|e| e.kind)
                    got.as_ref().map_err(|e| e.kind)
                    if !keep {
                    if !matches!(g.lookup_data(name), Some(DataName::Sort(x)) if x.data == *d) {
                    if b != a {
                    if g.lookup(s.name()) != Some(*d)
                    if g.lookup_data(s.name()) != Some(DataName::Record(*x)) {
                    if keep {
                    if ok {
                    if r.is_ok() {
                    if r.is_ok() {
                    if want {
                    ItemRef::Data(x) => g.data(x).is_some(),
                    ItemRef::Def(d) => g.def(d).is_some(),
                    ItemRef::Record(x) => g.record(x).is_some(),
                    items.len()
                    let (t1, t0) = (ty_n(g.terms(), 1), ty_n(g.terms(), 0));
                    let b = CONS[r.below(CONS.len())].to_string();
                    let before = self.g.item_refs().collect::<Vec<_>>();
                    let fresh = || checking.worker(StackBudget::UNLIMITED);
                    let keep = r.chance(1, 2);
                    let ok = match r.below(3) {
                    let r = catch_unwind(AssertUnwindSafe(|| self.g.begin_group()));
                    let r = catch_unwind(AssertUnwindSafe(|| self.g.end_group(keep)));
                    let snap = self.groups.pop().unwrap();
                    let top = live.pop().unwrap();
                    live.push(vec![]);
                    model,
                    other.map(|j| j.is_some()).map_err(|e| e.kind)
                    self.begin_group();
                    self.count("load dropped");
                    self.count(if keep {
                    self.dropped_outstanding = true;
                    self.fail(format!(
                    self.fail(format!("alone {s:?}: got {got:?}, model said {want}"));
                    self.fail(format!("finish_checking installed {n}, model {admitted}"));
                    self.fail(format!("{i:?} mentions {m:?}, which is not there"));
                    self.g.end_group(keep);
                    self.kept_by_a_panic = false;
                    self.late.clear();
                    self.log.push("begin_group refused (outstanding)".into());
                    self.log.push("end_group refused".into());
                    self.log.push(format!("end_group({keep})"));
                    self.pending.clear();
                    tm: t,
                    true => self.late.push((p, s)),
                    ty: ty_n(ts, 2),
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
                    } else {
                    });
                    };
                "holds_only_prelude {} with {} items",
                "id {id:?} issued AGAIN, now for {s:?} (before: {:?})",
                "ids: the kernel has {rows:?} rows and issues {:?} next, model {:?}",
                "on trust: {} / {} vs model {on_trust}",
                &[],
                (ItemRef::Data(d), Spec::Data { name, cons }) => {
                (ItemRef::Def(d), _) => {
                (ItemRef::Record(x), _) => {
                )),
                ));
                ));
                ));
                ));
                ));
                ));
                );
                *e = (*e).max(*v);
                *self.stats.entry("load items installed").or_default() += n as u64;
                *stats.entry(*k).or_default() += *v;
                .any(|n| matches!(n.split_once('.'), Some((h, _)) if !h.is_empty() && h == q));
                .collect(),
                .collect();
                .count();
                .filter(|s| matches!(s, Spec::Data { cons, .. } if cons.iter().any(|c| c.as_str() == *n)))
                .flatten()
                .iter()
                .iter()
                .map(|_| alphabet[r.below(alphabet.len())])
                .map(|d| d.name.to_string())
                // (the end of a load spends every outstanding id)
                0 => {
                1 if live.len() > 1 => {
                _ => None,
                _ => None,
                _ => None,
                _ => unreachable!(),
                _ => {
                _ => {}
                assert_eq!(
                assert_eq!(p.item(), foretold);
                bad: r.chance(1, 4),
                data: ds[r.below(ds.len())],
                data: ds[r.below(ds.len())],
                Err(e) if e.kind == kind => *self.stats.entry("spent ids judged").or_default() += 1,
                f.a_record_too_wide(&mut r);
                f.m = snap;
                g.admitted_on_trust(),
                g.holds_only_prelude(),
                g.next_data_id(),
                g.trust_report().on_trust.len()
                Handed::Data(sig)
                Handed::Def(dropped.unwrap_or(ty), body)
                Handed::Record(sig)
                if !there {
                if (0..4).any(|k| after[k] < before[k]) {
                if got.is_ok() != want {
                if n != admitted {
                if op == 6 {
                if r.chance(1, 2) {
                if self.outstanding() {
                if self.outstanding() || self.groups.is_empty() {
                ItemRef::Data(d) => ds.push(d),
                ItemRef::Data(d) => Some(*d),
                ItemRef::Data(x) => (sort(ts, x, &[], &[]), ErrorKind::UnknownData),
                ItemRef::Data(x) => g.data(x).is_some(),
                ItemRef::Def(d) => (def_t(ts, d), ErrorKind::UnknownDefinition),
                ItemRef::Def(d) => g.def(d).is_some(),
                ItemRef::Def(d) if s.is_type1_def() => Some(*d),
                ItemRef::Def(d) if s.is_type1_def() => t1.push(d),
                ItemRef::Record(x) => (rec_t(ts, x), ErrorKind::UnknownData),
                ItemRef::Record(x) => g.record(x).is_some(),
                ItemRef::Record(x) => rs.push(x),
                ItemRef::Record(x) => Some(*x),
                let (p, s) = self.late.remove(0);
                let (p, s) = self.pending.remove(0);
                let (t1, ds, rs) = self.pending_ids();
                let (t1, ds, rs) = self.pending_ids();
                let (ty, body) = s.terms(ts);
                let a = CONS[r.below(CONS.len())].to_string();
                let after = self.g.terms().final_lengths();
                let before = self.g.terms().final_lengths();
                let checking = self.g.begin_checking(&[&p]);
                let checking = self.g.begin_checking(&refs);
                let e = stats.entry(*k).or_default();
                let foretold = self.foretell(&s);
                let foretold = self.foretell(&s);
                let got = checking.worker(StackBudget::UNLIMITED).check(p).verdict;
                let got = self.one_shot(&s, self.handed(&s, false));
                let handed = self.handed(&s, false);
                let handed = self.handed(&s, true);
                let handed = self.handed(&s, true);
                let id = p.item();
                let items: Vec<(PreparedItem, Spec)> = std::mem::take(&mut self.pending);
                let keep = r.chance(1, 2);
                let model = all.iter().any(|n| matches!(n.split_once('.'), Some((h, _)) if !h.is_empty() && h == q.as_str()));
                let mut admitted = 0;
                let mut cons = vec![a.clone()];
                let mut m = self.m.clone();
                let mut sig = empty_record(name);
                let mut sig = plain(name, cons.iter().map(|c| constant(c)).collect());
                let n = self.g.finish_checking(checking);
                let name = "x".to_string();
                let p = self.prepare(&s, self.handed(&s, false));
                let refs: Vec<&PreparedItem> = items.iter().map(|(p, _)| p).collect();
                let s = self.pick_spec(r, &[], &[], &[]);
                let s = self.pick_spec(r, &[], &[], &[]);
                let s = self.pick_spec(r, &[], &[], &[]);
                let s = self.pick_spec(r, &t1, &ds, &rs);
                let s = self.pick_spec(r, &t1, &ds, &rs);
                let there = match *m {
                let trusted = r.chance(1, 2);
                let want = self.predict(&self.m, &s, false);
                let want = self.predict(&self.m, &s, false);
                Limits::on(antt_terms::StackBudget::UNLIMITED).with_arena(smallest_arena()),
                match (got, want) {
                match self.kept_by_a_panic {
                name,
                name,
                name,
                name,
                name,
                None => self.g.add_assumed_definition(s.name(), &[], ty),
                None => self.g.prepare_assumed_definition(s.name(), &[], ty),
                other => self.fail(format!(
                out.extend(cons.iter().cloned());
                q.push(ch);
                queries.insert(q.clone());
                rec: rs[r.below(rs.len())],
                self.count(if trusted {
                self.ever.get(&id)
                self.fail(format!(
                self.fail(format!(
                self.fail(format!(
                self.fail(format!("spent {i:?} holds an item"));
                self.foretell(&s);
                self.foretell(&s);
                self.foretell(&s);
                self.kept_by_a_panic = false;
                self.kept_by_a_panic = true;
                self.kept_by_a_panic = true;
                self.late.clear();
                self.log.push(format!(
                self.log.push(format!(
                self.log.push(format!(
                self.log.push(format!("prepare {s:?} as {:?}", p.item()));
                self.m = m;
                self.m.live.len()
                self.next
                self.panics("load, after a panic", &s, |f| {
                self.panics("one-shot at its entry", &s, |f| {
                self.panics("one-shot, spoiled", &s, |f| drop(f.one_shot(&s, handed)));
                self.panics("prepare, spoiled", &s, |f| drop(f.prepare(&s, handed)));
                sig.cons[0]
                sig.fields.extend(dropped.map(|ty| ("f".to_string(), ty)));
                Some(b) => self.g.add_definition(s.name(), &[], ty, b),
                Some(b) => self.g.prepare_definition(s.name(), &[], ty, b),
                Spec::Data { name, cons }
                Statement::Holds {
                to: t1[r.below(t1.len())],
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
                } else {
                } else {
                } else {
                } else {
                });
                });
                });
                },
                };
            "M", "N", "Ö", "MM", "M-x", "Mé", "tail", "", "lead", "Prim", "Pri", "M.A", "é", "X",
            "R", "Mx",
            (0..12).for_each(|_| f.begin_group());
            ) {
            )),
            ));
            ));
            ));
            ));
            ..empty_record(s.name())
            .assumed
            .chain(extra_data.iter().copied())
            .chain(extra_rec.iter().copied())
            .chain(extra_type1.iter().copied())
            .collect();
            .collect();
            .collect();
            .collect();
            .collect();
            .collect();
            .collect();
            .collect();
            .copied()
            .count();
            .defs()
            .filter(|i| !matches!(i, ItemRef::Def(d) if g.is_prelude(*d)))
            .filter(|i| !self.m.live.contains_key(*i))
            .filter(|i| !self.pending.iter().any(|(p, _)| p.item() == **i))
            .filter(|i| self.m.live.contains_key(*i))
            .filter(|s| matches!(s, Spec::Assumed { .. }))
            .filter_map(|(k, s)| match k {
            .filter_map(|k| match k {
            .filter_map(|k| match k {
            .flatten()
            .item_refs()
            .iter()
            .iter()
            .iter()
            .m
            .map(ItemRef::Def),
            .map(|d| d.name.to_string())
            .map(|n| n.to_string())
            .map(|s| s.name().to_string())
            .on_trust
            .trust_report()
            // a `prepare_…` that panics: it keeps its id, and what is pending stays so
            // a load of everything pending
            // a load of the next item alone. Finished, it spends what else is outstanding; dropped, it installs nothing
            // a one-shot call while an item is outstanding: refused at its entry, and it keeps its candidate's id
            // a one-shot call whose preparation panics before its block is closed: the id is spent, and
            // no table of the arena is shorter after the call than before it
            // one-shot door
            // prepare
            // what was prepared after a call that panicked is refused where a load begins, as out of its place
            0 => Spec::Ty1 {
            0..=3 if !self.outstanding() => {
            1 if !t1.is_empty() => Spec::RefDef {
            10 | 11 => {
            12 | 13 => {
            14 if !self.outstanding() => {
            15 if !self.dropped_outstanding => {
            16 if self.outstanding() => {
            17 if !self.late.is_empty() => {
            2 if !ds.is_empty() => Spec::Point {
            3 if !rs.is_empty() => Spec::RecDef {
            4 if !ds.is_empty() => Spec::Assumed {
            4 | 5 if !self.dropped_outstanding => {
            5 | 6 => {
            6 | 7 if !self.pending.is_empty() && !self.dropped_outstanding => {
            7 => Spec::Record { name },
            8 => self.abandon(),
            9 if !self.pending.is_empty() && !self.dropped_outstanding => {
            _ => (0, |n| ItemRef::Def(DefId(n))),
            _ => Spec::Ty1 { name, bad: false },
            _ => unreachable!(),
            _ => {
            _ => {}
            dropped_outstanding: false,
            ever: BTreeMap::new(),
            f.check();
            f.g.end_group(keep);
            f.step(&mut r);
            false => judged(Globals::on(antt_terms::StackBudget::UNLIMITED)),
            fields: vec![("f".to_string(), t0); smallest_arena().runs + 1],
            for ch in name.chars() {
            for m in g.mentions_of(i) {
            for q in &queries {
            g,
            g.defs()
            groups: vec![],
            Handed::Data(sig) => PreparedItem::Data(self.g.prepare_data(sig)),
            Handed::Data(sig) => self.g.add_data(&sig).map(ItemRef::Data),
            Handed::Def(ty, body) => match body {
            Handed::Def(ty, body) => PreparedItem::Def(match body {
            Handed::Record(sig) => PreparedItem::Record(self.g.prepare_record(&sig)),
            Handed::Record(sig) => self.g.add_record(&sig).map(ItemRef::Record),
            if !keep {
            if *k == "deepest group" {
            if g.cons_named(n).len() != cons_model {
            if g.name_heads_an_item(q) != model {
            if g.name_taken(n) != taken {
            if let Spec::Data { cons, .. } = s {
            if small && step == 35 {
            if there {
            issued: HashSet::new(),
            kept_by_a_panic: false,
            late: vec![],
            let (t, kind) = match i {
            let _region = ts.scratch();
            let all: Vec<&String> = live.iter().flatten().collect();
            let cons_model: usize = (self.m.live.values())
            let keep = r.chance(1, 2);
            let len = 1 + r.below(5);
            let model = names
            let mut q = String::new();
            let name: String = (0..len)
            let snap = f.groups.pop().unwrap();
            let taken = names.iter().any(|x| x.as_str() == *n);
            let there = match i {
            let ts = g.terms();
            level: Level::constant(1),
            log: vec![],
            m: Model::default(),
            match (id, s) {
            match g.judge(
            match p.item() {
            match r.below(6) {
            name: "Wide".into(),
            next: [prelude_names.len() as u32, 0, 0],
            out.push(s.name().to_string());
            pending: vec![],
            prelude_names,
            queries.insert(name.clone());
            return false;
            self.fail(format!(
            self.fail(format!(
            self.fail(format!(
            self.fail(format!(
            self.fail(format!("assumed {got_assumed:?} vs model {assumed:?}"));
            self.fail(format!("items: kernel {got:?}, model {want:?}"));
            self.fail(format!("mentions_cover_traces: {e}"));
            self.fail(format!("{what}: there was no panic"));
            self.foretell(&s);
            self.foretell(&s);
            self.kept_by_a_panic = true;
            self.panics("one-shot, too wide", &s, |f| drop(f.g.add_record(&wide)));
            self.panics("prepare, too wide", &s, |f| drop(f.g.prepare_record(&wide)));
            Spec::Assumed { data, .. } => (sort(ts, *data, &[], &[]), None),
            Spec::Data { .. } => (1, |n| ItemRef::Data(DataId(n))),
            Spec::Data { .. } | Spec::Record { .. } => true,
            Spec::Data { name, cons } => {
            Spec::Point { data, .. } => (sort(ts, *data, &[], &[]), Some(point(ts, *data, 0, &[]))),
            Spec::Point { data, .. } | Spec::Assumed { data, .. } => live(ItemRef::Data(*data)),
            Spec::RecDef { rec, .. } => (ty_n(ts, 0), Some(rec_t(ts, *rec))),
            Spec::RecDef { rec, .. } => live(ItemRef::Record(*rec)),
            Spec::Record { .. } => (2, |n| ItemRef::Record(RecordId(n))),
            Spec::Record { name } => {
            Spec::RefDef { to, .. } => (ty_n(ts, 1), Some(def_t(ts, *to))),
            Spec::RefDef { to, .. } => live(ItemRef::Def(*to)),
            Spec::Ty1 { bad, .. } => trusted || !bad,
            Spec::Ty1 { bad: false, .. } => (ty_n(ts, 1), Some(ty_n(ts, 0))),
            Spec::Ty1 { bad: true, .. } => (ty_n(ts, 0), Some(ty_n(ts, 0))),
            Spec::Ty1 { name, .. }
            stats: BTreeMap::new(),
            total += 1;
            true => judged(Globals::with_limits(
            ty_n(ts, 0)
            | Spec::Assumed { name, .. }
            | Spec::Data { name, .. }
            | Spec::Point { name, .. }
            | Spec::RecDef { name, .. }
            | Spec::Record { name } => name,
            | Spec::RefDef { name, .. }
            || (!self.outstanding() && rows != self.next)
            || (0..3).any(|k| rows[k] > self.next[k])
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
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
            })
            }),
            },
            },
            },
            },
            },
            };
            };
        !self.pending.is_empty() || self.dropped_outstanding || self.kept_by_a_panic
        "A", "B", ".", "é", "-", "/", "ℕ", "a", "0", " ", "\u{7f}", "Z",
        "load dropped",
        "load, after a panic",
        "one-shot admitted",
        "one-shot at its entry",
        "one-shot refused",
        "one-shot, spoiled",
        "prepare, spoiled",
        "spent ids judged",
        &self,
        (self.next() % n as u64) as usize
        (t1, ds, rs)
        *deepest = (*deepest).max(depth);
        *self.stats.entry(what).or_default() += 1;
        // close everything
        // every spent id names nothing, by judge
        // mentions of what is there are there
        // names
        // nothing prepared: the prelude alone iff the model holds nothing
        // the heads
        // the ids: what is issued next, and a row for each id that is no longer outstanding
        // the items
        // trust
        ] {
        ];
        assert!(stats.get(met).is_some_and(|&n| n > 100), "{met}: {stats:?}");
        assert!(stats.get(met).is_some_and(|&n| n > 50), "{met}: {stats:?}");
        bad: bool,
        cons: Vec<String>,
        data: DataId,
        data: DataId,
        extra_data: &[DataId],
        extra_rec: &[RecordId],
        extra_type1: &[DefId],
        f.abandon();
        for (id, s) in &self.m.live {
        for (k, v) in &f.stats {
        for (p, s) in &self.pending {
        for _ in 0..40 {
        for i in g.item_refs() {
        for i in spent {
        for n in NAMES.iter().chain(CONS.iter()) {
        for q in [
        for s in m.live.values() {
        for step in 0..70 {
        foretold
        Fuzz {
        if !self.issued.insert(id) {
        if !self.outstanding() && g.holds_only_prelude() != self.m.live.is_empty() {
        if catch_unwind(AssertUnwindSafe(|| call(self))).is_ok() {
        if g.admitted_on_trust() != on_trust || g.trust_report().on_trust.len() != on_trust {
        if g.next_data_id() != DataId(self.next[1])
        if got != want {
        if got_assumed != assumed {
        if let Err(e) = g.mentions_cover_traces() {
        if names.iter().any(|n| n == s.name()) {
        if r.chance(1, 2) {
        if seed.is_multiple_of(3) {
        let (kind, id): (usize, fn(u32) -> ItemRef) = match s {
        let (mut t1, mut ds, mut rs) = (vec![], vec![], vec![]);
        let assumed: BTreeSet<String> = (self.m.live.values())
        let deepest = self.stats.entry("deepest group").or_default();
        let depth = self.groups.len() as u64;
        let dropped = spoiled.then(|| {
        let ds: Vec<DataId> = (self.ever.keys())
        let foretold = id(self.next[kind]);
        let g = &self.g;
        let got: BTreeSet<ItemRef> = g
        let got_assumed: BTreeSet<String> = g
        let live = |r: ItemRef| m.live.contains_key(&r);
        let mut f = Fuzz::new(match small {
        let mut g = judged(Globals::on(antt_terms::StackBudget::UNLIMITED));
        let mut live: Vec<Vec<String>> = vec![
        let mut out = self.prelude_names.clone();
        let mut queries: BTreeSet<String> = BTreeSet::new();
        let mut r = Rng(seed.wrapping_mul(0x2545_F491_4F6C_DD1D) | 1);
        let mut r = Rng(seed.wrapping_mul(0x9E37_79B9_7F4A_7C15) | 1);
        let mut x = self.0;
        let name = NAMES[r.below(NAMES.len())].to_string();
        let names = self.live_names(&self.m);
        let names = self.live_names(m);
        let on_trust = self
        let op = r.below(18);
        let prelude_names: Vec<String> = g
        let rows = [g.defs().len(), g.datas().len(), g.records().len()].map(|n| n as u32);
        let rs: Vec<RecordId> = (self.ever.keys())
        let s = Spec::Record {
        let small = seed.is_multiple_of(2);
        let spent: Vec<ItemRef> = (self.issued.iter())
        let t0 = ty_n(self.g.terms(), 0);
        let t1: Vec<DefId> = (self.ever.iter())
        let ts = self.g.terms();
        let want: BTreeSet<ItemRef> = self.m.live.keys().copied().collect();
        let wide = RecordSig {
        match handed {
        match handed {
        match op {
        match r.below(8) {
        match s {
        match s {
        match self {
        match self {
        matches!(self, Spec::Ty1 { bad: false, .. } | Spec::RefDef { .. })
        name: String,
        name: String,
        name: String,
        name: String,
        name: String,
        name: String,
        name: String,
        out
        panic!("{what}\n--- ops:\n{}", self.log.join("\n"));
        r: &mut Rng,
        rec: RecordId,
        self.0 = x;
        self.abandon();
        self.check();
        self.check();
        self.count(what);
        self.dropped_outstanding = false;
        self.ever.insert(id, s.clone());
        self.g.abandon_prepared();
        self.g.begin_group();
        self.groups.push(self.m.clone());
        self.kept_by_a_panic = false;
        self.late.clear();
        self.log.push("abandon".into());
        self.log.push("begin_group".into());
        self.log.push(format!("{what}: {s:?}"));
        self.next() % of < k
        self.next[kind] += 1;
        self.note_issued(foretold, s);
        self.pending.clear();
        to: DefId,
        while !f.groups.is_empty() {
        x
        x ^= x << 13;
        x ^= x << 17;
        x ^= x >> 7;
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
        } else {
        });
        });
        };
        };
        };
    "M.A", "M.B", "N.D", "R", "M.R2", "X", "Ö.y", "MM.z", "M-x.q", "Mé.w", ".lead", "tail.",
    ) -> Spec {
    /// (ty, body) for a definition
    /// \`name : D = c\` (first constructor)
    /// \`name : D\`, no body
    /// \`name : Type 0 = R\`
    /// \`name : Type 1 = d\` for a Type-1 definition d
    /// \`name : Type 1 = Type 0\`, or (bad) \`name : Type 0 = Type 0\`
    /// `call`, which is made for the candidate `s`, has to panic. It is counted under `what`.
    /// a call that panicked keeps an id, which no item has
    /// a load was dropped unfinished: its item's id is outstanding
    /// after the record's block is closed, so this panics later than a spoiled candidate does.
    /// definition's type or as the type of one more field, and every call that prepares it panics.
    /// every id ever issued, with the spec it was issued for
    /// Every name a live item bears (the prelude's, definitions', sorts', records', constructors').
    /// holds, by a one-shot call or by `prepare_record`, and requires a panic. The fields are written
    /// In a session with the smallest arena: abandons what is outstanding (so that a one-shot call is not
    /// installed items: id -> spec
    /// It is issued with that, whatever becomes of the candidate.
    /// its type, and its body if it has one
    /// prepared after a call that panicked and kept its id: these can be submitted nowhere
    /// refused at its entry), then hands the kernel a record with one field more than the table of fields
    /// The candidate `s`. A `spoiled` one holds a handle of a scratch region that has been dropped, as the
    /// The id that a candidate `s` gets if it is prepared now, by the caller or inside a one-shot call.
    /// the id that the next definition, data declaration and record gets
    /// Whether \`s\` would be admitted given \`m\` (\`trusted\`: scope and names only).
    ] {
    ];
    ArenaCapacity::with_nodes(0)
    assert!(g.holds_only_prelude());
    assert_eq!(g.records().len(), 1);
    Assumed {
    Data {
    Data(DataSig),
    Def(TmId, Option<TmId>),
    dropped_outstanding: bool,
    eprintln!("ZZ steps {total}; {stats:?}");
    ever: BTreeMap<ItemRef, Spec>,
    fn a_record_too_wide(&mut self, r: &mut Rng) {
    fn abandon(&mut self) {
    fn begin_group(&mut self) {
    fn below(&mut self, n: usize) -> usize {
    fn chance(&mut self, k: u64, of: u64) -> bool {
    fn check(&mut self) {
    fn count(&mut self, what: &'static str) {
    fn fail(&self, what: String) -> ! {
    fn foretell(&mut self, s: &Spec) -> ItemRef {
    fn handed(&self, s: &Spec, spoiled: bool) -> Handed {
    fn is_type1_def(&self) -> bool {
    fn live_names(&self, m: &Model) -> Vec<String> {
    fn name(&self) -> &str {
    fn new(g: Globals) -> Fuzz {
    fn next(&mut self) -> u64 {
    fn note_issued(&mut self, id: ItemRef, s: &Spec) {
    fn one_shot(&mut self, s: &Spec, handed: Handed) -> Result<ItemRef, antt_terms::Error> {
    fn outstanding(&self) -> bool {
    fn panics(&mut self, what: &'static str, s: &Spec, call: impl FnOnce(&mut Fuzz)) {
    fn pending_ids(&self) -> (Vec<DefId>, Vec<DataId>, Vec<RecordId>) {
    fn pick_spec(
    fn predict(&self, m: &Model, s: &Spec, trusted: bool) -> bool {
    fn prepare(&mut self, s: &Spec, handed: Handed) -> PreparedItem {
    fn step(&mut self, r: &mut Rng) {
    fn terms(&self, ts: &Terms) -> (TmId, Option<TmId>) {
    for met in [
    for met in ["one-shot, too wide", "prepare, too wide"] {
    for seed in 1..=300u64 {
    for seed in 1..=400u64 {
    g.abandon_prepared();
    g.begin_group();
    g.end_group(false);
    g: Globals,
    groups: Vec<Model>,
    issued: HashSet<ItemRef>,
    kept_by_a_panic: bool,
    late: Vec<(PreparedItem, Spec)>,
    let (t1, t0) = (ty_n(g.terms(), 1), ty_n(g.terms(), 0));
    let _ = g.mentions_of(ItemRef::Def(a));
    let _ = g.prepare_record(&empty_record("W"));
    let a = g.add_definition("A", &[], t1, t0).unwrap();
    let alphabet = [
    let mut g = judged(Globals::on(antt_terms::StackBudget::UNLIMITED));
    let mut g = judged(Globals::on(antt_terms::StackBudget::UNLIMITED));
    let mut stats: BTreeMap<&'static str, u64> = BTreeMap::new();
    let mut total = 0;
    live: BTreeMap<ItemRef, Spec>,
    log: Vec<String>,
    m: Model,
    next: [u32; 3],
    on_trust: BTreeSet<ItemRef>,
    pending: Vec<(PreparedItem, Spec)>,
    Point {
    prelude_names: Vec<String>,
    RecDef {
    Record {
    Record(RecordSig),
    RefDef {
    stats: BTreeMap<&'static str, u64>,
    ts.add(Tm::Def(d, levels(ts, &[])))
    ts.add(Tm::RecordTy(r, levels(ts, &[])))
    Ty1 {
    universe(ts, Level::constant(n))
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    },
    },
    },
    },
    },
    },
    },
#[derive(Clone, Debug)]
#[derive(Default, Clone)]
#[should_panic(expected = "no item is held under id #")]
#[test]
#[test]
#[test]
#[test]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//!
//! `abandon_prepared`, loads that check, loads on trust and loads that are dropped unfinished,
//! `begin_group` and `end_group`, these two also where they must panic. After every call: which items are
//! caller can: each call that prepares one takes the next id of its kind, a one-shot call that refuses
//! installed, every name, the trust report, and that an id which was spent holds nothing, is refused
//! midway, hands the kernel a record too wide for it. Every third starts inside twelve nested groups.
//! one-shot call made while an item is outstanding: the id is outstanding with no item, what was prepared before it can
//! one-shot call whose preparation panics spends it. A `prepare_…` that panics keeps it, and so does a
//! Some calls are made to panic. Each takes the candidate's id all the same. A
//! still be submitted, and `abandon_prepared` or the end of a load spends it. Every second session has the smallest arena and,
//! The session's tables against a model, under random calls: the one-shot calls, `prepare_…`,
//! too.
//! where a term names it, and is not issued again. The model foretells the id of every candidate, as a
/// `holds_only_prelude` does not tell a spent id from one that was never issued: an empty row is no item.
/// A candidate as it is handed to the kernel.
/// name_heads_an_item against the first-segment model, over many names, with withdrawals.
/// The public `mentions_of` at a spent id: a panic, not an answer.
/// The smallest arena that a session can have: `with_nodes` raises 0 to its floor.
/// What an item is, for the model.
];
const CONS: [&str; 5] = ["c", "w", "M.c", "N.k", "é.c"];
const NAMES: [&str; 12] = [
enum Handed {
enum Spec {
fn a_spent_id_is_no_item_beyond_the_prelude() {
fn def_t(ts: &Terms, d: DefId) -> TmId {
fn groups_and_ids_by_a_model() {
fn rec_t(ts: &Terms, r: RecordId) -> TmId {
fn smallest_arena() -> ArenaCapacity {
fn the_heads_of_names_by_a_model() {
fn the_mentions_of_a_withdrawn_id_are_a_panic() {
fn ty_n(ts: &Terms, n: u32) -> TmId {
impl Fuzz {
impl Rng {
impl Spec {
struct Fuzz {
struct Model {
struct Rng(u64);
use antt_terms::data::{DataSig, FieldSig};
use antt_terms::globals::{DataName, ItemRef, PreparedItem, Statement};
use antt_terms::level::Level;
use antt_terms::record::RecordSig;
use antt_terms::store::Limits;
use antt_terms::syntax::{ArenaCapacity, DataId, DefId, RecordId, Terms, Tm, TmId};
use antt_terms::trust::TrustedAdmission;
use antt_terms::{ErrorKind, Globals, StackBudget};
use common::*;
use crate::common;
use crate::judged::judged;
use std::collections::{BTreeMap, BTreeSet, HashSet};
use std::panic::{AssertUnwindSafe, catch_unwind};
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
