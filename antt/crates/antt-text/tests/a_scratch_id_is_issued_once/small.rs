


























































                        (0..100).for_each(|_| ignore(sibling.add(Tm::I0)));
                        break;
                        drawing.store(true, Ordering::Relaxed);
                        let sibling = Terms::over(shared);
                    .expect("well typed");
                    .is_clean_under::<crate::judged::Decides>(),
                    .is_none_or(|last| (last.index() as usize) < place)
                    .last()
                    assert!(m.index() <= t.index(), "the numbers coincide");
                    clippy::mem_forget,
                    clippy::mem_forget,
                    if m == t {
                    let m = universe(here.terms(), 5);
                    reason = "the test asks what the kernel does after a leak"
                    reason = "the test asks what the kernel does after a leak"
                    std::hint::spin_loop();
                    while !done.load(Ordering::Relaxed) {
                    }
                    }
                !sealed,
                "a leak leaves the region {state}"
                "{what}"
                "{what}"
                #[expect(
                #[expect(
                )]
                )]
                .add_definition(&format!("h{k}.{i}"), &[], held[0], held[1])
                .expect("well typed");
                .map(|it| it.is_some())
                .push(if place == 6 { (t, ty) } else { (at_zero, t) });
                1,
                added
                assert_eq!(rows(&g), expected, "{what}");
                assert_eq!(universe(here.terms(), 1), handle, "the numbers coincide");
                clippy::mem_forget,
                doms: vec![],
                expected[kind] += usize::from(what_it_takes.starts_with(of_kind) || assumed);
                g.abandon_prepared();
                g.add_definition("earlier", &[], ty, body)
                g.finish_checking(checking);
                g.trust_report().is_clean_under::<crate::judged::Decides>(),
                here.trust_report()
                indices: vec![],
                indices: vec![],
                is_scratch(added),
                let (_, what_it_takes) = door.split_once('_').expect("a door's name");
                let [ty, body] = [1, 0].map(|n| universe(g.terms(), n));
                let _region = g.terms().scratch();
                let assumed = kind == 0 && what_it_takes.starts_with("assumed");
                let checking = g.begin_checking(&[]);
                let mine = here.terms().scratch();
                let mine = here.terms().scratch();
                loop {
                name: "X".into(),
                name: name.into(),
                panic!("not what was built")
                read(&ts, built.system);
                reason = "the test asks what the kernel does after a leak"
                region.seal();
                scope.spawn(|| {
                sort: 0,
                std::mem::forget(mine);
                std::mem::forget(mine);
                ts.add(Tm::App(universe(ts, 0), t))
                ts.add(Tm::I0);
                universe(&task, 0)
                universe(g.terms(), 0)
                vec![full_tree(ts, own, depth - 1), full_tree(ts, own, depth - 1)],
                while !drawing.load(Ordering::Relaxed) {
                }
                }
                });
            "judge, the term"
            "judge, the type"
            "keep, the type"
            "nodes, fields, level arguments, arguments"
            "{form}: {node:?}"
            "{terms_each} terms each: {spent}"
            #[expect(
            (None, None)
            (None, None)
            (sig.sorts[0].name, sig.cons[0].name) = ("Prepared".into(), "prepared".into());
            (Some(k), Some(k))
            (ts.written_index(finals[k]), other.written_index(finals[k])),
            (ts.written_index(ours[k]), other.written_index(theirs[k])),
            (ts.written_index(theirs[k]), other.written_index(ours[k])),
            ),
            );
            );
            );
            );
            )]
            ..
            .collect()
            .collect();
            .collect();
            .collect();
            .fields
            .flat_map(|r| r.join().unwrap())
            .into_iter()
            .map(|(k, hand)| s.spawn(move || work(k as u32, hand)))
            .map(|(now, before)| now - before)
            .map(|name| FieldSig::Rec {
            .push(recursive(vec![("d".to_string(), t)], vec![])),
            // (the sibling is told to stop even if the check panics: the scope waits for it)
            0 => (0, vec![]),
            [3, 2, 2, 4],
            [built.leaf, built.system].map(|t| ts.written_index(t)),
            [Some(0), Some(2)]
            _ => !is_scratch(ts.add(Tm::I0)),
            _ => (
            add(ts, built, if table == ArenaTable::Nodes { 7 } else { 8 });
            added.push(ts.add(Tm::I0));
            ArenaTable::Nodes => !ts.args(&[outside]).is_scratch(),
            assert!(
            assert!(
            assert!(
            assert!(is_scratch(handle));
            assert!(matches!(g.terms().get(stray), Tm::Type(_)));
            assert!(matches!(ts.get(built), Tm::Type(_)), "{whose}, {table:?}");
            assert!(place <= added[added.len() - 1].index() as usize);
            assert!(said.contains("open already"), "{said}");
            assert_eq!(
            assert_eq!(check(max_steps, beside_a_sibling), (true, steps));
            assert_eq!(g.next_data_id().0 as usize, expected[1], "{what}");
            assert_eq!(held(&g), before, "{what}");
            assert_eq!(rows(&g), expected, "{what}");
            assert_eq!(table_named(&*refusal), table, "{whose}");
            assert_eq!(ts.level(Level::constant(n)), l, "another hand's term");
            assert_eq!(ts.nodes_written() - at_first, added.len());
            Box::new(move |g, t| ignore(g.add_data(&data_holding(g, place, t)))),
            Box::new(move |g, t| ignore(g.prepare_data(data_holding(g, place, t)))),
            Box::new(move |g| ignore(g.add_definition("x", &[], ty, body).expect("well typed")))
            Box::new(|g| assert_eq!(g.finish_checking(checking), 1))
            Box::new(|g| g.discard_open_terms())
            Box::new(|g| ignore(g.bind_native_literals(literal(&[]).ext, SOME_SORT)))
            Box::new(|g| ignore(g.bind_native_op(literal(&[]).ext, 0, DefId(0))))
            Box::new(|g| loaded(g, PreparedItem::Data(prepared)))
            Box::new(|g| loaded(g, PreparedItem::Def(prepared)))
            Box::new(|g| loaded(g, PreparedItem::Record(prepared)))
            Box::new(|g| {
            call(&mut g);
            checked.verdict.expect("well typed");
            children[at] = t;
            con.boundary
            con.dims.push("i".into());
            con.fields.push(recursive(vec![], vec![t]));
            con.target_indices.push(t);
            con.target_indices.push(ty);
            con.target_indices.push(ty);
            cons: vec![constructor("leaf"), node, p],
            done.store(true, Ordering::Relaxed);
            drop(g.terms().scratch());
            drop(theirs);
            fills(&ts, whose);
            for (kind, of_kind) in ["def", "data", "record"].iter().enumerate() {
            for _ in 0..(i % 70) {
            format!("add_data, {name}"),
            format!("prepare_data, {name}"),
            format!("{node:?}").starts_with(&format!("{form}(")),
            g.abandon_prepared(); // (a `prepare_…` door that refuses keeps its id)
            goes_on(&mut g);
            goes_on(&mut here);
            goes_on(g);
            grown,
            here.abandon_prepared();
            here.judge(&[], Statement::Holds { ty, tm })
            if !BUILD_ON_WHAT_THEY_READ.contains(reader) {
            if beside_a_sibling {
            if door.starts_with("prepare") {
            if leak {
            if leak {
            if sealed {
            if used {
            ignore((0..n).fold(t, |t, _| ts.add(Tm::InS(t))))
            ignore(g.add_assumed_definition("x", &[], t))
            ignore(g.add_definition("x", &[], t, body))
            ignore(g.add_definition("x", &[], ty, t))
            ignore(g.add_record(&record_holding(false, t)))
            ignore(g.add_record(&record_holding(true, t)))
            ignore(g.prepare_assumed_definition("x", &[], t))
            ignore(g.prepare_definition("x", &[], t, body))
            ignore(g.prepare_definition("x", &[], ty, t))
            ignore(g.prepare_record(&record_holding(false, t)))
            ignore(g.prepare_record(&record_holding(true, t)))
            ignore(here.add_sealed_definition(cost, "o3", &[], t))
            ignore(here.keep(cost, ty_big, Some(t)))
            ignore(ts.args(&vec![t; n]))
            ignore(ts.fields(&vec![(ts.name("x"), t); n]))
            ignore(ts.level_args(&vec![constant(ts, 0); n]))
            indices,
            indices.push(("i".to_string(), t));
            indices.push(("i".to_string(), universe(ts, 1)));
            indices.push(("i".to_string(), universe(ts, 1)));
            keep(ts, region, &mut held);
            let (a, b) = (universe(ts, n), universe(ts, n));
            let (before, mut expected) = (held(&g), rows(&g));
            let (other, mut here) = two_hands(&mut g);
            let [ty, body] = [1, 0].map(|n| universe(g.terms(), n));
            let [ty, body] = [1, 0].map(|n| universe(g.terms(), n));
            let [ty, body] = [1, 0].map(|n| universe(g.terms(), n));
            let _region = ts.scratch();
            let _region = ts.scratch();
            let added = g.terms().add(Tm::I0);
            let at_zero = ts.add(Tm::CofEq(ts.add(Tm::Var(Ix(0))), ts.add(Tm::I0)));
            let body = ts.add(Tm::Lam(x, ts.add(Tm::Var(Ix(0)))));
            let body = universe(g.terms(), 0);
            let body = universe(g.terms(), 0);
            let built = universe(ts, 0); // (one of the eight nodes)
            let call = before_the_leak(&mut g);
            let check = || checking.worker(StackBudget::UNLIMITED).check(item);
            let checked = checking.worker(StackBudget::UNLIMITED).check(item);
            let checking = g.begin_checking(&[&item]);
            let field = universe(g.terms(), 0);
            let handle = universe(other.terms(), 0);
            let held = |g: &Globals| g.item_refs().collect::<Vec<_>>();
            let id = hand
            let item = PreparedItem::Def(g.prepare_definition("loaded", &[], ty, body));
            let mut children = vec![good; n];
            let mut g = session();
            let mut g = session();
            let mut g = session();
            let mut g = session();
            let mut held = [ty, body];
            let mut sig = data_holding(g, 2, field);
            let mut sig = record_holding(false, universe(g.terms(), 0));
            let n = k * 40 + i % 30;
            let outcome = catch_unwind(AssertUnwindSafe(check));
            let place = ts.len();
            let prepared = g.prepare_data(sig);
            let prepared = g.prepare_definition("prepared", &[], ty, body);
            let prepared = g.prepare_record(&sig);
            let refusal = outcome(|| add(ts, built, 1)).expect_err("no room");
            let region = g.terms().scratch();
            let region = hand.terms().scratch();
            let rows = |g: &Globals| [g.defs().len(), g.datas().len(), g.records().len()];
            let said = words(&*outcome(|| drop(g.terms().scratch())).expect_err("a second region"));
            let scratch_handle = if origin == "a task's arena" {
            let stray = leaked(&mut g);
            let stray = leaked(&mut g);
            let stray = universe(g.terms(), 0);
            let t = next.next().expect("enough");
            let t = ts.add(Tm::I0);
            let task = Terms::over(g.terms().shared());
            let theirs = other.terms().scratch();
            let Tm::Type(l) = ts.get(t) else {
            let ts = hand.terms();
            let ty = ts.add(Tm::Pi(x, a, b));
            let ty = universe(g.terms(), 1);
            let ty = universe(g.terms(), 1);
            let what = format!("add of {form} with the handle as child {at}, {state}");
            let what = format!("{door} after the guard of the {state} region was leaked");
            let what = format!("{door} after the guard of the {state} region was leaked");
            let what = format!("{door} on a hand, leak {leak}");
            let what = format!("{door}, given a handle of {origin}");
            let x = ts.name("x");
            level: Level::constant(1),
            level_names: vec![],
            mine.push((id, n));
            name: "a".into(),
            name: "X".into(),
            other.add(Tm::I1);
            outcome(|| holds(&here, t, ty_small)).is_err(),
            outcome(|| holds(&here, ty_big, t)).is_err(),
            outcome(|| ignore(here.keep(cost, t, Some(ty_small)))).is_err(),
            outcome.unwrap_or_else(|panic| std::panic::resume_unwind(panic))
            panic!("not what was built")
            params: vec![],
            read(&ts, live.system);
            read(&ts, outside.system);
            recovered(&mut g, stray, &what);
            recovered(&mut g, stray, &what);
            refused(&format!("{reader} {state}"), || read(&ts, inside.system));
            refused(&what("a child"), || ts.add(Tm::Lam(x, t)));
            refused(&what("a field"), || ts.fields(&[(x, t)]));
            refused(&what("a second child"), || {
            refused(&what("an argument"), || ts.args(&[t]));
            refused(&what, || call(&mut g, scratch_handle));
            refused(&what, || call(&mut g, stray));
            refused(&what, || call(&mut here, handle));
            refused(&what, || ts.add(node(x, &children)));
            refused_as_scratch(&format!("{reader} {state}"), || read(&ts, old.system));
            refused_as_scratch(what, || g.terms().get(stray));
            resource: Resource::TermArena(ArenaFull::Table { table, .. }),
            sig.name = "Prepared".into();
            sorts: vec![SortSig {
            spent <= 1 + 2 * (3 * terms_each).max(64),
            std::mem::forget(region);
            stray
            t
            Terms::over(ts.shared()).add(Tm::I0)
            ts.add(node)
            ts.add(Tm::Con(con, theirs.args))
            ts.add(Tm::I0)
            ts.add(Tm::RecTy(theirs.fields))
            ts.args(&[t]);
            ts.fields(&[(ts.name("x"), t)]);
            ts.get(built)
            ts.get(old)
            ts.level_args(&[constant(&ts, 0)]);
            ts.pathp(x, k[0], k[1], k[2])
            ty: t,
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
            });
            };
            };
            }],
        "a final run is left as it is"
        "after 100,000 final nodes and runs",
        "after 100,000 nodes and runs in its region",
        "in a sibling, its arena gone",
        "nodes, fields, level arguments, arguments"
        "SCRATCH handle",
        "SCRATCH handle",
        "SCRATCH handle",
        "the copies say and share what the originals did"
        "the handles given are rewritten"
        "the handles have gaps"
        "{:?}",
        &'static str,
        &b,
        &ts,
        &ts,
        ("a load of a data declaration", |g| {
        ("a load of a definition", |g| {
        ("a load of a record", |g| {
        ("abandon_prepared", |_| Box::new(|g| g.abandon_prepared())),
        ("add, a binder's name", Tm::Lam(theirs.name, live)),
        ("add, a field run", Tm::RecTy(their.fields)),
        ("add, a field's name", Tm::Proj(live, theirs.name)),
        ("add, a level", Tm::Type(theirs.level)),
        ("add, a level-argument run", Tm::Def(DefId(0), their.levels)),
        ("add, a literal", Tm::Lit(theirs.lit)),
        ("add, a term", Tm::The(live, their.leaf)),
        ("add, an argument run", Tm::Con(SOME_CON, their.args)),
        ("add_definition", |g| {
        ("begin_checking", |_| {
        ("bind_native_literals", |_| {
        ("bind_native_op", |_| {
        ("discard_open_terms", |_| {
        ("finish_checking", |g| {
        ("set_limits", |_| Box::new(|g| g.set_limits(g.limits()))),
        (0..terms_each).for_each(|_| ignore((a.add(Tm::I0), b.add(Tm::I0))));
        (ArenaTable::Args, short_runs, |ts, t, n| {
        (ArenaTable::Fields, short_runs, |ts, t, n| {
        (ArenaTable::LevelArgs, short_runs, |ts, _, n| {
        (ArenaTable::Nodes, few_nodes, |ts, t, n| {
        (here.keep(cost, ty_big, Some(ty_small))).expect("an honest body");
        (outcome.verdict.is_ok(), outcome.cost.steps)
        ));
        ));
        );
        );
        );
        );
        );
        );
        );
        );
        );
        );
        ..inside
        .collect();
        .map(|(now, before)| now - before)
        // (prepared under the default limit: deriving this declaration writes more terms than its check takes steps, since what is
        // (what is added is final with the region closed too: only a region in use refuses a second)
        // derived is no longer checked again in the task's own books)
        0 => params.push(("P".to_string(), t)),
        1 => {
        2 => con.fields.push(FieldSig::Ext {
        3 => con
        4 => {
        5 => {
        6 | 7 => {
        [copies[10], copies[11], copies[12]],
        [held[1], held[0], held[4]],
        [reached.len(), 2, 2, 3],
        _ => panic!("not a full table's refusal: {}", words(refusal)),
        _ => unreachable!(),
        added
        added.push(new.system);
        ArenaCapacity { nodes: 8, ..roomy },
        ArenaCapacity { runs: 8, ..roomy },
        args: ts.args(&[leaf, system]),
        args: ts.args(&[older.leaf, older.system]),
        arrow,
        assert!(
        assert!(
        assert!(
        assert!(
        assert!(
        assert!(!is_scratch(new.system));
        assert!(!new.args.is_scratch() && !new.fields.is_scratch() && !new.levels.is_scratch());
        assert!(g.trust_report().is_clean_under::<crate::judged::Decides>());
        assert!(matches!(ts.get(built), Tm::Sys(_)));
        assert!(said.contains("open already"), "{said}");
        assert!(said.contains("open already"), "{table:?}: {said}");
        assert!(still_sealed, "{table:?}");
        assert_eq!(
        assert_eq!(
        assert_eq!(
        assert_eq!(
        assert_eq!(
        assert_eq!([ts.len(), ts.nodes_written()], [lengths[0] + 3; 2]);
        assert_eq!([ts.len(), ts.nodes_written()], [lengths[0]; 2]);
        assert_eq!(is_scratch(ts.add(Tm::I0)), !sealed, "what is added to");
        assert_eq!(new.leaf.index() as usize, lengths[0]);
        assert_eq!(rendering(&ts, &[built.system]), said);
        assert_eq!(rendering(&ts, &[built]), said, "{table:?}");
        assert_eq!(rendering(&ts, &[new]), said);
        assert_eq!(table_named(&*refusal), table);
        assert_eq!(table_of(node), table, "{form}");
        assert_eq!(ts.arg_vec(built.args), [built.leaf, built.system]);
        assert_eq!(ts.field(built.fields, 1).1, built.system);
        assert_eq!(ts.final_lengths(), [0; 4], "{table:?}");
        assert_eq!(ts.level_arg(built.levels, 1), Level::constant(1));
        assert_eq!(ts.written_index(new.leaf), None);
        call(&mut g, final_handle);
        con: 0,
        con_1,
        con_2,
        cons: vec![con],
        data: DataId(0),
        def_1,
        def_2,
        doms,
        door("add_assumed_definition", |g, t| {
        door("add_definition, the body", |g, t| {
        door("add_definition, the type", |g, t| {
        door("add_record, a field's type", |g, t| {
        door("add_record, a parameter's type", |g, t| {
        door("prepare_assumed_definition", |g, t| {
        door("prepare_definition, the body", |g, t| {
        door("prepare_definition, the type", |g, t| {
        door("prepare_record, a field's type", |g, t| {
        door("prepare_record, a parameter's type", |g, t| {
        doors.push((
        doors.push((
        drop((a, b));
        drop(here);
        drop(other);
        drop(region);
        drop(region);
        fields: if as_parameter { vec![] } else { held },
        fields: ts.fields(&[(ts.name("a"), leaf), (ts.name("b"), system)]),
        fields: ts.fields(&[(ts.name("a"), older.leaf)]),
        fills(&Terms::over(ts.shared()), "a task's arena");
        first,
        fn(&mut Globals) -> Box<dyn FnOnce(&mut Globals)>,
        for (door, before_the_leak) in others {
        for (door, call) in &doors {
        for (origin, used) in origins.into_iter().flat_map(|o| [(o, false), (o, true)]) {
        for (reader, read) in READERS {
        for (reader, read) in READERS {
        for _ in 0..100_000 {
        for _ in 0..1_000 {
        for at in 0..n {
        for beside_a_sibling in [false, true, true, true] {
        for i in 0..300u32 {
        for leak in [false, true] {
        for t in [a, b] {
        for t in [theirs.leaf, theirs.system] {
        for whose in ["the first region", "the next region"] {
        g.add_definition("what-I-meant", &[], t1, meant)
        g.add_owing(cost, "owed", &[], ty_big).expect("owing");
        g.add_symbol(cost, "sym", top).expect("symbol");
        g.begin_group();
        g.discard_open_terms();
        g.finish_checking(checking);
        g.mentions_cover_traces().expect("whole");
        g.set_limits(session().limits().with_max_steps(max_steps));
        g.terms().settle();
        g.trust_report()
        g.trust_report().is_clean_under::<crate::judged::Decides>(),
        grown,
        here.begin(p);
        here.begin_group();
        here.discard_open_terms();
        here.end_group(false);
        here.fields(&[(theirs.name, live)])
        here.level_arg_id(their.levels, 0)
        here.with_level(theirs.level, |_| ())
        here.with_lit(theirs.lit, |_| ())
        if BUILD_ON_WHAT_THEY_READ.contains(reader) {
        if k.is_multiple_of(2) {
        ignore(ts.fold_cof(t, |_| Ok::<(), ()>(()), |_, (), ()| ()))
        ignore(ts.rebuild_free_vars::<()>(t, &mut |_, v, _, _| Ok(v)))
        indices,
        interned: 1 << 10,
        k[at] = t;
        k[at] = t;
        kept.install().expect("installed");
        leaf,
        leaf,
        let (a, b) = (Terms::over(ts.shared()), Terms::over(ts.shared()));
        let (con, subtrees) = match depth {
        let (drawing, done) = (AtomicBool::new(false), AtomicBool::new(false));
        let (mut added, at_first) = (Vec::<TmId>::new(), ts.nodes_written());
        let (mut node, mut p) = (constructor("node"), constructor("p"));
        let (other, mut here) = two_hands(&mut g);
        let (ts, own) = (g.terms(), g.next_data_id());
        let (ty_big, ty_small) = (universe(g.terms(), 1), universe(g.terms(), 0));
        let at = |call: &str| format!("{call} {state}");
        let at_zero = ts.add(Tm::CofEq(ts.add(Tm::Var(Ix(0))), ts.add(Tm::I0)));
        let built = sample(&ts).system;
        let checking = g.begin_checking(&[&item]);
        let def = g.def(id).expect("installed");
        let fills = |ts: &Terms, whose: &str| {
        let final_handle = universe(g.terms(), 0);
        let first = one_term_in(0);
        let grown: Vec<usize> = (ts.final_lengths().iter().zip(lengths))
        let holds = |here: &Globals, ty, tm| {
        let item = PreparedItem::Data(g.prepare_data(DataSig {
        let kept = here.done().expect("done");
        let leaked = |g: &mut Globals| {
        let lengths = ts.final_lengths();
        let mut g = crate::judged::judged(Globals::with_limits(session().limits()));
        let mut g = session();
        let mut g = session();
        let mut k = [good; 2];
        let mut k = [good; 3];
        let mut mine = Vec::new();
        let mut next = theirs.iter().copied();
        let mut shown = |here: &Globals| -> TmId {
        let new = sample(&ts);
        let outcome = std::thread::scope(|scope| {
        let outside = universe(&ts, 0);
        let p = g.promise().expect("free");
        let recovered = |g: &mut Globals, stray: TmId, what: &str| {
        let refusal = outcome(|| add(&ts, outside, 9)).expect_err("no room");
        let region = other.terms().scratch();
        let region = ts.scratch();
        let running: Vec<_> = (hands.into_iter().enumerate())
        let said = rendering(&ts, &[built]);
        let said = words(&*outcome(|| ignore(ts.scratch())).expect_err("a second region"));
        let said = words(&*outcome(|| ignore(ts.scratch())).expect_err("a second region"));
        let shared = g.terms().shared();
        let spent = spent_since(first);
        let still_sealed = match table {
        let t = shown(&here);
        let t = shown(&here);
        let t = shown(&here);
        let t = shown(&here);
        let t = shown(&here);
        let t = shown(&here);
        let theirs: Vec<TmId> = (0..32).map(|_| universe(other.terms(), 0)).collect();
        let Tm::Pi(_, a, b) = ts.get(def.ty) else {
        let top = g.terms().add(Tm::CofTop);
        let ts = Terms::with_capacity(capacity).expect("a tiny arena is reserved");
        let ts = Terms::with_capacity(capacity).expect("a tiny arena is reserved");
        let what = |w: &str| format!("{w}, {state}");
        let work = &work;
        level: Level::constant(2),
        level: Level::constant(2),
        level: task.level(Level::param(LevelParam(tag), 1)),
        level_names: vec![],
        level_names: vec![],
        levels: ts.level_args(&[constant(ts, 0), constant(ts, 1)]),
        listed.push(("DIRECT", form, node(x, &vec![s.leaf; n])));
        listed.push(("OVER_ARGS", form, node(ts.args(&vec![s.leaf; n]))));
        listed.push(("OVER_FIELDS", form, node(s.fields)));
        listed.push(("OVER_LEVELS", form, node(s.levels)));
        lit: task.lit(literal(&tag.to_le_bytes())).0,
        mine
        name: "R".into(),
        name: "r".into(),
        name: task.name(&format!("minted-{tag}")),
        no_node_is_built_over(&ts, old, &old_args, live, state);
        node.fields = (["l", "r"].into_iter())
        nodes: 64,
        nothing_is_built_on(&ts, old, live.leaf, state)
        of_a,
        of_b.sample,
        other => panic!("{other:?}"),
        ours[999].index() - ours[0].index() > 999,
        over_an_empty_run,
        over_the_final_run,
        p.boundary.push((at_zero, full_tree(ts, own, 10)));
        p.dims.push("i".into());
        params,
        params: if as_parameter { held.clone() } else { vec![] },
        read(&ts, old.system);
        read(here, own.system);
        record,
        record_type,
        refused("a final node over an empty run of the region", || {
        refused("add_owing", || ignore(here.add_owing(cost, "o2", &[], t)));
        refused("add_sealed", || {
        refused("add_symbol", || ignore(here.add_symbol(cost, "s2", t)));
        refused("keep, the body", || {
        refused(&at(form), || ts.add(node(run)));
        refused(&at(form), || ts.add(node(runs.fields)));
        refused(&at(form), || ts.add(node(runs.levels)));
        refused(&at(part), || here.add(node));
        refused(&format!("papp, part {at}, {state}"), || ts.papp(k[0], k[1]));
        refused(&format!("pathp, part {at}, {state}"), || {
        refused(&what("a run of arguments"), || ts.add(Tm::Sys(theirs.args)));
        refused(&what("a run of arguments"), || {
        refused(&what("a run of fields"), || ts.add(Tm::Rec(theirs.fields)));
        refused(&what("a run of fields"), || {
        refused_as_scratch("a handle of the region after the guard's end", || {
        refused_as_scratch("a handle of the region after the guard's end", || {
        refused_as_scratch(&at("arg"), || ts.arg(old.args, 1));
        refused_as_scratch(&at("arg_vec"), || ts.arg_vec(old.args));
        refused_as_scratch(&at("ext_app_parts"), || ts.ext_app_parts(old.args));
        refused_as_scratch(&at("field"), || ts.field(old.fields, 1));
        refused_as_scratch(&at("level_arg"), || ts.level_arg(old.levels, 1));
        refused_as_scratch(&at("level_arg_id"), || ts.level_arg_id(old.levels, 1));
        refused_saying(reads_say, &at(reader), || read(here, their.system));
        refuses_all_of(&task, late, own, state, "this arena sees");
        region.seal();
        region.seal();
        region.seal();
        rendering(&ts, &held),
        run_of(copies[8]),
        run_outside,
        running
        runs: 64,
        said,
        sample(&ts),
        sample(&ts),
        sample: sample(task),
        second,
        Some(ResourceLimitExceeded {
        sort: 0,
        sorts: vec![SortSig {
        system,
        theirs,
        theirs,
        third,
        Tm::Con(_, run) => run,
        Tm::Con(SOME_CON, no_args),
        Tm::Def(DefId(0), no_levels),
        Tm::RecTy(no_fields),
        ts.add(node(good.fields));
        ts.add(node(good.levels));
        ts.add(node(good_run));
        ts.add(node(x, &vec![good; n]));
        ts.add(node);
        ts.add(Tm::Con(ConRef { data: own, con }, ts.args(&subtrees)))
        ts.add(Tm::Con(SOME_CON, args))
        ts.add(Tm::Con(SOME_CON, args)),
        ts.add(Tm::Con(SOME_CON, run)),
        ts.add(Tm::Con(SOME_CON, run)),
        ts.add(Tm::Def(DefId(0), levels))
        ts.add(Tm::Def(DefId(0), levels)),
        ts.add(Tm::Def(DefId(0), levels)),
        ts.add(Tm::Def(DefId(1), levels)),
        ts.add(Tm::RecTy(fields))
        ts.add(Tm::RecTy(fields)),
        ts.arg(built.args, 0)
        ts.arg(live.args, 1);
        ts.arg_vec(live.args);
        ts.field(live.fields, 1);
        ts.fields(&[(x, good), (x, t)])
        ts.for_each_reachable(&[t], |_, _| ())
        ts.get(built.system)
        ts.level_arg(live.levels, 1);
        ts.level_arg_id(live.levels, 1);
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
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
        }) => *table,
        }));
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
        }),
        }),
        }),
        }),
        });
        });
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
        }],
    "a face's cofibration",
    "a face's term",
    "a field's type",
    "a parameter's type",
    "a recursive field's domain",
    "a recursive field's index",
    "a target index",
    "an index's type",
    ("as_path_boundary", |ts, t| ignore(ts.as_path_boundary(t))),
    ("bdry_parts", |ts, t| ignore(ts.bdry_parts(t))),
    ("children", |ts, t| ignore(ts.children(t))),
    ("children_under", |ts, t| ignore(ts.children_under(t))),
    ("each_child", |ts, t| ts.each_child(t, &mut |_| ())),
    ("ext_cof_closed", |ts, t| ignore(ts.ext_cof_closed(t, 0))),
    ("ext_parts", |ts, t| ignore(ts.ext_parts(t))),
    ("fold_cof", |ts, t| {
    ("for_each_reachable", |ts, t| {
    ("get", |ts, t| ignore(ts.get(t))),
    ("map_shape", |ts, t| ignore(ts.map_shape(t, &mut |c, _| c))),
    ("rebuild_free_vars", |ts, t| {
    ("shape", |ts, t| ignore(ts.shape(t))),
    ("shift", |ts, t| ignore(ts.shift(t, 0, 1))),
    ("sys_parts", |ts, t| ignore(ts.sys_parts(t))),
    (1..1_000_000).for_each(|k| ignore(one_term_in(k)));
    (100..600).for_each(|tag| ignore(mint(&ts, tag)));
    (g.add_data(&data_holding(g, 2, field))).expect("an honest data declaration is admitted");
    (g.add_definition("honest", &[], held[0], held[1])).expect("an honest definition is admitted");
    (g.add_record(&record_holding(false, field))).expect("an honest record is admitted");
    (g.hand(), g.hand())
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    ); // one run twice
    // (a limit that the check meets if it is charged a tenth more)
    // (given out of their order, and one of them twice)
    // (what the driver interns is final whether or not its region is open)
    // a final term and a final run, which the copied terms name and which are left alone
    // and the final tables grew by the nodes and the three scratch runs that were reached, no more
    // and the task's arena still reads them
    // one run stays one run
    // the calls that are given no term to build on: each is run on what was made before the leak
    /// `[⊤ ↦ Type 0]`: a node that every reader in [`READERS`] answers for
    /// `a: Type 0; b: [⊤ ↦ Type 0]`
    /// `Type 0, [⊤ ↦ Type 0]`
    /// `Type 0`
    /// `{0, 1}`
    [
    ]
    ];
    ];
    ];
    ];
    ];
    ];
    ArenaCapacity, ArenaFull, ArenaTable, Args, ConRef, DataId, DefId, Fields, Ix, LevelArgs,
    args: Args,
    assert!(
    assert!(
    assert!(admitted);
    assert!(built.args.is_scratch() && built.fields.is_scratch() && built.levels.is_scratch());
    assert!(g.trust_report().is_clean_under::<crate::judged::Decides>());
    assert!(held.iter().all(|&t| ts.children(t).is_empty()));
    assert!(matches!(task.get(theirs.sample.system), Tm::Sys(_)));
    assert!(matches!(ts.get(held[0]), Tm::Sys(_)));
    assert!(matches!(ts.get(held[0]), Tm::Sys(_)));
    assert!(ours.iter().all(|&t| ts.written_index(t).is_none()));
    assert!(run_of(copies[9]).is_empty());
    assert!(said.contains("this is a task's arena"), "{said}");
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(copied, reached, "what is reached is copied, oldest first");
    assert_eq!(g.defs().len(), rows + 1, "the candidate's id is spent");
    assert_eq!(g.finish_checking(load), 1);
    assert_eq!(g.item_refs().count(), before, "something was installed");
    assert_eq!(held, [live, old]);
    assert_eq!(held[0], held[2]);
    assert_eq!(held[3], outside, "a final handle is left as it is");
    assert_eq!(mine.args, theirs.args, "the runs coincide");
    assert_eq!(mine.leaf, theirs.leaf, "the numbers coincide");
    assert_eq!(names.len(), listed.len(), "a form is listed twice");
    assert_eq!(newer.name_str(late.name), g.terms().name_str(late.name));
    assert_eq!(places, expected, "the copies are final, one after another");
    assert_eq!(rendering(&newer, &[late.sample.system]), said);
    assert_eq!(rendering(&ts, &held), before);
    assert_eq!(run_of(copies[2]), run_of(copies[3]));
    assert_eq!(spent_since(first), 1_000_000);
    assert_eq!(ts.arg_vec(args), vec![]);
    assert_eq!(ts.final_lengths(), lengths);
    assert_eq!(ts.written_index(built.leaf), None);
    assert_eq!(ts.written_index(ts.add(Tm::I0)), Some(0));
    assert_ne!(meant, other, "one number for two terms");
    check("after that region", ts);
    check("no region", ts);
    check("under the seal over a region that holds those numbers", ts);
    check("with no region open", sample(ts));
    check("with the next region open", sample(ts));
    check("with the next region sealed", sample(ts));
    checked.verdict.expect("an honest item is admitted");
    DataSig {
    doors
    drop(a);
    drop(earlier);
    drop(region);
    drop(region);
    drop(region);
    drop(region);
    drop(region);
    drop(region);
    drop(region);
    drop(region);
    drop(region);
    drop(region);
    fields: Fields,
    fn a_thousand_in_turn(ts: &Terms, other: &Terms) -> Vec<TmId> {
    fn full_tree(ts: &Terms, own: DataId, depth: u32) -> TmId {
    for &(form, n, node) in DIRECT {
    for &(form, n, node) in DIRECT {
    for &(form, n, node) in OVER_ARGS {
    for &(form, node) in OVER_FIELDS {
    for &(form, node) in OVER_FIELDS {
    for &(form, node) in OVER_LEVELS {
    for &(form, node) in OVER_LEVELS {
    for &(table, form, node) in &listed {
    for ((&(form, _, node), &run), good_run) in OVER_ARGS.iter().zip(args).zip(good_args) {
    for (_, read) in READERS {
    for (door, call) in doors() {
    for (door, call) in doors() {
    for (id, n) in made {
    for (part, node) in nodes {
    for (place, name) in PLACES_IN_A_DATA_SIGNATURE.iter().enumerate() {
    for (reader, read) in READERS {
    for (reader, read) in READERS {
    for (state, sealed) in [("open", false), ("sealed", true)] {
    for (table, capacity, add) in a_small_arena_for_each_table() {
    for (table, capacity, add) in a_small_arena_for_each_table() {
    for _ in 0..2 {
    for at in 0..2 {
    for at in 0..3 {
    for k in 0..1_000 {
    for leak in [false, true] {
    for max_steps in [Limits::DEFAULT_MAX_STEPS, steps + steps / 10] {
    for new in added {
    for node in over_nothing {
    for old in reached.into_iter().chain(dropped) {
    for sealed in [false, true] {
    for state in ["before it is published", "after it is published"] {
    for terms_each in [1, 10_000] {
    g.mentions_cover_traces().expect("whole");
    goes_on(&mut g);
    grow();
    grow();
    in_every_state(&ts, |state, live| {
    in_every_state(&ts, |state, live| {
    in_every_state(&ts, |state, live| {
    keep(&ts, again, &mut held);
    keep(&ts, next, &mut held);
    keep(&ts, region, &mut held);
    keep(g.terms(), region, &mut held);
    leaf: TmId,
    let (a, b) = (Terms::over(ts.shared()), Terms::over(ts.shared()));
    let (admitted, steps) = check(Limits::DEFAULT_MAX_STEPS, false);
    let (args, fields, levels) = (ts.args(&[]), ts.fields(&[]), ts.level_args(&[]));
    let (before, rows) = (g.item_refs().count(), g.defs().len());
    let (con_1, con_2) = (
    let (copied, copies): (Vec<TmId>, Vec<TmId>) = keep(&ts, region, &mut held).into_iter().unzip();
    let (def_1, def_2) = (
    let (few_nodes, short_runs) = (
    let (mut params, mut indices, mut con) = (vec![], vec![], constructor("c"));
    let (no_args, no_fields, no_levels) = (ts.args(&[]), ts.fields(&[]), ts.level_args(&[]));
    let (of_a, of_b) = (mint(&a, 1), mint(&b, 2));
    let (other, here) = two_hands(&mut g);
    let (record_type, record) = (ts.add(Tm::RecTy(fields)), ts.add(Tm::Rec(fields))); // again
    let (s, x) = (sample(&ts), ts.name("x"));
    let (state, outside) = ("under the seal", sample(&ts));
    let (t0, t1, a) = (universe(ts, 0), universe(ts, 1), ts.name("A"));
    let (ty, body) = (universe(g.terms(), 1), universe(g.terms(), 0));
    let (x, live, their) = (here.name("x"), own.leaf, theirs.sample);
    let _next = ts.scratch();
    let _theirs = other.terms().scratch();
    let again = ts.scratch();
    let args_inside = a_run_for_each_form(&ts, inside.leaf);
    let args_of_final_terms = a_run_for_each_form(&ts, older.leaf);
    let arrow = ts.add(Tm::Pi(x, leaf, leaf)); // the leaf twice
    let at = |call: &str| format!("{call} {state}");
    let at = |form: &str| format!("add of {form} {state}");
    let before = rendering(&ts, &held);
    let built = sample(&ts).system;
    let built = sample(&ts);
    let c = Terms::over(ts.shared());
    let check = |max_steps: u64, beside_a_sibling: bool| -> (bool, u64) {
    let check = |state: &str, ts: &Terms| {
    let checked = load.worker(StackBudget::UNLIMITED).check(item);
    let con = ConRef {
    let cost = &mut TaskCost::default();
    let door = |name: &str, call: fn(&mut Globals, TmId)| -> Door { (name.into(), Box::new(call)) };
    let doors = doors();
    let dropped = [junk_1, junk_2, junk_3];
    let earlier = ts.scratch();
    let emptier = Terms::with_capacity(ArenaCapacity::SMALL).expect("an arena is reserved");
    let expected: Vec<usize> = (lengths_before[0]..).take(reached.len()).collect();
    let field = universe(g.terms(), 0);
    let fields = ts.fields(&[(ts.name("a"), con_1), (ts.name("b"), con_2)]);
    let finals = a_thousand_in_turn(&ts, &task);
    let first = one_term_in(0);
    let first = ts.add(Tm::The(record_type, record));
    let good_args = a_run_for_each_form(ts, good.leaf);
    let grow = || {
    let grown: Vec<usize> = (ts.final_lengths().iter().zip(lengths_before))
    let hands: Vec<Globals> = (0..8).map(|_| g.hand()).collect();
    let held = vec![("p".to_string(), t)];
    let inside = sample(&ts);
    let junk_1 = ts.add(Tm::I0);
    let junk_2 = ts.add(Tm::App(leaf, junk_1));
    let junk_3 = ts.add(Tm::The(record, record_type));
    let late = mint(g.terms(), 1);
    let leaf = universe(&ts, 0);
    let leaf = universe(ts, 0);
    let lengths = ts.final_lengths();
    let lengths_before = ts.final_lengths();
    let levels = ts.level_args(&[constant(&ts, 3), constant(&ts, 4)]);
    let live = sample(&ts).system;
    let load = g.begin_checking(&[&item]);
    let made: Vec<(DefId, u32)> = std::thread::scope(|s| {
    let meant = ts.add(Tm::Pi(a, t0, v));
    let mine = sample(ts);
    let mut added = Vec::new();
    let mut doors = vec![
    let mut g = session();
    let mut g = session();
    let mut g = session();
    let mut g = session();
    let mut held = [
    let mut held = [built];
    let mut held = [live, old];
    let mut held = [sample(&ts).system];
    let mut held = [universe(g.terms(), 1), universe(g.terms(), 0)];
    let mut held = vec![second, first, second, outside, third];
    let mut listed: Vec<(&str, &str, Tm)> = Vec::new();
    let mut names: Vec<&str> = listed.iter().map(|l| l.1).collect();
    let newer = Terms::over(g.terms().shared());
    let next = ts.scratch();
    let next = ts.scratch();
    let nodes = [
    let of_c = mint(&c, 3);
    let of_final_terms = Sample {
    let old = sample(&ts).leaf;
    let old = sample(&ts).system;
    let old = sample(&ts);
    let old = sample(&ts);
    let old_args = a_run_for_each_form(&ts, old.leaf);
    let older = sample(&ts);
    let one_term_in = |k: u32| {
    let origins = ["a region that has been dropped", "a task's arena"];
    let other = Terms::over(ts.shared());
    let other = ts.add(Tm::Pi(a, t0, x));
    let others: [Other; 11] = [
    let ours = a_thousand_in_turn(&ts, &task);
    let outside = universe(&ts, 7);
    let over_an_empty_run = ts.add(Tm::Con(SOME_CON, ts.args(&[])));
    let over_nothing = [
    let over_the_final_run = ts.add(Tm::Con(SOME_CON, run_outside));
    let own = sample(&task);
    let places: Vec<usize> = copies.iter().map(|c| c.index() as usize).collect();
    let prepared = g.prepare_definition("honest-in-two-steps", &[], ty, body);
    let reached = [
    let recursive = |doms, indices| FieldSig::Rec {
    let region = g.terms().scratch();
    let region = ts.scratch();
    let region = ts.scratch();
    let region = ts.scratch();
    let region = ts.scratch();
    let region = ts.scratch();
    let region = ts.scratch();
    let region = ts.scratch();
    let region = ts.scratch();
    let region = ts.scratch();
    let region = ts.scratch();
    let region = ts.scratch();
    let region = ts.scratch();
    let region = ts.scratch();
    let region = ts.scratch();
    let roomy = ArenaCapacity {
    let run = ts.args(&[arrow, leaf, outside]);
    let run_of = |t: TmId| match ts.get(t) {
    let run_outside = ts.args(&[outside, outside]);
    let said = rendering(&ts, &[built.system]);
    let said = rendering(&ts, &held);
    let said = rendering(g.terms(), &[late.sample.system]);
    let said = words(&*outcome(|| ignore(task.scratch())).expect_err("a region in a task's arena"));
    let second = ts.add(Tm::App(def_1, def_2));
    let spent_since = |first: TmId| one_term_in(0).index() - first.index();
    let state = "in a driver that has written less";
    let system = ts.add(Tm::Sys(ts.args(&[top, leaf])));
    let task = Terms::over(g.terms().shared());
    let task = Terms::over(ts.shared());
    let task = Terms::over(ts.shared());
    let task = Terms::over(ts.shared());
    let theirs = a_thousand_in_turn(&other, &ts);
    let theirs = mint(&task, 1);
    let theirs = sample(other.terms());
    let third = ts.add(Tm::App(over_the_final_run, over_an_empty_run));
    let top = ts.add(Tm::CofTop);
    let ts = g.terms();
    let ts = g.terms();
    let ts = g.terms();
    let ts = here.terms();
    let ts = small_arena();
    let ts = small_arena();
    let ts = small_arena();
    let ts = small_arena();
    let ts = small_arena();
    let ts = small_arena();
    let ts = small_arena();
    let ts = small_arena();
    let ts = small_arena();
    let ts = small_arena();
    let ts = small_arena();
    let ts = small_arena();
    let ts = small_arena();
    let ts = small_arena();
    let ty = universe(ts, 0);
    let v = ts.add(Tm::Var(Ix(0)));
    let work = |k: u32, mut hand: Globals| {
    let x = ts.add(Tm::Pi(a, t0, t0));
    let x = ts.name("x");
    let x = ts.name("x");
    let x = ts.name("x");
    level: LevelId,
    LevelId, LitId, Name, Terms, Tm, TmId,
    levels: LevelArgs,
    lit: LitId,
    loaded(g, PreparedItem::Def(prepared));
    match place {
    match refusal.downcast_ref::<ResourceLimitExceeded>() {
    Minted {
    name: Name,
    names.dedup();
    names.sort_unstable();
    next.seal();
    no_node_is_built_over(&ts, inside, &args_inside, outside, state);
    no_node_is_built_over(&ts, of_final_terms, &args_of_final_terms, outside, state);
    nothing_is_built_on(&ts, inside.leaf, outside.leaf, state);
    OVER_ARGS.iter().map(|f| ts.args(&vec![t; f.1])).collect()
    RecordSig {
    refused("a final node over a scratch run", || {
    refused("a final node over a scratch run", || {
    refused("a final node over a scratch run", || {
    refused(&at("args"), || here.args(&[live, their.leaf]));
    refused(&at("fields, the name"), || {
    refused(&at("fields, the term"), || here.fields(&[(x, their.leaf)]));
    refused(&at("level_args"), || here.level_args(&[theirs.level]));
    refused(&format!("args {state}"), || ts.args(&[good, t]));
    refused(&format!("fields {state}"), || {
    refused_as_scratch("a run of the region after the guard's end", || {
    refused_as_scratch("a term of the region after the guard's end", || {
    refused_as_scratch("add_definition, given the handle that was kept", || {
    refused_as_scratch("keep", || keep(&ts, region, &mut held));
    refused_as_scratch("the region went with the refusal", || ts.get(live));
    refused_saying(reads_say, &at("arg"), || here.arg(their.args, 0));
    refused_saying(reads_say, &at("arg_vec"), || here.arg_vec(their.args));
    refused_saying(reads_say, &at("field"), || here.field(their.fields, 0));
    refused_saying(reads_say, &at("get_level"), || here.get_level(theirs.level));
    refused_saying(reads_say, &at("get_lit"), || here.get_lit(theirs.lit));
    refused_saying(reads_say, &at("level_arg_id"), || {
    refused_saying(reads_say, &at("name_str"), || here.name_str(theirs.name));
    refused_saying(reads_say, &at("with_level"), || {
    refused_saying(reads_say, &at("with_lit"), || {
    refuses_all_of(
    refuses_all_of(
    refuses_all_of(
    refuses_all_of(&a, of_b, of_a.sample, "in a sibling", "SCRATCH handle");
    refuses_all_of(&b, of_a, of_b.sample, "in a sibling", "SCRATCH handle");
    refuses_all_of(&c, of_a, of_c.sample, "in a later arena", "SCRATCH handle");
    refuses_all_of(&emptier, late, sample(&emptier), state, "this arena sees");
    refuses_all_of(&ts, theirs, sample(&ts), "at once", "SCRATCH handle");
    region.seal();
    region.seal();
    Sample {
    sample(&ts);
    sample(&ts);
    sample: Sample,
    system: TmId,
    ts.args(&[good, good]);
    ts.args(&[junk_1, junk_2, leaf]);
    ts.fields(&[(x, good), (x, good)]);
    ts.papp(good, good);
    ts.pathp(x, good, good, good);
    type Other = (
    use antt_terms::globals::Statement;
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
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
    });
    });
    });
    });
    });
    });
    });
    });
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
#[derive(Clone, Copy, Debug)]
#[derive(Clone, Copy, Debug)]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
// ---------------------------------------------------------------------- hands
// ---------------------------------------------------------------------------------- full tables
// ---------------------------------------------------------------------------------- task arenas
// ---------------------------------------------------------------------------------------- doors
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! Small programs, one property each.
///
///
///
///
///
///
///
///
///
///
///
///
///
///
///
///
///
///
///
///
/// (`Terms::written_index`) and cannot be read. The guard ends with the refusal, and the arena goes on.
/// 0, 1, 2, … in the order they were added since its scratch was last empty. It answers `None` for
/// `(A : Type 0) → (A : Type 0) → Type 0`, and gives the door the handle it kept of the first. With
/// `add` refuses `t` as a child, in every form and at every position, and so do `args`, `fields` and
/// `add` refuses a node of any form over `runs`' runs or over `args` ([`a_run_for_each_form`]). The
/// `data X … : Type 2 where c : … → X …` with `t` in the given place and final terms elsewhere.
/// `item` alone in a load, which admits it.
/// `record R … : Type 2 where …` with `t` as its parameter's type or as its field's.
/// `ScratchRegion::seal`: from then until the guard ends, what is added (nodes and runs) is final, is
/// `Terms::nodes_written` rises by one for each term added. `Terms::len` lies above every handle
/// A call that hands the session a term, named, taking the term to hand it.
/// A caller that sets out to copy a handle of an EARLIER region learns of it in the arena's words
/// a definition, where a door closes its item's block without walking it.
/// a final handle, for another arena's, and for one whose region is gone, and the next region
/// A final node or run names final things only. So under the seal, where what is added is final,
/// A final table that has no room for what is added under the seal raises the arena's resource
/// A hand's door, given another hand's live scratch handle whose number this hand's own leaked region
/// A public call that reads the node behind a term handle.
/// A run of `t`s of each length that the forms of [`OVER_ARGS`] take, in their order.
/// A sample, with a name, a level and a literal that the session's tables do not hold yet, so that
/// A table, an arena that has room for 8 entries in it, and a call that adds `n` entries to it
/// a task's arena mints them in its own scratch. `tag` tells one arena's values from another's.
/// A task's arena sees the final tables as they were published when it was opened. What the driver
/// A term handle made in a region names nothing once the region is dropped: every reader refuses
/// about an index.
/// afterward.
/// An arena counts and places its own terms, whatever other arenas of the session draw meanwhile:
/// An arena that is dropped gives back the ids that it drew and did not issue, so arenas that come
/// An EMPTY run names nothing, so nothing about it can go stale: one kept past its region still
/// and a task's arena draw their ids from separate counters (the third round).
/// and go one at a time spend one id for each term they add: a million of them, task arenas and
/// and there is still room for less. (What a caller had copied by then stays, as nodes that nothing
/// another worker of a parallel load would.
/// arena from then on; the region can be opened again, which until then is refused; and what was
/// arena that cannot lengthen its stretch of ids, because another has drawn since, goes on in a new
/// Arenas that draw in turn cannot give back, nor lengthen the stretch of ids they hold. Each new
/// arenas would spend them all, and every arena of the session would be refused from then on.
/// as a node of its own (the second and third rounds answer). It also fails if the driver's region
/// as, once. This fails if an entry is put in the wrong table or listed twice.
/// before it has copied anything: the handle has no place among the terms written
/// before it, or keeps its entries when its region is dropped.
/// block, hands the refused call's id to a later item, or leaves the arena half closed when it refuses.
/// borrow and never drops the region. That costs the caller the region's handles and not the
/// built or prepared before the leak is admitted.
/// caller copies children first.
/// candidate was to get, a `prepare_…` door keeps the id that it took, which `abandon_prepared` spends,
/// charge in a task is made where what the kernel derived is checked again, in a store of its own whose
/// controls. From the second state on, the next region's rows lie exactly where the old one's lay,
/// counts from 0.
/// did and keeps its place among the terms written there. Sealing again changes nothing. After the
/// Each of a region's four tables, and of a task arena's, holds exactly as many entries as the arena
/// each that they issue, or 64.
/// Eight hands on threads, each building in regions whose ids coincide with the others', each installs what it built.
/// end every handle of the region is refused, those of the copied terms too, and the copies read on.
/// entered, and drops a region that it finds open or sealed. So after a leak, of an open region or
/// Every door refuses a scratch handle in words, whether its region has been dropped or it is alive
/// every form, be it empty or a run of final terms; `args`, `fields` and the helpers for path types
/// Every one-shot door and every `prepare_…` door, once for each place where what it takes holds a
/// Every way of showing `here` what another arena made, `theirs`, is refused, the reads in words
/// final or is not the only thing written, or if the guard's end leaves a sealed region readable.
/// guard's end spares a sealed region, or takes with it what was added under the seal.
/// guard's end the region's handles are refused, and what was added under the seal reads on.
/// had `mark` and `discard_to`. It builds `(A : Type 0) → A`, drops it, builds
/// has made final since (terms, runs, a name, a level, a literal) is refused there in words, before
/// here another arena adds a term between every two, so that the handles' own numbers have gaps.
/// holds too: refused in words, and the hand goes on.
/// in a task's arena, as a root or anywhere in a signature. Nothing is installed, a one-shot door spends the id that its
/// in it can be read and copied. A task's arena has no region to open.
/// in the same words a final handle past what it has written, which only another session can have
/// is a final node over an empty run. A final node cannot be built over it directly, as over any
/// issued so far and at or below the next. `Terms::written_index` numbers an arena's scratch terms
/// issued.
/// it and one of them in a load, and has taken nothing on trust.
/// It is checked alone, and beside a thread that keeps adding terms to task arenas of its own, as
/// it is published and after, and an arena opened after the publication reads it. A driver refuses
/// It would fail if something counted the terms an arena had built by the difference of two ids. An
/// it, in words that say it is a scratch handle, whether or not another region has been opened
/// it. If it is sealed, the region can never be opened again.
/// its region: with no region open, with the next region open, and with the next region sealed. Each
/// limit, naming the table, as it does with no region. The region stays sealed and reads as it did,
/// made in a region cannot be read once the region is dropped, and no form of node can be built
/// names: the kernel takes nothing final back.)
/// Nothing can be built on a term handle whose region is gone ([`nothing_is_built_on`]).
/// nothing can be built on what is in the region, alive and readable though it is: `add` refuses a
/// Nothing final can be built over another hand's handle, whatever this hand holds under its number.
/// nothing: the first guard still stands, the region is open or sealed as it was, and what was built
/// of a sealed one, every door refuses in words what was built in the leaked region, and so does the
/// of the session draw ids while it runs. The item is one whose check, with debug assertions, builds many
/// One of each thing an arena hands out while a term is built.
/// originals said, share what they shared (nodes and runs), and stand one after another, in the
/// originals' order, from where the final tables ended. Nothing else is written. After the guard's
/// other, so that every row of the one has a row of the other in the same place.
/// over `t`.
/// over it.
/// reads as empty, a scratch node may be built over it, and the copy that [`keep`] makes of that node
/// reads, and once the guard has ended the next region has the room again.
/// refuse its terms; and so do the arena's own calls that share leaves with the term they read. A
/// region is dropped.
/// regions of the driver in turn, with one term each, spend a million ids of the session's 2³¹.
/// reserved for the final table of its kind, so `--arena-nodes` stops a caller that writes nodes or
/// Runs `check` in the three states in which the driver can be shown something that has outlived
/// runs without end. The refusal is the arena's own and names the table. What was written still
/// same calls on `good`'s runs are accepted.
/// scratch run.
/// session: a call that takes the session exclusively knows that no guard can be alive when it is
/// since, in its final tables or in its region.
/// since. Every reader answers for the handle while its region stands, and for a live handle
/// steps and verdict are the same beside a sibling.
/// steps no figure shows. So that charge cannot make the test fail. It holds that a check's
/// stretch further up, so the difference takes in the other arena's ids. The one such
/// stretch is twice as long as the last and the first is of 64, so they spend under three ids for
/// Task arenas over one session refuse each other's terms, runs, names, levels and literals: two
/// term of the region as a child, in every form and at every position, and a run of the region under
/// term.
/// terms in its task's arena: `data X where leaf : X; node : X → X → X; p : (i : 𝕀) → X [i = 0 ↦ a full tree]`.
/// that are alive together, and one opened after the other is gone. Each has made as much as the
/// that contain `reads_say`. `own` is alive in `here` and is what the controls use.
/// the fault the second term took the first one's number, and the door checked it and installed it
/// the first), or if the refusal opens, closes or empties the region.
/// The guard borrows the arena, so a door, which takes the session exclusively, cannot be called
/// the old handle, and goes on to submit a term that it did not build.
/// the old handles and the readers answer), or if a reader reaches the table by position.
/// The places where a data signature holds a term.
/// The program that showed the fault, call for call, with a region where it
/// The public API is enough for a caller to keep part of a region ([`keep`]). The copies say what the
/// The readers that also build: each makes a new term that shares leaves with the one it read.
/// The same call with a final handle to the same term is not refused (what the checker
/// The same for the doors of a promise, and for `judge`.
/// The session admits an honest item of each kind, one of them built in a region and copied out of
/// The table that a full arena's refusal names.
/// The tables of forms are what the tests below walk. Each entry must build the form it is listed
/// The three kinds of run handle (`Args`, `Fields`, `LevelArgs`) go the way of term handles: one
/// the trust report stays clean, and the session then goes on to admit honest items.
/// the two helpers for path types. The same calls on `good` alone are accepted.
/// then makes of the item is not the point). All this in a new session and in one that has admitted
/// then panics over its own bookkeeping, in words that blame the kernel, and so does every door after
/// then refuses such a handle only until it has grown past that number, and from then on reads it
/// There is one region. Opening it while it is open or sealed is refused in words and disturbs
/// This fails if `add` leaves one position of one form unchecked, or if ids are issued again.
/// This fails if a count or an index is worked out from a handle's number, or outlives the term.
/// This fails if a door leaves the leaked region as it finds it. If the region is open, the door
/// This fails if a door reads a scratch handle as a position in the final tables, lets one into a
/// This fails if a dropped region's ids are issued again (the next region's sample then lies under
/// This fails if a run table's ids are issued again, or if `add` takes a run of some form on trust.
/// This fails if a scratch table grows past the capacity of the final table of its kind, refuses
/// This fails if a sealed region cannot be read in full, if what is added under the seal is not
/// This fails if a task's arena numbers what it makes from the length of its snapshot: the driver
/// This fails if a task's arena reads past its snapshot, or if a refusal is the table's own panic
/// This fails if an arena's end loses what it drew ahead. At a thousand ids an arena, two million
/// This fails if an empty run is ever read as anything but empty.
/// This fails if anything final can come to name something scratch: it would name nothing once the
/// This fails if each arena counts its scratch ids for itself: the same ids then name rows in both.
/// This fails if ids are issued again: the caller then copies whatever the new region holds under
/// This fails if the refusal opens, closes or empties the region.
/// This fails if the seal does nothing, empties the region, or is undone by a second seal; or if the
/// This fails if the second call hands out a guard (dropping that guard would drop the region under
/// This fails if the two terms get one number, or if the door takes the handle that was kept.
/// time `check` is given the state in words and a new sample that can be built on there, for its
/// under the caller's name, without a word.
/// What a check costs, and so what it comes to at a step limit, is the same whatever other arenas
/// What a task's arena makes is refused by the DRIVER, at once and however far the driver has grown
/// which is where a position that was taken for an id would find them.
/// while a guard is alive. Safe Rust can still LEAK a guard (`std::mem::forget`), which ends the
/// written where the final tables ended, and is counted as final. Everything in the region reads as it
];
];
const BUILD_ON_WHAT_THEY_READ: [&str; 3] = ["map_shape", "shift", "rebuild_free_vars"];
const PLACES_IN_A_DATA_SIGNATURE: [&str; 8] = [
const READERS: &[Reader] = &[
fn a_checks_steps_and_verdict_do_not_depend_on_what_other_arenas_draw() {
fn a_final_handle_past_what_an_arena_sees_is_refused_in_words() {
fn a_leaked_guard_costs_its_handles_and_not_the_session() {
fn a_region_holds_as_much_as_the_arena_has_room_for_and_no_more() {
fn a_run_for_each_form(ts: &Terms, t: TmId) -> Vec<Args> {
fn a_run_that_outlives_its_region_is_refused() {
fn a_second_region_while_one_is_open_is_refused() {
fn a_small_arena_for_each_table() -> [Adds; 4] {
fn a_table_that_fills_under_the_seal_is_refused_as_ever_and_the_region_stands() {
fn a_term_handle_that_outlives_its_region_is_refused_by_every_reader() {
fn an_arena_counts_and_places_its_own_terms_whatever_others_draw() {
fn an_empty_run_that_outlives_its_region_is_still_empty() {
fn arenas_spend_few_ids_besides_those_they_issue() {
fn data_holding(g: &Globals, place: usize, t: TmId) -> DataSig {
fn doors() -> Vec<Door> {
fn every_door_of_a_hand_refuses_another_hands_handle() {
fn every_door_refuses_a_scratch_handle_and_the_session_goes_on() {
fn goes_on(g: &mut Globals) {
fn hands_on_threads_each_install_what_they_built() {
fn in_every_state(ts: &Terms, check: impl Fn(&str, Sample)) {
fn keep_refuses_a_handle_of_an_earlier_region() {
fn loaded(g: &mut Globals, item: PreparedItem) {
fn mint(task: &Terms, tag: u32) -> Minted {
fn no_final_node_or_run_names_another_hands_handle() {
fn no_node_is_built_over(ts: &Terms, runs: Sample, args: &[Args], good: Sample, state: &str) {
fn nothing_can_be_built_on_a_term_handle_that_outlives_its_region() {
fn nothing_is_built_on(ts: &Terms, t: TmId, good: TmId, state: &str) {
fn record_holding(as_parameter: bool, t: TmId) -> RecordSig {
fn refuses_all_of(here: &Terms, theirs: Minted, own: Sample, state: &str, reads_say: &str) {
fn sample(ts: &Terms) -> Sample {
fn table_named(refusal: &(dyn std::any::Any + Send)) -> ArenaTable {
fn task_arenas_refuse_each_others_handles() {
fn the_doors_of_a_promise_refuse_another_hands_handle() {
fn the_driver_refuses_a_task_arenas_handles_however_far_it_grows() {
fn the_program_that_had_another_term_installed_is_refused() {
fn the_tables_of_forms_list_each_form_once_in_its_place() {
fn two_hands(g: &mut Globals) -> (Globals, Globals) {
fn under_the_seal_nothing_final_can_name_what_is_in_the_region() {
fn under_the_seal_what_is_added_is_final_and_the_region_still_reads() {
fn what_is_copied_under_the_seal_survives_with_its_sharing_and_order_and_the_rest_does_not() {
struct Minted {
struct Sample {
type Adds = (ArenaTable, ArenaCapacity, fn(&Terms, TmId, usize));
type Door = (String, Box<dyn Fn(&mut Globals, TmId)>);
type Reader = (&'static str, fn(&Terms, TmId));
use antt_terms::data::{DataSig, FieldSig, SortSig};
use antt_terms::globals::{PreparedItem, TaskCost};
use antt_terms::level::{Level, LevelParam};
use antt_terms::record::RecordSig;
use antt_terms::store::{Limits, Resource, ResourceLimitExceeded};
use antt_terms::syntax::{
use antt_terms::{Globals, StackBudget};
use crate::common::*;
use std::panic::{AssertUnwindSafe, catch_unwind};
use std::sync::atomic::{AtomicBool, Ordering};
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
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
