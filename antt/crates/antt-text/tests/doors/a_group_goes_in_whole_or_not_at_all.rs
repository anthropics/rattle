














































                        .check(item)
                        .is_ok()
                        .verdict
                        .worker(StackBudget::UNLIMITED)
                    && said.contains("a `prepare_…` that panicked"),
                    checking
                "an item outstanding"
                "in a load"
                "{what} went in"
                "{what}"
                "{what}: {said}"
                (def(ts, ids.0), ErrorKind::UnknownDefinition),
                (point(ts, d, 0, &[]), ErrorKind::UnknownData),
                (record(ts, r), ErrorKind::UnknownData),
                (sort(ts, d, &[], &[]), ErrorKind::UnknownData),
                );
                ..empty_record("X")
                ..empty_record("X")
                ..plain("X", vec![])
                ..plain("X", vec![])
                _ => what.contains("data"),
                assert!(
                assert_eq!(g.finish_checking(checking), 1);
                catch_unwind(AssertUnwindSafe(|| call(&mut g))).is_err(),
                catch_unwind(AssertUnwindSafe(|| g.begin_checking(&[&late]))).is_err(),
                false => fresh().check(item).verdict,
                fields,
                fields,
                fill(g);
                fill(g);
                g.abandon_prepared();
                g.add_data(&plain("Unit", vec![constant("tt")]))
                g.begin_group();
                g.begin_group();
                g.end_group(false);
                g.end_group(true);
                let (t1, t0) = (type1(g.terms()), type0(g.terms()));
                let _ = g.prepare_data(plain("D", vec![constant("c")]));
                let _ = g.prepare_definition("A", &[], t1, t0);
                let _ = g.prepare_record(&empty_record("R"));
                params,
                params,
                said.contains("called while a prepared item is outstanding")
                Tm::Def(..) => what.contains("definition") || what.contains("symbol"),
                Tm::RecordTy(..) => what.contains("record"),
                true => fresh().admit_trusted(TrustedAdmission::granted_by_the_user(), item),
            "a kept group",
            "a withdrawn group",
            "an abandoned item of each kind",
            "{name}"
            "{name}"
            "{what} took the handle"
            && spent.1.is_none_or(|s| d > s)
            && spent.2.is_none_or(|s| r > s),
            &mut g,
            &written,
            (Some(ids.0), Some(ids.1), Some(ids.2)),
            );
            );
            );
            ..constant("M.l")
            .collect();
            .collect();
            .copied()
            .filter(|&(t, _)| match g.terms().get(t) {
            .iter()
            .map(|(name, d)| (name, g.iface_hash(d), g.body_hash(d)))
            .map(|d| (d.name.clone(), g.lookup(&d.name).expect("held")))
            // (what is prepared after it can be submitted nowhere)
            // the id is outstanding, with no item: the session refuses in words until it is spent
            ]
            _ => (None, Some(ids.1), None),
            _ if what.contains("record") => (None, None, Some(ids.2)),
            assert!(
            assert!(
            assert!(
            assert_eq!(kind(verdict), unknown, "road {road}, term {t:?}");
            boundary: vec![(at_end(ts, 0, Tm::I0), c), (at_end(ts, 0, Tm::I1), c)],
            catch_unwind(AssertUnwindSafe(|| call(&mut g, t1, bad))).is_err(),
            con: 1
            con: 1
            data: again.d,
            data: first,
            dims: vec!["i".into()],
            drop(g.add_assumed_definition("X", &[], bad))
            drop(g.add_data(&antt_terms::data::DataSig {
            drop(g.add_data(&plain("Empty", vec![])))
            drop(g.add_definition("X", &[], t, bad))
            drop(g.add_definition("X", &[], t1, t0))
            drop(g.add_record(&antt_terms::record::RecordSig {
            drop(g.add_record(&empty_record("X")))
            drop(g.add_symbol(&mut Default::default(), "X", bad))
            drop(g.prepare_assumed_definition("X", &[], bad))
            drop(g.prepare_data(antt_terms::data::DataSig {
            drop(g.prepare_definition("X", &[], t, bad))
            drop(g.prepare_record(&antt_terms::record::RecordSig {
            drop(g.prepare_sealed_definition("X", &[], bad))
            drop(g.prepare_symbol("X", bad))
            ErrorKind::UnknownDefinition => (Some(ids.0), None, None),
            false,
            g.abandon_prepared();
            g.lookup(name).is_none() && g.lookup_data(name).is_none(),
            g.lookup_data(name).is_none() && g.cons_named(name).is_empty(),
            if in_a_load {
            let (t1, t0) = (type1(g.terms()), type0(g.terms()));
            let fields = vec![("f".to_string(), bad)];
            let fields = vec![("f".to_string(), bad)];
            let fresh = || checking.worker(StackBudget::UNLIMITED);
            let late = PreparedItem::Def(g.prepare_definition("late", &[], t1, t0));
            let params = vec![("p".to_string(), bad)];
            let params = vec![("p".to_string(), bad)];
            let refused = catch_unwind(AssertUnwindSafe(|| {
            let said = refused.expect_err(what);
            let said = said.downcast_ref::<String>().expect("words");
            let ts = g.terms();
            match on_trust {
            None => loaded(&mut g, [item]).expect("held"),
            Some(checking) => {
            stale.push((t, ErrorKind::UnknownData));
            true,
            true,
            vec![
            verdict.unwrap_or_else(|e| panic!("twin {k}, road {road}: {e}"));
            |g| {
            |g| {
            |g| {
            }
            }
            } else {
            })
            }));
            }));
            }));
            }));
            }));
            },
            },
            },
            },
        "a taken name is refused before anything runs"
        "idle"
        "nothing"
        "{again:?}"
        "{what}: {a:?} {d:?} {r:?} after {spent:?}"
        (
        (
        (
        ("add_assumed_definition", |g, _, bad| {
        ("add_data", |g, _, bad| {
        ("add_definition", |g, t, bad| {
        ("add_record", |g, _, bad| {
        ("add_symbol", |g, _, bad| {
        ("prepare_assumed_definition", |g, _, bad| {
        ("prepare_data", |g, _, bad| {
        ("prepare_definition", |g, t, bad| {
        ("prepare_record", |g, _, bad| {
        ("prepare_sealed_definition", |g, _, bad| {
        ("prepare_symbol", |g, _, bad| {
        (4, 4)
        (a, d, r),
        (def(g.terms(), again.a), t1),
        (def(ts, a), ErrorKind::UnknownDefinition),
        (def(ts, a), ErrorKind::UnknownDefinition),
        (def(ts, f.a), ErrorKind::UnknownDefinition),
        (def(ts, f.b), ErrorKind::UnknownDefinition),
        (def(ts, f.h), ErrorKind::UnknownDefinition),
        (DefId(next[0]), DataId(next[1]), RecordId(next[2]))
        (g.item_refs().collect::<Vec<_>>(), hashes, g.trust_report())
        (g.trust_report(), g.admitted_on_trust()),
        (g.trust_report(), g.admitted_on_trust()),
        (g.trust_report().on_trust.len(), g.admitted_on_trust()),
        (point(ts, d, 0, &[]), ErrorKind::UnknownData),
        (point(ts, f.d, 0, &[]), ErrorKind::UnknownData),
        (record(ts, f.r), ErrorKind::UnknownData),
        (record(ts, r), ErrorKind::UnknownData),
        (record(ts, r), ErrorKind::UnknownData),
        (report, on_trust)
        (report, on_trust)
        (sort(g.terms(), again.d, &[], &[]), t0),
        (sort(ts, d, &[], &[]), ErrorKind::UnknownData),
        (sort(ts, d, &[], &[]), ErrorKind::UnknownData),
        (sort(ts, f.d, &[], &[]), ErrorKind::UnknownData),
        (ts.add(elim), ErrorKind::UnknownData),
        (ts.add(elim), ErrorKind::UnknownData),
        (ts.add(path), ErrorKind::UnknownData),
        ),
        ),
        ),
        );
        );
        );
        );
        ..constant("c")
        ..constant("o")
        ..empty_record("R")
        .add_data(&plain("Unit", vec![constant("tt")]))
        .add_definition("ill-typed", &[], t1, t0)
        .collect();
        .expect("a definition");
        .expect("Unit");
        .map(|&d| (def(g.terms(), d), ErrorKind::UnknownDefinition))
        // (a point constructor is checked against its type, which names the declaration too)
        // (of the two other kinds nothing was taken by the call itself, so only this kind's terms are asked about)
        // (one definition is outstanding, so the next definition's id is one past the table's length)
        [&before[..], &the_outer_ones[..]].concat()
        [0, 1, 2].map(|k| (before[k] + spent[k]) as usize)
        [ConRef {
        [ConRef {
        [kept]
        again.a > first.h && again.d > first.d && again.r > first.r,
        assert!(
        assert!(
        assert!(
        assert!(!g.name_taken(name) && !g.name_taken_for_con(name), "{name}");
        assert!(!g.name_taken(name) && !g.name_taken_for_con(name), "{name}");
        assert!(!kinds.is_empty(), "{what}");
        assert!(g.cons_named(name).is_empty(), "{name}");
        assert!(g.data(d).is_none());
        assert!(g.def(DefId(before[0] + k)).is_none());
        assert!(g.record(RecordId(before[2] + k)).is_none());
        assert_eq!(g.holds_only_prelude(), only_the_prelude, "{what}");
        assert_eq!(g.lookup("held"), Some(held_id));
        ConSig {
        cost.steps, 0,
        data: first,
        DefId(few(g.defs().len())),
        drop(checking);
        Err(e) => e.kind,
        ErrorKind::DuplicateDefinition
        ErrorKind::DuplicateDefinition
        ErrorKind::DuplicateDefinition
        ErrorKind::DuplicateDefinition
        ErrorKind::InvalidSignature
        ErrorKind::MetaInKernel
        ErrorKind::TypeMismatch
        ErrorKind::UnknownDefinition
        fields: vec![("f".into(), t0)],
        for (road, verdict) in by_every_road(&mut g, ty, t).into_iter().enumerate() {
        for (road, verdict) in by_every_road(g, ty, t).into_iter().enumerate() {
        for t in [sort(ts, d, &[], &[]), point(ts, d, 0, &[]), ts.add(elim)] {
        fresh().admit_trusted(grant, item).expect("admitted");
        g.abandon_prepared();
        g.cons_named("c").iter().map(|c| c.data).collect::<Vec<_>>(),
        g.cons_named("M.l"),
        g.cons_named("o"),
        g.end_group(false);
        g.end_group(true);
        g.item_refs().collect::<Vec<_>>(),
        g.next_data_id(),
        if what.starts_with("prepare") {
        indices: vec![],
        ItemRef::Data(again.d),
        ItemRef::Def(again.a),
        ItemRef::Def(again.b),
        ItemRef::Def(again.h),
        ItemRef::Def(d) => d,
        ItemRef::Def(first),
        ItemRef::Def(last),
        ItemRef::Record(again.r),
        judged(Globals::on(antt_terms::StackBudget::UNLIMITED)),
        judged(Globals::on(antt_terms::StackBudget::UNLIMITED)),
        kind(g.add_assumed_definition("taken", &[], t0)),
        kind(g.add_assumed_definition("typed by a hole", &[], hole)),
        kind(g.add_data(&plain("D", vec![no_such_sort]))),
        kind(g.add_data(&plain("taken", vec![constant("c")]))),
        kind(g.add_definition("ill-typed", &[], t0, t0)),
        kind(g.add_definition_with_cost(&mut cost, "taken", &[], t1, t0)),
        kind(g.add_record(&empty_record("taken"))),
        kind(g.judge(&[], of_the_group)),
        last = ts.add(Tm::App(last, last));
        lengths(&g),
        let ((a, d, r), _) = foretold(&g);
        let (ids, written) = foretold(&g);
        let (t1, t0) = (type1(g.terms()), type0(g.terms()));
        let [.., on_trust] = by_every_road(&mut g, t1, t);
        let c = point(ts, g.next_data_id(), 0, &[]);
        let checking = g.begin_checking(&[&item]);
        let checking = in_a_load.then(|| g.begin_checking(&[&item]));
        let d = DataId(before[1] + k);
        let elim = Tm::Elim(SortRef { data: d, sort: 0 }, levels(ts, &[zero()]));
        let grant = TrustedAdmission::granted_by_the_user();
        let hashes: Vec<_> = (g.defs().iter().flatten())
        let held = g.prepare_definition("held", &[], t1, t0);
        let held_id = held.id();
        let ids = (DefId(a.0 + 1), d, r);
        let item = PreparedItem::Def(g.prepare_definition("X", &[], ty, body));
        let item = PreparedItem::Def(held);
        let kinds: Vec<(TmId, ErrorKind)> = written
        let mut g = judged(Globals::on(antt_terms::StackBudget::UNLIMITED));
        let mut g = judged(Globals::on(StackBudget::UNLIMITED));
        let mut g = judged(Globals::on(StackBudget::UNLIMITED));
        let mut refused = |what: &str, call: &mut dyn FnMut(&mut Globals)| {
        let spent = match kinds[0].1 {
        let t1 = type1(g.terms());
        let ts = g.terms();
        let ty = type1(g.terms());
        let verdict = {
        let written = {
        match checking {
        name: name.into(),
        Ok(_) => panic!("accepted, but a refusal was expected"),
        on_trust.unwrap_or_else(|e| panic!("twin {k} of the stale terms: {e}"));
        other => panic!("{other:?}"),
        PreparedItem::Data(g.prepare_data(plain("D", vec![constant("c")]))),
        PreparedItem::Def(g.prepare_definition("A", &[], t1, t0)),
        PreparedItem::Def(g.prepare_definition("A", &[], t1, t0)),
        PreparedItem::Def(g.prepare_definition("C", &[], t1, t0)),
        PreparedItem::Def(g.prepare_definition("ill-typed", &[], t0, t0)),
        PreparedItem::Record(g.prepare_record(&empty_record("R"))),
        RecordId(few(g.records().len())),
        refused("add_data", &mut |g| {
        refused("add_definition", &mut |g| {
        refused("add_record", &mut |g| {
        sort: 1,
        sort: 1,
        sort: 7,
        spent.0.is_none_or(|s| a > s)
        stale.push((def(ts, DefId(before[0] + k)), ErrorKind::UnknownDefinition));
        stale.push((record(ts, RecordId(before[2] + k)), ErrorKind::UnknownData));
        the_ids_are_nobodys(
        the_ids_are_nobodys(&mut g, spent, &kinds, what);
        tm: def(ts, f.b),
        tm: sort(ts, two, &[], &[]),
        touch(&mut g);
        ty: type0(ts),
        ty: type1(ts),
        verdict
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
        }),
        }),
        }),
        }),
        });
        });
        });
        };
        };
        };
        };
        }]
        }]
    ((a, d, r), written)
    (g.add_data(&plain("W", vec![constant("c"), constant("w")]))).expect("W");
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
    .enumerate()
    .into_iter()
    // (and each of the stale terms' own twins, on trust: there the scope pass alone is asked, so that
    // (and it is closed for good: the next group's end does not reach it)
    // (the twins, which name the items that are there)
    // most of them are not of `Type 1` does not matter)
    // nothing went in, and each refusal left one empty row
    // the next candidates get ids of their own, under the names that were refused too
    [
    [one_shot, judged, load(false), load(true)]
    ]
    ]
    ];
    ];
    ];
    ];
    ];
    ];
    ];
    a: DefId,
    assert!(
    assert!(
    assert!(!g.name_heads_an_item("M"));
    assert!(!NAMES.iter().any(|n| g.name_taken(n)) && !g.name_taken("O"));
    assert!(both.is_ok(), "two were opened, and two are not closed");
    assert!(g.cons_named("w").is_empty());
    assert!(g.data(f.d).is_none() && g.record(f.r).is_none());
    assert!(g.def(a).is_none() && g.data(d).is_none() && g.record(r).is_none());
    assert!(g.def(f.a).is_none() && g.def(f.b).is_none() && g.def(f.h).is_none());
    assert!(g.def(ids[0]).is_some() && g.def(ids[1]).is_none() && g.def(ids[2]).is_none());
    assert!(g.judge(&[], of_the_group).expect("well typed").is_some());
    assert!(g.judge(&[], of_the_rest).expect("well typed").is_some());
    assert!(g.judge(&[], of_the_rest).expect("well typed").is_some());
    assert!(g.trust_report().is_clean_under::<Decides>(), "{what}");
    assert!(NAMES.iter().all(|n| g.name_taken(n)) && g.name_heads_an_item("M"));
    assert!(NAMES.iter().all(|n| g.name_taken(n)) && g.name_taken("O"));
    assert!(next[0] >= before[0] + spent[0] && next[1] >= before[1] + spent[1]);
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!((report.on_trust.len(), on_trust), (1, 1));
    assert_eq!(c, DefId(ids[2].0 + 1));
    assert_eq!(fill(&mut grouped), f);
    assert_eq!(g.add_data(&sig).expect("again"), DataId(first.0 + 1));
    assert_eq!(g.cons_named("c").len(), 2);
    assert_eq!(g.finish_checking(checking), 1);
    assert_eq!(g.finish_checking(checking), N);
    assert_eq!(g.item_refs().collect::<Vec<_>>(), before);
    assert_eq!(g.item_refs().collect::<Vec<_>>(), before);
    assert_eq!(g.item_refs().collect::<Vec<_>>(), before);
    assert_eq!(g.item_refs().collect::<Vec<_>>(), held);
    assert_eq!(g.lookup("A"), Some(DefId(a.0 + 1)));
    assert_eq!(g.lookup("M.A"), Some(again.a));
    assert_eq!(g.lookup_data("M.R"), Some(DataName::Record(again.r)));
    assert_eq!(g.lookup_data("Odd"), Some(DataName::Sort(odd)));
    assert_eq!(g.next_data_id(), DataId(before[1]));
    assert_eq!(g.next_data_id(), DataId(d.0 + 1));
    assert_eq!(g.next_data_id(), DataId(next[1]));
    assert_eq!(g.trust_report(), report);
    assert_eq!(g.trust_report().assumed.len(), 1);
    assert_eq!(g.trust_report().assumed.len(), 1);
    assert_eq!(kind(g.add_record(&too_large)), ErrorKind::InvalidSignature);
    assert_eq!(next.id(), DefId(a.0 + 1));
    assert_eq!(seen(&grouped), seen(&plain));
    assert_eq!(seen(&grouped), seen(&plain));
    assert_eq!(verdicts, [true, false, true]);
    b: DefId,
    d: DataId,
    each_is_refused(&mut g, &stale);
    each_is_refused(&mut g, &stale);
    each_is_refused(&mut g, &stale);
    each_is_refused(&mut g, &stale);
    each_is_refused(&mut g, &stale);
    each_is_refused(&mut g, &stale);
    each_is_refused(&mut g, &stale);
    each_is_refused(&mut g, &stale);
    each_is_refused(g, written);
    each_is_refused(g, written);
    expected = "Globals::begin_group: called while a load of this session is being checked"
    expected = "Globals::end_group: called while a load of this session is being checked"
    Filled { a, b, d, r, h }
    fn name(&self) -> &'static str {
    fn summary(&self) -> &'static str {
    for &(t, unknown) in terms {
    for (k, (t, _)) in naming(g.terms(), again).into_iter().enumerate() {
    for (k, (t, ty)) in [
    for (what, call) in calls {
    for (what, touch, only_the_prelude) in touches {
    for _ in 0..4_096 {
    for in_a_load in [false, true] {
    for item in items {
    for k in 0..spent[0] {
    for k in 0..spent[1] {
    for k in 0..spent[2] {
    for name in ["Even", "Odd", "e", "o"] {
    for name in NAMES {
    g.abandon_prepared();
    g.add_definition("taken", &[], t1, t0).expect("taken");
    g.begin_group();
    g.begin_group();
    g.begin_group();
    g.begin_group();
    g.begin_group();
    g.begin_group();
    g.begin_group();
    g.begin_group();
    g.begin_group();
    g.begin_group();
    g.begin_group();
    g.begin_group();
    g.begin_group();
    g.begin_group();
    g.begin_group();
    g.begin_group();
    g.begin_group();
    g.begin_group();
    g.begin_group();
    g.begin_group();
    g.end_group(false);
    g.end_group(false);
    g.end_group(false);
    g.end_group(false);
    g.end_group(false);
    g.end_group(false);
    g.end_group(false);
    g.end_group(false);
    g.end_group(false);
    g.end_group(false);
    g.end_group(false);
    g.end_group(true);
    g.end_group(true);
    g.end_group(true);
    g.end_group(true);
    g.mentions_cover_traces().expect("what is left is whole");
    g.mentions_cover_traces().expect("what is left is whole");
    g: &mut Globals,
    grouped.begin_group();
    grouped.begin_group();
    grouped.end_group(false);
    grouped.end_group(true);
    h: DefId,
    judged(Globals::on(antt_terms::StackBudget::UNLIMITED)).end_group(true);
    last
    let (a, d, r) = (
    let (mut plain, mut grouped) = (
    let (report, on_trust) = (g.trust_report(), g.admitted_on_trust());
    let (report, on_trust) = (g.trust_report(), g.admitted_on_trust());
    let (t1, t0) = (type1(g.terms()), type0(g.terms()));
    let (t1, t0) = (type1(g.terms()), type0(g.terms()));
    let (t1, t0) = (type1(g.terms()), type0(g.terms()));
    let (t1, t0) = (type1(g.terms()), type0(g.terms()));
    let (t1, t0) = (type1(g.terms()), type0(g.terms()));
    let (t1, t0) = (type1(g.terms()), type0(g.terms()));
    let (t1, t0) = (type1(g.terms()), type0(g.terms()));
    let (t1, t0) = (type1(g.terms()), type0(g.terms()));
    let (t1, t0) = (type1(g.terms()), type0(g.terms()));
    let (t1, t0) = (type1(g.terms()), type0(g.terms()));
    let (t1, t0) = (type1(g.terms()), type0(g.terms()));
    let _ = g.bind_native_literals(an_extension(), sort);
    let _ = g.bind_native_op(an_extension(), 0, DefId(0));
    let _held = g.prepare_definition("A", &[], t1, t0);
    let _held = g.prepare_definition("A", &[], t1, t0);
    let _load = g.begin_checking(&[]);
    let _load = g.begin_checking(&[]);
    let a = g
    let a = g.add_definition("M.A", &[], t1, t0).expect("M.A");
    let a = g.add_definition("next", &[], t1, t0).expect("a definition");
    let a = g.prepare_definition("A", &[], t1, t0).id();
    let again = fill(&mut g);
    let again = fill(&mut g);
    let b = g.add_definition("M.B", &[], t1, of_a).expect("M.B");
    let bad = not_issued_here();
    let before = lengths(&g).map(|n| u32::try_from(n).expect("few"));
    let before: Vec<ItemRef> = g.item_refs().collect();
    let before: Vec<ItemRef> = g.item_refs().collect();
    let before: Vec<ItemRef> = g.item_refs().collect();
    let before: Vec<ItemRef> = g.item_refs().collect();
    let both = catch_unwind(AssertUnwindSafe(|| {
    let c = g.add_definition("C", &[], t1, t0).expect("C");
    let calls: [(&str, Call); 11] = [
    let checking = g.begin_checking(&items.iter().collect::<Vec<_>>());
    let checking = g.begin_checking(&items.iter().collect::<Vec<_>>());
    let d = (g.add_data(&plain("M.D", vec![constant("M.c"), l]))).expect("M.D");
    let d = g
    let d = g.add_data(&plain("D", vec![constant("c")])).expect("D");
    let d = g.prepare_data(plain("D", vec![constant("c")])).id();
    let data = two(&mut g);
    let earlier = [PreparedItem::Def(g.prepare_definition("K", &[], t1, t0))];
    let elim = Tm::Elim(SortRef { data: d, sort: 0 }, levels(ts, &[zero()]));
    let elim = Tm::Elim(SortRef { data: f.d, sort: 0 }, levels(ts, &[zero()]));
    let f = fill(&mut g);
    let f = fill(&mut g);
    let f = fill(&mut plain);
    let few = |n: usize| u32::try_from(n).expect("few");
    let first = fill(&mut g);
    let first = g.add_data(&sig).expect("Even and Odd");
    let first = g.add_definition("O.first", &[], t1, t0).expect("O.first");
    let fresh = || checking.worker(StackBudget::UNLIMITED);
    let fresh = || checking.worker(StackBudget::UNLIMITED);
    let h = (g.add_assumed_definition("M.h", &[], of_d)).expect("M.h");
    let held: Vec<ItemRef> = g.item_refs().collect();
    let hole = g.terms().add(Tm::Meta(antt_terms::syntax::MetaId(0)));
    let ids = items.each_ref().map(|i| match i.item() {
    let inner = fill(&mut g);
    let inner = fill(&mut g);
    let items = [
    let items = [
    let judged = (g.judge(&[], Statement::Holds { ty, tm: body })).map(|_| ());
    let kept = (g.add_data(&plain("K", vec![constant("c")]))).expect("K");
    let l = {
    let last = g.add_definition("O.last", &[], t1, of_first);
    let last = last.expect("O.last");
    let lengths = |g: &Globals| [g.defs().len(), g.datas().len(), g.records().len()];
    let mut cost = antt_terms::globals::TaskCost::default();
    let mut g = judged(Globals::on(antt_terms::StackBudget::UNLIMITED));
    let mut g = judged(Globals::on(antt_terms::StackBudget::UNLIMITED));
    let mut g = judged(Globals::on(antt_terms::StackBudget::UNLIMITED));
    let mut g = judged(Globals::on(antt_terms::StackBudget::UNLIMITED));
    let mut g = judged(Globals::on(antt_terms::StackBudget::UNLIMITED));
    let mut g = judged(Globals::on(antt_terms::StackBudget::UNLIMITED));
    let mut g = judged(Globals::on(antt_terms::StackBudget::UNLIMITED));
    let mut g = judged(Globals::on(antt_terms::StackBudget::UNLIMITED));
    let mut g = judged(Globals::on(antt_terms::StackBudget::UNLIMITED));
    let mut g = judged(Globals::on(antt_terms::StackBudget::UNLIMITED));
    let mut g = judged(Globals::on(antt_terms::StackBudget::UNLIMITED));
    let mut g = judged(Globals::on(antt_terms::StackBudget::UNLIMITED));
    let mut g = judged(Globals::on(antt_terms::StackBudget::UNLIMITED));
    let mut g = judged(Globals::on(antt_terms::StackBudget::UNLIMITED));
    let mut g = judged(Globals::on(antt_terms::StackBudget::UNLIMITED));
    let mut g = judged(Globals::on(antt_terms::StackBudget::UNLIMITED));
    let mut g = judged(Globals::on(antt_terms::StackBudget::UNLIMITED));
    let mut g = judged(Globals::on(antt_terms::StackBudget::UNLIMITED));
    let mut last = type0(ts);
    let mut load = |on_trust: bool| {
    let mut stale = Vec::new();
    let next = g.prepare_definition("A", &[], t1, t0);
    let next = lengths(&g).map(|n| u32::try_from(n).expect("few"));
    let no_such_sort = ConSig {
    let odd = SortRef {
    let of_a = def(g.terms(), a);
    let of_d = sort(g.terms(), d, &[], &[]);
    let of_first = def(g.terms(), first);
    let of_odd = ConSig {
    let of_the_group = Statement::Holds {
    let of_the_rest = Statement::Holds {
    let one_shot = g.add_definition("X", &[], ty, body).map(|_| ());
    let other = judged(Globals::on(StackBudget::UNLIMITED));
    let outer = g.add_definition("O", &[], t1, t0).expect("O");
    let path = Tm::PathCon(ConRef { data: f.d, con: 1 }, levels(ts, &[]));
    let r = g.add_record(&empty_record("M.R")).expect("M.R");
    let r = g.add_record(&empty_record("Next")).expect("a record");
    let r = g.add_record(&empty_record("R")).expect("R");
    let r = g.prepare_record(&empty_record("R")).id();
    let report = g.trust_report();
    let seen = |g: &Globals| {
    let sig = data(sorts.to_vec(), vec![constant("e"), of_odd]);
    let sort = antt_terms::syntax::SortRef { data, sort: 0 };
    let sorts = ["Even", "Odd"].map(|name| SortSig {
    let spent = [4, 2, 2];
    let stale = [
    let stale = [(def(g.terms(), outer), ErrorKind::UnknownDefinition)];
    let stale = naming(g.terms(), first);
    let stale = naming(g.terms(), inner);
    let stale = naming(g.terms(), inner);
    let stale: Vec<_> = (ids[1..].iter())
    let the_outer_ones = [
    let too_large = antt_terms::record::RecordSig {
    let touches: [(&str, Touch, bool); 3] = [
    let ts = g.terms();
    let ts = g.terms();
    let ts = g.terms();
    let ts = g.terms();
    let ts = other.terms();
    let two = two(&mut g);
    let verdicts = items.map(|item| fresh().check(item).verdict.is_ok());
    let written = vec![
    loaded(&mut g, [PreparedItem::Def(next)]).expect("A");
    match r {
    NativeRegistry::new(&ALL).get("idle").expect("there").0
    r: RecordId,
    spent: (Option<DefId>, Option<DataId>, Option<RecordId>),
    static ALL: [ExtensionRef; 1] = [&Idle];
    take_on_trust(&mut g, earlier);
    take_on_trust(&mut g, items);
    ts.add(Tm::Def(d, levels(ts, &[])))
    ts.add(Tm::RecordTy(r, levels(ts, &[])))
    two(&mut g);
    two(&mut g);
    type Call = fn(&mut Globals, TmId, TmId);
    type Touch = fn(&mut Globals);
    universe(ts, Level::constant(1))
    universe(ts, zero())
    what: &str,
    written: &[(TmId, ErrorKind)],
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
    }));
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
#[derive(Clone, Copy, PartialEq, Debug)]
#[derive(Debug)]
#[should_panic(
#[should_panic(
#[should_panic(expected = "Globals::begin_group: called while a prepared item is outstanding")]
#[should_panic(expected = "Globals::bind_native_literals: called inside an open group")]
#[should_panic(expected = "Globals::bind_native_op: called inside an open group")]
#[should_panic(expected = "Globals::end_group: called while a prepared item is outstanding")]
#[should_panic(expected = "no group is open")]
#[should_panic(expected = "no group is open")]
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
) {
)]
)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! `Globals::end_group`), and an id is issued once (`docs/soundness-ledger.md`, I1). This file stands
//! A group of items goes into a session whole or not at all (`Globals::begin_group`,
//! outside the crate, so the compiler holds it to public items.
/// `data M.D = M.c | M.l [i] [i = 0 ↦ M.c | i = 1 ↦ M.c]`, `record M.R`, and `M.h : M.D` with no body.
/// `M.A : Type 1 = Type 0`, `M.B : Type 1 = M.A`,
/// A call that PANICS leaves the id that it was to take to nobody, whichever call it is. Otherwise the next
/// A constructor's name that another declaration shares is still that declaration's.
/// A group may be opened inside a group. What the inner one kept stands as the outer one's own items
/// A handle that a new session's arena has not issued: a larger session's.
/// A load installs its items up to the first that was refused. The ids of the rest are spent.
/// A native extension is bound for good, so not to what may yet be withdrawn: not while any group is
/// A one-shot call hands its candidate's id to nobody unless it admits it, but a caller can foretell
/// A one-shot call that is refused at its entry, because an item is outstanding or a load is being checked, takes the id that its
/// A session that kept nothing of what it was given holds only the prelude, whatever ids it has
/// A yes that `judge` gave inside a group is of the session as it then stood. Asked again after the
/// After `end_group(false)` the session holds what it held when the group was opened: the same items,
/// An id that `prepare_…` issued and that was abandoned is spent: the item prepared next gets the
/// An inner group that is withdrawn takes its own items and no others. What the outer group admitted
/// And none is closed.
/// before and after.
/// before it and after it stays when the outer group is kept, and the inner group's names are free
/// candidate was to get all the same. What was prepared before it can still be submitted.
/// checks and a load on trust. Nothing is left of it.
/// Closed terms that name each item of `f`, the data declaration by each form that names one, each
/// comes.
/// do: withdrawn, the outer group leaves nothing of either.
/// Each `end_group` closes one group, the last opened: after as many as were opened none is open.
/// Each sort's name and each constructor's goes with a declaration of several sorts.
/// Every term of `terms` is refused by every road, with its kind.
/// for the outer group's later items.
/// group is withdrawn, a statement that names one of its items is refused, and one that names only
/// item would get the id, and a term that the caller had written on the foretold id would name that
/// item: written for an empty type and its first constructor, it would be admitted as `tt : Unit`. Here each of the
/// load that is refused and not a prepared item.)
/// next one, and a term built for the abandoned item names nothing.
/// Nor are its literals bound to a sort there.
/// One item of each kind goes in, none under an id of `spent`, and the terms `written` on those ids are refused by every road,
/// open, here the outer of two.
/// outstanding, and closed terms written on them, each with the kind of the refusal of a term that names nothing.
/// six `prepare_…` calls and of the five one-shot calls is handed a handle that this arena has not issued.
/// spent, at each of the four calls and whatever refused it, a taken name too. It keeps an empty row,
/// spent. One that kept a group does not.
/// taken on trust before it.
/// Takes `items`, which are all that is prepared, on trust.
/// that id (`next_data_id`, a table's length) and write terms on it. So a refused candidate's id is
/// that was built for a withdrawn item names nothing, by whatever road it comes.
/// The ids of [`fill`]'s items.
/// The ids that the next definition, data declaration and record will get, as a caller can foretell them where nothing is
/// the next candidate gets the next id, and a term written on it names nothing, by whatever road it
/// The same items can be admitted again under the same names. They get ids of their own, and a term
/// the same trust report, and none of the group's names.
/// trust: the trust report and its count are then those of before the group, which list what was
/// What a load installs inside a group goes with the group. Here an item of each kind is taken on
/// What each road into the kernel says of `X : ty = body`: the one-shot call, `judge`, a load that
/// what is left is judged as before.
/// While a load is being checked no group is opened. (A load of no item holds no id, so it is the
/// With `keep` the session is the one that no group was opened in.
/// with the kind of the refusal of a term that names nothing.
const NAMES: [&str; 7] = ["M.A", "M.B", "M.D", "M.c", "M.l", "M.R", "M.h"];
fn a_call_that_panics_over_a_bad_handle_leaves_its_id_to_nobody() {
fn a_group_is_closed_once() {
fn a_kept_group_is_as_if_none_had_been_opened() {
fn a_kept_inner_group_goes_with_the_outer_one() {
fn a_load_inside_a_withdrawn_group_goes_with_it() {
fn a_one_shot_call_that_is_refused_at_its_entry_leaves_its_id_to_nobody() {
fn a_one_shot_call_that_refuses_spends_its_id() {
fn a_session_that_kept_nothing_holds_only_the_prelude() {
fn a_statement_about_a_withdrawn_item_is_not_judged_again() {
fn a_withdrawn_constructor_leaves_the_others_of_its_name() {
fn a_withdrawn_declaration_of_two_sorts_leaves_none_of_its_names() {
fn a_withdrawn_group_leaves_nothing() {
fn a_withdrawn_id_is_not_issued_again() {
fn a_withdrawn_inner_group_leaves_the_outer_ones_items() {
fn an_abandoned_id_is_not_issued_again() {
fn an_extension() -> antt_terms::native::ExtIx {
fn by_every_road(g: &mut Globals, ty: TmId, body: TmId) -> [Result<(), Error>; 4] {
fn def(ts: &Terms, d: DefId) -> TmId {
fn each_is_refused(g: &mut Globals, terms: &[(TmId, ErrorKind)]) {
fn fill(g: &mut Globals) -> Filled {
fn foretold(g: &Globals) -> ((DefId, DataId, RecordId), Vec<(TmId, ErrorKind)>) {
fn kind<T>(r: Result<T, Error>) -> ErrorKind {
fn naming(ts: &Terms, f: Filled) -> [(TmId, ErrorKind); 8] {
fn no_group_is_closed_over_a_load() {
fn no_group_is_closed_over_a_prepared_item() {
fn no_group_is_opened_over_a_load() {
fn no_group_is_opened_over_a_prepared_item() {
fn no_native_literals_are_bound_inside_a_group() {
fn no_native_operation_is_bound_inside_a_group() {
fn not_issued_here() -> TmId {
fn only_an_open_group_is_closed() {
fn record(ts: &Terms, r: RecordId) -> TmId {
fn take_on_trust<const N: usize>(g: &mut Globals, items: [PreparedItem; N]) {
fn the_ids_are_nobodys(
fn type0(ts: &Terms) -> TmId {
fn type1(ts: &Terms) -> TmId {
fn what_a_load_does_not_install_is_not_issued_again() {
impl antt_terms::native::NativeExtension for Idle {
struct Filled {
struct Idle;
use antt_terms::data::{ConSig, SortSig};
use antt_terms::globals::{DataName, ItemRef, PreparedItem, Statement};
use antt_terms::level::Level;
use antt_terms::native::{ExtensionRef, NativeRegistry};
use antt_terms::syntax::{ConRef, DataId, DefId, RecordId, SortRef, Terms, Tm, TmId};
use antt_terms::trust::TrustedAdmission;
use antt_terms::{Error, ErrorKind, Globals, StackBudget};
use common::*;
use common::digest::Hashed as _;
use crate::common;
use crate::judged::{Decides, judged};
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
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
