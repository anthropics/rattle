










































                        doms: vec![],
                        indices: vec![],
                        name: "x".into(),
                        name: "xs".into(),
                        sort: 0,
                        ty: b.v(0),
                    body = b.app(b.v(1), body);
                    data: b.g.next_data_id(),
                    Err(e) => e.kind,
                    false => ck.check(p).verdict,
                    FieldSig::Ext {
                    FieldSig::Rec {
                    name: "a".into(),
                    name: "x".into(),
                    Ok(()) => ErrorKind::Internal, // stands for "admitted" below
                    sort: 0,
                    true => ck.admit_trusted(TrustedAdmission::granted_by_the_user(), p),
                    ty: b.v(0),
                    ty: b.v(0),
                    },
                    },
                "N",
                .collect();
                .expect("admitted");
                .into_iter()
                .map(|p| match ck.check(p).verdict {
                .rev()
                .unwrap();
                ],
                b.g.prepare_definition("small", &[], natt(&b), b.def(five, &[]));
                b.lams(&["N", "s", "z"], body)
                b.pi("s", b.pi("_", b.v(0), b.v(1)), b.pi("z", b.v(1), b.v(2))),
                b.ty(0),
                boundary: vec![(eq0, f0), (eq1, f1)],
                boundary: vec![],
                boundary: vec![],
                boundary: vec![],
                dims: vec!["i".into()],
                dims: vec![],
                dims: vec![],
                dims: vec![],
                fields: vec![
                fields: vec![("f".into(), b.def(a, &[]))],
                fields: vec![],
                fields: vec![FieldSig::Ext {
                fields: vec![FieldSig::Ext {
                for _ in 0..k {
                last = b.t().add(Tm::App(last, last));
                let mut body = b.v(0);
                level: Level::constant(1),
                level_names: vec![],
                ls,
                match on_trust {
                name: "cons".into(),
                name: "ln".into(),
                name: "nil".into(),
                name: "pt".into(),
                name: "R".into(),
                params: vec![],
                sort: 0,
                sort: 0,
                sort: 0,
                sort: 0,
                SortRef {
                target_indices: vec![],
                target_indices: vec![],
                target_indices: vec![],
                target_indices: vec![],
                }
                }
                })
                },
                }],
                }],
            "one_shot = {one_shot}: there was room for a node"
            "the derivation outgrows an arena of 65,536 nodes"
            (deep, small)
            ));
            );
            .collect()
            .collect();
            .expect("A");
            .into_iter()
            .into_iter()
            .into_iter()
            .map(|p| ck.admit_trusted(leave, p))
            .map(|p| ck.admit_trusted(leave, p))
            .map(|p| ck.check(p).verdict)
            .next()
            .rev()
            .term(&[], b.con(bzero, &[])),
            .unwrap()
            .unwrap_err()
            .with_arena(ArenaCapacity::with_nodes(1 << 16))
            .with_max_steps(u64::MAX);
            .with_stack(stack)
            // Nat through the one-shot door; then the deep numeral and a small one, prepared
            antt_terms::trust::TrustedAdmission::granted_by_the_user(),
            assert!(ck.check(it).verdict.is_ok());
            assert!(ck.check(it).verdict.is_ok());
            b.app(head, b.v(2))
            b.g.add_definition(&format!("d{k}"), given, ty, body)
            b.g.add_definition(x, &[], ty, body).unwrap();
            b.g.body_hash(a).unwrap(),
            b.g.data_hash(n).unwrap(),
            b.g.iface_hash(a).unwrap(),
            call.is_err(),
            checked.g.body_hash(d).unwrap()
            checked.g.iface_hash(d).unwrap()
            con_tm(b, pt, &[b.def(fiber, &[Level::constant(0)])]),
            con_tm(b, pt, &[b.v(1)]),
            ConSig {
            ConSig {
            ConSig {
            ConSig {
            ErrorKind::UnknownDefinition
            ErrorKind::UnknownDefinition
            false => drop(b.g.prepare_symbol("s", top)),
            for p in items {
            g: judged(Globals::with_limits(limits)),
            g: judged(Globals::with_limits(limits)),
            indices: vec![],
            indices: vec![],
            items.push(PreparedItem::Data(b.g.prepare_data(list)));
            items.push(PreparedItem::Record(b.g.prepare_record(&record)));
            kind(b.g.add_definition("B", &[], b.ty(1), b.def(spent, &[]))),
            kind(b.g.add_definition("on-it", &[], ty1, on_it)),
            let (ty, body) = (b.ty(1), b.ty(0));
            let checking = b.g.begin_checking(&refs);
            let deep = ck.check(it.next().unwrap()).verdict;
            let five = b.g.add_definition("five", &[], natt(&b), five).unwrap();
            let five = num(&mut b, 5);
            let head = b.t().add(Tm::DataTy(
            let huge = num(&mut b, 200_000);
            let items = vec![PreparedItem::Def(p_deep), PreparedItem::Def(p_small)];
            let list = list_sig(&b, b.def(a, &[]));
            let ls = b.t().level_args(&[]);
            let mut b = B::new();
            let mut ck = checking.worker(antt_terms::StackBudget::UNLIMITED);
            let mut ck = checking.worker(antt_terms::StackBudget::UNLIMITED);
            let mut ck = checking.worker(stack);
            let mut it = items.into_iter();
            let mut last = top;
            let mut v: Vec<_> = items
            let nat = b.g.add_definition("Nat", &[], b.ty(1), nat_body).unwrap();
            let nat_body = b.pi(
            let natt = |b: &B| b.def(nat, &[]);
            let num = |b: &mut B, k: usize| {
            let p_deep = b.g.prepare_definition("deep", &[], natt(&b), huge);
            let p_small =
            let record = RecordSig {
            let refs: Vec<&PreparedItem> = items.iter().collect();
            let small = ck.check(it.next().unwrap()).verdict;
            let stack = antt_terms::StackBudget::at_thread_entry(STACK);
            loop {
            name: "K".into(),
            name: "List".into(),
            p,
            PreparedItem::Data(p_bin),
            PreparedItem::Data(p_nat),
            PreparedItem::Def(p_def),
            std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| b.g.prepare_data(sig)));
            true => drop(b.g.add_symbol(&mut Default::default(), "s", top)),
            trusted.g.body_hash(d).unwrap(),
            trusted.g.iface_hash(d).unwrap(),
            unwound.is_err(),
            v
            v.reverse();
            }
            }
            },
            },
            },
            },
            };
            };
        "a handle the arena has not issued was taken"
        "a handle the arena has not issued was taken"
        "a well-shaped signature derives at preparation"
        "Bin.zero"
        "nothing is installed before finish"
        "the driver numbers on past what it published for the load"
        "the scope pass runs on a trusted item"
        "the second A, although it was checked first"
        "{said}"
        "{}",
        "{}",
        &["a", "b", "c"],
        &["a", "b"],
        &["a", "b"],
        &["a", "b"],
        &["a", "c"],
        &["a"],
        &[],
        &[ItemRef::Data(n.data), ItemRef::Data(id)]
        &[ItemRef::Def(p_a.id()), ItemRef::Def(p_b.id())]
        &mut b,
        &mut b,
        (
        (
        (b, a, second)
        (b.g.give_body(leave, other, b.def(to, &[]))).expect_err("it leads back");
        (b.g.iface_hash(a).unwrap(), b.g.body_hash(a).unwrap()),
        (b.g.terms().get(ty_next), b.g.terms().get(body_next)),
        (c.g.add_definition("A", &[], t1, c.ty(0)).unwrap_err()).words()
        (con_tm(b, pt, &[b.v(7)]), con_tm(b, pt, &[b.v(1)]))
        (con_tm(b, pt, &[bogus]), con_tm(b, pt, &[b.v(1)]))
        (con_tm(b, pt, &[hole]), con_tm(b, pt, &[hole]))
        (iface_a, body_a)
        (one_shot.kind, &one_shot.words())
        (one_shot.kind, &one_shot.words())
        (pt_a, b.t().add(Tm::HCom(run)))
        (split.kind, &split.words()),
        (split.kind, &split.words()),
        (verdicts, installed)
        )
        )
        )
        );
        );
        );
        );
        );
        );
        *sort = 7;
        *sort = 7;
        ..crate::common::empty_record("R")
        .admit_trusted(
        .expect("A");
        .expect("no stack overflow, no stray panic");
        .join()
        .spawn(|| {
        .stack_size(STACK)
        .unwrap()
        // C first (it mentions nothing), then A, then B (which mentions A)
        // last to first
        // pt Fiber — a definition where an element of A is wanted
        ["A", "A", "X"]
        [&report.withheld, &report.on_trust, &report.assumed].map(|list| names(list)),
        ],
        ],
        ],
        antt_text::print::Printer::of(&b.g, antt_terms::StackBudget::UNLIMITED)
        assert!(
        assert!(
        assert!(ck.check(ia).verdict.is_ok());
        assert!(ck.check(ib).verdict.is_ok());
        assert!(ck.check(ic).verdict.is_ok());
        assert!(full.is_err(), "the arena has an end");
        assert!(has.iter().map(|it| &**it).eq(given.iter().copied()));
        assert_eq!(
        assert_eq!(
        assert_eq!(
        assert_eq!(
        assert_eq!(b.g.finish_checking(checking), many);
        assert_eq!(b.g.next_data_id().0, foretold.0 + 1);
        assert_eq!(b.g.trust_report().withheld.len(), 1);
        assert_eq!(d.admission, Admission::Checked);
        assert_eq!(next.0, foretold.0 + 1, "one_shot = {one_shot}");
        b.app(head, b.data_ty_(n))
        b.g.abandon_prepared();
        b.g.give_body(leave, a, body).expect_err("refused");
        b.g.lookup("A").is_none(),
        b.g.prepare_definition("A", &[], ty1, dropped)
        b.g.prepare_definition("B", &[], b.ty(1), b.def(p_a.id(), &[]));
        b.g.prepare_definition("B", &[], b.ty(1), b.def(p_a.id(), &[]));
        b.g.prepare_definition("B", &[], b.ty(1), b.def(p_a.id(), &[]));
        b.g.prepare_definition("C", &[], b.def(p_b.id(), &[]), b.def(p_a.id(), &[]));
        b.g.prepare_record(&sig(dropped))
        b.t().add(Tm::Con(ConRef { data: id, con: 0 }, a))
        before
        c.g.add_definition("A", &[], t1, c.ty(0)).unwrap();
        con: 0,
        cons: vec![
        cons: vec![
        data: b.g.cons_named("zero")[1].data,
        ErrorKind::DuplicateDefinition
        ErrorKind::DuplicateDefinition
        ErrorKind::DuplicateDefinition
        ErrorKind::DuplicateDefinition
        ErrorKind::DuplicateDefinition,
        ErrorKind::MetaInKernel,
        ErrorKind::TypeMismatch
        ErrorKind::TypeMismatch
        ErrorKind::UnknownDefinition
        ErrorKind::UnknownDefinition
        fields: vec![("f".into(), b.def(other, &[]))],
        fields: vec![("f".into(), field)],
        for it in items {
        for it in items {
        for x in ["m", "z", "a", "q"] {
        g.add_definition("after-the-panic", &[], any, any)
        if on_trust {
        items
        items
        kind(b.g.add_data(&nat_sig())),
        kind(b.g.add_definition("E", &[], b.ty(1), b.def(c, &[]))),
        kind(b.g.add_definition("E", &[], b.ty(1), b.def(c, &[]))),
        kind(b.g.add_definition("zero", &[], b.ty(1), b.ty(0))),
        kind(loaded(&mut b.g, [Def(p1), Def(p2)])),
        kind(loaded(&mut b.g, [p_a, p_b, p_c].map(Def))),
        kind(verdicts[1].clone().map(|()| 0)),
        kind(verdicts[3].clone().map(|()| 0)),
        kind(verdicts[3].clone().map(|()| 0)),
        kind(verdicts[4].clone().map(|()| 0)),
        let (ia, ib, ic) = (it.next().unwrap(), it.next().unwrap(), it.next().unwrap());
        let (on_it, ty1, ty0) = (b.def(foretold, &[]), b.ty(1), b.ty(0));
        let (refs, many): (Vec<&PreparedItem>, _) = (items.iter().collect(), items.len());
        let (ty, body) = (b.ty(1), b.ty(0));
        let [p_a, p_c] = items;
        let a = b.g.add_definition("A", &[], ty1, b.ty(0)).unwrap();
        let a = b.t().args(&[]);
        let a = p_a.id();
        let bogus = b.def(antt_terms::syntax::DefId(9_999), &[]);
        let call = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| match one_shot {
        let checking = b.g.begin_checking(&refs);
        let checking = b.g.begin_checking(&refs);
        let d =
        let d = b.g.def(a).unwrap();
        let foretold = b.g.next_data_id();
        let foretold = DefId(b.g.defs().len() as u32);
        let full = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
        let has = &b.g.def(d).unwrap().level_names;
        let head = b.t().add(Tm::DataTy(SortRef { data: id, sort: 0 }, ls));
        let hole = b.t().add(Tm::Meta(MetaId(0)));
        let hole = b.t().add(Tm::Meta(MetaId(1)));
        let i0 = b.t().add(Tm::I0);
        let i1 = b.t().add(Tm::I1);
        let installed = b.g.finish_checking(checking);
        let k_a = {
        let limits = LIMITS
        let limits = LIMITS.with_arena(ArenaCapacity::with_nodes(1 << 16));
        let ls = b.t().level_args(&[]);
        let mut b = B {
        let mut b = B {
        let mut b = B::new();
        let mut b = B::new();
        let mut c = B::new();
        let mut ck = checking.worker(antt_terms::StackBudget::UNLIMITED);
        let mut ck = checking.worker(antt_terms::StackBudget::UNLIMITED);
        let mut ck = checking.worker(antt_terms::StackBudget::UNLIMITED);
        let mut ck = checking.worker(antt_terms::StackBudget::UNLIMITED);
        let mut ck = checking.worker(antt_terms::StackBudget::UNLIMITED);
        let mut ck = checking.worker(antt_terms::StackBudget::UNLIMITED);
        let mut it = items.into_iter();
        let mut items = vec![PreparedItem::Def(p_a), PreparedItem::Def(p_b)];
        let mut v: Vec<_> = items
        let mut w = checking.worker(antt_terms::StackBudget::UNLIMITED);
        let n = b.g.add_data(&nat_sig()).unwrap();
        let next = b.g.add_definition("next", &[], ty1, ty0).unwrap();
        let p_a = b.g.prepare_definition("A", &[], ty1, b.ty(0));
        let p_b = b.g.prepare_definition("B", &[], ty1, b.def(a, &[]));
        let pt_a = con_tm(b, pt, &[b.v(1)]);
        let refs: Vec<&PreparedItem> = items.iter().collect();
        let run = b.t().args(&[i0, i1, k_a, pt_a, hole, tube]);
        let second = p_b.id();
        let sig = self_applied_face_tower(&b, 8_000);
        let t1 = c.ty(1);
        let top = b.t().add(Tm::CofTop);
        let tube = b.t().add(Tm::Bind(b.name("j"), con_tm(b, pt, &[b.v(2)])));
        let ty1 = b.ty(1);
        let ty1 = b.ty(1);
        let unwound =
        let verdicts: Vec<ErrorKind> = {
        level: antt_terms::level::Level::constant(2),
        level: Level::constant(0),
        level: Level::constant(0),
        level: Level::constant(1),
        level_names: vec![],
        level_names: vec![],
        level_names: vec![],
        name: "R".into(),
        one_shot.words()
        one_shot.words().contains("targets sort #7"),
        p.derived(),
        p_c.mentions(),
        p_def.mentions(),
        panic!("{:?}: {}", e.kind, e.words());
        params: vec![("A".into(), b.ty(0))],
        params: vec![("A".into(), elem)],
        params: vec![],
        PreparedItem::Data(p_n),
        PreparedItem::Def(p_a),
        PreparedItem::Def(p_a),
        PreparedItem::Def(p_a),
        PreparedItem::Def(p_b),
        PreparedItem::Def(p_bad),
        PreparedItem::Def(p_bad),
        PreparedItem::Def(p_c),
        PreparedItem::Def(p_c),
        PreparedItem::Def(p_dup),
        PreparedItem::Def(p_dup),
        PreparedItem::Def(p_meta),
        refusal.words()
        refusal.words().contains("cannot be admitted on trust"),
        refused.is_err(),
        refused.is_err(),
        said.contains("called while a prepared item is outstanding"),
        sorts: vec![SortSig {
        sorts: vec![SortSig {
        the_id_is_outstanding_until_it_is_abandoned(&mut b.g);
        ty_next.index() as usize >= frozen_len && body_next.index() as usize >= frozen_len,
        v
        v.reverse();
        vec![
        vec![PreparedItem::Def(p_def), PreparedItem::Data(p_nat)],
        w.admit_trusted(TrustedAdmission::granted_by_the_user(), p_a)
        w.check(p_c).verdict.expect("C");
        {
        }
        }
        }
        }
        }
        })
        }));
        }));
        };
        };
        };
        };
        }],
        }],
    (b, a, x)
    (b.g.add_definition("C", &[], b.def(a, &[]), b.ty(0))).expect("now it unfolds");
    (b.g.add_definition("named", &[], b.ty(2), b.def(a, &[]))).expect("its type alone");
    (checking.worker(antt_terms::StackBudget::UNLIMITED))
    (one_shot, derived)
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
    );
    );
    );
    );
    );
    );
    // (the door refuses before it reads a term)
    // (the one-shot door has spent its candidate's id; the other is spent when the load ends)
    // (the one-shot door has spent its candidate's id; the other is spent when the load ends)
    // (the one-shot door that was refused at its entry kept an id too)
    // [i = 0 ↦ pt ?0 | i = 1 ↦ pt ?0] — the hole in an external position
    // `A : Type 1 = Type 0` and `B : Type 1 = A`, checked; or those two, `data List (P : A)` and `record R` with a
    // `A : Type 2 = Type 1` on trust, then `C : A = Type 0` checked: the check reads `A`'s interface and unfolds it
    // `an_error_printed_during_a_declarations_own_check_sees_its_constructors` in tests/data.rs)
    // A : Type 1 = Type 0
    // a body mentioning A, built in a second load's window, likewise
    // a definition `zero` FIRST, then ℕ: the declaration is the duplicate, although checked first
    // a load: same verdict, nothing derived in between
    // a signature whose SHAPE allows no derivation is refused on trust too — nothing could stand
    // and in a tube's cofibration of a face composition: hcom 0 1 (K A) [? ↦ j. pt a] (pt a)
    // and the candidate they belong to closes and is admitted like any other
    // and the one-shot doors agree on both files
    // B : Type 1 = A        (mentions A by the id prepare announced, before A is checked)
    // blocks are disjoint and in order
    // built in the window while A is in flight: the next candidate's type and body
    // C : B = A   — ill-typed (A : Type 1, B's value is Type 0… A : Type 1 ≠ Type 0 = B) to be
    // checked definition of type A (= Type 0) unfolds A and records its body hash
    // cons (x : #3) … — index 3 under one parameter
    // data List (A : Type 0) : Type 0 where nil | cons (x : A) (xs : List A)
    // declared names — is exercised through a load's error text in antt-text's tests and by
    // empty : List ℕ = nil — prepared now, against the announced id
    // field `f : A`, taken on trust
    // gets the id after the load's last, and a term that names C's is refused
    // in for the declaration — with a message naming that (the check's own refusal of it is
    // once installed, the second `zero` prints by its sort (the in-flight case — the board's
    // one-shot door: today's verdict and text
    // only A is installed: Bad failed, and nothing after it counts
    // rejected AFTER A and B are in
    // same handles, same terms
    // that names it is refused
    // the arena is the session's again: a one-shot admission closes its block as before
    // the checked twin, for the hashes
    // the load's ids past A are spent, that of C, which was admitted, among them: the next item
    // the rejected item's id is spent: what is prepared next gets the one after it, and a term
    // what was admitted on trust is then READ by a checked item like anything else: a later,
    // whatever the signature check says first)
    // ℕ, Bin (both with `zero`), then a definition `zero`
    ];
    ];
    ];
    ];
    antt_terms::with_large_stack(|stack| {
    assert!(
    assert!(
    assert!(
    assert!(
    assert!(
    assert!(
    assert!(
    assert!(
    assert!(!derived);
    assert!(!p.derived());
    assert!(!p.derived());
    assert!(!p_bad_data.derived());
    assert!(b.g.data(id).is_none(), "nothing is installed by preparing");
    assert!(b.g.data(id).unwrap().mentions.is_empty());
    assert!(b.g.def(c).is_none());
    assert!(b.g.def(c).is_none());
    assert!(b.g.lookup("A").is_some());
    assert!(b.g.lookup("A").is_some());
    assert!(b.g.lookup("C").is_none());
    assert!(b.g.lookup("empty").is_some());
    assert!(b.g.lookup("zero").is_none());
    assert!(b.g.lookup("zero").is_some() && b.g.cons_named("zero").is_empty());
    assert!(b.g.trust_report().withheld.is_empty() && b.g.mentions_of(ItemRef::Def(a)).is_empty());
    assert!(d.trace.reads.is_empty());
    assert!(derived);
    assert!(derived);
    assert!(derived, "a hole is a leaf to the shape check");
    assert!(derived, "an item reference is a leaf to the shape check");
    assert!(e.words().contains("ill-scoped"), "{}", e.words());
    assert!(p_a.block().end <= p_b.block().start && p_b.block().end <= p_c.block().start);
    assert!(refused.contains("`a`"), "{refused}");
    assert!(small.is_ok(), "{small:?}");
    assert!(trace.contains(ItemRef::Def(a), ReadKind::Body));
    assert!(trace.contains(ItemRef::Def(a), ReadKind::Interface));
    assert!(unfolded, "{:?}", du.trace);
    assert!(verdicts[0].is_ok() && verdicts[1].is_ok() && verdicts[2].is_ok());
    assert!(verdicts[0].is_ok());
    assert!(verdicts[2].is_ok(), "C is admitted on its own merits");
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
    assert_eq!((b.held()[1], b.spent()[1]), (0, 1));
    assert_eq!((b.held()[1], b.spent()[1]), (0, 1));
    assert_eq!((b.held()[1], b.spent()[1]), (0, 2));
    assert_eq!((b.held()[1], b.spent()[1]), (0, 2));
    assert_eq!((b.held()[1], b.spent()[1]), (0, spent + 2));
    assert_eq!((split.kind, split_said), (one_shot.kind, one_shot_said));
    assert_eq!(a.0, foretold.0 + 2);
    assert_eq!(b.g.admitted_on_trust(), before + 3);
    assert_eq!(b.g.cons_named("zero").len(), 2);
    assert_eq!(b.g.data(id).unwrap().cons.len(), 2);
    assert_eq!(b.g.data(n).unwrap().admission, Admission::Trusted);
    assert_eq!(b.g.data_hash(n).unwrap(), hash_nat);
    assert_eq!(b.g.def(bad).unwrap().admission, Admission::Trusted);
    assert_eq!(b.g.def(bb).unwrap().mentions, vec![ItemRef::Def(a)]);
    assert_eq!(b.g.finish_checking(checking), 0);
    assert_eq!(b.g.finish_checking(checking), 1);
    assert_eq!(b.g.finish_checking(checking), 1);
    assert_eq!(b.g.finish_checking(checking), 1);
    assert_eq!(b.g.finish_checking(checking), 1);
    assert_eq!(b.g.finish_checking(checking), 1);
    assert_eq!(b.g.finish_checking(checking), 2);
    assert_eq!(b.g.finish_checking(checking), 3);
    assert_eq!(b.g.finish_checking(checking), 3);
    assert_eq!(b.g.lookup("A"), Some(a));
    assert_eq!(b.g.lookup("A"), Some(a));
    assert_eq!(b.g.lookup("A"), Some(a));
    assert_eq!(b.g.lookup("B"), Some(bb));
    assert_eq!(b.g.lookup("B"), Some(bb));
    assert_eq!(b.g.lookup("C"), None);
    assert_eq!(b.g.lookup("C"), Some(c));
    assert_eq!(b.g.lookup("D"), Some(d));
    assert_eq!(b.g.mentions_of(ItemRef::Def(a)), [ItemRef::Def(x)]);
    assert_eq!(b.g.terms().len(), frozen_len + 2);
    assert_eq!(d.0, c.0 + 1);
    assert_eq!(d.admission, Admission::Trusted);
    assert_eq!(du.admission, Admission::Checked);
    assert_eq!(e.kind, ErrorKind::InvalidSignature);
    assert_eq!(e.kind, ErrorKind::MetaInKernel);
    assert_eq!(e.kind, ErrorKind::MetaInKernel);
    assert_eq!(e.kind, ErrorKind::TypeMismatch);
    assert_eq!(e.kind, ErrorKind::UnknownDefinition);
    assert_eq!(id.0, n.data.0 + 1);
    assert_eq!(installed, 1);
    assert_eq!(installed, 2);
    assert_eq!(kind(deep.map(|()| 0)), ErrorKind::ResourceLimit);
    assert_eq!(n.0, a.0 + 1);
    assert_eq!(one_shot.kind, ErrorKind::InvalidSignature);
    assert_eq!(one_shot.kind, ErrorKind::UnboundVariable);
    assert_eq!(p.id(), id);
    assert_eq!(p_a.mentions(), &[] as &[ItemRef]);
    assert_eq!(p_b.id().0, p_a.id().0 + 1);
    assert_eq!(p_b.mentions(), &[ItemRef::Def(p_a.id())]);
    assert_eq!(p_c.id().0, p_a.id().0 + 2);
    assert_eq!(p_d.id().0, c.0 + 1);
    assert_eq!(p_next.id().0, dup.0 + 1);
    assert_eq!(r.0 as usize, foretold + 1);
    assert_eq!(refusal.kind, ErrorKind::InvalidSignature);
    assert_eq!(stopped.limit, Some(antt_terms::store::Resource::Body));
    assert_eq!(stopped.limit, Some(antt_terms::store::Resource::Body));
    assert_eq!(verdicts, vec![OK, ErrorKind::DuplicateDefinition]);
    assert_eq!(verdicts, vec![OK, OK, ErrorKind::DuplicateDefinition]);
    assert_eq!(verdicts[3].as_ref().unwrap_err().words(), twin);
    b.g.add_data(&bin_sig()).unwrap();
    b.g.add_data(&nat_sig()).unwrap();
    b.g.add_definition("zero", &[], b.ty(1), b.ty(0)).unwrap();
    b.g.begin_group();
    b.g.finish_checking(load);
    b.g.give_body(leave, a, b.ty(1)).expect("a body");
    b.g.give_body(leave, a, b.ty(1)).expect("a body");
    b.g.give_body(leave, a, both).expect("a body");
    b.g.give_body(leave, other, b.ty(1)).expect("a body");
    b.t().add(Tm::Con(c, a))
    const OK: ErrorKind = ErrorKind::Internal;
    const STACK: usize = 4 << 20;
    DataSig {
    DataSig {
    drop(worker);
    drop(worker);
    far.expect("some")
    for (k, given) in lists.into_iter().enumerate() {
    for b in [&mut other, &mut one] {
    for body in [b.def(a, &[]), b.def(later, &[]), unbound] {
    for d in [a, second] {
    for one_shot in [false, true] {
    for spent in [foretold, DefId(foretold.0 + 1)] {
    for to in [a, upper, twin, middle, over_a] {
    g.abandon_prepared();
    if let Err(e) = loaded(&mut b.g, [Data(p), Def(p_def)]) {
    if let FieldSig::Rec { sort, .. } = &mut shapeless.cons[1].fields[1] {
    if let FieldSig::Rec { sort, .. } = &mut sig.cons[1].fields[1] {
    let (_ia, ib) = (it.next().unwrap(), it.next().unwrap());
    let (a, bad, n) = (p_a.id(), p_bad.id(), p_n.id());
    let (a, bb, c) = (p_a.id(), p_b.id(), p_c.id());
    let (a, bb, c) = (p_a.id(), p_b.id(), p_c.id());
    let (a, p) = (p.id(), PreparedItem::Def(p));
    let (c, dup) = (p_c.id(), p_dup.id());
    let (checked, a, second) = session(false);
    let (deep, small) = std::thread::Builder::new()
    let (dropped, ty1) = (not_issued(&b), b.ty(1));
    let (e, derived) = doors_agree(&mut b, |b, pt| {
    let (e, derived) = doors_agree(&mut b, |b, pt| {
    let (e, derived) = doors_agree(&mut b, |b, pt| {
    let (e, derived) = doors_agree(&mut b, |b, pt| {
    let (e, derived) = doors_agree(&mut b, |b, pt| {
    let (f0, f1) = faces(b, pt);
    let (iface_a, body_a, hash_nat) = {
    let (mut b, _, x) = with_a_body_withheld();
    let (mut b, a, _) = with_a_body_withheld();
    let (mut b, a, _) = with_a_body_withheld();
    let (mut b, a, _) = with_a_body_withheld();
    let (mut b, a, _) = with_a_body_withheld();
    let (mut b, a, x) = with_a_body_withheld();
    let (mut b, a, x) = with_a_body_withheld();
    let (n, _zero, _suc) = nat(&mut b);
    let (other, p) = (p.id(), PreparedItem::Def(p));
    let (trusted, ..) = session(true);
    let (upper, over_a) = (above(&mut b, "upper", middle), above(&mut b, "over", a));
    let (verdicts, installed) = check_reversed(
    let (verdicts, installed) = check_reversed(
    let _ = (b.g).prepare_withheld_definition("A", &[], b.ty(2), &[DefId(1 << 20)]);
    let _ = b.g.give_body(leave, a, b.ty(0));
    let _ = b.g.give_body(leave, a, b.ty(1));
    let _ = b.g.give_body(leave, x, b.ty(0));
    let _ = ck.check(ib); // B before A
    let _ = loaded(&mut b.g, [Def(p)]);
    let _ = loaded(&mut b.g, [Def(second)]);
    let _first = b.g.prepare_definition("A", &[], ty1, b.ty(0));
    let a = b.g.add_definition("A", &[], b.ty(1), b.ty(0)).unwrap();
    let a = b.t().args(args);
    let a = p_a.id();
    let a = p_a.id();
    let a_ty = b.def(a, &[]);
    let above = |b: &mut B, x, d| b.g.add_definition(x, &[], b.ty(2), b.def(d, &[])).expect(x);
    let any = g.def(DefId(0)).expect("of the prelude").ty;
    let before = (b.g.terms().get(ty_next), b.g.terms().get(body_next));
    let before = b.g.admitted_on_trust();
    let body = other.t().add(Tm::The(other.ty(2), other.ty(1)));
    let body_next = b.ty(0);
    let both = b.pi("x", b.def(upper, &[]), b.def(twin, &[]));
    let bzero = ConRef {
    let c = p_c.id();
    let check_reversed = |b: &mut B, items: Vec<PreparedItem>| {
    let checking = b.g.begin_checking(&[&p]);
    let checking = b.g.begin_checking(&[&p]);
    let checking = b.g.begin_checking(&[&p]);
    let checking = b.g.begin_checking(&refs);
    let checking = b.g.begin_checking(&refs);
    let checking = b.g.begin_checking(&refs);
    let checking = b.g.begin_checking(&refs);
    let checking = b.g.begin_checking(&refs);
    let checking = b.g.begin_checking(&refs);
    let checking = b.g.begin_checking(&refs);
    let checking = b.g.begin_checking(&refs);
    let d = b.g.add_definition("D", &[], ty1, b.def(a, &[])).unwrap();
    let d = b.g.add_definition("D", &[], ty1, use_a).unwrap();
    let d = b.g.def(a).unwrap();
    let derived = p.derived();
    let dropped = not_issued(&b);
    let du = b.g.def(u).unwrap();
    let eq0 = b.t().add(Tm::CofEq(i, b.t().add(Tm::I0)));
    let eq1 = b.t().add(Tm::CofEq(i, b.t().add(Tm::I1)));
    let far = (0..b.t().len() + 8).map(|_| other.add(Tm::I0)).last();
    let fiber = b.g.prelude().fiber;
    let foretold = b.g.records().len();
    let foretold = DefId(b.g.defs().len() as u32);
    let frozen_len = b.g.terms().len();
    let i = b.v(0);
    let id = b.g.next_data_id();
    let id = b.g.next_data_id();
    let item = Data(p);
    let items = [PreparedItem::Def(p_a), PreparedItem::Def(p_c)];
    let items = vec![
    let items = vec![
    let items = vec![
    let items = vec![PreparedItem::Data(p_bad_data)];
    let items = vec![PreparedItem::Def(p_a), PreparedItem::Def(p_b)];
    let items = vec![PreparedItem::Def(p_a)];
    let items = vec![PreparedItem::Def(p_c)];
    let later = (b.g.add_definition("later", &[], b.ty(2), b.def(a, &[]))).expect("later");
    let leave = antt_terms::trust::TrustedAdmission::granted_by_the_user();
    let leave = antt_terms::trust::TrustedAdmission::granted_by_the_user();
    let leave = antt_terms::trust::TrustedAdmission::granted_by_the_user();
    let leave = antt_terms::trust::TrustedAdmission::granted_by_the_user();
    let leave = antt_terms::trust::TrustedAdmission::granted_by_the_user();
    let leave = antt_terms::trust::TrustedAdmission::granted_by_the_user();
    let leave = antt_terms::trust::TrustedAdmission::granted_by_the_user();
    let leave = TrustedAdmission::granted_by_the_user();
    let list_ty0 = {
    let lists: [&[&str]; 7] = [
    let load = b.g.begin_checking(&[&item]);
    let meta = b.t().add(Tm::Meta(MetaId(0)));
    let middle = (b.g.add_definition("middle", &[], b.ty(2), record)).expect("middle");
    let mut b = B::new();
    let mut b = B::new();
    let mut b = B::new();
    let mut b = B::new();
    let mut b = B::new();
    let mut b = B::new();
    let mut b = B::new();
    let mut b = B::new();
    let mut b = B::new();
    let mut b = B::new();
    let mut b = B::new();
    let mut b = B::new();
    let mut b = B::new();
    let mut b = B::new();
    let mut b = B::new();
    let mut b = B::new();
    let mut b = B::new();
    let mut b = B::new();
    let mut b = B::new();
    let mut b = B::new();
    let mut b = B::new();
    let mut b = B::new();
    let mut b = B::new();
    let mut b = B::new();
    let mut b = B::new();
    let mut b = B::new();
    let mut ck = checking.worker(antt_terms::StackBudget::UNLIMITED);
    let mut it = items.into_iter();
    let mut one = B::new();
    let mut other = B { g: b.g.hand() };
    let mut other = B { g: one.g.hand() };
    let mut shapeless = list_sig(&b, b.ty(0));
    let mut sig = list_sig(&b, b.ty(0));
    let mut worker = checking.worker(antt_terms::StackBudget::UNLIMITED);
    let mut worker = checking.worker(antt_terms::StackBudget::UNLIMITED);
    let mut worker = load.worker(antt_terms::StackBudget::UNLIMITED);
    let n = b.g.add_definition("Next", &[], ty_next, body_next).unwrap();
    let names = |list: &[std::sync::Arc<str>]| list.join(" ");
    let nat_ty = b.data_ty_(SortRef { data: n, sort: 0 });
    let nil = {
    let one_shot = b.g.add_data(&k_sig(b, &faces)).unwrap_err();
    let one_shot = b.g.add_data(&sig.clone()).unwrap_err();
    let one_shot = b.g.add_data(&sig.clone()).unwrap_err();
    let one_shot_said = common::said(&one_shot, b.g.showing());
    let other = Terms::new();
    let p = (b.g).prepare_withheld_definition("A", &[], b.ty(2), &[x]);
    let p = (b.g).prepare_withheld_definition("B", &[], b.ty(2), &[x]);
    let p = b.g.prepare_data(k_sig(b, &faces));
    let p = b.g.prepare_data(sig);
    let p = b.g.prepare_data(sig);
    let p = b.g.prepare_data(sig);
    let p = b.g.prepare_withheld_definition("A", &[], b.ty(2), &[]);
    let p = PreparedItem::Def(b.g.prepare_definition("C", &[], b.def(a, &[]), b.ty(0)));
    let p1 = b.g.prepare_definition("A", &[], ty1, b.ty(0));
    let p2 = b.g.prepare_definition("A", &[], ty1, b.ty(0));
    let p_a = b.g.prepare_definition("A", &[], b.ty(2), b.ty(1));
    let p_a = b.g.prepare_definition("A", &[], ty1, b.ty(0));
    let p_a = b.g.prepare_definition("A", &[], ty1, b.ty(0));
    let p_a = b.g.prepare_definition("A", &[], ty1, b.ty(0));
    let p_a = b.g.prepare_definition("A", &[], ty1, b.ty(0));
    let p_a = b.g.prepare_definition("A", &[], ty1, b.ty(0));
    let p_a = b.g.prepare_definition("A", &[], ty1, b.ty(0));
    let p_b =
    let p_b =
    let p_b =
    let p_bad = b.g.prepare_definition("Bad", &[], b.ty(0), b.ty(0)); // Type 0 : Type 0
    let p_bad = b.g.prepare_definition("Bad", &[], b.ty(0), b.ty(0)); // Type 0 : Type 0 — no
    let p_bad_data = b.g.prepare_data(shapeless);
    let p_bin = b.g.prepare_data(bin_sig());
    let p_c =
    let p_c = b.g.prepare_definition("C", &[], b.def(a, &[]), b.ty(0));
    let p_c = b.g.prepare_definition("C", &[], ty1, b.ty(0));
    let p_c = b.g.prepare_definition("C", &[], ty1, b.ty(0));
    let p_c = b.g.prepare_definition("C", &[], ty1, b.ty(0)); // independent of A and B
    let p_d = b.g.prepare_definition("D", &[], ty1, b.ty(0));
    let p_def = b.g.prepare_definition("empty", &[], list_ty0, nil);
    let p_def = b.g.prepare_definition("zero", &[], b.ty(1), b.ty(0));
    let p_def = b.g.prepare_definition("zero", &[], b.ty(1), b.ty(0));
    let p_dup = b.g.prepare_definition("A", &[], ty1, b.ty(0));
    let p_dup = b.g.prepare_definition("A", &[], ty1, b.ty(0)); // A again
    let p_meta = b.g.prepare_definition("M", &[], ty1, meta);
    let p_n = b.g.prepare_data(nat_sig());
    let p_nat = b.g.prepare_data(nat_sig());
    let p_nat = b.g.prepare_data(nat_sig());
    let p_next = b.g.prepare_definition("Next", &[], ty1, b.ty(0));
    let pt = ConRef { data: id, con: 0 };
    let r = b.g.add_record(&sig(b.ty(0))).unwrap();
    let record = b.g.add_record(&record).expect("R");
    let record = b.t().add(Tm::RecordTy(record, b.t().level_args(&[])));
    let record = RecordSig {
    let refs: Vec<&PreparedItem> = items.iter().collect();
    let refs: Vec<&PreparedItem> = items.iter().collect();
    let refs: Vec<&PreparedItem> = items.iter().collect();
    let refs: Vec<&PreparedItem> = items.iter().collect();
    let refs: Vec<&PreparedItem> = items.iter().collect();
    let refs: Vec<&PreparedItem> = items.iter().collect();
    let refs: Vec<&PreparedItem> = items.iter().collect();
    let refs: Vec<&PreparedItem> = items.iter().collect();
    let refusal = {
    let refused = format!("{:?}", other.g.promise().unwrap_err());
    let refused = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
    let refused = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
    let refused = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
    let report = b.g.trust_report();
    let said = refused.expect_err("an id is outstanding");
    let said = said.downcast_ref::<String>().expect("words");
    let second = b.g.prepare_definition("B", &[], ty1, b.ty(0));
    let session = |on_trust: bool| {
    let sig = list_sig(&b, b.ty(0));
    let sig = list_sig(&b, b.v(3));
    let sig = |field| RecordSig {
    let spent = b.spent()[1];
    let split = loaded(&mut b.g, [Data(p)]).unwrap_err();
    let split = loaded(&mut b.g, [Data(p)]).unwrap_err();
    let split = worker.check(item).verdict.unwrap_err();
    let split_said = common::said(&split, worker.last_check().expect("checked"));
    let stopped = (b.g.add_definition("C", &[], b.def(a, &[]), b.ty(0))).expect_err("it unfolds A");
    let stopped = worker.check(p).verdict.expect_err("it unfolds A");
    let trace = &b.g.def(c).unwrap().trace;
    let twin = above(&mut b, "twin", middle);
    let twin = {
    let ty1 = b.ty(1);
    let ty1 = b.ty(1);
    let ty1 = b.ty(1);
    let ty1 = b.ty(1);
    let ty1 = b.ty(1);
    let ty1 = b.ty(1);
    let ty1 = b.ty(1);
    let ty1 = b.ty(1);
    let ty_next = b.ty(1);
    let u = b.g.add_definition("U", &[], a_ty, nat_ty).unwrap();
    let unbound = b.g.terms().add(Tm::Var(antt_terms::syntax::Ix(0)));
    let unfolded = (du.trace).contains(ItemRef::Def(a), antt_terms::trace::ReadKind::Body);
    let use_a = b.def(a, &[]);
    let verdicts: Vec<_> = {
    let verdicts: Vec<_> = {
    let x = (b.g.add_assumed_definition("X", &[], b.ty(1))).expect("X");
    loaded(&mut b.g, [Def(p_d)]).unwrap();
    loaded(&mut b.g, [Def(p_next)]).unwrap();
    other.g.begin_group();
    other.g.give_body(leave, a, body).expect("a body");
    the_id_is_outstanding_until_it_is_abandoned(&mut b.g);
    the_id_is_outstanding_until_it_is_abandoned(&mut b.g);
    use antt_terms::trace::ReadKind;
    use antt_terms::trust::TrustedAdmission;
    use antt_terms::trust::TrustedAdmission;
    use antt_terms::trust::{Admission, TrustedAdmission};
    worker.admit_trusted(leave, p).expect("B");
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
    }));
    }));
    }));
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
    };
#[should_panic(expected = "a group is open")]
#[should_panic(expected = "begin_checking: the definition `B` is LISTED OUT OF ITS PLACE")]
#[should_panic(expected = "comes in on trust alone")]
#[should_panic(expected = "is not withheld")]
#[should_panic(expected = "is not withheld")]
#[should_panic(expected = "is said to rest on what is not there")]
#[should_panic(expected = "read before it is published")]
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
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! items PREPARED — terms frozen, ids fixed, data declarations derived — before any is checked,
//! Loads (`docs/parallelism.md`, stage two, Phase A / Phase B): a whole file's
//! then checked and published in order; and the invariants that hold the two halves together.
/// (`docs/kernel/signatures.md`, "Names"), by FILE order whatever order items are checked in: two
/// (the surface driver elaborating declaration i+1 while i is checked).
/// (What the body names could be withdrawn with the group.)
/// `Checked`, refuses a taken name in `check`'s own words (two globals must never share a name,
/// `data K (A : Type 0) : Type 0 where pt : A → K A | ln : (a : A) (i : 𝕀) → K A [i = 0 ↦ f0 | i = 1 ↦ f1]`
/// `finish_checking` keeps its handle and its meaning, unseen by the tasks, and a definition over
/// A `prepare_…` takes its id before it reads or writes a term, so one that panics while it prepares an item keeps the id, and the id
/// A body is refused that leads back to its definition, also through a later one, or that is out of scope. The definition stays withheld.
/// a check refuses it. The session counts what it installed on trust.
/// A check that needs a withheld body says neither yes nor no. One that needs the type alone goes through, and so does the first once the body has come.
/// A data declaration is derived when PREPARED — before its parameter types are even checked —
/// A definition has the level names that it was given, whatever the one before had.
/// a duplicate among the load's items is the LATER one's error whatever order they are checked.
/// A duplicate name is refused when the prepared item is submitted, in the kernel's usual
/// A handle that `b`'s arena has not issued, nor is about to.
/// A hole in a face is a leaf to the shape check and to derivation (refusing it
/// A session with the axiom `X : Type 1`, and `A : Type 2` with its body withheld, said to rest on `X`.
/// A signature whose SHAPE does not allow deriving (a recursive field targeting a sort the
/// A symbol's sort `𝔽` is a node that the kernel writes itself. It writes it after the id is taken, so a full arena leaves the id
/// A two-phase load decides shared constructor names as the one-shot doors do
/// A worker goes by the arena as it stood when the worker was made. A body that another hand writes later has not come for it.
/// Admission ON TRUST (`antt_terms::trust`): `Worker::admit_trusted` publishes a prepared item
/// After a call has panicked and kept its id: a one-shot door is refused in words, [`Globals::abandon_prepared`] spends the id, and
/// An API-built face mentioning a definition that does not exist is an ordinary rejection:
/// An item reaching one it mentions before that one is published is the scheduler's bug, and
/// An out-of-scope index in a field type is a shape failure too (derivation re-scopes field
/// An out-of-scope variable inside a face's external subterm is refused by the boundary
/// and a definition using its constructors can be prepared against the announced id; both
/// and neither panics; returns whether preparation derived. The signature is built afresh for each
/// and the declaration refused — the board tells definition, sort and record names (which
/// and the same worker admits the next.
/// as the one-shot door rejects it.
/// computes the hashes `check` computes, marks each item `Trusted` where the checked twin is
/// declaration derives at preparation and is rejected where a hole always is — when the face
/// declaration does not have) is prepared without deriving and rejected by the signature check
/// declaration's).
/// declarations sharing `zero` are both admitted and a definition `zero` after them is the
/// depth is heap) — is that item's `ResourceLimit` verdict,
/// door, on the id that its declaration will get: the first door's refusal spends the first id.
/// duplicate; a definition `zero` BEFORE a declaration with a constructor `zero` is admitted
/// exclude everything) from constructor names (which exclude only those and their own
/// grammar (so by the shape check and by the signature check alike): prepared without deriving,
/// has just taken another on trust keeps its trace.
/// Here the body is a handle that was not issued. A term written on the foretold id names nothing afterward.
/// however the second arrives), and runs the scope pass: a metavariable in a body is refused as
/// in file order afterward; the session's arena appendable throughout.
/// index 0), built against the id the declaration will get.
/// Installation stops at the first item not admitted; the rest of the board's ids are spent;
/// is nobody's.
/// is typed.
/// it — begun during the load, closed after it — is admitted as if it had been built afterward
/// mentions as written. The id of the one that is rejected is spent.
/// nothing looks the name up before the boundary check has refused the reference.
/// Of several names that another hand has taken, the least is named.
/// Phase B through the board: items checked — in any order their mentions allow — by a
/// published when the load began), so a term built between `begin_checking` and
/// References to other items are leaves to the shape check too (derivation copies them);
/// rejected in the signature check's words, no panic.
/// That no read is recorded is said of a task, not of the worker that runs it: an item that is checked on a worker which
/// the checker's own recursion on the term cannot fit in 4 MiB (conversion would not do: its
/// the driver keeps its writers (checking tasks only read, through snapshots of what was
/// The hashes of what was taken on trust are
/// the kernel says so rather than wait.
/// The one-shot door and a load agree on [`k_sig`] with `faces` — same verdict, same words —
/// The parallel checker's path under a stack budget (what a pool thread runs: `Checking::worker`
/// The same for the data door, where the preparation unwinds late: the derivation fills the smallest arena there is. (Eight
/// The same for the record door, whose field type is such a handle.
/// the session goes on.
/// then admitted in order: the same table as admitting them one by one, ids as announced,
/// then check in order.
/// there would make the kernel's "shape ⊆ signature check" invariant fire on user input): the
/// those that a session which checked the items gives. (The kernel makes no hash at either admission.)
/// thousand levels: the signature takes a quarter of the nodes, and the derivation wants more than twice what there is.)
/// thread's stack — a numeral written out as two hundred thousand nested applications, which
/// Three definitions prepared up front, each built against the ids the earlier ones WILL have,
/// to nobody too, at `prepare_symbol` and at the one-shot door.
/// types and must not meet one): prepared without deriving, rejected by the scope check exactly
/// untyped — an ILL-TYPED definition (`Type 0 : Type 0`) among them, which is the point —,
/// What an earlier gift has walked hides no circle from a later one.
/// What the session builds in its own arena WHILE a load is being checked survives the load:
/// what they denote is the boundary check's to judge, as before.
/// with its usual verdict — the shape check never speaks to the user.
/// with the thread's own budget, then `check`): an item whose check recurses deeper than the
/// with the two face terms supplied (scoped under A, a, i: `A` is index 2, `a` index 1, `i`
/// words — the driver's earlier refusal is a courtesy, not the authority.
/// worker, published into the board as they pass, and installed into the session
fn a_body_given_while_a_load_is_checked_has_not_come_for_its_worker() {
fn a_body_is_given_once() {
fn a_body_that_leads_back_to_its_definition_is_refused() {
fn a_circle_through_two_gifts_is_refused() {
fn a_data_declaration_is_derived_at_preparation_and_usable_by_the_next_item() {
fn a_definition_has_its_own_level_names() {
fn a_definition_with_its_body_withheld_is_not_checked() {
fn a_hole_in_a_face_derives_and_is_rejected_when_the_face_is_typed() {
fn a_load_decides_shared_constructor_names_by_file_order() {
fn a_nonexistent_definition_in_a_face_is_refused_not_a_panic() {
fn a_preparation_of_a_data_declaration_that_unwinds_keeps_its_id() {
fn a_preparation_of_a_record_that_panics_keeps_its_id() {
fn a_preparation_that_panics_keeps_its_id() {
fn a_prepared_definition_out_of_order_is_a_driver_bug() {
fn a_prepared_duplicate_is_refused_at_submission() {
fn a_shapeless_signature_derives_nothing_and_is_rejected_as_usual() {
fn a_symbol_that_meets_a_full_arena_keeps_its_id() {
fn a_withheld_body_stops_the_check_that_wants_it_until_it_is_given() {
fn a_withheld_definition_rests_on_earlier_ones_alone() {
fn a_worker_under_a_stack_budget_refuses_the_deep_item_and_admits_the_next() {
fn admission_on_trust_publishes_unchecked_with_a_checks_hashes_and_refuses_taken_names() {
fn an_axiom_is_given_no_body() {
fn an_ill_scoped_face_external_is_refused_by_grammar_on_both_doors() {
fn an_ill_scoped_field_type_is_a_shape_failure_and_an_ordinary_rejection() {
fn an_item_checked_after_one_taken_on_trust_on_the_same_worker_keeps_its_trace() {
fn an_item_checked_before_its_mentions_are_published_panics() {
fn an_item_reference_in_a_face_derives_and_is_judged_by_typing() {
fn con_tm(b: &B, c: ConRef, args: &[TmId]) -> TmId {
fn doors_agree(b: &mut B, faces: impl Fn(&B, ConRef) -> (TmId, TmId)) -> (antt_terms::Error, bool) {
fn installation_stops_at_the_first_failure_and_duplicates_are_decided_by_file_order() {
fn k_sig(b: &B, faces: impl FnOnce(&B, ConRef) -> (TmId, TmId)) -> DataSig {
fn list_sig(b: &B, elem: TmId) -> DataSig {
fn no_body_is_given_inside_a_group() {
fn not_issued(b: &B) -> TmId {
fn of_several_taken_names_the_least_is_named() {
fn prepared_definitions_are_admitted_in_order_with_their_announced_ids() {
fn terms_built_in_the_window_during_a_load_survive_it() {
fn the_board_admits_in_any_admissible_order_and_installs_in_file_order() {
fn the_id_is_outstanding_until_it_is_abandoned(g: &mut Globals) {
fn what_is_taken_on_trust_hashes_as_what_is_checked() {
fn with_a_body_withheld() -> (B, DefId, DefId) {
use antt_terms::data::{ConSig, DataSig, FieldSig, SortSig};
use antt_terms::error::ErrorKind;
use antt_terms::globals::{ItemRef, PreparedItem};
use antt_terms::record::RecordSig;
use antt_terms::syntax::{ArenaCapacity, ConRef, MetaId, SortRef, Tm};
use antt_text::digest::Hashed as _;
use crate::build::*;
use crate::common::loaded;
use crate::data::{bin_sig, kind, nat, nat_sig, self_applied_face_tower};
use PreparedItem::{Data, Def};
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
