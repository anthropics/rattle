




















                            doms: vec![],
                            doms: vec![],
                            indices: vec![],
                            indices: vec![],
                            name: "l".into(),
                            name: "r".into(),
                            sort: 0,
                            sort: 0,
                        doms: vec![("x".into(), b.v(0))],
                        FieldSig::Rec {
                        FieldSig::Rec {
                        indices: vec![],
                        name: "f".into(),
                        name: "X".into(),
                        sort: 0,
                        ty: b.ty(0),
                        },
                        },
                    (ts.add(Tm::CofEq(i, i0)), b.con(s_con(1), &[held])),
                    (ts.add(Tm::CofEq(i, i1)), b.con(s_con(0), &[])),
                    (ts.add(Tm::CofEq(k, i0)), lp_face),
                    (ts.add(Tm::CofEq(k, i1)), lp_face),
                    (ts.add(Tm::CofEq(l2, i0)), nest),
                    (ts.add(Tm::CofEq(l2, i1)), nest),
                    ],
                    boundary: vec![],
                    boundary: vec![],
                    dims: vec![],
                    dims: vec![],
                    doms: vec![("p".into(), b.app(b.v(1), b.v(0)))],
                    doms: vec![],
                    doms: vec![],
                    doms: vec![],
                    fields: vec![
                    fields: vec![],
                    FieldSig::Ext {
                    FieldSig::Rec {
                    indices: vec![],
                    indices: vec![],
                    indices: vec![],
                    indices: vec![],
                    name: "b".into(),
                    name: "b".into(),
                    name: "f".into(),
                    name: "leaf".into(),
                    name: "n".into(),
                    name: "node".into(),
                    name: "s".into(),
                    name: "t".into(),
                    sort: 0,
                    sort: 0,
                    sort: 0,
                    sort: 0,
                    sort: 0,
                    sort: 1,
                    target_indices: vec![],
                    target_indices: vec![],
                    ty: b.v(1),
                    ty: t_ty,
                    },
                    },
                ],
                ],
                ],
                ],
                boundary: vec![
                boundary: vec![
                boundary: vec![
                boundary: vec![],
                boundary: vec![],
                boundary: vec![],
                boundary: vec![],
                boundary: vec![],
                boundary: vec![],
                boundary: vec![],
                boundary: vec![],
                boundary: vec![],
                boundary: vec![],
                con: 99,
                con: 99,
                ConSig {
                ConSig {
                data: nat.data,
                data: nat.data,
                data: nat.data,
                dims: vec!["i".into()],
                dims: vec!["i".into()],
                dims: vec!["k".into(), "l".into()],
                dims: vec!["k".into()],
                dims: vec![],
                dims: vec![],
                dims: vec![],
                dims: vec![],
                dims: vec![],
                dims: vec![],
                dims: vec![],
                dims: vec![],
                dims: vec![],
                fields: vec![
                fields: vec![],
                fields: vec![],
                fields: vec![],
                fields: vec![],
                fields: vec![],
                fields: vec![],
                fields: vec![FieldSig::Ext {
                fields: vec![FieldSig::Rec {
                fields: vec![FieldSig::Rec {
                fields: vec![FieldSig::Rec {
                fields: vec![rec("x")],
                fields: vec![rec("x")],
                FieldSig::Ext {
                FieldSig::Rec {
                indices: vec![],
                indices: vec![],
                indices: vec![],
                indices: vec![],
                indices: vec![],
                name: "base".into(),
                name: "Big".into(),
                name: "Even".into(),
                name: "f".into(),
                name: "inT".into(),
                name: "loop".into(),
                name: "mkBig".into(),
                name: "mkS".into(),
                name: "Odd".into(),
                name: "pt".into(),
                name: "S".into(),
                name: "seg".into(),
                name: "suc".into(),
                name: "T".into(),
                name: "twice".into(),
                name: "x".into(),
                name: "zero".into(),
                name: "zero".into(),
                name: format!("lp{n}"),
                name: format!("tw{n}"),
                sort: 0,
                sort: 0,
                sort: 0,
                sort: 0,
                sort: 0,
                sort: 0,
                sort: 0,
                sort: 0,
                sort: 0,
                sort: 0,
                sort: 0,
                sort: 0,
                sort: 1,
                sort: 7,
                target_indices: vec![],
                target_indices: vec![],
                target_indices: vec![],
                target_indices: vec![],
                target_indices: vec![],
                target_indices: vec![],
                target_indices: vec![],
                target_indices: vec![],
                target_indices: vec![],
                target_indices: vec![],
                target_indices: vec![],
                target_indices: vec![],
                target_indices: vec![],
                ty: bad_field_ty,
                ty: shared_ty(ts),
                },
                },
                }, // p : P s (ctx S P s)
                }, // s : S   (ctx S P)
                }],
                }],
                }],
                }],
            "[needs a calm machine] it took {:?} to be refused",
            "the stopped derivation built more than its limit: {added} nodes past the signature"
            "{}",
            ("P".into(), b.pi("_", b.v(0), b.ty(0))),
            ("S".into(), b.ty(0)),
            .expect("Bin admitted: its zero is another sort's");
            .expect_err("two `step`s in one signature");
            .expect_err("two `twice` of one declaration");
            // an index type over the parameter: `big` is closed, so it fits at any depth
            // mkBig : (X : Type 0) →Ext (f : X →ext S) → Big ;  mkS : (b : Big) → S
            // the index of `c`'s target: leaf
            ],
            ],
            added < 11_000,
            boundary: vec![],
            boundary: vec![],
            boundary: vec![],
            con("step", vec![rec("e", 0)], 1),
            con("step", vec![rec("o", 1)], 0),
            con("zero", vec![], 0),
            ConRef {
            ConRef {
            ConRef { data: d, con: 0 },
            ConRef { data: d, con: 1 },
            cons: vec![
            ConSig {
            ConSig {
            ConSig {
            ConSig {
            ConSig {
            ConSig {
            ConSig {
            ConSig {
            ConSig {
            ConSig {
            ConSig {
            ConSig {
            ConSig {
            dims: vec![],
            dims: vec![],
            dims: vec![],
            e.words()
            e.words().contains("by the time it stopped"),
            fields: vec![
            fields: vec![("T".into(), b.ty(0))],
            fields: vec![FieldSig::Ext {
            fields: vec![FieldSig::Ext {
            indices: vec![("i".into(), shared_ty(ts))],
            indices: vec![],
            indices: vec![],
            indices: vec![],
            indices: vec![],
            indices: vec![],
            indices: vec![],
            indices: vec![],
            indices: vec![],
            level: Level::constant(0),
            level: Level::constant(1),
            level_names: vec![],
            level_names: vec![],
            name: "Bin".into(),
            name: "Box".into(),
            name: "box".into(),
            name: "c".into(),
            name: "D".into(),
            name: "S".into(),
            name: "sup".into(),
            name: "S¹".into(),
            name: "twice".into(),
            name: "W".into(),
            name: "ℕ".into(),
            name: "⊥".into(),
            name: format!("R{n}"),
            no_args,
            no_levels,
            params: vec![],
            params: vec![],
            plain(&format!("b{n}"), vec![]),
            plain(&format!("nd{n}"), vec![rec("x")]),
            sort: 0,
            sort: 0,
            sort: 0,
            SortRef {
            SortRef { data: d, sort: 0 },
            sorts: vec![SortSig {
            SortSig {
            SortSig {
            SortSig {
            SortSig {
            started.elapsed()
            started.elapsed() < std::time::Duration::from_secs(5),
            target_indices: vec![],
            target_indices: vec![],
            target_indices: vec![b.con(leaf, &[])],
            ts.args(&[]),
            ty,
            under(bad_arity),
            under(bad_con),
            under(bad_record),
            under(bad_sort),
            },
            },
            },
            },
            },
            },
            },
            },
            },
            },
            },
            },
            },
            },
            },
            },
            },
            },
            },
            },
            }],
            }],
            }],
         ((s : S) → (f : P s → W S P) → ((p : P s) → P' (f p)) → P' (sup s f)) → \
         (x : W S P) → P' x"
        "(S : Type 0) → (P : S → Type 0) → (P' : W S P → Type κ) → \
        "[needs a calm machine] preparing it took {:?}",
        "[needs a calm machine] preparing it took {:?}",
        "A",
        "Bin's zero at ℕ"
        "preparing a path constructor whose face holds a {n}-node shared term added {added} terms"
        "preparing a signature over a {n}-node shared term added {added} terms"
        "suc zero"
        "twice Bin.zero"
        "{}",
        "{}",
        "ℕ's zero under Bin's twice"
        &["A", "x"],
        (
        (
        )
        )
        ));
        ));
        ));
        );
        );
        );
        .expect("Bin2 with constructors zero, suc");
        .expect("twice Bin.zero : Bin");
        .unwrap_or_else(|e| panic!("{}", e.words()));
        .with_level_names(vec!["κ".into()]);
        // a thousand levels at a 10,000-step limit: refused as a resource limit, promptly, naming the
        // and the session took nothing from it: the next declaration is admitted as usual
        // constructor — the message says the derivation built about the limit, not all the tower
        // data T : Type 0 where leaf : T; node : T → T → T
        // the U [⊤ ↦ ℕ | 0=1 ↦ Con#99]  — the second component is dead and ill-scoped
        // three levels: admitted (and checked: the derived terms are re-checked by the kernel)
        // would take — and what it had built, about the limit's worth, stays in the arena as dead nodes
        ],
        ],
        ],
        ],
        ],
        ],
        ],
        ],
        ],
        ],
        added < 200 * n,
        added < 200 * n,
        antt_text::print::Printer::of(&b.g, antt_terms::StackBudget::UNLIMITED).term(&[], one),
        antt_text::print::Printer::of(&b.g, antt_terms::StackBudget::UNLIMITED).term(&[], t)
        assert!(
        assert!(
        assert!(
        assert!(b.g.lookup_data("tw1000").is_none());
        assert!(e.words().contains("`tw1000`"), "{}", e.words());
        assert_eq!(e.kind, ErrorKind::ResourceLimit, "{}", e.words());
        b.apps(b.elim(bot, &[a]), &[b.lam("_", b.v(2)), b.v(0)]),
        b.g.add_data(&bin_sig())
        b.g.add_data(&sig)
        b.g.add_data(&sig).expect("a three-level tower is admitted");
        b.g.add_data(&twice_twice)
        b.g.set_limits(limits);
        b.g.set_limits(limits);
        b.g.set_limits(limits.with_max_steps(10_000));
        b.pi("_", b.data_ty(bot, &[]), b.v(1)),
        b.ty_l(a.clone()),
        boundary: vec![],
        boundary: vec![],
        ConRef { data: bin, con: 0 },
        ConRef { data: bin, con: 1 },
        ConRef { data: d, con: 0 },
        ConRef { data: d, con: 1 },
        cons: vec![
        cons: vec![
        cons: vec![
        cons: vec![
        cons: vec![
        cons: vec![
        cons: vec![
        cons: vec![],
        cons: vec![ConSig {
        cons: vec![ConSig {
        cons: vec![ConSig {
        DataSig::first_unavailable_of(&["A", "A", "B"], &[], b_taken, none),
        DataSig::first_unavailable_of(&["A", "B", "A"], &[], none, none),
        DataSig::first_unavailable_of(&["A"], &["c", "A"], none, none),
        DataSig::first_unavailable_of(&["A"], &["c", "d", "c"], none, none),
        DataSig::first_unavailable_of(&["A"], &["c"], c_taken, none),
        DataSig::first_unavailable_of(&["A"], &["c"], none, c_taken),
        DataSig::first_unavailable_of(&["B", "B"], &[], b_taken, none),
        DataSig::first_unavailable_of(&["c"], &["c"], none, c_taken),
        dims: vec![],
        dims: vec![],
        doms: vec![],
        doms: vec![],
        e.words()
        e.words()
        e.words().contains("gives the name `step` twice"),
        e.words().contains("gives the name `twice` twice"),
        Err(e) => e.kind,
        ErrorKind::CannotInfer
        ErrorKind::ConstructorArity
        ErrorKind::DuplicateDefinition
        ErrorKind::DuplicateDefinition
        ErrorKind::DuplicateDefinition
        ErrorKind::DuplicateDefinition
        ErrorKind::DuplicateDefinition
        ErrorKind::DuplicateDefinition
        ErrorKind::DuplicateDefinition
        ErrorKind::ExpectedDataType
        ErrorKind::ExpectedDataType,
        ErrorKind::ExpectedDataType,
        ErrorKind::LevelArity
        ErrorKind::LevelArity
        ErrorKind::TypeMismatch
        ErrorKind::TypeMismatch
        ErrorKind::UnknownData
        ErrorKind::UnknownData
        ErrorKind::UnknownData
        ety,
        fields,
        fields,
        indices: vec![],
        indices: vec![],
        kind(b.g.add_data(&con_named_b1)),
        kind(b.g.add_data(&con_named_b1)),
        kind(b.g.add_data(&sort_named_zero)),
        kind(b.g.add_data(&twice_twice)),
        kind(b.g.add_definition("deadArity", &[], ty, dead_arity)),
        kind(b.g.add_definition("deadCon", &[], ty, dead_con)),
        kind(b.g.add_definition("deadRecord", &[], ty, dead_record)),
        kind(b.g.add_definition("deadSort", &[], ty, dead_sort)),
        kind(b.g.add_definition("e1", &[], bin_ty, b.con(twice, &[b.con(zero, &[])]))),
        kind(b.g.add_definition("e1", &[], nat_ty, b.con(suc, &[b.ty(0)]))),
        kind(b.g.add_definition("e2", &[], nat_ty, b.con(bzero, &[]))),
        kind(b.g.add_definition("e2", &[], nat_ty, b.con(suc, &[]))),
        kind(b.g.add_definition("e3", &[], b.ty(0), b.con(zero, &[]))),
        kind(b.g.add_definition("e4", &[], b.ty(1), b.app(b.con(zero, &[]), b.ty(0)))),
        kind(b.g.add_definition("e5", &[], b.ty(1), nat_ty)),
        kind(b.g.add_definition("e6", &[], b.ty(0), b.elim(n, &[]))),
        kind(b.g.add_definition("suc", &[], b.ty(0), nat_ty)),
        kind(b.g.add_definition("zero", &[], b.ty(1), b.ty(0))),
        kind(b.g.add_record(&antt_terms::record::RecordSig {
        let (i0, i1) = (ts.add(Tm::I0), ts.add(Tm::I1));
        let (i0, i1) = (ts.add(Tm::I0), ts.add(Tm::I1));
        let _ = nat(&mut b);
        let a = self.t().args(args);
        let absurd = ts.add(Tm::CofEq(i0, i1));
        let absurd = ts.add(Tm::CofEq(i0, i1));
        let added = b.t().len() - before;
        let app = ts.add(Tm::App(lp_head, t));
        let bad = ts.add(Tm::Con(
        let bad_arity = ts.add(Tm::DataTy(nat, one_level));
        let bad_con = ts.add(Tm::Con(
        let bad_record = ts.add(Tm::RecordTy(antt_terms::syntax::RecordId(99), no_levels));
        let bad_sort = ts.add(Tm::DataTy(
        let before = b.t().len();
        let d = b.g.add_data(&sig).expect("T admitted");
        let e = b.g.add_data(&sig).expect_err("refused");
        let limits = LIMITS.with_stack(stack);
        let ls = self.t().level_args(&ls);
        let ls = self.t().level_args(&ls);
        let ls: Vec<_> = levels.iter().map(|l| self.t().level(l.clone())).collect();
        let ls: Vec<_> = levels.iter().map(|l| self.t().level(l.clone())).collect();
        let mut b = B::new();
        let nat_ty = ts.add(Tm::DataTy(nat, ts.level_args(&[])));
        let no_args = ts.args(&[]);
        let no_levels = ts.level_args(&[]);
        let one_level = ts.level_args(&[ts.level(Level::constant(0))]);
        let prf = ts.add(Tm::PrfType(absurd));
        let sig = DataSig {
        let sig = tower(&b, 1_000);
        let sig = tower(&b, 3);
        let started = std::time::Instant::now();
        let sys = ts.add(Tm::Sys(ts.args(&[top, nat_ty, absurd, bad])));
        let top = ts.add(Tm::CofTop);
        let tower = self_applied_face_tower;
        let ts = b.g.terms();
        let ts = b.g.terms();
        let ty = ts.add(Tm::Pi(ts.name("_"), prf, u));
        let u = b.ty(0);
        let u = ts.add(Tm::Type(ts.level(Level::constant(0))));
        let under = |t| ts.add(Tm::LamP(absurd, t));
        level: Level::constant(0),
        level: Level::constant(0),
        level: Level::constant(0),
        level: Level::constant(0),
        level: Level::constant(0),
        level: Level::constant(0),
        level: Level::constant(0),
        level: Level::constant(0),
        level: Level::constant(0),
        level: Level::constant(0),
        level: Level::constant(0),
        level_names: vec![],
        level_names: vec![],
        level_names: vec![],
        level_names: vec![],
        level_names: vec![],
        level_names: vec![],
        level_names: vec![],
        level_names: vec![],
        level_names: vec![],
        level_names: vec![],
        level_names: vec![],
        name: name.into(),
        name: name.into(),
        name: name.into(),
        name: name.into(),
        None
        Ok(_) => panic!("accepted, but a rejection was expected"),
        params: vec![
        params: vec![("p".into(), shared_ty(ts))],
        params: vec![],
        params: vec![],
        params: vec![],
        params: vec![],
        params: vec![],
        params: vec![],
        params: vec![],
        params: vec![],
        params: vec![],
        print(&b, b.con(twice, &[b.con(bzero, &[])])),
        self.data_ty(s, &[])
        self.t().add(Tm::Con(c, a))
        self.t().add(Tm::DataTy(s, ls))
        self.t().add(Tm::Elim(s, ls))
        Some(NameClash::Taken("B"))
        Some(NameClash::Taken("c"))
        Some(NameClash::Twice("A"))
        Some(NameClash::Twice("A"))
        Some(NameClash::Twice("A"))
        Some(NameClash::Twice("c"))
        Some(NameClash::Twice("c"))
        sort,
        sort,
        sort: 0,
        sort: 0,
        SortRef { data: bin, sort: 0 },
        SortRef { data: d, sort: 0 },
        sorts: vec![
        sorts: vec![
        sorts: vec![SortSig {
        sorts: vec![SortSig {
        sorts: vec![SortSig {
        sorts: vec![SortSig {
        sorts: vec![SortSig {
        sorts: vec![SortSig {
        sorts: vec![SortSig {
        sorts: vec![SortSig {
        sorts: vec![SortSig {
        started.elapsed()
        started.elapsed()
        started.elapsed() < std::time::Duration::from_secs(5),
        started.elapsed() < std::time::Duration::from_secs(5),
        target_indices: vec![],
        target_indices: vec![],
        ts.add(Tm::App(app, k2))
        ts.add(Tm::The(u, sys))
        ts.add(Tm::Var(Ix(0))),
        ts.add(Tm::Var(Ix(1))),
        ts.add(Tm::Var(Ix(2))),
        })),
        };
        }],
        }],
        }],
        }],
        }],
        }],
        }],
        }],
        }],
        }],
        }],
        }],
    (
    )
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
    // `let w : T = big in T` — a type, with the shared term inside
    // a binder named like the qualifying sort is renamed apart, so `ℕ.zero` keeps its reading
    // a constructor is tested against the constructors' predicate only
    // a constructor named like a definition (`b1`) or a sort (`ℕ`): refused
    // a definition or a record named like a constructor: refused; a sort named like one: refused
    // a name merely sharing a prefix, not a full dotted name
    // a repeat is reported where it is met the second time, whichever list that is in
    // and in a path constructor's FACE, as the external argument of an earlier constructor —
    // at one name that is both a repeat and taken, the repeat is what is reported
    // Bin's `zero` is admitted beside ℕ's
    // data S : Type 0 where pt : S; inT : T → S; seg : (i : 𝕀) → S [i=0 ↦ inT (let w = big in leaf) | i=1 ↦ pt]
    // each is checked against its own sort: the name buys nothing
    // exfalso {ℓ} : (A : Type ℓ) → ⊥ → A  =  λ A x. elim ⊥ {ℓ} (λ _. A) x
    // hashing: the two constructors' references differ, and ℕ.zero's did not move when Bin came
    // lp : (x : R) (k : 𝕀) → R [k = 0 ↦ nd x | k = 1 ↦ nd x] — scoped x, k
    // names are taken
    // names are visited in order, and at each one the repeat test comes first
    // node (node (… leaf …) (…)) sharing each level: n + 1 nodes, 2ⁿ⁺¹ − 1 as a tree
    // nothing refused above was installed, and each of the five data declarations spent its id
    // one declaration's constructors have distinct names; a constructor may not bear a sort's name
    // printing: by its sort now that both are in view; `suc`, `twice` stay bare
    // suc applied to a type, wrong arity, a constructor at the wrong type, a bare constructor
    // the boundary grammar's scan of external subterms (`mentions`) walks it too:
    // the derived eliminator type mentions the hypothesis as a function: print it
    // the display's question: a module's name as its items carry it (`Prim` of `Prim.Fiber`) — not
    // tw : (x : R) (k l : 𝕀) → R [l = 0 ↦ lp (… (nd x) k …) k | l = 1 ↦ same] — scoped x, k, l
    // with ℕ alone in view, `zero` prints bare
    // … but named like another sort's constructor (`suc`), admitted
    // ℕ : Type 0, not Type 1 (non-cumulative), and elim takes exactly one level argument
    antt_terms::with_large_stack(|stack| {
    assert!(
    assert!(
    assert!(
    assert!(
    assert!(
    assert!(
    assert!(!b.g.name_heads_an_item("Pri") && !b.g.name_heads_an_item("Prim.Fiber"));
    assert!(!b.g.name_heads_an_item("zero") && !b.g.name_taken("Prim"));
    assert!(b.g.name_heads_an_item("Prim"));
    assert!(b.g.name_taken("zero") && !b.g.name_taken_for_con("zero"));
    assert!(b.g.name_taken_for_con("ℕ") && b.g.name_taken_for_con("Prim.Fiber"));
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
    assert_eq!((b.held()[1] as u32, b.spent()[1]), (bin.0 + 2, 5));
    assert_eq!((b.held()[1], b.spent()[1]), (0, 1));
    assert_eq!(b.g.con_of_sort(bin_s, "suc"), None);
    assert_eq!(b.g.con_of_sort(bin_s, "zero"), Some(bzero));
    assert_eq!(b.g.con_of_sort(n, "zero"), Some(zero));
    assert_eq!(b.g.cons_named("base").len(), 1);
    assert_eq!(b.g.cons_named("suc").len(), 2);
    assert_eq!(b.g.cons_named("zero"), &[zero, bzero]);
    assert_eq!(DataSig::first_unavailable_of(&[], &[], none, none), None);
    assert_eq!(e.kind, ErrorKind::DuplicateDefinition);
    assert_eq!(e.kind, ErrorKind::DuplicateDefinition);
    assert_eq!(h_nat_zero, h_nat_zero_before);
    assert_eq!(kind(b.g.add_data(&sig)), ErrorKind::InvalidSignature);
    assert_eq!(kind(b.g.add_data(&sig)), ErrorKind::UnknownData);
    assert_eq!(print(&b, one), "suc ℕ.zero");
    assert_eq!(print(&b, one), "ℕ.suc ℕ.zero");
    assert_eq!(print(&b, shadow), "λ ℕ'. ℕ.zero");
    assert_ne!(h_nat_zero, h_bin_zero);
    b.g.add_data(&circle).expect("admitted");
    b.g.add_data(&con_named_b1)
    b.g.add_data(&sig).expect("distinct names admitted");
    b.g.add_definition("b1", &[], bin_ty, b.con(twice, &[b.con(bzero, &[])]))
    b.g.add_definition("exfalso", &["ℓ"], ty, body)
    b.g.add_definition("N", &[], b.ty(0), nat_ty).unwrap();
    con_named_b1.cons[1].name = "b1".into();
    con_named_b1.cons[1].name = "suc".into();
    con_named_b1.cons[1].name = "ℕ".into();
    con_named_b1.sorts[0].name = "Bin2".into();
    DataSig {
    DataSig {
    DataSig {
    drop(prepared);
    drop(prepared);
    fn data_ty(&self, s: SortRef, levels: &[Level]) -> TmId {
    let (bin_s, bzero, twice) = (
    let (i0, i1) = (ts.add(Tm::I0), ts.add(Tm::I1));
    let (i0, i1) = (ts.add(Tm::I0), ts.add(Tm::I1));
    let (n, zero, suc) = nat(&mut b);
    let (n, zero, suc) = nat(&mut b);
    let (nat, _zero, _suc) = nat(&mut b);
    let (nat, _zero, _suc) = nat(&mut b);
    let (t_sort, leaf, node2) = {
    let (ty, dead_con, dead_sort, dead_arity, dead_record) = {
    let (x2, k2, l2) = (
    let _ = w;
    let a = Level::param(LevelParam(0), 0);
    let added = b.t().len() - before;
    let added = b.t().len() - before;
    let b_taken = |n: &str| n == "B";
    let bad_field_ty = {
    let before = ts.len();
    let before = ts.len();
    let big = (0..n).fold(b.con(leaf, &[]), |v, _| b.con(node2, &[v, v]));
    let bin =
    let bin_ty = b.data_ty(bin_s, &[]);
    let body = b.lams(
    let bot = SortRef { data: d, sort: 0 };
    let c_taken = |n: &str| n == "c";
    let circle = DataSig {
    let con = |name: &str, fields: Vec<FieldSig>, sort: u32| ConSig {
    let cref = |con| ConRef { data: id, con };
    let d = b.g.add_data(&nat_sig()).unwrap();
    let d = b.g.add_data(&sig).unwrap();
    let d = b.g.add_data(&sig).unwrap();
    let decl = b.g.data(d).unwrap();
    let e =
    let e =
    let ety = p.term(&[], decl.sorts[0].elim_ty);
    let h_bin_zero = antt_text::digest::hash_term(b.t(), &b.g, b.con(bzero, &[]));
    let h_nat_zero = antt_text::digest::hash_term(b.t(), &b.g, b.con(zero, &[]));
    let h_nat_zero_before = antt_text::digest::hash_term(b.t(), &b.g, b.con(zero, &[]));
    let held = ts.add(Tm::Let(ts.name("w"), t_ty, big, leaf_tm));
    let i = ts.add(Tm::Var(antt_terms::syntax::Ix(0)));
    let id = b.g.next_data_id();
    let id = b.g.next_data_id();
    let k = ts.add(Tm::Var(Ix(0)));
    let la = ts.level_args(&[]);
    let leaf_tm = b.con(leaf, &[]);
    let lp_face = b.con(cref(1), &[ts.add(Tm::Var(Ix(1)))]);
    let lp_head = ts.add(Tm::PathCon(cref(2), la));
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
    let mut con_named_b1 = bin_sig();
    let mut sig = DataSig {
    let mut sort_named_zero = bin_sig();
    let mut twice_twice = bin_sig();
    let n = 40;
    let nat_ty = b.data_ty(n, &[]);
    let nat_ty = b.data_ty(n, &[]);
    let nest = (0..n).fold(b.con(cref(1), &[x2]), |t, _| {
    let none = |_: &str| false;
    let one = b.con(suc, &[b.con(zero, &[])]);
    let p = antt_text::print::Printer::of(&b.g, antt_terms::StackBudget::UNLIMITED)
    let plain = |name: &str, fields: Vec<FieldSig>| ConSig {
    let prepared = b.g.prepare_data(sig);
    let prepared = b.g.prepare_data(sig);
    let print = |b: &B, t| {
    let rec = |name: &str, sort: u32| FieldSig::Rec {
    let rec = |name: &str| FieldSig::Rec {
    let s_con = |con| ConRef { data: id, con };
    let shadow = b.lam("ℕ", b.con(zero, &[]));
    let shared_ty = |ts: &Terms| ts.add(Tm::Let(ts.name("w"), t_ty, big, t_ty));
    let sig = DataSig {
    let sig = DataSig {
    let sig = DataSig {
    let sig = DataSig {
    let sig = DataSig {
    let sig = DataSig {
    let started = std::time::Instant::now();
    let started = std::time::Instant::now();
    let t_ty = b.data_ty(t_sort, &[]);
    let ts = b.t();
    let ts = b.t();
    let ts = b.t();
    let ty = b.pi(
    let w = SortRef { data: d, sort: 0 };
    match r {
    pub fn con(&self, c: ConRef, args: &[TmId]) -> TmId {
    pub fn data_ty_(&self, s: SortRef) -> TmId {
    pub fn elim(&self, s: SortRef, levels: &[Level]) -> TmId {
    sig.cons[2].name = "ostep".into();
    sort_named_zero.cons[0].name = "z".into();
    sort_named_zero.sorts[0].name = "zero".into();
    twice_twice.cons[0].name = "Bin3".into();
    twice_twice.cons[0].name = "twice".into();
    twice_twice.sorts[0].name = "Bin3".into();
    use antt_terms::data::{DataSig, NameClash};
    use antt_terms::syntax::Ix;
    }
    }
    }
    }
    }
    }
    }
    }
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
    };
    };
    };
    };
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
// ------------------------------------------------------------------------------------------
// ------------------------------------------------------------------------------------------
// Constructor names shared between sorts (`docs/kernel/signatures.md`, "Names")
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! Data declarations through `Globals::add_data`.
///
/// ([`self_applied_face_tower`]), built when the declaration is PREPARED, outside any task. The terms
/// (which indexes the declaration's sorts and constructors by these numbers).
/// `Bin` with constructors `zero`, `twice`: its `zero` shares ℕ's constructor's name.
/// `lp (lp (… (nd x) k …) k) k`, n deep — has eighteen derived terms a level
/// `lp` inside itself `n` deep (`lp (lp (… (nd x) k …) k) k`). The signature is 2 n + 14 terms. Its derived
/// A constructor with a dimension and an EMPTY boundary is a point constructor taking a
/// A data or record reference with an out-of-range index under an absurd hypothesis
/// A signature whose terms SHARE subterms — the elaborator's zonked types do: a β-reduct puts one
/// An earlier path constructor applied inside itself in a later face — `tw`'s face
/// an out-of-range reference in a dead branch is refused, not installed and then met by the
/// are admitted.
/// argument at every occurrence of the bound variable, so `let w = K arg in T` with K's body
/// at prepare time, outside every budget. Here n = 40 in a constructor's field type, a parameter
/// at the shared universe its large external field does not fit (the paradox of trees).
/// declaration hash or the re-scoping of field types.
/// derivation and the checks are each as deep as the nest.
/// dimension (Cavallo–Harper Def. 3.1 allows x̄ non-empty with no faces): admitted.
/// has ONE level), so SET split over two sorts cannot be declared with the second sort larger;
/// have distinct names.
/// hypothesis is a function.
/// index), checks it against ITS sort whatever it is called, prints it by its sort exactly when
/// is rejected by admission's scope check, not admitted and then met by the dependency hash
/// key stay unique with sort names unique.
/// limit is refused as a resource limit, promptly, and the session is intact afterward; a few levels
/// linear in the graph: the scope check (`vars_below`) visits each node once and the derivation's
/// may not each have a `step`): the unit of sharing is the declaration — the surface language's
/// nesting its argument n deep is a graph of n nodes whose tree has 2ⁿ — is prepared in work
/// once, adding a number of terms linear in n.
/// re-scoping (`Terms::rebuild_free_vars`) rebuilds each once and keeps the sharing. Both walked
/// record names stay unique among all names, constructors' included; one declaration's constructors
/// rule for a `mutual` block, `docs/elaborator/s3` (4) — so `X.c` and the hash's (sort, name)
/// S, P ⊢ W : sup : (s : S) →Ext (f : (p : P s) →ext W) → W — an infinitary field, whose
/// Soundness: all sorts of a signature live in one universe (R6 — the signature
/// subterms the boundary grammar scans, `mentions`, once per node likewise): each prepared at
/// task. A caller with a large `n` runs on the large stack: the reading, the
/// terms are 18 n + 221, and are built when the declaration is PREPARED, outside any
/// The declaration `R n` with a path constructor `lp` and a second one, `tw`, whose face applies
/// the derivation adds are counted against the session's step limit, so a tower that is tall for the
/// The empty type: no constructors, an eliminator with no methods (ex falso).
/// The limit is one that the DERIVATION meets, and neither what comes before it nor what comes after. At a
/// the other is in view, and hashes it by (sort name, constructor name). Definition, sort and
/// The same scope check guards the other front doors: a signature's parameter or field type with
/// the tree before: n = 26 took 29 s and 11.8 GB, n = 40 never came back,
/// thousand levels: under 6,008 steps the reading of the faces stops first, in other
/// Two sorts may each have a constructor `zero`; the kernel addresses each by (declaration,
/// type and an index type at once, and then inside a path constructor's face (whose external
/// Within ONE signature constructor names are distinct even across its sorts (`Even` and `Odd`
/// words; from 18,221 the derivation gets through, and the checks' task stops.
/// ℕ : N : Type 0, zero : N, suc : (n : N) → N
/// ℕ's signature: `ℕ : Type 0, zero : ℕ, suc : (n : ℕ) → ℕ`.
fn a_declarations_first_name_clash_is_reported_a_repeat_before_a_taken_name() {
fn a_dimension_with_an_empty_boundary_is_admitted() {
fn a_face_whose_derived_terms_outgrow_the_step_limit_is_refused_not_fatal() {
fn a_signature_sharing_subterms_is_prepared_in_the_size_of_its_graph() {
fn constructor_names_are_shared_between_sorts_only() {
fn constructors_are_checked_against_their_sort() {
fn dead_branches_in_a_signature_are_scope_checked() {
fn one_signatures_constructors_have_distinct_names_across_its_sorts() {
fn out_of_range_data_references_under_an_absurd_hypothesis() {
fn sorts_of_one_signature_share_a_universe() {
fn the_empty_type() {
fn w_types_and_infinitary_hypotheses() {
impl B {
pub fn bin_sig() -> DataSig {
pub fn kind<T>(r: Result<T, antt_terms::Error>) -> ErrorKind {
pub fn nat(b: &mut B) -> (SortRef, ConRef, ConRef) {
pub fn nat_sig() -> DataSig {
pub fn self_applied_face_tower(b: &B, n: usize) -> DataSig {
use antt_terms::data::{ConSig, DataSig, FieldSig, SortSig};
use antt_terms::error::ErrorKind;
use antt_terms::level::{Level, LevelParam};
use antt_terms::syntax::{ConRef, SortRef, Tm, TmId};
use crate::build::*;
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
