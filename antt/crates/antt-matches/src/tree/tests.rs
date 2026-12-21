

















































































                .all(|a| a.open.len() == 1 && a.open[0].0 == Slot(0))
                .err()
                .expect("more than one element");
                .iter()
                1,
                1,
                con(c3, vec![con(suc, vec![var(1)], 54)], 55),
                con(c3, vec![con(zero, vec![], 51)], 52),
                con(suc, vec![var(0)], 53),
                con(zero, vec![], 50),
                node: NodeId(0),
                position: 0,
                vec![con(suc, vec![var(0)], 52), con(c3, vec![blank()], 53)],
                vec![tuple(vec![var(0), var(1)], 51), con(suc, vec![var(2)], 52)],
            &f,
            &mut p.m,
            &st.label,
            (leaves.borrow_mut()).push((against, leaf.live.clone(), leaf.left_out.clone()));
            ),
            ),
            ..
            ..
            ..
            ..
            ..
            ..
            ..
            ..
            ..
            ..
            ..
            ..
            ..
            .collect(),
            .map(|(k, pat)| clause(k as u32, vec![blank(), pat]))
            0,
            0,
            0,
            1,
            1,
            2,
            ],
            ],
            absurd,
            absurd: told,
            after: 0,
            alive
            bound: y,
            clause(
            clause(
            clause(0, vec![blank(), con(nil, vec![], 50), var(0)]),
            clause(0, vec![blank(), var(0), con(nil, vec![], 50)]),
            clause(0, vec![con(zero, vec![], 50), var(0)]),
            clause(0, vec![var(0), con(c3, vec![con(zero, vec![], 50)], 51)]),
            clause(0, vec![var(0), con(zero, vec![], 50)]),
            clause(0, vec![var(0), con(zero, vec![], 50)]),
            clause(1, vec![blank(), at_cons(), tuple(vec![var(0), var(1)], 51)]),
            clause(1, vec![blank(), tuple(vec![var(0), var(1)], 51), at_cons()]),
            clause(1, vec![con(suc, vec![var(0)], 51), blank()]),
            clause(1, vec![var(0), var(1)]),
            clause(2, vec![var(0), con(c4, vec![var(1)], 54)]),
            clause_at(0, con(fz, vec![var(2)], 60)),
            clause_at(1, con(fs, vec![var(2), var(3)], 61)),
            con(c, vec![var(1)], 52),
            con(c3, vec![con(suc, vec![var(0)], 58)], 59),
            con(zero, vec![], 57),
            fields: 1,
            found: 2,
            found: 3,
            gy = ok(p.m.instance(gy, &[(g, id)]));
            head: HeadKind::Data,
            head: HeadKind::DeclaredRecord,
            head: HeadKind::DeclaredRecord,
            head: HeadKind::DeclaredRecord,
            head: HeadKind::Stuck,
            head: HeadKind::Stuck,
            head: HeadKind::Stuck,
            head: HeadKind::Stuck,
            id,
            let against = m.show(leaf.against);
            let more = ok(crate::judge::elements(&mut p.m, held.ty))
            levels: Vec::new(),
            made(column::next(&mut p.m, &f, &st, &alive)),
            matches!(ok(crate::judge::value_head(&mut p.m, held.value, &more)), crate::judge::Head::Variable(x) if x == y.var)
            motive: p.m.lam(x, universe),
            motive_level: 1,
            name_at: Span(60),
            named: Some(PatVar(2)),
            Next::Split { x, .. } if x == y
            node: NodeId(0),
            none(),
            Ok(Rc::new(crate::model::Term::Body(leaf.clause)))
            p.m.elim(&head, vec![at_zero, at_suc], Vec::new(), scrutinee);
            panic!("another refusal")
            panic!("no split")
            panic!("one binder is left out, the rider's: {left_out:?}")
            panic!("row 1 gives the slot a tuple's parts")
            panic!("the pair has two parts")
            passed_over: false,
            pat: var(1),
            pattern: Span(50),
            pattern: Span(50),
            pattern: Span(50),
            pattern: Span(50),
            pattern: Span(50),
            pattern: Span(50),
            pattern: Span(50),
            pattern: Span(51),
            pattern: Span(51),
            place: None,
            place: Span(50),
            place: Span(50),
            place: Span(60)
            position: 0,
            positions: vec![None],
            ps: Vec::new(),
            role: Role::Index {
            siblings: Vec::new(),
            sort: p.nat_sort,
            sort: SortOf::Kan(0),
            Span(70),
            state,
            tuple(vec![con(zero, vec![], 50), var(0)], 51),
            ty,
            ty: ty.unwrap(),
            value,
            vec![
            vec![
            vec![blank(), a_cons(52), con(fs, vec![var(3), var(4)], 53)],
            vec![blank(), tuple(vec![var(0), var(1)], 50 + id), later],
            vec![blank(), tuple(vec![var(0), var(1)], 50), var(2)],
            vec![clause(0, vec![var(0), con(suc, vec![var(1)], 50)])],
            vec![con(suc, vec![var(0)], 53), con(suc, vec![var(1)], 54)],
            vec![var(0), tuple(vec![var(1), var(2)], 50), var(3)],
            Vec::new(),
            wanted: 2,
            x: None,
            x: None,
            x: None,
            x: Some(_),
            x: Some(_),
            x: Some(_),
            x: Some(_),
            yes(),
            },
        &[],
        &[field],
        &alive,
        &f,
        &mut p,
        &mut p.m,
        &mut p.m,
        &mut p.m,
        &mut p.m,
        &mut st,
        &mut st,
        &mut st,
        &st.label,
        )
        ))
        ));
        ),
        ),
        ),
        ),
        );
        );
        )],
        )],
        ..
        .collect()
        .fold(p.nat, |cod, x| p.m.pi_value(x, cod))
        .into(),
        .iter()
        .map(|e| p.m.show(e.as_variable().unwrap().bound.ty))
        .rev()
        .unwrap_or_else(|_| panic!("what stays does not live before p"));
        .unwrap_or_else(|_| panic!("what stays does not live before z"));
        // (m n : ℕ), y in front with no slot; m ≔ g y, n ≔ y; `suc k` at n's slot
        // column 2, whatever the order of the clauses
        // m's slot, the leftmost, is y's own, whichever clause's constraint stands first
        // what such a search would have been told of m's slot
        // z is still whole
        0,
        1,
        3,
        [Slot(0), Slot(1), slots[0], slots[1], Slot(2)]
        ],
        ],
        ],
        ],
        ],
        ],
        ],
        ],
        ],
        assert!(
        assert!(against.contains('→'), "{against}");
        assert!(alive[0].open.is_empty());
        assert!(live.contains(&x));
        assert!(made(indirect(&mut p.m, &f, &mut st, &mut alive)).is_none());
        assert!(made(indirect(&mut p.m, &f, &mut st, &mut alive)).is_none());
        assert!(made(indirect(&mut p.m, &f, &mut st, &mut alive)).is_none());
        assert!(matches!(
        assert!(st.label.row(first).own.is_none() && st.label.row(second).own.is_none());
        assert!(st.label.row(Slot(0)).own == Some(y) && st.label.row(Slot(1)).own.is_none());
        assert!(state.len() == 1 && told == absurd);
        assert!(x == bound(&st, 1).var);
        assert_eq!(alive[0].names, [(PatVar(0), first), (PatVar(1), second)]);
        assert_eq!(is_y, instance);
        assert_eq!(st.delta.len(), 1);
        at: Span(1000 + name),
        at: Span(50),
        at: Span(50),
        at: Span(60),
        at: Span(900),
        at: Span(at),
        at: Span(at),
        at: Span(id),
        binders: Vec::new(),
        body: Body::Term,
        bound: y,
        Bound::<M>::fresh(&mut p.m, p.nat, Hint::Nothing),
        Bound::<M>::fresh(&mut p.m, p.nat, Hint::Nothing),
        Bound::<M>::fresh(&mut p.m, p.type0, Hint::Nothing),
        BY,
        BY,
        calls: Vec::new(),
        cases::held_to_the_declaration(&mut p.m, &f, &st, Slot(0), family, ty, &declared, alive)
        clause(
        clause(
        clause(
        clause(
        clause(
        clause(0, vec![blank(), a_cons(50), con(fz, vec![var(3)], 51)]),
        clause(0, vec![con(nil, vec![], 50), var(0)]),
        clause(0, vec![con(zero, vec![], 50), con(suc, vec![var(0)], 51)]),
        clause(0, vec![con(zero, vec![], 50)]),
        clause(1, vec![con(cons, vec![var(1), var(2), var(3)], 51), var(0)]),
        clause(1, vec![con(suc, vec![var(0)], 51)]),
        clause(1, vec![var(0), con(zero, vec![], 52)]),
        clause(2, vec![var(0), con(c4, vec![var(1)], 56)]),
        clause, dropped_by, ..
        clause.body = Body::ElimOfNoCase(PatVar(0));
        clause: named,
        clauses
        clauses,
        cons: vec![c],
        cons: vec![suc],
        cons: vec![tt, suc],
        decl,
        else {
        Err(Ended::Refused(failed)) => failed.into_parts().0,
        Err(Ended::Stopped(_)) => panic!("expected a refusal, and the judgment stopped"),
        explicit,
        explicit: clauses[0].explicit.len(),
        explicit: explicit.into(),
        explicit: vec![var(0)].into(),
        explicit: vec![var(0)].into(),
        false,
        field: Rc::new(var(1)),
        hypothesis: Some(PatVar(2)),
        id: ClauseId(id),
        id: FunctionId(0),
        if instance {
        labels: crate::text::Labels::places(),
        let (at_zero, pair) = (ok(p.m.quote(p.nat)), ok(p.m.quote(pair)));
        let (f, mut st, mut alive) = at_a_solved_pair(&mut p, pat(), value);
        let (f, mut st, mut alive, y) = two_slots_hold_a_variable_with_none(&mut p, clauses);
        let (family, ty) = (p.nat_sort, p.nat);
        let (h, _) = p.m.generic("h", p.type0);
        let (k, _) = p.m.generic("k", p.nat);
        let (m, m_value) = p.m.generic("m", p.nat);
        let (mut st, mut alive) = root(&mut p, &f);
        let (st, alive) = root(&mut p, &f);
        let (st, alive) = root(p, &f);
        let (value, ty) = ok(st.label.read(&mut p.m, Slot(0)));
        let (x, _) = p.m.generic("x", p.nat);
        let (x, value) = p.m.generic(name, ty);
        let [first, second] = parts[..] else {
        let [x] = left_out[..] else {
        let at_suc = p.m.lam(h, pair);
        let at_suc = p.m.lam(k, at_suc);
        let body = move |m: &mut Model, leaf: &Leaf<M>| {
        let entry = Variable {
        let f = function(
        let f = function(ty, vec![clause(0, vec![pat])]);
        let f = the_three_clauses(&mut p, order);
        let f = the_three_clauses(&mut p, order);
        let first = p.m.field(p.pair, 0);
        let gm = ok(p.m.apply(g_value, m));
        let head = ElimHead {
        let held = Typed {
        let hz = ok(p.m.apply(h_value, z));
        let inner = p.pair_ty(p.nat, p.nat);
        let is_y = {
        let leaves = leaves.clone();
        let m = bound(&st, 1).var;
        let mut gy = ok(p.m.apply(g_value, y.value));
        let mut p = Prelude::new();
        let n = bound(&st, 1).var;
        let n = ok(p.m.project(v[1], first));
        let named = leaf.names.iter().find(|n| n.name == PatVar(name));
        let Next::Split { x, .. } = made(column::next(&mut p.m, &f, &st, &alive)) else {
        let pair = p.pair_ty(p.nat, p.nat);
        let Parts::Tuple(parts, _) = &st.label.row(Slot(1)).parts else {
        let scrutinee = ok(p.m.quote(v[0]));
        let term =
        let ty = telescope(&mut p, vec![("m", &nat), ("n", &nat)]);
        let ty = ty(p, &values);
        let universe = ok(p.m.quote(p.type0));
        let Why::MissingCase {
        let x = bound(&st, 1).var;
        let y = Bound::fresh(&mut p.m, p.nat, Hint::Nothing);
        let zero = p.zero_value();
        let zero = p.zero_value();
        levels: Vec::new(),
        m.quote(named.expect("the clause binds the name").value)
        made(column::next(&mut p.m, &f, &st, &alive)),
        made(column::next(&mut p.m, &f, &st, &alive)),
        made(column::next(&mut p.m, &f, &st, &alive)),
        made(column::next(&mut p.m, &f, &st, &alive)),
        made(column::next(&mut p.m, &f, &st, &alive[..1])),
        motive,
        motive_level: 1,
        name: PatVar(name),
        named: vec![Named {
        named: Vec::new(),
        named: Vec::new().into(),
        named: Vec::new().into(),
        Next::Absurd { y, at: Span(0) } if y == n.var
        Next::Leaf(_)
        Next::Leaf(one) if one.clause == ClauseId(0)
        Next::Split { .. }
        Next::Split { x, at: Span(51) } if x == m
        none(),
        Ok(_) => panic!("expected a refusal, and it was admitted"),
        ok(p.m.eval(&term))
        ok(p.m.instance(gm, &[(g, id)]))
        ok(p.m.instance(hz, &[(h, id)]))
        open_nat(&mut p, "a"),
        open_nat(&mut p, "a"),
        open_nat(&mut p, "b"),
        open_nat(&mut p, "b"),
        open_nat(&mut p, "c"),
        open_nat(&mut p, "k"),
        open_nat(&mut p, "y"),
        p.m.bodies.push((ClauseId(id), Rc::new(body)));
        p.m.con_value(c, vec![b]),
        p.m.con_value(c3, vec![suc_k]),
        p.m.con_value(c3, vec![zero]),
        p.m.con_value(c4, vec![k]),
        p.m.con_value(cons, vec![k, y, t]),
        p.m.con_value(nil, vec![]),
        p.m.data_value(p.fin, vec![], vec![zero])
        p.m.declare_con(d3, name, vec![(m, false)], vec![m_value])
        p.m.elim(&head, vec![at_zero, at_suc], Vec::new(), scrutinee);
        p.m.tuple_value(vec![zero_value, b]),
        p.pair_ty(inner, p.nat)
        p.vec_ty(p.nat, n)
        p.vec_ty(p.nat, zero)
        pair.var,
        panic!("admitted")
        panic!("another refusal")
        panic!("another refusal")
        panic!("another refusal")
        panic!("another refusal")
        panic!("no opening")
        panic!("no parts")
        panic!("no parts")
        panic!("no parts")
        panic!("no split")
        panic!("row 3 gives the slot its constructor's parts")
        panic!("suc has one field")
        panic!("suc has one field, so x's slot has one part")
        parts: parts.into(),
        place: None,
        ps: Vec::new(),
        refusal(&mut p, con(suc, vec![var(0), var(1)], 50)),
        refusal(&mut p, con(tt, vec![], 50)),
        refusal(&mut p, named),
        refuted(),
        refuted_by,
        role: Role::Index {
        seen.push((shown(&mut p, &st, first), shown(&mut p, &st, second)));
        siblings: Vec::new(),
        Slot(1),
        solve(&mut p, &mut st, m, gy);
        solve(&mut p, &mut st, n, y.value);
        solve(p, &mut st, x, y.value);
        sort: p.nat_sort,
        sort: SortOf::Kan(0),
        Span(50),
        Span(50),
        Span(70),
        st.insert(0, vec![Entry::Variable(entry)]);
        st.label.in_order(),
        state: Box::new(st.clone()),
        stays,
        stays,
        steps: Vec::new(),
        taken.push(st.label.slot_of(y.var).unwrap());
        true,
        true,
        ty,
        ty,
        ty,
        ty,
        ty,
        ty,
        ty,
        ty,
        ty,
        ty,
        ty,
        ty,
        ty,
        ty,
        values.push((compiled(&mut p, &f), f.ty));
        values.push(value);
        vars.push(x);
        vec![
        vec![
        vec![
        vec![
        vec![
        vec![
        vec![
        vec![
        vec![
        vec![("a", &nat), ("p", &pair_of_nats), ("v", &vec_at)],
        vec![clause(
        vec![clause(
        vec![clause(0, vec![blank(), con(suc, vec![var(0)], 50)])],
        vec![clause(0, vec![blank(), con(zero, vec![], 50), var(2)])],
        vec![clause(0, vec![var(7), con(suc, vec![var(7)], 50)])],
        vec![tuple(vec![con(suc, vec![var(0)], 53), var(1)], 54), var(2)],
        Vec::new(),
        why(beneath(&mut p.m, &f, refuted(), Span(70), &st.label, alive, none(), false)),
        why(column::next(&mut p.m, &f, &st, &alive))
        why(column::next(&mut p.m, &f, &st, &alive)),
        why(column::next(&mut p.m, &f, &st, &alive)),
        why(column::next(&mut p.m, &f, &st, &alive)),
        why(column::next(&mut p.m, &f, &st, &alive)),
        why(compile(&mut p.m, &f)),
        why(compile(&mut p.m, &f)),
        why(compile(&mut p.m, &f)),
        why(compile(&mut p.m, &f)),
        why(compile(&mut p.m, &function(ty, bad))),
        why(compile(&mut p.m, &function(ty, vec![written.clone()]))),
        why(indirect(&mut p.m, &f, &mut st, &mut alive)),
        why(indirect(&mut p.m, &f, &mut st, &mut alive)),
        why(indirect(&mut p.m, &f, &mut st, &mut alive)),
        why(indirect(&mut p.m, &f, &mut st, &mut alive)),
        why(indirect(&mut p.m, &f, &mut st, &mut alive)),
        Why::ConstructorArity {
        Why::ExpectedRecord {
        Why::ExpectedRecord {
        Why::ExpectedRecord {
        Why::ExpectedRecord {
        Why::ExpectedRecord {
        Why::ExpectedRecord {
        Why::ExpectedRecord {
        Why::Inaccessible {
        Why::MissingCase { absurd: false, .. }
        Why::MissingCase { absurd: false, .. }
        Why::NoSuchField { name: Span(60), .. }
        Why::NotData {
        Why::Scope {
        Why::TupleArity {
        Why::Unreachable { clause, .. } if clause.id == ClauseId(0)
        Why::Unreachable { clause, .. } if clause.id == ClauseId(3)
        Why::WrongConstructor {
        Why::WrongConstructor {
        z.var,
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        } = why(beneath(
        },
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
        }]
    (alive[0].open).push((Slot(0), con(suc, vec![blank()], 51), sent.clone()));
    (c3, c4, telescope(p, vec![("n", &nat), ("x", &d3_n)]))
    (f, st, alive)
    (f, st, alive)
    (f, st, alive, y.var)
    (st, alive)
    ));
    ));
    ));
    ));
    ));
    ));
    ));
    ));
    ));
    ));
    ));
    ));
    ));
    ));
    ));
    ));
    ));
    ));
    ));
    ));
    ));
    ));
    ));
    ));
    ));
    ));
    ));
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
    // (a : ℕ) (p : ℕ × ℕ) (v : Vec ℕ (p.0)) → ℕ
    // (n is live at the second leaf, and is listed)
    // (of whatever arity: the refusal is about the record, and not about how many parts are written)
    // (z : ℕ × ℕ) (n : ℕ), n ≔ z.0, and `suc k` at n's slot
    // (z p : Both ℕ ℕ) → ℕ, f _ (a , b), and then p ≔ z: 4.7's rows 1 and 2 ask the head form of the slot's type
    // 4.5: get (x , xs) (fz k) = x ; get (x , xs) (fs k i) = get xs i. The column is taken by the text: the leftmost
    // 4.7's run text L2-law: the base's value is `h z`, no variable; at h := λ x. x it IS z. Row 1
    // 4.8's run text L3-law: once an equation has solved y the clause is a leaf, "also where that value
    // 8.4: the opening is a β-redex, so the clause holds at an open variable too
    // a constructor there
    // a tuple there, and no other column open
    // a1 nil i = elim i [ ] ; a1 (cons m a t) i = elim i [ ]   at  Vec ℕ zero → Fin zero → ℕ
    // a5 n (c3 zero) = zero ; a5 (suc k) (c3 _) = k ; a5 n (c4 m) = m
    // a6 zero (c3 zero) = zero ; a6 (suc k) (c3 (suc j)) = j ; a6 n (c4 m) = m
    // against (x : P) → ℕ (15.4), and binds an x of its own.
    // an overloaded name is resolved by the type
    // and column 1 is then split
    // asks no head form of the value, so base and instance do the same.
    // at g := λ x. x the value IS m: row 5. The converse of Law 2 is not claimed (1.3).
    // beside them, a7 zero (c3 (suc j)) = j
    // clause 0's `suc m` is replaced by `z /? m`, which is solved
    // f zero (suc m) = m ; f n zero = n ; f (suc n) (suc m) = n
    // f zero = e₀ ; f (suc n) = e₁  at ℕ → (x : P) → ℕ, P the pretype. The rider brings x in (3.8), each body is read
    // f1 n x nil = x ; f1 n (a , b) (cons k y t) = a   at  (n : ℕ) → T n → Vec ℕ n → ℕ: column 2 qualifies by the text (a
    // f5 (zero , b) (c m) = m  at (p : ℕ × ℕ) → D p → ℕ, c : (m : ℕ) → D (zero , m). The tuple is
    // follows its new binder
    // IS a live variable"
    // lookup n (cons m x xs) (fz k) = x ; lookup n (cons m x xs) (fs k i) = x
    // lookup n nil i = elim i [ ]
    // m's slot holds y too, and stands further left; no clause writes a constructor there
    // nothing looks (4.10): the author writes the absurd clause.
    // one alone is a leaf
    // opened, its first component split, and the case `suc` has no clause. `D (suc _ , b)` is empty, and
    // p (a , b) = a  at  Both ℕ ℕ → ℕ. 8.1: a written tuple pattern is a × type's; a declared record's fields go by their labels.
    // p's slot is indirect and reads ⟨c̄⟩; its parts are the components' slots, each direct; v's slot
    // p4 ((a , b) , c) = b
    // q2 (suc a b) = a: two arguments, where `suc` has one field
    // refuted, and a clause: unreachable
    // refuted, and no clause: closed, with no rest
    // row 3 made a new, indirect slot that holds m; row 5 sent `suc k` on to m's own slot
    // section 4's worked example, without its call:
    // that qualifies is h's, and `HL n` has no head form.
    // the case `suc` of the split of column 2
    // the field has a new slot, direct, listed as the part of x's
    // the first clause alone is admitted: an absurd split of i, both of whose cases are refuted
    // the opening; then the constraint goes to the component's slot, which is direct
    // the order of columns: by the argument, then depth first
    // The remedy: the column that shows n stands first. f1 n nil x = x ; f1 n (cons k y t) (a , b) = a
    // the same text at ℕ × ℕ is read
    // tuple, and no constructor), and `T n` has no head form.
    // where no clause is copied, the tree does not see the order of the clauses (4.5)
    // yes, and no clause: a missing case
    // Δ = a , c₀ , c₁ , v' : Vec ℕ c₀
    ];
    ];
    ];
    ];
    ];
    _ = every_clause_has_its_leaf(&mut p.m, Form::Clauses, &f, &lost);
    absurd.body = Body::ElimOfNoCase(PatVar(0));
    absurd.body = Body::ElimOfNoCase(PatVar(1));
    absurd.body = Body::ElimOfNoCase(PatVar(2));
    alive[0].open.push((Slot(0), con(zero, vec![], 52), sent));
    answer.unwrap_or_else(|_| panic!("a judgment stopped"))
    assert!(!holds(&mut p, f, &[suc_k, suc_l], l));
    assert!(*c == p.suc);
    assert!(*c == suc);
    assert!(alive.len() == 2 && alive[0].open.len() == 1 && alive[0].open[0].0 == Slot(0));
    assert!(alive[0].open.len() == 1 && alive[0].open[0].0 == Slot(0));
    assert!(alive[0].open[0].0 == parts[0]);
    assert!(alive[0].open[0].0 == Slot(0));
    assert!(alive[0].open[0].1.at() == Span(51));
    assert!(alive[1].names.is_empty() && alive[1].open.len() == 1);
    assert!(bound(&st, 0).var == a.var && bound(&st, 3).var != v.var);
    assert!(clause.id == ClauseId(0) && dropped_by.len() == 1);
    assert!(held(&mut p, &alive).is_ok());
    assert!(here[0].open.len() == 1 && here[0].open[0].0 == Slot(0));
    assert!(holds(&mut p, a5, &[k, other], k));
    assert!(holds(&mut p, a5, &[suc_k, at_suc], k));
    assert!(holds(&mut p, a5, &[zero, at_zero], zero));
    assert!(holds(&mut p, a6, &[suc_k, at_suc], k));
    assert!(holds(&mut p, f, &[k, zero], k));
    assert!(holds(&mut p, f, &[suc_k, suc_l], k));
    assert!(holds(&mut p, f, &[zero, suc_k], k));
    assert!(holds(&mut p, f1, &[suc_k, full, pair], a));
    assert!(holds(&mut p, f1, &[zero, empty, a], a));
    assert!(holds(&mut p, f5, &[at, x], b));
    assert!(holds(&mut p, lookup, &[suc_m, v, first], x));
    assert!(holds(&mut p, p4, &[outer], b));
    assert!(holds(&mut p, p4, &[q], q01));
    assert!(made(indirect(&mut p.m, &f, &mut st, &mut alive)) == Some((z.var, Span(50))));
    assert!(made(indirect(&mut p.m, &f, &mut st, &mut alive)).is_none());
    assert!(made(indirect(&mut p.m, &f, &mut st, &mut alive)).is_none());
    assert!(made(indirect(&mut p.m, &f, &mut st, &mut alive)).is_none());
    assert!(made(indirect(&mut p.m, &f, &mut st, &mut alive)).is_none());
    assert!(matches!(
    assert!(matches!(
    assert!(matches!(
    assert!(matches!(
    assert!(matches!(
    assert!(matches!(
    assert!(matches!(
    assert!(matches!(
    assert!(matches!(
    assert!(matches!(
    assert!(matches!(
    assert!(matches!(
    assert!(matches!(
    assert!(matches!(
    assert!(matches!(
    assert!(matches!(
    assert!(matches!(
    assert!(matches!(
    assert!(matches!(
    assert!(matches!(
    assert!(matches!(
    assert!(matches!(
    assert!(matches!(
    assert!(matches!(
    assert!(matches!(failed.into_parts().0, Why::Unreachable { .. }));
    assert!(named.id == ClauseId(1) && refuted_by.is_some());
    assert!(ok(judge::converts(&mut p.m, f, values[1].0, ty)).is_ok());
    assert!(parts.frame.xi.len() == 1 && parts.frame.xi[0].key() == v.var);
    assert!(parts.rebound.len() == 1 && parts.rebound[0].key() == bound(&st, 3).var);
    assert!(parts.x.var == pair.var && parts.components.len() == 2);
    assert!(st.label.row(of_the_field).own == Some(field.var));
    assert!(st.label.row(of_the_field).own.is_none() && shown(&mut p, &st, of_the_field) == "m");
    assert!(st.label.row(parts[0]).own == Some(bound(&st, 0).var));
    assert!(st.label.row(Slot(0)).own.is_none());
    assert!(st.label.row(Slot(1)).own == Some(y) && alive[0].open[0].0 == Slot(1));
    assert!(st.label.row(Slot(1)).own.is_none());
    assert!(st.label.row(Slot(1)).own.is_none());
    assert!(st.label.row(Slot(2)).own == Some(bound(&st, 3).var));
    assert!(st.label.row(slots[0]).own == Some(bound(&st, 1).var));
    assert!(st.label.row(slots[1]).own == Some(bound(&st, 2).var));
    assert!(steps.is_empty() && rest.is_none());
    assert!(variable == PatVar(7) && places.len() == 2);
    assert!(x == bound(&st, 0).var && at == Span(51));
    assert!(x == bound(&st, 1).var);
    assert_eq!(
    assert_eq!((leaves[0].1.len(), leaves[1].1.len()), (1, 2));
    assert_eq!(alive[0].names, [(PatVar(0), Slot(1))]);
    assert_eq!(clauses.len(), 2);
    assert_eq!(delta(&p, &st), ["ℕ", "ℕ", "ℕ", "(Vec ℕ c0)"]);
    assert_eq!(delta(&p, &st), ["ℕ", "ℕ"]);
    assert_eq!(here.iter().map(|a| a.clause.0).collect::<Vec<_>>(), [0, 2]);
    assert_eq!(here[0].names, [(PatVar(0), of_the_field)]);
    assert_eq!(leaves.len(), 2);
    assert_eq!(p.m.show(dropped_by[0].value), "(suc m)");
    assert_eq!(seen[0], ("(h z).0".to_owned(), "(h z).1".to_owned()));
    assert_eq!(seen[1], ("z.0".to_owned(), "z.1".to_owned()));
    assert_eq!(shown(&mut p, &st, Slot(1)), "⟨c0 , c1⟩");
    assert_eq!(st.label.columns, [Slot(0), Slot(1)]);
    assert_eq!(st.label.in_order(), [Slot(0), Slot(1), of_the_field]);
    assert_eq!(taken, [Slot(1), Slot(1)]);
    bad.push(clause(
    Body, Clause, ClauseId, Form, Function, FunctionId, Named, Pat, PatPlace, PatVar, Unserved,
    Clause {
    clauses.pop();
    clauses.push(absurd);
    clauses: Vec<Clause<M>>,
    compiled(&mut p, &f);
    else {
    else {
    for (against, live, left_out) in leaves.iter() {
    for (name, ty) in binders {
    for _ in 0..2 {
    for absurd in [false, true] {
    for clause in &mut clauses {
    for clauses in [vec![at_n.clone(), at_m.clone()], vec![at_m, at_n]] {
    for id in 0..2 {
    for instance in [false, true] {
    for order in [[0, 1, 2], [2, 0, 1]] {
    for order in [[0, 1, 2], [2, 1, 0], [1, 0, 2]] {
    for value in [&base as &dyn Fn(&mut Prelude, Val) -> Val, &instance] {
    Function {
    function(ty, order.iter().map(|&k| clauses[k].clone()).collect())
    gives(&mut p, 0, 0);
    gives(&mut p, 0, 0);
    gives(&mut p, 0, 0);
    gives(&mut p, 0, 1);
    gives(&mut p, 0, 1);
    gives(&mut p, 0, 1);
    gives(&mut p, 1, 0);
    gives(&mut p, 1, 0);
    gives(&mut p, 1, 0);
    gives(&mut p, 1, 1);
    gives(&mut p, 1, 1);
    gives(&mut p, 2, 0);
    gives(&mut p, 2, 1);
    gives(&mut p, 2, 1);
    gives_zero(&mut p, 0);
    gives_zero(&mut p, 0);
    let (a, b, c) = (
    let (a, b, k, y) = (
    let (a, pair, v) = (bound(&st, 0), bound(&st, 1), bound(&st, 2));
    let (at, x) = (
    let (at_zero, at_suc, other) = (
    let (at_zero, pair) = (ok(p.m.quote(p.nat)), ok(p.m.quote(pair)));
    let (c3, c4) = (a_con(p, "c3"), a_con(p, "c4"));
    let (c3, c4, ty) = d3(&mut p);
    let (c3, c4, ty) = d3(&mut p);
    let (empty, full) = (
    let (f, mut st, mut alive) = at_a_solved_pair(&mut p, pat, |_, z| z);
    let (f, mut st, mut alive) = at_a_solved_slot(&mut p, vec![pat()], at_sigma);
    let (f, mut st, mut alive) = at_a_solved_slot(&mut p, vec![pat()], stuck);
    let (f, mut st, mut alive) = at_a_solved_slot(&mut p, vec![pat], |p, m| p.suc_value(m));
    let (f, mut st, mut alive) = at_a_solved_slot(&mut p, vec![pat], |p, m| p.suc_value(m));
    let (f, mut st, mut alive) = at_a_solved_slot(&mut p, vec![pat], |p, m| p.suc_value(m));
    let (f, mut st, mut alive) = at_a_solved_slot(&mut p, vec![pat], |p, m| p.suc_value(m));
    let (f, mut st, mut alive, y) = two_slots_hold_a_variable_with_none(&mut p, vec![at_n]);
    let (f, ty) = values[0];
    let (first, second) = (p.m.field(p.pair, 0), p.m.field(p.pair, 1));
    let (fz, fs) = (p.fz, p.fs);
    let (g, g_value) = p.m.outer("g", endo);
    let (g, g_value) = p.m.outer("g", endo);
    let (h, h_value) = p.m.outer("h", endo);
    let (i, _) = p.m.generic("i", p.nat);
    let (i, _) = p.m.generic("i", pair);
    let (k, l) = (open_nat(&mut p, "k"), open_nat(&mut p, "l"));
    let (m, m_value) = p.m.generic("m", p.nat);
    let (m, n) = (bound(&st, 0), bound(&st, 1));
    let (m, n) = (bound(&st, 0), bound(&st, 1));
    let (m, x) = (open_nat(&mut p, "m"), open_nat(&mut p, "x"));
    let (mut st, _) = root(&mut p, &f);
    let (mut st, alive) = root(&mut p, &f);
    let (mut st, alive) = root(&mut p, &f);
    let (mut st, alive) = root(p, &f);
    let (mut st, alive) = root(p, &f);
    let (mut st, alive) = root(p, &f);
    let (mut st, mut alive) = root(&mut p, &f);
    let (mut st, mut alive) = root(&mut p, &f);
    let (nil, cons) = (p.nil, p.cons);
    let (nil, cons) = (p.nil, p.cons);
    let (nil, cons, fz, fs) = (p.nil, p.cons, p.fz, p.fs);
    let (st, alive) = root(&mut p, &f);
    let (st, alive) = root(&mut p, &f);
    let (st, alive) = root(&mut p, &f);
    let (st, alive) = root(&mut p, &f);
    let (st, alive) = root(&mut p, &f);
    let (st, alive) = root(&mut p, &f);
    let (st, alive) = root(&mut p, &f);
    let (st, alive) = root(&mut p, &f);
    let (st, alive) = root(&mut p, &f);
    let (st, alive) = root(&mut p, &f);
    let (st, mut alive) = root(&mut p, &f);
    let (steps, rest) = made(beneath(
    let (suc, tt) = (p.suc, p.tt);
    let (suc_m, v) = (p.suc_value(m), p.m.con_value(cons, vec![m, x, xs]));
    let (value, _) = ok(st.label.read(&mut p.m, slot));
    let (x, k, h) = (
    let (x, x_value) = p.m.generic("x", p.nat);
    let (x, x_value) = p.m.generic("x", p.nat);
    let (x, x_value) = p.m.generic("x", pair);
    let (z, n) = (bound(&st, 0), bound(&st, 1));
    let (z, pair) = (bound(&st, 0), bound(&st, 1));
    let (z, pair) = (bound(&st, 0), bound(&st, 1));
    let (zero, suc) = (p.zero, p.suc);
    let (zero, suc) = (p.zero, p.suc);
    let (zero, suc) = (p.zero, p.suc);
    let (zero, suc) = (p.zero, p.suc);
    let (zero, suc) = (p.zero, p.suc);
    let (zero, suc) = (p.zero, p.suc);
    let (zero, suc) = (p.zero, p.suc);
    let (zero, suc) = (p.zero, p.suc);
    let (zero, suc) = (p.zero, p.suc);
    let (zero, suc_k) = (p.zero_value(), p.suc_value(k));
    let (zero, suc_k) = (p.zero_value(), p.suc_value(k));
    let (zero, suc_k, suc_l) = (p.zero_value(), p.suc_value(k), p.suc_value(l));
    let [of_the_field] = parts[..] else {
    let [of_the_field] = parts[..] else {
    let a5 = compiled(&mut p, &f);
    let a6 = compiled(&mut p, &function(ty, good.clone()));
    let a_con = |p: &mut Prelude, name| {
    let a_cons = |at| con(cons, vec![var(0), var(1), var(2)], at);
    let alive = at_the_root(&st, f);
    let at_cons = || con(cons, vec![var(2), var(3), var(4)], 52);
    let at_m = clause(1, vec![con(zero, vec![], 51), var(0)]);
    let at_n = clause(0, vec![var(0), con(suc, vec![var(1)], 50)]);
    let at_n = clause(0, vec![var(0), con(suc, vec![var(1)], 50)]);
    let at_sigma = move |p: &mut Prelude, m| {
    let at_suc = p.m.con_value(c3, vec![suc_k]);
    let at_suc = p.m.lam(h.var, pair);
    let at_suc = p.m.lam(k.var, at_suc);
    let b = open_nat(&mut p, "b");
    let base = move |p: &mut Prelude, z| ok(p.m.apply(h_value, z));
    let body = move |m: &mut Model, _: &Leaf<M>| Ok(m.con_tm(zero, &[], Vec::new(), Vec::new()));
    let body = move |m: &mut Model, leaf: &Leaf<M>| {
    let both = column::first_match(&mut p.m, &f, &st, &mut alive.clone());
    let both = |p: &mut Prelude, _: &[Val]| p.both_ty(p.nat, p.nat);
    let both = |p: &mut Prelude, _: &[Val]| p.both_ty(p.nat, p.nat);
    let c = p.m.declare_con(d, "c", vec![(m, false)], vec![target]);
    let clause_at = |id: u32, later: Pat<M>| {
    let clauses = [
    let clauses = pats.into_iter().enumerate();
    let clauses = vec![
    let d = p.m.declare_data("D", 0, vec![], vec![i]);
    let d3 = p.m.declare_data("D3", 0, vec![], vec![i]);
    let d3_n = move |p: &mut Prelude, v: &[Val]| p.m.data_value(d3, vec![], vec![v[0]]);
    let d_p = move |p: &mut Prelude, v: &[Val]| p.m.data_value(d, vec![], vec![v[0]]);
    let decl = declared.con(p.suc).unwrap().1;
    let declared = ok(p.m.declared(p.nat_sort, Span(0)));
    let declared = ok(p.m.declared(p.nat_sort, Span(0)));
    let either = Pat::Con {
    let endo = p.m.arrow(p.nat, p.nat);
    let endo = p.m.arrow(p.nat, p.nat);
    let endo = p.m.arrow(pair, pair);
    let entry = Variable {
    let Err(failed) = held(&mut p, &alive) else {
    let f = function(
    let f = function(
    let f = function(
    let f = function(
    let f = function(
    let f = function(
    let f = function(
    let f = function(
    let f = function(
    let f = function(
    let f = function(
    let f = function(
    let f = function(
    let f = function(p.nat, vec![clause(3, Vec::new())]);
    let f = function(ty, clauses);
    let f = function(ty, clauses);
    let f = function(ty, clauses.clone());
    let f = function(ty, vec![absurd]);
    let f = function(ty, vec![clause(0, vec![blank(), pat])]);
    let f = function(ty, vec![clause(0, vec![blank(), pat])]);
    let f = function(ty, vec![clause(0, vec![con(suc, vec![var(0)], 50)])]);
    let f = function(ty, vec![clause(0, vec![either])]);
    let f = function(ty, vec![clause(0, vec![three])]);
    let f = function(ty, vec![clause(0, vec![tuple(vec![var(0), var(1)], 50)])]);
    let f = function(ty, vec![clause(0, vec![tuple(vec![var(0), var(1)], 50)])]);
    let f = function(ty, vec![clause(0, vec![var(0), con(suc, vec![named], 50)])]);
    let f = function(ty, vec![clause(0, vec![var(0)]), clause(1, vec![blank()])]);
    let f = function(ty, vec![clause(0, vec![var(0)])]);
    let f = the_three_clauses(&mut p, [0, 1, 2]);
    let f1 = compiled(&mut p, &f);
    let f5 = compiled(&mut p, &function(ty, vec![written, absurd]));
    let field = Bound::fresh(&mut p.m, p.nat, Hint::Field(p.suc, 0));
    let fin_n = |p: &mut Prelude, v: &[Val]| p.m.data_value(p.fin, vec![], vec![v[0]]);
    let fin_n = |p: &mut Prelude, v: &[Val]| p.m.data_value(p.fin, vec![], vec![v[0]]);
    let fin_zero = |p: &mut Prelude, _: &[Val]| {
    let first = p.m.con_value(fz, vec![m]);
    let first = p.m.field(p.pair, 0);
    let from = st.copy_from(pair.var, None, &[]);
    let from = st.copy_from(z.var, None, &[]);
    let good = vec![
    let head = ElimHead {
    let held = |p: &mut Prelude, alive: &[Alive<M>]| {
    let here = made(sort(
    let hl_n = |p: &mut Prelude, v: &[Val]| {
    let id = p.m.lam_value(x, x_value);
    let id = p.m.lam_value(x, x_value);
    let id = p.m.lam_value(x, x_value);
    let inner = p.m.tuple_value(vec![a, b]);
    let instance = move |p: &mut Prelude, z| {
    let k = open_nat(&mut p, "k");
    let k = open_nat(&mut p, "k");
    let leaves = leaves.borrow();
    let leaves = Rc::new(std::cell::RefCell::new(Vec::new()));
    let lookup = compiled(&mut p, &f);
    let lost = [Alive::<M>::new(ClauseId(3))];
    let m = bound(&st, 0).var;
    let motive = p.m.lam(x.var, universe);
    let mut absurd = clause(
    let mut absurd = clause(0, vec![var(0), var(1)]);
    let mut absurd = clause(2, vec![blank(), con(nil, vec![], 54), var(0)]);
    let mut bad = good;
    let mut clauses = vec![
    let mut clauses = vec![
    let mut p = Prelude::new();
    let mut p = Prelude::new();
    let mut p = Prelude::new();
    let mut p = Prelude::new();
    let mut p = Prelude::new();
    let mut p = Prelude::new();
    let mut p = Prelude::new();
    let mut p = Prelude::new();
    let mut p = Prelude::new();
    let mut p = Prelude::new();
    let mut p = Prelude::new();
    let mut p = Prelude::new();
    let mut p = Prelude::new();
    let mut p = Prelude::new();
    let mut p = Prelude::new();
    let mut p = Prelude::new();
    let mut p = Prelude::new();
    let mut p = Prelude::new();
    let mut p = Prelude::new();
    let mut p = Prelude::new();
    let mut p = Prelude::new();
    let mut p = Prelude::new();
    let mut p = Prelude::new();
    let mut p = Prelude::new();
    let mut p = Prelude::new();
    let mut p = Prelude::new();
    let mut p = Prelude::new();
    let mut p = Prelude::new();
    let mut p = Prelude::new();
    let mut p = Prelude::new();
    let mut p = Prelude::new();
    let mut p = Prelude::new();
    let mut p = Prelude::new();
    let mut p = Prelude::new();
    let mut p = Prelude::new();
    let mut seen = Vec::new();
    let mut taken = Vec::new();
    let mut values = Vec::new();
    let mut values = Vec::new();
    let mut vars = Vec::new();
    let named = Pat::Con {
    let named = Pat::WithHypothesis {
    let nested = |p: &mut Prelude, _: &[Val]| {
    let Next::Open { x, at } = made(column::next(&mut p.m, &f, &st, &alive)) else {
    let Next::Split { x, .. } = made(column::next(&mut p.m, &f, &st, &alive)) else {
    let none = Unserved::default;
    let opening = made(unify::open(
    let outer = p.m.tuple_value(vec![inner, c]);
    let p4 = compiled(&mut p, &function(ty, vec![clause(0, vec![pat])]));
    let pair = p.m.tuple_value(vec![a, b]);
    let pair = p.pair_ty(p.nat, p.nat);
    let pair = p.pair_ty(p.nat, p.nat);
    let pair = p.pair_ty(p.nat, p.nat);
    let parts = opening.parts();
    let Parts::Con(c, parts) = &st.label.row(Slot(1)).parts else {
    let Parts::Con(c, parts) = &st.label.row(Slot(1)).parts else {
    let Parts::Tuple(parts, _) = &st.label.row(Slot(0)).parts else {
    let Parts::Tuple(slots, _) = &st.label.row(Slot(1)).parts else {
    let pat = con(p.tt, vec![], 50);
    let pat = con(suc, vec![con(suc, vec![var(0)], 51)], 50);
    let pat = con(zero, vec![], 50);
    let pat = tuple(vec![tuple(vec![var(0), var(1)], 50), var(2)], 51);
    let pat = tuple(vec![var(0), var(1), var(2)], 50);
    let pat = tuple(vec![var(0), var(1)], 50);
    let pat = tuple(vec![var(0), var(1)], 50);
    let pat = || con(suc, vec![var(0)], 50);
    let pat = || tuple(vec![var(0), var(1)], 50);
    let pretype = |p: &mut Prelude, _: &[Val]| p.m.pretype();
    let q = p.m.outer("q", whole_ty).1;
    let q0 = ok(p.m.project(q, first));
    let q01 = ok(p.m.project(q0, second));
    let refusal = |p: &mut Prelude, pat: Pat<M>| {
    let refuted = || Outcome::Refuted { steps: Vec::new() };
    let scrutinee = ok(p.m.quote(n));
    let sent = PatPlace::column(0);
    let st = made(State::initial(&mut p.m, Form::Clauses, f));
    let stays = ok(judge::what_stays(&mut p.m, &st, pair.var, BY, &from))
    let stays = ok(judge::what_stays(&mut p.m, &st, z.var, BY, &from))
    let stuck = move |p: &mut Prelude, m| ok(p.m.apply(g_value, m));
    let suc = p.suc;
    let suc = p.suc;
    let suc = p.suc;
    let suc = p.suc;
    let suc = p.suc;
    let suc = p.suc;
    let suc_k = p.suc_value(k);
    let t = p.m.outer("t", tail).1;
    let t_n = |p: &mut Prelude, v: &[Val]| t_of(p, v[0]);
    let tail = p.vec_ty(p.nat, k);
    let tail = p.vec_ty(p.nat, m);
    let target = p.m.tuple_value(vec![zero_value, m_value]);
    let term =
    let term = made(compile(&mut p.m, f));
    let three = tuple(vec![var(0), var(1), var(2)], 51);
    let ty = get(&mut p);
    let ty = get(&mut p);
    let ty = lookup_type(&mut p);
    let ty = telescope(
    let ty = telescope(&mut p, vec![("a", &nat), ("b", &nat)]);
    let ty = telescope(&mut p, vec![("a", &nat), ("b", &nat)]);
    let ty = telescope(&mut p, vec![("a", &nat), ("b", &nat)]);
    let ty = telescope(&mut p, vec![("a", &nat)]);
    let ty = telescope(&mut p, vec![("a", &nat)]);
    let ty = telescope(&mut p, vec![("a", &nat)]);
    let ty = telescope(&mut p, vec![("a", &nat)]);
    let ty = telescope(&mut p, vec![("m", &nat), ("n", &nat)]);
    let ty = telescope(&mut p, vec![("n", &nat), ("v", &vec_n), ("x", &t_n)]);
    let ty = telescope(&mut p, vec![("n", &nat), ("x", &pretype)]);
    let ty = telescope(&mut p, vec![("n", &nat), ("x", &t_n), ("v", &vec_n)]);
    let ty = telescope(&mut p, vec![("p", &both)]);
    let ty = telescope(&mut p, vec![("p", &both)]);
    let ty = telescope(&mut p, vec![("p", &nested)]);
    let ty = telescope(&mut p, vec![("p", &pair_of_nats), ("b", &nat)]);
    let ty = telescope(&mut p, vec![("p", &pair_of_nats), ("x", &d_p)]);
    let ty = telescope(&mut p, vec![("p", &pair_of_nats)]);
    let ty = telescope(&mut p, vec![("v", &vec_zero), ("i", &fin_zero)]);
    let ty = telescope(&mut p, vec![("z", &both), ("p", &both)]);
    let ty = telescope(&mut p, vec![("z", &pair_of_nats), ("n", &nat)]);
    let ty = telescope(p, vec![("a", &nat), ("b", &nat)]);
    let ty = telescope(p, vec![("m", &nat), ("n", &nat)]);
    let ty = telescope(p, vec![("m", &nat), ("n", &nat)]);
    let ty = telescope(p, vec![("z", &pair_of_nats), ("p", &pair_of_nats)]);
    let universe = ok(p.m.quote(p.type0));
    let value = args.iter().fold(f, |f, arg| ok(p.m.apply(f, *arg)));
    let value = value(p, m.value);
    let value = value(p, z.value);
    let vec_at = |p: &mut Prelude, v: &[Val]| {
    let vec_n = |p: &mut Prelude, v: &[Val]| p.vec_ty(p.nat, v[0]);
    let vec_n = |p: &mut Prelude, v: &[Val]| p.vec_ty(p.nat, v[0]);
    let vec_zero = |p: &mut Prelude, _: &[Val]| {
    let whole_ty = nested(&mut p, &[]);
    let Why::NonLinear { variable, places } = why(compile(&mut p.m, &f)) else {
    let Why::Overlap { clauses, .. } = why(both) else {
    let Why::Unreachable {
    let Why::Unreachable {
    let written = clause(
    let xi = st.movable_after(st.position(x).unwrap(), &[]);
    let xs = p.m.outer("xs", tail).1;
    let y = Bound::fresh(&mut p.m, p.nat, Hint::Nothing);
    let yes = || Outcome::Yes {
    let z0 = ok(p.m.project(z.value, first));
    let zero = p.zero;
    let zero = p.zero;
    let zero = p.zero;
    let zero = p.zero;
    let zero_value = p.zero_value();
    made(compile(&mut p.m, &function(ty, clauses)));
    made(compile(&mut p.m, &function(ty, clauses)));
    made(unify::open(
    made.unwrap_or_else(|_| panic!("expected an answer, and it was refused or stopped"))
    match made {
    ok(judge::converts(&mut p.m, value, expected, p.nat)).is_ok()
    ok(p.m.eval(&term))
    ok(p.m.eval(&term))
    ok(st.bind_again(&mut p.m, vec![(x, value)], &[x], &xi, BY));
    p.m.bodies.push((ClauseId(clause), Rc::new(body)));
    p.m.bodies.push((ClauseId(clause), Rc::new(body)));
    p.m.outer(name, p.nat).1
    p.m.show(value)
    p.nat
    p.pair_ty(p.nat, p.nat)
    p: &mut Prelude,
    p: &mut Prelude,
    p: &mut Prelude,
    pat: Pat<M>,
    Pat::blank(Span(999))
    Pat::Con {
    Pat::Tuple {
    Pat::Variable {
    pats: Vec<Pat<M>>,
    premise: Premise::Carrying,
    rule: Rule::Binder,
    solve(&mut p, &mut st, n.var, m.value);
    solve(&mut p, &mut st, n.var, z0);
    solve(&mut p, &mut st, pair.var, z.value);
    solve(p, &mut st, n.var, value);
    solve(p, &mut st, pair.var, value);
    st.delta
    st.delta[position].as_variable().unwrap().bound
    st.insert(0, vec![Entry::Variable(entry)]);
    telescope(p, vec![("n", &nat), ("h", &hl_n), ("i", &fin_n)])
    telescope(p, vec![("n", &nat), ("v", &vec_n), ("i", &fin_n)])
    value: impl Fn(&mut Prelude, Val) -> Val,
    value: impl Fn(&mut Prelude, Val) -> Val,
    vars.into_iter()
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    } = why(compile(&mut p.m, &function(ty, clauses.clone())))
    } = why(indirect(&mut p.m, &f, &mut st, &mut alive))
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
 {
#[should_panic(expected = "came to 0 leaves")]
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
#[test]
#[test]
) -> (Function<M>, State<M>, Vec<Alive<M>>) {
) -> (Function<M>, State<M>, Vec<Alive<M>>) {
) -> (Function<M>, State<M>, Vec<Alive<M>>, VarId) {
// ---- 4.1
// ---- 4.2: the root
// ---- 4.4
// ---- 4.5
// ---- 4.6, 18.7
// ---- 4.7
// ---- 4.8, 4.9
// ---- 8.1
// ---- 9.7, 15.4; 20.7a, 1
// ---- the text
// ---- whole functions: the tree with the split, the equations and the lowering beneath it
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! rule's own [RUN …] mark gives it.
//! test has the shape of one of the specification's run texts, it cites that text by the name that the
//! The tree's tests, on the model: each rule by its own function, and then whole functions. Where a
/// 4.5's own example: `f zero (suc m) ; f n zero ; f (suc n) (suc m)`.
/// 4.7's run text L/O3: a variable with no slot of its own, which two slots hold. `(m n : ℕ) → ℕ`, y put in
/// `(m n : ℕ) → ℕ` with one clause `f _ pat` for each of `pats`, and then `n ≔ value(m)`: n's slot is indirect.
/// `(n : ℕ) → HL n → Fin n → ℕ`, with `HL zero = ℕ ; HL (suc k) = ℕ × ℕ`: an eliminator stuck on n, so that `HL n` has
/// `(n : ℕ) → Vec ℕ n → Fin n → ℕ`.
/// `(x₁ : A₁) … (xₙ : Aₙ) → ℕ`, each type made from the values of the earlier binders.
/// `(z p : ℕ × ℕ) → ℕ`, one clause `f _ pat`, and then `p ≔ value(z)`.
/// `c p̄`, at the span `at`.
/// `data D3 : ℕ → Type 0 ; c3 c4 : (m : ℕ) → D3 m`, and `(n : ℕ) → D3 n → ℕ`.
/// `f ā ≡ expected : ℕ`: that a clause holds by `refl`.
/// `T : ℕ → Type 0 ; T zero = ℕ ; T (suc n) = ℕ × ℕ`, at n: a type that has no head form until n
/// `x ≔ value`, as a solution leaves the state (7.9): x leaves, what stands after it is bound again.
/// base and IS y at g := λ x. x. A search for the leftmost slot that holds y would ask m's slot, pass
/// front as a `rec` node's index variable is, `m ≔ y`, `n ≔ y`.
/// has a constructor.
/// no head form.
/// on at its no, and give y n's slot at the base and m's at the instance: two orders of columns.
/// The clause's body is `zero`.
/// The clause's body is the value of one of its pattern variables.
/// The compiled function as a value.
/// The root's state and clauses.
/// Why row 5 asks no slot but those with a pattern. Here m's slot holds `g y`, which is *other* at the
const BY: Asked = Asked {
fn a_case_that_no_clause_reaches_and_that_is_not_refuted_is_missing_until_the_absurd_clause_is_written()
fn a_clause_at_a_refuted_case_is_unreachable() {
fn a_clause_goes_to_the_case_of_its_constructor_and_to_no_other() {
fn a_clause_that_is_lost_is_a_panic() {
fn a_column_is_opened_when_some_clause_writes_a_tuple_and_the_others_a_name() {
fn a_column_whose_type_has_no_head_form_is_refused_though_a_later_column_qualifies() {
fn a_pattern_is_held_to_the_declaration_before_the_split_is_made() {
fn a_tuple_at_a_type_that_a_later_column_would_show_is_refused_and_admitted_with_that_column_first()
fn a_variable_occurs_once_and_a_clause_names_no_hypothesis() {
fn a_written_tuple_pattern_at_a_declared_record_is_refused_at_a_direct_slot() {
fn a_written_tuple_pattern_at_a_declared_record_is_refused_at_an_indirect_slot() {
fn an_absurd_clause_is_an_absurd_split_at_a_direct_slot_and_a_leaf_at_an_indirect_one() {
fn an_opening_puts_the_components_where_the_variable_stood() {
fn at_a_solved_pair(
fn at_a_solved_slot(
fn at_a_type_with_no_head_form_a_tuple_is_told_as_no_record_and_a_constructor_as_no_data() {
fn at_row_4_a_constructor_of_another_type_is_told_as_at_a_split() {
fn at_the_root_every_clause_is_alive_with_a_constraint_for_each_argument() {
fn blank() -> Pat<M> {
fn bound(st: &State<M>, position: usize) -> Bound<M> {
fn clause(id: u32, explicit: Vec<Pat<M>>) -> Clause<M> {
fn compiled(p: &mut Prelude, f: &Function<M>) -> Val {
fn con(c: ConId, explicit: Vec<Pat<M>>, at: u32) -> Pat<M> {
fn d3(p: &mut Prelude) -> (ConId, ConId, Val) {
fn delta(p: &Prelude, st: &State<M>) -> Vec<String> {
fn function(ty: Val, clauses: Vec<Clause<M>>) -> Function<M> {
fn get(p: &mut Prelude) -> Val {
fn gives(p: &mut Prelude, clause: u32, name: u32) {
fn gives_zero(p: &mut Prelude, clause: u32) {
fn holds(p: &mut Prelude, f: Val, args: &[Val], expected: Val) -> bool {
fn lookup_type(p: &mut Prelude) -> Val {
fn made<R>(made: Made<Model, R>) -> R {
fn nat(p: &mut Prelude, _: &[Val]) -> Val {
fn nested_tuples_are_opened_one_node_each() {
fn no_case_is_closed_by_a_search_for_an_empty_type() {
fn ok<R>(answer: Result<R, crate::stop::Stop>) -> R {
fn open_nat(p: &mut Prelude, name: &str) -> Val {
fn pair_of_nats(p: &mut Prelude, _: &[Val]) -> Val {
fn root(p: &mut Prelude, f: &Function<M>) -> (State<M>, Vec<Alive<M>>) {
fn row_1_a_tuple_reads_projections_and_opens_nothing_also_at_a_live_variable() {
fn row_2_a_tuple_at_no_record_type_or_of_another_arity_is_refused() {
fn row_4_another_constructor_drops_the_clause_which_then_reaches_no_leaf() {
fn row_5_a_variable_with_no_slot_takes_the_leftmost_slot_with_such_a_pattern_in_either_order() {
fn row_5_asks_no_slot_at_which_no_clause_has_a_pattern() {
fn row_5_sends_a_pattern_to_a_column_at_which_another_clause_writes_its_own() {
fn row_5_takes_the_same_slot_at_the_base_and_at_an_instance() {
fn row_6_a_constructor_at_a_component_asks_for_the_opening() {
fn row_7_anything_else_is_inaccessible_and_an_instance_may_admit_it() {
fn rows_3_and_5_a_constructor_goes_on_to_the_fields_and_a_variable_to_its_own_slot() {
fn shown(p: &mut Prelude, st: &State<M>, slot: Slot) -> String {
fn solve(p: &mut Prelude, st: &mut State<M>, x: VarId, value: Val) {
fn t_of(p: &mut Prelude, n: Val) -> Val {
fn telescope(p: &mut Prelude, binders: Vec<(&str, &dyn Fn(&mut Prelude, &[Val]) -> Val)>) -> Val {
fn the_leftmost_column_at_which_every_clause_has_a_constructor_is_split() {
fn the_three_clauses(p: &mut Prelude, order: [usize; 3]) -> Function<M> {
fn the_three_clauses_compile_in_any_order_to_terms_that_convert() {
fn tuple(parts: Vec<Pat<M>>, at: u32) -> Pat<M> {
fn two_clauses_alive_and_solved_overlap() {
fn two_constraints_on_one_slot_must_name_one_constructor() {
fn two_patterns_on_one_slot_are_admitted_if_they_agree_and_unreachable_if_they_do_not() {
fn two_slots_hold_a_variable_with_none(
fn var(name: u32) -> Pat<M> {
fn what_the_clauses_owe_beneath_a_case() {
fn what_the_rider_brought_in_is_live_at_a_leaf_and_left_out_of_what_a_goal_lists() {
fn why<R>(made: Made<Model, R>) -> Why<M> {
fn with_no_column_of_constructors_the_first_clause_names_the_column() {
use crate::deriv::Outcome;
use crate::judge;
use crate::model::prelude::Prelude;
use crate::model::{ConId, M, Model, Span, Val, VarId};
use crate::sem::{Asked, Bound, ElimHead, Hint, Leaf, Premise, Rule, Sem, SortOf, Typed};
use crate::state::{Entry, NodeId, Parts, Role, Slot, State, Variable};
use crate::text::{
use crate::unify;
use crate::why::{Ended, HeadKind, Made, Why};
use std::rc::Rc;
use super::column::{self, Next};
use super::indirect::indirect;
use super::{Alive, at_the_root, beneath, cases, compile, every_clause_has_its_leaf, sort};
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
}
}
}
}
}
}
}
}
}
}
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
