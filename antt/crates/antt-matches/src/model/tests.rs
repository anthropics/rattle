








































































































                            index: 0,
                            rec: NO_DECLARATION,
                        after: 0,
                        at,
                        cons: Vec::new(),
                        explicit: Vec::new().into(),
                        FieldId {
                        name_at: at,
                        named: named.into(),
                        passed_over: false,
                        pat: p,
                        place,
                        positions: Vec::new(),
                        },
                    )]
                    .into(),
                    at,
                    at,
                    at,
                    cons: Vec::new(),
                    cons: Vec::new(),
                    cons: Vec::new(),
                    crate::text::Labels::places(),
                    explicit: vec![beside, p].into(),
                    explicit: vec![CallArg::Blank, a].into(),
                    explicit: Vec::new().into(),
                    field: std::rc::Rc::new(p),
                    hypothesis: None,
                    labels: crate::text::Labels::places(),
                    let named = vec![Named {
                    named: vec![(Vec::new(), a)].into(),
                    named: Vec::new().into(),
                    named: Vec::new().into(),
                    parts: vec![p, beside].into(),
                    Pat::Con {
                    vec![(
                    vec![a, CallArg::Other].into(),
                    }
                    }];
                && ok(judge::converts(&mut p.m, value, its_value, its_ty)).is_ok()
                ),
                ),
                ..
                .clauses
                .collect();
                .collect::<Vec<_>>()
                .cons
                .flat_map(|c| c.calls.iter().map(|c| c.of))
                .iter()
                .iter()
                .map(|c| c.con)
                0 => CallArg::Con {
                0 => Pat::Con {
                0 => Place::Con(ConId(0), vec![beside, place].into()),
                1 => CallArg::Con {
                1 => {
                2 => Pat::Tuple {
                _ => CallArg::Tuple(
                _ => Pat::WithHypothesis {
                _ => Place::Record(
                at,
                at: Span(100 + k as u32),
                beside = Some(place.then(TargetStep::Con(ConId(1), 0)));
                Ended::Refused(failed) => format!("refused: {}", failed.into_parts().0.name()),
                Ended::Stopped(_) => "stopped".to_owned(),
                field: std::rc::Rc::new(q),
                format!("refused: {}", failed.into_parts().0.name())
                hypothesis: None,
                index: 0,
                index: 1,
                meta: MetaId(3),
                name: PatVar(k as u32),
                ok(p.m.instance(ty, &sigma)),
                ok(p.m.instance(value, &sigma)),
                path: Vec::new(),
                path: Vec::new(),
                position: 0,
                position: 1,
                rec: NO_DECLARATION,
                rec: NO_DECLARATION,
                return true; // no law is owed
                }
                },
                },
                },
                },
                },
              (J' ℕ m (λ k' _. (b₁ : B) (u₁ : Vec B k') → Vec (Pr A B) (suc m)) (λ b₁ u₁. cons m (pr a b₁) (h m refl u₁)) k q₁ b u) e α) ]) refl) n° q w° ]) n refl w
            "at the start a slot holds its own variable"
            "f : (i : 𝕀) (x : ℕ) (y : ℕ [ i = 0 ↦ x ]) → ℕ\nf i zero y = zero\nf i (suc n) y = zero"
            "f : (i : 𝕀) (y : ℕ [ i = 0 ↦ zero ]) (b : Bool) → ℕ\nf i y true = y\nf i y false = zero"
            && printed.contains(" → ")
            && printed.contains("ℕ.no_confusion {0}")
            &mut p,
            &mut p,
            (FieldNow::Unsolved(VarId(1)), [])
            (FunctionId(0), vec![0, 1], vec![FunctionId(1)]),
            (FunctionId(1), vec![2, 3], vec![FunctionId(0)])
            );
            .all(|kind| matches!(kind, FaceKind::Neighbor(d) if *d == c.base))
            .bare()
            .bare()
            .collect(),
            .is_err()
            .is_err()
            .is_err()
            .is_ok(),
            .is_some_and(|(k, path)| k == 0 && path.is_empty())
            .is_some_and(|(k, path)| k == 0 && path.is_empty())
            .iter()
            .map(|h| h.0)
            .map(|h| h.0)
            .map(|h| h.0)
            .map(|h| h.0)
            .map(|k| Pat::Variable {
            _ => panic!("a data type"),
            a = match k % 3 {
            at,
            at,
            at: Span(9),
            bf,
            bg,
            binders: vec![Plicity::Explicit, Plicity::Implicit],
            clauses,
            crate::tree::compile(m, f).map_err(|ended| match ended {
            crate::why::Ended::Refused(failed) => {
            crate::why::Ended::Stopped(_) => "stopped".to_owned(),
            Ended::Refused(failed) => format!("refused: {}", failed.into_parts().0.name()),
            Ended::Stopped(_) => format!("stopped: {}", m.said_outside.take().unwrap_or_default()),
            explicit: clauses[0].explicit.len(),
            f = ok(p.m.apply(f, *a));
            f.binders.clone(),
            f.clauses.len(),
            f.clauses[1].calls.len(),
            f.explicit,
            failed.into_parts().0,
            field = FieldNow::Opened(vec![(first, field), (second, FieldNow::Solved)].into());
            field.reach(&path),
            FieldId {
            FieldId {
            id: FunctionId(0),
            if k == DEEP / 2 {
            if said.is_err() {
            J' (Id ℕ (suc k) (suc m)) (ℕ.ap_suc k m q₁) (λ e' _. Vec (Pr A B) (suc m))
            let (its_ty, its_value) = (p.ty(&name).unwrap(), p.value(&name).unwrap());
            let (ty, value) = (
            let (ty, value) = (p.ty("fb").unwrap(), p.value("fb").unwrap());
            let beside = Pat::blank(at);
            let beside = Place::Field(k % 3, Vec::new());
            let calls: Vec<FunctionId> = f
            let clauses: Vec<u32> = f.clauses.iter().map(|c| c.id.0).collect();
            let inner = p.m.lam(h.var, v);
            let sigma = [(p.outer("oi").unwrap(), p.m.end(end == "1"))];
            let ty = ok(p.m.method_type(*c, &head, &[]));
            let ty = ok(p.m.method_type(p.suc, &head, &[]));
            let v = p.m.var(n.var);
            name: PatVar(0),
            name: PatVar(0),
            notes.borrow_mut().push((f.id, clauses, calls));
            ok(judge::types_convert(&mut p.m, ty, its_ty)).is_ok()
            ok(p.m.declared(*s, Span(0)))
            p = match k % 4 {
            p.m.lam(n.var, inner)
            p.m.show(ty)
            p.m.show(ty)
            panic!("refused")
            panic!("Vec is a data type")
            place = match k % 2 {
            place = place.then(TargetStep::Con(ConId(0), k % 3));
            q = Pat::WithHypothesis {
            Role::Field {
            Role::Field {
            sort, ps, indices, ..
            st.label.row(*slot).own == Some(entry.key()),
            ty,
            ty: p.nat,
            ty: p.nat,
            ty: p.nat,
            ty: refl_ty,
            TypeHead::Data { sort, .. } => sort,
            value: n.value,
            value: refl,
            value: suc_m,
            value: t,
            Why::WaitsOn {
            }
            }
            }
            }
            })
            })
            },
            },
            },
            },
            };
            };
            };
            };
         same : (A B : Type 0) (n : ℕ) (v : Vec A n) (w : Vec B n) → Id (Vec (Pr A B) n) (zip·again A B n v w) (zip·hand A B n v w)\n\
         same A B n v w = refl\n"
        "
        "
        "
        "
        "((_ : Tree) → ((h__ : ℕ) → ((_ : Forest) → ((h__ : ℕ) → ℕ))))"
        "((_ : ℕ) → ((_ : Forest) → ((h__ : Unit {0}) → ℕ)))"
        "((i : 𝕀) → ℕ [ i = 0 ↦ zero | i = 1 ↦ zero ])"
        "((n : ℕ) → ((h_n : ℕ) → ℕ))"
        "@ : (p : Lp) (x : TB (p oi)) → ℕ\n@ p true = zero\n@ p false = suc zero",
        "mod _ (oi : 𝕀) where\n{}",
        "nothing is sought for a refusal's sake in the first run (18.2)"
        "t is the fifth name"
        "the match itself has not stopped"
        "what was left out keeps its place"
        "zip·again : (A B : Type 0) (n : ℕ) → Vec A n → Vec B n → Vec (Pr A B) n\nzip·again = {printed}\n\
        "{LINES}mod _ (oi : 𝕀) where\n  {}\n{}\n",
        "{shown}"
        &from,
        &from,
        &mut p.m,
        &mut p.m,
        ("(x (x x))".to_owned(), "(x' (x' x'))".to_owned())
        (p.m.show(a), p.m.show(b)),
        ));
        ));
        ));
        ),
        ),
        ),
        ),
        );
        );
        *innermost = FieldNow::Spared(VarId(2));
        *seen.borrow(),
        ..head.clone()
        .collect()
        .collect()
        .collect();
        .collect();
        .collect();
        .collect();
        .collect();
        .columns
        .err()
        .expect("a data type");
        .expect("a thread")
        .expect("it neither overflowed nor panicked");
        .fields
        .filter(|s| !s.1)
        .filter_map(Entry::as_variable)
        .filter_map(Entry::as_variable)
        .flat_map(|s| {
        .iter()
        .iter()
        .iter()
        .iter()
        .iter()
        .iter()
        .iter()
        .iter()
        .join()
        .label
        .map(|c| {
        .map(|f| f.recursive.expect("recursive").member)
        .map(|s| s.0.as_str())
        .map(|s| st.label.row(*s).implicit)
        .map(|v| m.show(v.bound.ty))
        .map(|v| p.m.show(v.bound.ty))
        .spawn(f)
        .statements
        .term("node zero (fcons (node zero fnil) fnil)", Some(tree_ty))
        .unwrap();
        .zip(&cons)
        // (a place beside, which shares the first half of the path)
        // `(… ((x → _) → _) …)` is solved, however many names are put round it
        // a change goes to the one that is changed, and not to a copy made before it
        // a copy shares what stands beneath; whichever goes last frees it
        // what cannot hold under it is not assumed
        [
        [ nil ↦ λ e. ℕ.no_confusion {0} (Vec (Pr A B) (suc m)) zero (suc m) e
        [ nil ↦ λ e. ℕ.no_confusion {0} (Vec (Pr A B) zero) zero zero e (λ α. J' (Id ℕ zero zero) ℕ.ap_zero (λ e' _. Vec (Pr A B) zero) nil e α)
        ["Type0", "Type0", "ℕ", "(Vec A n)", "(Vec B n)"]
        ]
        _ => None,
        a,
        a.clone(),
        a.clone(),
        assert!(
        assert!(!ok(m.assume(at_1)));
        assert!(!p.is_solved());
        assert!(before.holds(VarId(1)) && !before.holds(VarId(2)));
        assert!(f(&mut p, spine), "it must stop");
        assert!(field.holds(VarId(1)) && !field.holds(VarId(2)));
        assert!(field.holds(VarId(2)) && !field.holds(VarId(1)));
        assert!(matches!(
        assert!(matches!(
        assert!(matches!(elements, Elements::MoreThanOne(_)));
        assert!(matches!(failed.into_parts().0, Why::Arity { .. }));
        assert!(matches!(steps[DEEP - 1], TargetStep::Con(_, k) if k == (DEEP - 1) % 3));
        assert!(ok(head(value, into_unit, &mut p)).is_none());
        assert!(ok(judge::converts(m, open, c.base_value, c.ty)).is_ok());
        assert!(ok(judge::converts(m, taken_out, zero, p.nat)).is_ok());
        assert!(ok(judge::elements(&mut p.m, ty)).is_err());
        assert!(ok(judge::elements(&mut p.m, ty)).is_ok());
        assert!(ok(m.assume(at_0)));
        assert!(ok(m.assume(at_0)));
        assert!(p.m.aside(|_| ()).1.is_none());
        assert!(q.is_solved());
        assert!(rest.is_empty());
        assert!(sort == p.vec && ps.len() == 1 && indices.len() == 1);
        assert_eq!(beside.path.len(), DEEP / 2 + 2);
        assert_eq!(ok(judge::converts(&mut p.m, at, other, ty)).is_ok(), same);
        assert_eq!(p.m.show(at_the_end), "base");
        assert_eq!(place.names(), FieldSet::of([0, 1, 2, 7]));
        assert_eq!(place.path.before().len(), DEEP - 1);
        assert_eq!(place.path.len(), DEEP);
        at: Span(0),
        at: Span(0),
        at: Span(9),
        at: Span(id),
        base,
        base_value,
        binders: vec![Plicity::Explicit, Plicity::Implicit],
        binders: Vec::new(),
        body: Body::Term,
        bound,
        BY,
        BY,
        c.at_place(&TargetPlace::index(0))
        c.ty,
        calls: Vec::new(),
        clauses: vec![clause(0, 2), clause(1, 2)],
        clauses: vec![clause(0, 2)],
        con: 0,
        crate::judge::type_head_or_none(&mut p.m, hole)
        crate::judge::type_head_or_none(&mut p.m, p.nat)
        crate::judge::type_head_or_none(&mut p.m, spine)
        crate::judge::type_head_or_none(m, hole)
        crate::sem::JForm::J,
        crate::tree::compile(m, f).map_err(|ended| match ended {
        crate::tree::compile_block(m, block).map_err(|ended| match ended {
        cubes_before: Vec::new(),
        decl.replace('@', "f1").replace("oi", "1")
        decl.replace('@', "fb").replace('\n', "\n  "),
        declared,
        declared.below,
        declared.indices == 2 && declared.rests_on.iter().all(Vec::is_empty) && !declared.mutual()
        declared.no_confusion,
        drop(a);
        drop(before);
        drop(beside);
        drop(copy);
        drop(copy);
        drop(copy);
        drop(copy);
        drop(field);
        drop(p);
        drop(place);
        drop(place);
        else {
        ends.push(instance.map(|()| {
        entries: bounds.iter().map(|b| SegEntry::Variable(*b)).collect(),
        Err("stop here".to_owned())
        Err("stop here".to_owned())
        Err(more) => judge::value_head(&mut p.m, value, &more).map(Some),
        explicit: (0..explicit)
        explicit: 2,
        explicit: 2,
        f
        fields: vec![FieldNow::Unsolved(bf.var), FieldNow::Unsolved(bg.var)],
        for _ in 0..DEEP {
        for _ in 0..DEEP {
        for a in args {
        for f in block {
        for k in 0..DEEP {
        for k in 0..DEEP {
        for k in 0..DEEP {
        for k in 0..DEEP {
        fresh(p.nat, &mut p),
        fresh(p.nat, &mut p),
        fresh(p.nat, &mut p),
        Head::Con { con, .. } if con == c.base
        Head::Other
        id: ClauseId(id),
        id: FunctionId(0),
        id: FunctionId(0),
        indented(&decl.replace('@', "fb"))
        index: 0,
        index: 1,
        is_variable(indices[0].value, indices[0].ty, &mut p),
        judge::converts(&mut p.m, zero, spine, p.nat).is_err()
        later_fields: Vec::new(),
        later_fields: Vec::new(),
        law_2_at_the_ends("@ : (n : ℕ) (q : Qn) → ℕ\n@ zero q = q oi\n@ (suc n) q = @ n q");
        law_2_at_the_ends("@ : (p : Lp) → D2 (p oi) → ℕ\n@ p d0 = zero\n@ p d1 = suc zero");
        law_2_at_the_ends("@ : (x : S¹) (q : Qn) → ℕ\n@ base q = q oi\n@ (loop j) q = q oi");
        let (_, elements) = ok(judge::type_head_or_none(&mut p.m, ty));
        let (first, second) = (
        let (innermost, rest) = field.reach_mut(&path);
        let asking = Asking::of(BY, Vec::new());
        let at = ok(p.m.instance(base, &sigma));
        let at = Span(0);
        let at_1 = m.face_eq(i, one);
        let at_the_end = p.m.con_value(c.lp, vec![end]);
        let b = p.m.var(k.var);
        let before = field.clone();
        let beside = beside.expect("made half way");
        let copy = a.clone();
        let copy = p.clone();
        let copy = place.clone();
        let copy = place.clone();
        let endo = p.m.arrow(p.nat, p.nat);
        let Err(Ended::Refused(failed)) = State::initial(&mut p.m, Form::Clauses, &f) else {
        let f = Function {
        let failed = finish(&mut p.m, stop, asking, Label::empty(Form::Clauses), Span(0));
        let h = p.m.var(h.var);
        let hole = p.m.meta(MetaId(3));
        let inner = p.m.lam(e.var, nat.clone());
        let inner = p.m.lam(h.var, suc_h);
        let inner = p.m.lam(x.var, nat);
        let instance = p.read(&text, &serve, &mut compile);
        let mut a: CallArg<M> = CallArg::Variable(PatVar(0), 0);
        let mut beside = None;
        let mut compile = |m: &mut super::Model, f: &Function<M>| {
        let mut field: FieldNow<M> = FieldNow::Unsolved(VarId(1));
        let mut p = Prelude::new();
        let mut p: Pat<M> = Pat::Variable {
        let mut place: Place<M> = Place::Field(7, Vec::new());
        let mut place: TargetPlace<M> = TargetPlace::index(0);
        let mut q: Pat<M> = Pat::Variable {
        let name = format!("f{end}");
        let one = p.suc_value(m.value);
        let one = p.suc_value(z);
        let path = vec![first; DEEP];
        let plus_f = ok(p.m.apply(plus, f_value));
        let s = p.m.var(k.var);
        let serve: super::read::Serve = std::rc::Rc::new(crate::rec::serve::<super::Model>);
        let sigma = [(oi, p.m.end(end))];
        let spine = ok(p.m.apply(hole, zero));
        let step = {
        let steps = place.path.steps();
        let stop = crate::stop::Stop::made_by_the_implementation();
        let text = decl.replace('@', &name).replace("oi", end);
        let tm = ok(p.m.derived(nat_sort, which, &[], Span(0)));
        let ty = ok(p.m.method_type(*c, &head, &[]));
        let ty = p.m.arrow(from, universe);
        let TypeHead::Data {
        let under = ok(p.m.instance(value, &[(j_var, zero)]));
        let universe = p.m.universe_value(0);
        let v = p.term("λ _. ℕ", Some(ty)).unwrap();
        let v = p.term(text, Some(ty)).unwrap();
        let value = p.m.face_value(face);
        let z = p.zero_value();
        let zero = p.zero_value();
        let zero = p.zero_value();
        level: 0,
        level: 0,
        levels: Vec::new(),
        levels: Vec::new(),
        levels: Vec::new(),
        levels: Vec::new(),
        lp,
        lp.faces
        matches!(call.args[3], crate::text::CallArg::Variable(PatVar(4), 0)),
        matches!(why, Why::WaitsOn { meta: MetaId(7), asked, .. } if asked.rule == Rule::Split)
        methods.push(ok(p.m.quote(v)));
        motive,
        motive,
        motive,
        motive,
        motive: at_tree,
        motive_level,
        motive_level: 0,
        motive_level: 0,
        motive_level: 0,
        motive_level: 1,
        n.var,
        n.var,
        named: Vec::new(),
        nat,
        node: NodeId(0),
        Ok(())
        Ok(_) => Ok(None),
        ok(crate::judge::type_head_or_none(&mut p.m, at_sigma).map(|h| h.0)),
        ok(crate::judge::type_head_or_none(&mut p.m, stuck).map(|h| h.0)),
        ok(crate::judge::type_head_or_none(&mut p.m, x.ty).map(|h| h.0))
        ok(head(q0, p.nat, &mut p)),
        ok(head(suc_n, p.nat, &mut p)),
        ok(judge::type_head_or_none(&mut p.m, loops)).0,
        ok(judge::type_head_or_none(&mut p.m, sub)).0,
        ok(judge::value_head(&mut p.m, at_own, &more)),
        ok(judge::value_head(&mut p.m, c.base_value, &more)),
        ok(judge::value_head_for_a_call(&mut p.m, at_outer, &more)),
        ok(judge::value_head_for_a_call(&mut p.m, at_own, &more)),
        ok(p.m.apply(plus_f, g_value))
        ok(p.m.eval(&term)),
        ok(p.m.eval(&tm))
        ok(p.m.quote(v))
        Open::ClosedByShape(ClosedBy::PathConstructor)
        Open::ClosedByShape(ClosedBy::PathConstructor)
        p.m.arrow(p.nat, endo)
        p.m.con_tm(p.suc, &[], Vec::new(), vec![h])
        p.m.elim(&head, vec![b, step], Vec::new(), s)
        p.m.face_eq(i, j),
        p.m.face_eq(i, one),
        p.m.face_eq(i, zero),
        p.m.face_eq(j, one),
        p.m.lam(k.var, inner)
        p.m.lam(n.var, inner)
        p.m.lam(y.var, inner)
        p.m.show(ty),
        p.m.show(ty),
        p.m.show(under)
        p.read(src, &no_serve(), &mut compile),
        p.suc_value(one)
        p.suc_value(one)
        p.term("Forest", None).unwrap(),
        p.term("suc (suc zero)", Some(nat)).unwrap(),
        p.term("Tree", None).unwrap(),
        p.ty("f1").unwrap(),
        p.value("f1").unwrap(),
        p.value("fb").unwrap(),
        panic!("a crossing")
        panic!("a crossing")
        panic!("a stop is sticky")
        panic!("admitted")
        panic!("admitted")
        panic!("cons m a t")
        panic!("g (f n) lives before n: f n and f n' convert at ⊤")
        panic!("Id ℕ n n does not live before n")
        panic!("no data")
        panic!("no step is left")
        panic!("refused")
        panic!("the pretype names nothing")
        panic!("Vec B (g (f n)) lives before n")
        panic!("W2 holds")
        panic!("W2")
        panic!("W2")
        panic!("η at ⊤")
        parts.last.is_none(),
        place: None,
        place: Some(TargetPlace::index(0)),
        place: Some(TargetPlace::index(1)),
        printed.contains("elim ")
        ps,
        ps: Vec::new(),
        ps: Vec::new(),
        ps: Vec::new(),
        put_by: NodeId(0),
        put_by: NodeId(0),
        q,
        refused("GoalIsAPretype")
        refused("PatternAtAPretype")
        refused("StaysOver")
        refused("StaysOver")
        role,
        said(
        said(
        said("f : (i : 𝕀) (p : ℕ × ℕ) (y : ℕ [ i = 0 ↦ p.0 ]) → ℕ\nf i (a , b) y = a"),
        said("f : (i : 𝕀) (y : ℕ [ i = 0 ↦ zero ]) → ℕ\nf i zero = zero\nf i (suc n) = n"),
        said("f : (i : 𝕀) → Bool → (ℕ [ i = 0 ↦ zero ])\nf i true = zero\nf i false = zero"),
        scrutinee: side,
        scrutinee: Typed {
        second
        seen = Some((
        shown.contains("(P t)") && shown.contains("(Q f)"),
        siblings: vec![(forest, at_forest)],
        siblings: Vec::new(),
        siblings: Vec::new(),
        siblings: Vec::new(),
        siblings: Vec::new(),
        Some(Head::Component { of, path }) if of == q.var && path == vec![f0]
        Some(Head::Con { con, fields }) if con == suc && fields.len() == 1
        Some(Head::Variable(x)) => Some(x),
        Some(st.delta[0].key())
        sort,
        sort,
        sort: c.sort,
        sort: p.nat_sort,
        sort: p.vec,
        sort: tree,
        st.delta[1].key() == h.var,
        target: side,
        target: Typed {
        ty,
        ty,
        ty: p.m.data_value(sort, Vec::new(), Vec::new()),
        ty: p.nat,
        ty: p.nat,
        ty: p.nat,
        ty: p.nat,
        ty: to_top,
        ty_level,
        Typed {
        Typed {
        TypeHead::Data { .. }
        TypeHead::Ext { dims: 1 }
        TypeHead::Stuck
        TypeHead::Subtype
        types[2],
        types_of_model(&p.m, &st),
        value: bf.value,
        value: constant,
        value: t,
        ValueHead::Other
        ValueHead::PathCon { con, fields } if con == c.lp && fields.len() == 1
        variable(
        variable(
        variable(&mut p, e, Role::Argument),
        variable(&mut p, h, Role::Argument),
        variable(&mut p, m, Role::Argument),
        variable(&mut p, n, Role::Copy { node: NodeId(0) }),
        variable(&mut p, q, Role::Equation(Box::new(equation))),
        variable(&mut p, w, Role::Argument),
        variable(&mut p, x, Role::Argument),
        variable(&mut p, y, Role::Argument),
        vec![(at_0, c.base_value), (at_1, c.base_value)],
        vec![i],
        {
        | cons k b u ↦ λ e. ℕ.no_confusion {0} (Vec (Pr A B) (suc m)) (suc k) (suc m) e (λ q₁ α.
        | cons k b u ↦ λ e. ℕ.no_confusion {0} (Vec (Pr A B) zero) (suc k) zero e ]) refl) n° q w°
        |m: &mut super::Model, ty| match ok(crate::judge::type_head_or_none(m, ty).map(|h| h.0)) {
        }
        }
        }
        }
        }
        }
        }
        }
        } = ok(crate::judge::type_head_or_none(&mut p.m, ty).map(|h| h.0))
        })
        })
        })
        })
        }));
        },
        },
        },
        },
        },
        };
        };
        };
        };
        };
        };
        };
        };
      (λ w₁. (elim w₁ as (λ y _. Id ℕ y (suc m) → Vec (Pr A B) (suc m))
      (λ w₁. (elim w₁ as (λ y _. Id ℕ y zero → Vec (Pr A B) zero)
    (p, said)
    (said, ends)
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
    // "one element: no" is turned by an instance
    // (1) holds the field f: a bare place
    // (2) holds something else, which names both fields
    // (h stands after n° only to be left out, as a block's field is: 6.3.)
    // (the last statement is ill typed on purpose where B is not A; the model only compares)
    // 15.2's premise, of all that stays at once: the token's list is as long as what stays
    // 17.3's clients 2 and 3 hand over a TYPE that spells w and does not depend on it
    // 2.11: no rule treats *waits* as *none*; 16.2: a no only if it fails whatever ?m is solved by
    // 2.6's runs: yes at a record with no field, `ℕ → ⊤`, `⊤ × ⊤`; no at a data type with one constructor
    // 3.7's run: c : (f g : ℕ) → D f (plus f g)
    // `refl : Id ℕ n n` mentions nothing, and its type does (6.4): the type is asked all the same
    // `λ x. ((w x).0 , (w x).1)` IS w at `ℕ → ℕ × ℕ`, and no η-reduction of the spelling finds it (19.2)
    // a component
    // a conversion that holds is kept
    // a field gives its own sort's motive
    // a head form is kept
    // a neutral element, taken out, is the boundary's value where the face holds
    // a NEUTRAL of that type meets the boundary
    // a stuck one converts with itself under a copy that rebuilds its arguments
    // a type that is stuck on a variable is a Kan type (15.1)
    // a value at ℕ → ⊤, one of 2.6's own examples
    // A, the implicit n that stands between, and the vector; the last ℕ stays in the goal
    // an entry at a pretype that names nothing of what is split stays where it stands, and the match is admitted
    // an equation with no place has an empty block
    // and at a data type or a universe the token comes with the head form, One element unasked
    // and under a face that is assumed, until the scope ends
    // and when q is solved by refl it computes
    // another method, another neutral
    // ask judgments:  x's type is E at an index that IS the live variable n
    // at a neutral method of that type
    // at F := λ _. ℕ the same type has a head form: a "none, blocked on Γ" is not kept by σ
    // at k := suc (suc zero) it computes: suc (suc m)
    // build a term, print it, evaluate it
    // by σ
    // declare a family:  data E : ℕ → Type 0 ;  c : (m : ℕ) → E (suc m)
    // each member by its place; the clauses numbered through the block; each call says whom it calls
    // elim_Vec A (λ y x'. ℕ) … at motive level 1, which is 0
    // fcons : Tree → Forest → Forest: both fields are recursive, each in its own member
    // how many nodes: P_Tree = P_Forest = λ _. ℕ ;
    // Id (Type 0) ℕ ℕ stands at level 1
    // instantiate a declaration:  c's field, and its target at a value for the field
    // J ℕ n (λ k _. ℕ) n n q, whose levels are 0 and 0
    // less the fields that are solved
    // m , n° , h , q : Id ℕ (suc m) n° , w° : Vec B n° ⊢ Vec B n°, and then n° ≔ suc m.
    // make a state:  n : ℕ , x : E n ⊢ ℕ,  from  f : (n : ℕ) (x : E n) → ℕ  and one clause  f n x = …
    // node n f hf ↦ suc hf ; fnil ↦ zero ; fcons t ht f hf ↦ ht, which forgets the rest on purpose
    // opened at fresh dimensions: a row for each face
    // past what the declared target has, the place holds nothing, and names what the last point names
    // plus k m = elim_ℕ (λ _. ℕ) m (λ n h. suc h) k
    // section 2's worked example, with g for h: `g n` is *other* at the base and `var n` at g := id
    // section 8's worked example: c2 : (m : ℕ) → E2 (zero , m); the place (1, .1) is bare
    // the binder does not reach what stands beside it, nor an ascription's type
    // the end of section 3's worked example, shortened:
    // the hand's zip, printed as surface text, read again under another name, and held to the first
    // the only way to a value's head form is a token that this type does not give
    // the second run seeks: t lives before q₂ and not before g
    // the witness names nothing that the copy takes (17.1, W1), and W2 was asked in `witness`
    // with no sibling the other sort's hypothesis is padded: Unit {κ}
    // Γ = f , g ; Δ = n , q₂ : Id ℕ (g (f n)) n
    // Δ = n , f , g , q₂: the copy is g' (f' n'), and the answer is no
    // η
    // λ x. suc-like application of Γ's n to x and y: y alone is unbound; Γ's variable is nobody's to bind
    // σ: j := 0 makes `i = j` into `i = 0`, and `j = 1` false
    // ℕ.ap_suc m m refl ≡ refl, and it is stuck on a variable
    // ℕ.Below P (suc m) is the record type of P m and ℕ.Below P m
    // ℕ.no_confusion R (suc m) (suc m) refl k ≡ k refl refl
    // ℕ.rec_below P F (suc zero) ≡ F (suc zero) ⟨F zero ⟨⟩ , ⟨⟩⟩
    ];
    ];
    ];
    a_j(0, 0);
    a_j(0, 1);
    a_j(1, 0);
    answer.unwrap_or_else(|_| panic!("a judgment stopped"))
    ask(&|p, spine| head(spine, p.nat, p).is_err());
    ask(&|p, spine| p.m.sort(spine).is_err());
    ask(&|p, spine| {
    ask(&|p, spine| {
    Ask, Asked, Bound, Client, ClosedBy, ElimHead, FaceKind, Hint, Open, Premise, Rule, SegEntry,
    assert!(
    assert!(
    assert!(
    assert!(
    assert!(
    assert!(
    assert!(
    assert!(
    assert!(
    assert!(
    assert!(
    assert!(
    assert!(!p.m.face_is_top(ends) && !p.m.face_is_bottom(ends));
    assert!(again.old.len() == 1 && again.old[0].key() == w.var && again.new[0].key() != w.var);
    assert!(all.before() == x.var && all.yeses().len() == 1);
    assert!(answer && waited == Some(MetaId(5)));
    assert!(at.is_some());
    assert!(call.args.len() == 5);
    assert!(cons.len() == 1 && explicit.len() == 3);
    assert!(declared.path_constructors);
    assert!(dims.len() == 1 && at.faces.len() == 2);
    assert!(facts.signature == [tree, forest] && facts.mutual());
    assert!(first.bare().is_none() && first.holds.is_some() && first.names.iter().count() == 0);
    assert!(implicit == [false, true, false]);
    assert!(lp.dims == 1 && lp.faces.len() == 2);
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
    assert!(matches!(failed.into_parts().0, Why::Limit { .. }));
    assert!(matches!(ok(head(a, p.nat, &mut p)), Some(Head::Other)));
    assert!(matches!(ok(head(gn, p.nat, &mut p)), Some(Head::Other)));
    assert!(matches!(ok(p.m.sort(a)), SortOf::Kan(0)));
    assert!(matches!(ok(p.m.sort(loops)), SortOf::Kan(0)));
    assert!(matches!(ok(p.m.sort(p.nat)), SortOf::Kan(0)));
    assert!(matches!(ok(p.m.sort(p.type0)), SortOf::Kan(1)));
    assert!(matches!(ok(st.check(&mut p.m)), Ok(())));
    assert!(matches!(ok(st.check(&mut p.m)), Ok(())));
    assert!(no.into_parts().asked_of == TypeOrValue::Type);
    assert!(no.into_parts().last == Some(g.var));
    assert!(ok(judge::converts(&mut p.m, at_one, rebuilt, ty)).is_ok());
    assert!(ok(judge::converts(&mut p.m, at_sigma, n.value, p.nat)).is_ok());
    assert!(ok(judge::converts(&mut p.m, gn, gn_again, p.nat)).is_ok());
    assert!(ok(judge::converts(&mut p.m, gn, n.value, p.nat)).is_err());
    assert!(ok(judge::converts(&mut p.m, long, q, loops)).is_ok());
    assert!(ok(judge::converts(&mut p.m, open, c.base_value, c.ty)).is_err());
    assert!(ok(judge::converts(&mut p.m, open, c.base_value, c.ty)).is_err());
    assert!(ok(judge::converts(&mut p.m, stuck, again, p.nat)).is_ok());
    assert!(ok(judge::converts(&mut p.m, stuck, other, p.nat)).is_err());
    assert!(ok(judge::converts(&mut p.m, taken_out, zero, p.nat)).is_err());
    assert!(ok(judge::converts(&mut p.m, taken_out, zero, p.nat)).is_err());
    assert!(ok(judge::converts(&mut p.m, value, expected, p.nat)).is_ok());
    assert!(ok(judge::converts(&mut p.m, value, two, nat)).is_ok());
    assert!(ok(judge::elements(&mut p.m, a_value)).is_err());
    assert!(ok(judge::elements(&mut p.m, at_sigma)).is_ok());
    assert!(ok(judge::elements(&mut p.m, into_unit)).is_ok());
    assert!(ok(p.m.lv_absorbs(1, 0)) && !ok(p.m.lv_absorbs(0, 1)) && p.m.lv_join(0, 1) == 1);
    assert!(ok(p.m.sort(pre)).is_pretype() && ok(p.m.sort(into_pre)).is_pretype());
    assert!(ok(p.m.sort(sub)).is_pretype());
    assert!(p.m.face_is_bottom(both_ends));
    assert!(p.m.face_is_bottom(through_an_equation));
    assert!(p.m.face_is_top(same));
    assert!(p.m.unbound(&closed).is_empty());
    assert!(p.statements.iter().all(|s| s.1), "{:?}", p.statements);
    assert!(p.statements.iter().all(|s| s.1), "{:?}", p.statements);
    assert!(parts.asked_of == TypeOrValue::Value && parts.w == n.var && parts.by == BY);
    assert!(parts.copies.entries.len() == 4);
    assert!(past.holds.is_none() && past.names.iter().eq([0, 1]));
    assert!(second.bare().is_none() && second.names.iter().eq([0, 1]));
    assert!(sort == e);
    assert!(st.block(&equation, None) == vec![bf.var, bg.var]);
    assert!(st.block(&equation, None) == vec![bg.var]);
    assert!(st.block(&equation, None).is_empty());
    assert!(st.equation_in_hand().is_none());
    assert!(st.equation_in_hand().is_some_and(|e| e.q.var == q.var));
    assert!(st.gone.entries.len() == 3, "n°, q, and w°'s old binder");
    assert!(st.label.columns.len() == 3 && st.label.in_order() == st.label.columns);
    assert!(st.movable_after(0, &[]) == vec![y.var]);
    assert!(st.position(n.var).is_none() && st.position(w.var).is_none());
    assert!(stays.len() == 1 && stays[0].var == e.var);
    assert!(xi == vec![w.var]);
    assert!(yes.before() == n.var);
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
    assert_eq!(at(&mut p, either), "(i = 1)");
    assert_eq!(at(&mut p, ij), "(i = 0)");
    assert_eq!(at(&mut p, j1), "(0 = 1)");
    assert_eq!(base, Err("refused: NotData".to_owned()));
    assert_eq!(base, Err(refused()));
    assert_eq!(ends, KEPT.to_vec());
    assert_eq!(ends, vec![Err(refused()), Err(refused())]);
    assert_eq!(facts.below, Open::Open);
    assert_eq!(failing, ["wrong"]);
    assert_eq!(index, (Ok(()), KEPT.to_vec()));
    assert_eq!(is_variable(at_sigma, p.nat, &mut p), Some(n.var));
    assert_eq!(is_variable(expanded, fun, &mut p), Some(w.var));
    assert_eq!(is_variable(n.value, p.nat, &mut p), Some(n.var));
    assert_eq!(leaf, (Ok(()), KEPT.to_vec()));
    assert_eq!(members, [0, 1]);
    assert_eq!(p.m.show(at.family), "S¹");
    assert_eq!(p.m.show(at_refl), "refl");
    assert_eq!(p.m.show(at_suc), "⟪(P x) × (ℕ.Below P x)⟫");
    assert_eq!(p.m.show(at_the_end), "base");
    assert_eq!(p.m.show(at_the_end), "zero");
    assert_eq!(p.m.show(closed), "base");
    assert_eq!(p.m.show(fired), "((k refl) refl)");
    assert_eq!(p.m.show(open), "(loop i)");
    assert_eq!(p.m.show(open), "(q @ j)");
    assert_eq!(p.m.show(solved), "refl");
    assert_eq!(p.m.show(st.goal), "((_ : ℕ) → ℕ)");
    assert_eq!(p.m.show(st.goal), "(Vec B (suc x))");
    assert_eq!(p.m.show(stuck), "(ℕ.ap_suc x x x)");
    assert_eq!(p.m.show(taken_out), "(out_s y)");
    assert_eq!(p.m.show(target[0].value), "(suc m)");
    assert_eq!(p.m.show(value), "((F (suc zero)) ⟨((F zero) ⟨⟩) , ⟨⟩⟩)");
    assert_eq!(p.m.show(value), "(l @ j)");
    assert_eq!(p.m.show(value), "m");
    assert_eq!(p.m.show(witnessed.witness()), "(g ⟨⟩)");
    assert_eq!(p.m.show(witnessed.witness()), "(Vec B (g ⟨⟩))");
    assert_eq!(p.m.show(witnessed.witness()), "(λ _. ⟨⟩)");
    assert_eq!(p.m.show_term(&tm), "((λ x. x) m)");
    assert_eq!(p.m.unbound(&ascribed), [x.var]);
    assert_eq!(p.m.unbound(&beside), [x.var]);
    assert_eq!(p.m.unbound(&closed_over_x), [y.var]);
    assert_eq!(p.read(text, &serve, &mut compile), Ok(()));
    assert_eq!(p.statements, [("holds".to_owned(), true)]);
    assert_eq!(p.statements.last(), Some(&("same".to_owned(), true)));
    assert_eq!(parameter, (Ok(()), KEPT.to_vec()));
    assert_eq!(said, [("cl-1", true), ("cl-2", true), ("wrong", false)]);
    assert_eq!(said, Err("refused: FaceNotMet".to_owned()));
    assert_eq!(said, Ok(()));
    assert_eq!(said, Ok(()));
    assert_eq!(said, Ok(()));
    assert_eq!(said, Ok(()));
    assert_eq!(seen, Some((5, vec![Plicity::Explicit; 5], 2, 1)));
    assert_eq!(types[0], "((_ : ℕ) → ((_ : Forest) → ((h__ : ℕ) → ℕ)))");
    assert_eq!(types_of(&p, &st), ["Type0", "ℕ", "(Vec A n)"]);
    assert_eq!(types_of(&p, &st), ["ℕ", "ℕ", "(Vec B (suc x))"]);
    assert_eq!(under_a_cube, (Ok(()), KEPT.to_vec()));
    assert_eq!(with_a_call, (Ok(()), KEPT.to_vec()));
    base: super::ConId,
    base_value: Val,
    Bound::fresh(&mut p.m, ty, Hint::Nothing)
    CaseInHand, Entry, Equation, FieldNow, Label, NodeId, Role, State, TargetPlace, TargetStep,
    Circle {
    Clause {
    else {
    Entry::Variable(Variable {
    equation.place = None;
    fcons : Tree → Forest → Forest
    fnil : Forest
    for (end, same) in [(false, false), (true, true)] {
    for (entry, slot) in st.delta.iter().zip(&st.label.columns) {
    for (text, c) in ["λ n f hf. suc hf", "zero", "λ t ht f hf. ht"]
    for clauses in [vec![clause(0, 2), clause(1, 1)], vec![clause(0, 4)]] {
    for end in ["0", "1"] {
    for end in [zero, one] {
    for ty in [p.nat, universe] {
    for ty in [p.top, into_top, tops] {
    for ty in [u1, p.nat, p.bottom, half] {
    for ty in [vec, vec_at_sigma] {
    for value in [g.value, hn, long] {
    let (_, a) = p.m.outer("a", p.nat);
    let (_, a) = p.m.outer("a", p.nat);
    let (_, a) = p.m.outer("A", p.type0);
    let (_, a) = p.m.outer("A", p.type0);
    let (_, b) = p.m.outer("B", p.type0);
    let (_, b) = p.m.outer("B", p.type0);
    let (_, f) = p.m.outer("f", to_top);
    let (_, f) = p.m.outer("f", to_top);
    let (_, g) = p.m.outer("g", from_top);
    let (_, g) = p.m.outer("g", from_top);
    let (_, h) = p.m.outer("h", to_that);
    let (_, i) = p.m.outer("i", interval);
    let (_, i) = p.m.outer("i", interval);
    let (_, j) = p.m.outer("j", interval);
    let (_, k) = p.m.outer("k", p.type0);
    let (_, motive) = p.m.outer("P", family);
    let (_, n) = p.m.outer("n", p.nat);
    let (_, outer) = p.m.outer("i", interval);
    let (_, plus) = p.m.outer("plus", binary);
    let (_, q) = p.m.outer("q", loops);
    let (_, r) = p.m.outer("R", p.type0);
    let (_, said) = through_the_crate(
    let (_, said) = through_the_crate(
    let (_, step) = p.m.outer("F", p.type0);
    let (_, y) = p.m.outer("y", sub);
    let (a, a_value) = p.m.generic("A", p.type0);
    let (a, a_value) = p.m.outer("A", p.type0);
    let (a, b, at) = parts.differs.into_parts();
    let (a, q) = (p.m.var(n.var), p.m.var(q.var));
    let (answer, waited) = p.m.aside(|m| {
    let (at_0, at_1) = (p.m.face_eq(i_value, zero), p.m.face_eq(i_value, one));
    let (at_0, at_1) = (p.m.face_eq(i_value, zero), p.m.face_eq(i_value, one));
    let (at_tree, at_forest) = (to_nat(&mut p, tree_ty), to_nat(&mut p, forest_ty));
    let (base, ends) = law_2_at_the_ends(
    let (base, ends) = law_2_at_the_ends("@ : (p : ℕ × ℕ) → [ oi = 0 ] → ℕ\n@ (a , b) = a");
    let (base, other, ty) = (
    let (base, scrutinee) = (p.m.var(m.var), p.m.var(k.var));
    let (bf, bg) = (fresh(p.nat, &mut p), fresh(p.nat, &mut p));
    let (dims, at) = ok(judge::opened(&mut p.m, loops, &[Hint::Nothing]));
    let (f, f_value) = p.m.generic("f", p.nat);
    let (f, f_value) = p.m.outer("F", family);
    let (f0, f1) = (p.m.field(p.pair, 0), p.m.field(p.pair, 1));
    let (f0, f1) = (p.m.field(p.pair, 0), p.m.field(p.pair, 1));
    let (g, g_value) = p.m.generic("g", p.nat);
    let (g, g_value) = p.m.outer("g", endo);
    let (gamma, _) = p.m.outer("n", p.nat);
    let (i, _) = p.m.generic("i", p.nat);
    let (i, _) = p.m.generic("i", pair);
    let (i, i_value) = p.m.generic("i", interval);
    let (i, i_value) = p.m.generic("i", interval);
    let (i0, i1, j1, ij) = (
    let (i1, _) = p.m.generic("i", p.nat);
    let (i2, _) = p.m.generic("j", p.nat);
    let (i_var, i) = p.m.outer("i", interval);
    let (index, scrutinee) = (p.m.var(n.var), p.m.var(v.var));
    let (j_var, j) = p.m.outer("j", interval);
    let (j_var, j) = p.m.outer("j", interval);
    let (k, k_value) = p.m.generic("k", interval);
    let (k, m) = (fresh(p.nat, &mut p), fresh(p.nat, &mut p));
    let (l_var, _) = p.m.outer("l", ty);
    let (m, m_value) = p.m.generic("m", p.nat);
    let (m, m_value) = p.m.generic("m", p.nat);
    let (mut p, said) = through_the_crate(&format!("{LINES}{base}"));
    let (mut p, said) = through_the_crate(&text);
    let (n, n_value) = p.m.generic("n", p.nat);
    let (n, n_value) = p.m.generic("n", p.nat);
    let (nat_sort, suc) = (p.nat_sort, p.suc);
    let (p, said) = through_the_crate(
    let (p, said) = through_the_crate(
    let (q, k, e) = (fresh(id, &mut p), fresh(p.nat, &mut p), fresh(id, &mut p));
    let (to_top, from_top) = (p.m.arrow(p.nat, p.top), p.m.arrow(p.top, p.nat));
    let (to_top, from_top) = (p.m.arrow(p.nat, p.top), p.m.arrow(p.top, p.nat));
    let (to_top, from_top) = (p.m.arrow(p.nat, p.top), p.m.arrow(p.top, p.nat));
    let (tree, forest) = (sort_of(&mut p.m, tree_ty), sort_of(&mut p.m, forest_ty));
    let (tree_ty, forest_ty) = (
    let (v, y, x) = (fresh(vec, &mut p), fresh(p.nat, &mut p), fresh(vec, &mut p));
    let (value, two) = (
    let (var, arg) = (p.m.var(x.var), p.m.var(field.var));
    let (vx, vy, vg) = (p.m.var(x.var), p.m.var(y.var), p.m.var(gamma));
    let (why, ..) = failed.into_parts();
    let (x, _) = p.m.generic("_", p.nat);
    let (x, _) = p.m.generic("_", p.nat);
    let (x, _) = p.m.generic("x", c.ty);
    let (x, _) = p.m.generic("x", e_n);
    let (x, _) = p.m.generic("x", p.nat);
    let (x, n, h) = (
    let (x, x_value) = p.m.generic("x", p.nat);
    let (x, x_value) = p.m.generic("x", p.nat);
    let (zero, one) = (p.m.end(false), p.m.end(true));
    let (zero, one) = (p.m.end(false), p.m.end(true));
    let (zero, one) = (p.m.end(false), p.m.end(true));
    let (zero, one) = (p.m.end(false), p.m.end(true));
    let (zero_end, zero) = (p.m.end(false), p.zero_value());
    let again = format!(
    let again = ok(p.m.eval(&plus));
    let again = ok(st.bind_again(&mut p.m, puts, &[n.var, q.var], &xi, BY));
    let alone = ElimHead {
    let ap = derived(&mut p, Derived::Ap(suc));
    let apply = |p: &mut Prelude, mut f: Val, args: &[Val]| {
    let ascribed = p.m.ascribe(family, nat);
    let ask = |f: &dyn Fn(&mut Prelude, Val) -> bool| {
    let asking = Asking::of(Asked::new(Rule::Root, Premise::GoalSort), Vec::new());
    let asking = Asking::of(Asked::new(Rule::Split, Premise::TypeHead), Vec::new());
    let at = p.m.span("S¹");
    let at = |p: &mut Prelude, face| {
    let at_0 = p.m.face_eq(i, zero);
    let at_0 = p.m.face_eq(i, zero_end);
    let at_base = ok(p.m.quote(zero_value));
    let at_j = p.m.con_value(c.lp, vec![j]);
    let at_n = st.position(n.var).unwrap();
    let at_one = apply(&mut p, ap, &[one, one, q.value]);
    let at_outer = p.m.con_value(c.lp, vec![outer]);
    let at_own = p.m.con_value(c.lp, vec![own]);
    let at_refl = apply(&mut p, ap, &[m.value, m.value, refl]);
    let at_sigma = ok(p.m.instance(a_value, &[(a, p.top)]));
    let at_sigma = ok(p.m.instance(gn, &[(g, id)]));
    let at_sigma = ok(p.m.instance(stuck, &[(f, constant)]));
    let at_suc = apply(&mut p, below, &[motive, suc_m]);
    let at_the_end = ok(p.m.ext_apply(q, &[one]));
    let at_the_end = ok(p.m.instance(value, &[(j_var, zero)]));
    let base = format!(
    let base = p.m.declare_con(sort, "base", Vec::new(), Vec::new());
    let base_value = p.m.con_value(base, Vec::new());
    let below = "λ P Q t f. Forest.Below {0} P Q (fcons t f)";
    let below = derived(&mut p, Derived::Below);
    let below = p.term(below, None).unwrap();
    let beside = p.m.app(id, vec![vx.clone()]);
    let binary = {
    let body = ok(p.m.ext_apply(q, &[k_value]));
    let body = p.m.app(vg, vec![vx.clone(), vy.clone(), vy]);
    let both_ends = p.m.face_and(&[i0, i1]);
    let c = &declared.cons[0];
    let c = circle(&mut p);
    let c = circle(&mut p);
    let c = circle(&mut p);
    let c = circle(&mut p);
    let c = circle(&mut p);
    let c = p.m.declare_con(e, "c", vec![(m, false)], vec![suc_m]);
    let c2 = &declared.cons[0];
    let call = &f.clauses[1].calls[0];
    let closed = ok(p.m.instance(open, &[(i_var, one)]));
    let closed = p.m.lam(y.var, closed_over_x);
    let closed_over_x = p.m.lam(x.var, body);
    let cons: Vec<_> = [tree, forest]
    let constant = p.m.lam_value(x, fn_);
    let constant = p.m.lam_value(x, p.nat);
    let d = p.m.declare_data("D", 0, vec![], vec![i1, i2]);
    let decl = "@ : (q : Qn) (b : Bool) → ℕ\n@ q true = q oi\n@ q false = zero";
    let declared = ok(p.m.declared(c.sort, at));
    let declared = ok(p.m.declared(d, Span(0)));
    let declared = ok(p.m.declared(e2, Span(0)));
    let derived = |p: &mut Prelude, which| {
    let e = fresh(pre, &mut p);
    let e = p.m.declare_data("E", 0, vec![], vec![i]);
    let e2 = p.m.declare_data("E2", 0, vec![], vec![i]);
    let e_n = p.m.data_value(e, vec![], vec![n_value]);
    let either = p.m.face_or(&[j1, i1]);
    let endo = p.m.arrow(p.nat, p.nat);
    let ends = p.m.face_or(&[i0, i1]);
    let equation = Equation {
    let Err(no) = no else {
    let Err(no) = ok(judge::lives_before(&mut p.m, t, n.var, BY, &from)) else {
    let Err(no) = ok(judge::lives_before(&mut p.m, t, n.var, BY, &from)) else {
    let Err(stop) = crate::judge::type_head_or_none(&mut p.m, p.nat).map(|h| h.0) else {
    let Err(stop) = p.m.sort(p.nat) else {
    let expanded = p.m.lam_value(x, tuple);
    let expected = {
    let f = &p.functions[0].1;
    let f = fresh(to_top, &mut p);
    let f = Function {
    let f = Function {
    let facts = ok(p.m.declared(forest, Span(0)));
    let failed = finish(&mut p.m, stop, asking, Label::empty(Form::Clauses), Span(0));
    let failed = finish(&mut p.m, stop, asking, Label::empty(Form::Clauses), Span(0));
    let failing: Vec<&str> = p
    let family = p.m.app(vx, vec![nat.clone()]);
    let family = p.m.arrow(p.nat, p.type0);
    let family = p.m.arrow(p.nat, p.type0);
    let field = Bound::fresh(&mut p.m, field_ty, Hint::Field(c, 0));
    let field_ty = ok(p.m.tele_type(&tele.fields, &[]));
    let fired = apply(&mut p, no_confusion, &[r, suc_m, suc_m, refl, k]);
    let first = c2.at_place(&TargetPlace::index(0).then(TargetStep::Field(f0)));
    let fn_ = ok(p.m.apply(f, n));
    let fn_ = ok(p.m.apply(f, n.value));
    let from = AllStay::of_all(n.var, segment(&[n, f, g, q2]));
    let from = AllStay::of_all(n.var, segment(&[n, q2]));
    let from = AllStay::of_all(n.var, segment(&[n]));
    let from = st.segment(&[x.var, y.var]);
    let from_n = p.m.pi_value(n, from_vec);
    let from_vec = p.m.arrow(vec, rest);
    let from_x = p.m.pi_value(x, p.nat);
    let fun = p.m.arrow(p.nat, pair);
    let g = Bound::fresh(&mut p.m, into_unit, Hint::Nothing);
    let g = fresh(from_top, &mut p);
    let gn = ok(p.m.apply(g_value, n.value));
    let gn_again = ok(p.m.apply(g_value, n.value));
    let h = fresh(p.nat, &mut p);
    let half = p.pair_ty(p.top, p.nat);
    let hand = p.value("zip·hand").unwrap();
    let head = ElimHead {
    let head = ElimHead {
    let head = ElimHead {
    let head = ElimHead {
    let hn = ok(p.m.apply(h, n));
    let hole = p.m.meta(MetaId(5));
    let hole = p.m.meta(MetaId(7));
    let id = p.m.id_type(0, p.nat, m.value, m.value);
    let id = p.m.id_type(0, p.nat, n.value, n.value);
    let id = p.m.id_type(0, p.nat, suc_m, n.value);
    let id = p.m.id_type(0, p.nat, t, n.value);
    let id = p.m.id_type(0, p.nat, t, n.value);
    let id = p.m.lam(x.var, vx.clone());
    let id = p.m.lam_value(x, x_value);
    let implicit: Vec<bool> = st
    let indented = |text: &str| text.lines().map(|l| format!("  {l}\n")).collect::<String>();
    let index = g_of_f_of_n(&mut p, f, g, n.value);
    let index = law_2_at_the_ends("@ : (q : Qn) (n : ℕ) (e : EE ℕ n (q oi)) → ℕ\n@ q n rf = zero");
    let interval = p.m.interval();
    let interval = p.m.interval();
    let interval = p.m.interval();
    let interval = p.m.interval();
    let interval = p.m.interval();
    let interval = p.m.interval();
    let interval = p.m.interval();
    let into_pre = p.m.arrow(p.nat, pre);
    let into_top = p.m.arrow(p.nat, p.top);
    let into_unit = p.m.arrow(p.nat, p.top);
    let l = p.m.var(l_var);
    let lam = p.m.lam(x.var, var);
    let leaf = law_2_at_the_ends("@ : (b : Bool) → S¹\n@ true = loop oi\n@ false = base");
    let long = p.m.ext_lam_value(vec![k], body);
    let long = p.m.lam_value(x, unit);
    let loops = p.m.ext_value(
    let lp = &declared.cons[1];
    let lp = p.m.declare_con(sort, "loop", Vec::new(), Vec::new());
    let m = fresh(p.nat, &mut p);
    let m = fresh(p.nat, &mut p);
    let members: Vec<usize> = facts.cons[1]
    let more = ok(judge::elements(&mut p.m, c.ty))
    let motive = ok(p.m.quote(motive_value));
    let motive = p.m.lam(x.var, nat);
    let motive = {
    let motive = {
    let motive_value = p.m.lam_value(x, p.nat);
    let mut compile = |_: &mut super::Model, _: &Function<M>| Err("nothing to compile".to_owned());
    let mut compile = |_: &mut super::Model, _: &Function<M>| Err("nothing to compile".to_owned());
    let mut compile = |_: &mut super::Model, _: &Function<M>| Err("nothing to compile".to_owned());
    let mut compile = |_: &mut super::Model, _: &Function<M>| Err("nothing to compile".to_owned());
    let mut compile = |_: &mut super::Model, _: &Function<M>| Err("nothing to compile".to_owned());
    let mut compile = |_: &mut super::Model, f: &Function<M>| {
    let mut compile = |m: &mut super::Model, f: &Function<M>| {
    let mut ends = Vec::new();
    let mut equation = Equation {
    let mut methods = Vec::new();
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
    let mut p = super::read::Program::new();
    let mut p = super::read::Program::new();
    let mut p = super::read::Program::new();
    let mut p = super::read::Program::new();
    let mut p = super::read::Program::new();
    let mut p = super::read::Program::new();
    let mut p = super::read::Program::new();
    let mut seen = None;
    let mut st = State::empty(Form::Clauses, p.nat);
    let mut st = State::empty(Form::Clauses, p.nat);
    let mut st = State::empty(Form::Clauses, vec_n);
    let n = fresh(p.nat, &mut p);
    let n = fresh(p.nat, &mut p);
    let n = fresh(p.nat, &mut p);
    let n = fresh(p.nat, &mut p);
    let n = fresh(p.nat, &mut p);
    let n = fresh(p.nat, &mut p);
    let n = fresh(p.nat, &mut p);
    let n = fresh(p.nat, &mut p);
    let nat = ok(p.m.quote(p.nat));
    let nat = ok(p.m.quote(p.nat));
    let nat = ok(p.m.quote(p.nat));
    let nat = ok(p.m.quote(p.nat));
    let nat = p.term("ℕ", None).unwrap();
    let no = ok(judge::lives_before(
    let no_confusion = derived(&mut p, Derived::NoConfusion);
    let notes = seen.clone();
    let oi = p.outer("oi").unwrap();
    let Ok(all) = ok(judge::what_stays(&mut p.m, &st, x.var, BY, &from)) else {
    let Ok(st) = State::initial(&mut p.m, Form::Clauses, &f) else {
    let Ok(st) = State::initial(&mut p.m, Form::Clauses, &f) else {
    let Ok(st) = State::initial(&mut p.m, Form::Clauses, f) else {
    let Ok(witnessed) = ok(judge::witness(&mut p.m, yes, Client::Solution)) else {
    let Ok(witnessed) = ok(judge::witness(&mut p.m, yes, Client::Solution)) else {
    let Ok(witnessed) = ok(judge::witness(&mut p.m, yes, Client::Stays)) else {
    let Ok(yes) = ok(judge::lives_before(&mut p.m, t, n.var, BY, &from)) else {
    let Ok(yes) = ok(judge::type_lives_before(&mut p.m, ty, n.var, BY, &from)) else {
    let Ok(yes) = yes else {
    let one = p.suc_value(zero);
    let open = ok(p.m.ext_apply(q, &[j]));
    let open = p.m.con_value(c.lp, vec![i]);
    let other = ok(p.m.eval(&other));
    let other = {
    let own = p.m.fresh_dims(&[Hint::Nothing])[0].1;
    let pair = p.pair_ty(p.nat, p.nat);
    let pair = p.pair_ty(p.nat, p.nat);
    let parameter =
    let parts = no.into_parts();
    let parts = vec![ok(p.m.project(wx, f0)), ok(p.m.project(wx, f1))];
    let past = c.at_place(&TargetPlace::index(1).then(TargetStep::Con(p.suc, 0)));
    let Pat::Con { cons, explicit, .. } = &f.clauses[1].explicit[3] else {
    let plus = p.m.elim(&head, vec![base, step], Vec::new(), scrutinee);
    let pre = p.m.pretype();
    let pre = p.m.pretype();
    let printed = p.m.antt_value(hand);
    let ps = vec![ok(p.m.quote(a))];
    let puts = vec![(n.var, suc_m), (q.var, refl)];
    let q = fresh(id, &mut p);
    let q = fresh(id, &mut p);
    let q = fresh(pair, &mut p);
    let q0 = ok(p.m.project(q.value, f0));
    let q2 = fresh(id, &mut p);
    let q2 = fresh(id, &mut p);
    let rebuilt = ok(p.m.under(at_one, &rho));
    let rec_below = derived(&mut p, Derived::RecBelow);
    let refl = p.m.refl_at(p.nat, m.value);
    let refl = p.m.refl_at(p.nat, n.value);
    let refl = p.m.refl_at(p.nat, suc_m);
    let refl_ty = p.m.id_type(0, p.nat, n.value, n.value);
    let refused = |variant: &str| Err(format!("refused: {variant}"));
    let refused = || "refused: NotDesigned".to_owned();
    let rest = p.m.arrow(p.nat, p.nat);
    let rho = p.m.bind(&[(k.var, two)]);
    let rho = p.m.bind(&[(m.var, zero)]);
    let rho = p.m.bind(&[(q.var, refl)]);
    let said = p.read(text, &serve, &mut compile);
    let said = |text: &str| through_the_crate(text).1;
    let said: Vec<(&str, bool)> = p.statements.iter().map(|(n, b)| (n.as_str(), *b)).collect();
    let same = p.m.face_eq(i, i);
    let scrutinee = ok(p.m.quote(at_j));
    let scrutinee = ok(p.m.quote(whole));
    let second = c.at_place(&TargetPlace::index(1));
    let second = c2.at_place(&TargetPlace::index(0).then(TargetStep::Field(f1)));
    let seen = std::rc::Rc::new(std::cell::RefCell::new(Vec::new()));
    let serve: super::read::Serve = std::rc::Rc::new(crate::rec::serve::<super::Model>);
    let serve: super::read::Serve = std::rc::Rc::new(crate::rec::serve::<super::Model>);
    let shown = p.m.show(below);
    let side = Typed {
    let solved = ok(p.m.under(stuck, &rho));
    let sort = ok(p.m.sort(bound.ty));
    let sort = p.m.declare_data("S¹", 0, Vec::new(), Vec::new());
    let sort_of =
    let src = "
    let stays = st.variables_that_stay_after(0);
    let step = {
    let stuck = apply(&mut p, ap, &[m.value, m.value, q.value]);
    let stuck = ok(p.m.apply(f_value, a));
    let stuck = ok(p.m.eval(&plus));
    let sub = p.m.sub_value(p.nat, vec![(at_0, zero)]);
    let suc = p.suc;
    let suc_h = {
    let suc_m = p.suc_value(m.value);
    let suc_m = p.suc_value(m.value);
    let suc_m = p.suc_value(m_value);
    let suc_n = p.suc_value(n.value);
    let suc_one = p.suc_value(one);
    let sum = {
    let t = g_of_f_of_n(&mut p, f, g, n.value);
    let t = g_of_f_of_n(&mut p, f.value, g.value, n.value);
    let t = Typed {
    let t = Typed {
    let taken_out = ok(p.m.eval(&std::rc::Rc::new(super::Term::OutS(y_term))));
    let target = ok(p.m.con_target(&tele, &[field.value]));
    let target = p.m.tuple_value(vec![zero, m_value]);
    let tele = ok(p.m.con_tele(c, &[], &[]));
    let term = p.m.elim(&head, methods, Vec::new(), scrutinee);
    let text = "
    let text = "
    let text = format!(
    let thread = std::thread::Builder::new().stack_size(256 << 10);
    let through_an_equation = p.m.face_and(&[ij, i0, j1]);
    let tm = Sem::app(&mut p.m, lam, vec![arg]);
    let to_nat = |p: &mut super::read::Program, from| {
    let to_that = p.m.arrow(p.nat, into_unit);
    let tops = p.pair_ty(p.top, p.top);
    let tuple = p.m.tuple_value(parts);
    let two = {
    let ty = a_declared_type(&mut p);
    let ty = a_declared_type(&mut p);
    let ty = ok(p.m.method_type(c.lp, &head, std::slice::from_ref(&at_base)));
    let ty = ok(p.m.method_type(cons[0], &alone, &[]));
    let ty = p.m.id_type(0, p.nat, suc_one, suc_one);
    let ty = p.m.pi_value(n, from_x);
    let ty = p.vec_ty(b, index);
    let TypeHead::Data { sort, indices, .. } =
    let types: Vec<String> = cons
    let u1 = p.m.data_value(u1, vec![], vec![]);
    let u1 = p.m.declare_data("U1", 0, vec![], vec![]);
    let under_a_cube =
    let unit = p.m.tuple_value(Vec::new());
    let universe = p.m.universe_value(0);
    let value = apply(&mut p, rec_below, &[motive, step, one]);
    let value = ok(p.m.eval(&tm));
    let value = ok(p.m.eval(&whole));
    let value = ok(p.m.under(stuck, &rho));
    let vec = p.vec_ty(a, n.value);
    let vec = p.vec_ty(a_value, n_value);
    let vec = p.vec_ty(stuck, a);
    let vec_at_sigma = ok(p.m.instance(vec, &[(f, constant)]));
    let vec_n = p.vec_ty(b, n.value);
    let w = fresh(fun, &mut p);
    let w = fresh(vec_n, &mut p);
    let whole = p
    let whole = p.m.elim(&head, vec![at_base, l], Vec::new(), scrutinee);
    let with_a_call =
    let wx = ok(p.m.apply(w.value, x_value));
    let x = Bound::fresh(&mut p.m, p.nat, Hint::Nothing);
    let x = fresh(p.nat, &mut p);
    let x = st.delta[1].as_variable().unwrap().bound;
    let xi = st.movable_after(at_n, &[h.var, q.var]);
    let y = Bound::fresh(&mut p.m, p.nat, Hint::Nothing);
    let y = fresh(p.nat, &mut p);
    let y_term = ok(p.m.quote(y));
    let yes = ok(judge::lives_before(
    let zero = p.m.end(false);
    let zero = p.zero_value();
    let zero = p.zero_value();
    let zero_value = p.zero_value();
    lp: super::ConId,
    match judge::elements(&mut p.m, ty)? {
    match ok(head(value, ty, p)) {
    node : ℕ → Forest → Tree
    ok(p.m.apply(g, fn_))
    on_a_small_stack(|| {
    on_a_small_stack(|| {
    on_a_small_stack(|| {
    on_a_small_stack(|| {
    on_a_small_stack(|| {
    p.compile_block = Some(std::rc::Rc::new(move |m, block| {
    p.m.declare_con(d, "c", vec![(f, false), (g, false)], vec![f_value, sum]);
    p.m.declare_con(e2, "c2", vec![(m, false)], vec![target]);
    p.m.declare_con(u1, "u1", vec![], vec![]);
    p.m.declare_faces(lp, vec![i], vec![(at_0, base_value), (at_1, base_value)]);
    p.m.elim(&head, Vec::new(), vec![index], scrutinee);
    p.m.fuel = 0;
    p.m.fuel = 0; // a limit would be met now, but the match has stopped already
    p.m.id_type(0, p.type0, p.nat, p.nat);
    p.m.j(
    p.m.pi_value(a, from_n)
    p.m.scope(|m| {
    p.m.scope(|m| {
    p.m.second_run = true;
    p.read(&again, &no_serve(), &mut compile).unwrap();
    p.read(CIRCLE, &serve, &mut compile).unwrap();
    p.read(text, &no_serve(), &mut compile).unwrap();
    p.read(TREES, &no_serve(), &mut compile).unwrap();
    p.read(ZIP_HAND, &no_serve(), &mut compile).unwrap();
    p.read(ZIP_HAND, &no_serve(), &mut compile).unwrap();
    p.read(ZIP_PRELUDE, &no_serve(), &mut compile).unwrap();
    p.read(ZIP_PRELUDE, &no_serve(), &mut compile).unwrap();
    p.read(ZIP_PRELUDE, &no_serve(), &mut compile).unwrap();
    premise: Premise::OtherSide,
    rule: Rule::Binder,
    Segment {
    Segment, Sem, SortOf, TypeHead, Typed, ValueHead,
    sort: super::SortId,
    st.case = Some(CaseInHand {
    st.delta
    st.delta
    st.delta = vec![
    st.delta = vec![
    st.delta = vec![
    st.take_out(bf.var);
    std::rc::Rc::new(|_, _, _, _, _| panic!("no call is served in this test"))
    thread
    ty: Val,
    use crate::sem::Derived;
    use crate::sem::ElimHead;
    use crate::sem::ElimHead;
    use crate::sem::{ElimHead, Open};
    use crate::sem::{FieldSet, Place};
    use crate::state::FieldNow;
    use crate::state::{TargetPlace, TargetStep};
    use crate::text::CallArg;
    use crate::text::FunctionId;
    use crate::text::Named;
    use super::ConId;
    use super::{ConId, FieldId, NO_DECLARATION};
    use super::{FieldId, NO_DECLARATION, VarId};
    Variable,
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
    })
    }));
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
    };
    };
    };
    };
  [ nil ↦ λ n° q w°. J ℕ zero (λ n₁ _. (w₁ : Vec B n₁) → Vec (Pr A B) n₁)
  base : S¹
  cons : (n : ℕ) → A → Vec A n → Vec A (suc n)
  cons : (n : ℕ) → A → Vec A n → Vec A (suc n)
  d0 d1 : D2 s
  data Forest : Type 0 where
  data Tree : Type 0 where
  even (suc n) = odd n
  even : ℕ → Bool
  even zero = true
  inside : ℕ
  inside = suc a
  loop : (i : 𝕀) → S¹ [ i = 0 ↦ base | i = 1 ↦ base ]
  nil  : Vec A zero
  nil  : Vec A zero
  odd (suc n) = even n
  odd : ℕ → Bool
  odd zero = false
  pr : A → B → Pr A B
  rf : EE A a a
  suc : ℕ → ℕ
  suc : ℕ → ℕ
  suc : ℕ → ℕ
  suc : ℕ → ℕ
  suc : ℕ → ℕ
  true false : Bool
  true false : Bool
  zero : ℕ
  zero : ℕ
  zero : ℕ
  zero : ℕ
  zero : ℕ
  | cons m a (t → h) ↦ λ n° q w°. J ℕ (suc m) (λ n₁ _. (w₁ : Vec B n₁) → Vec (Pr A B) n₁)
",
",
",
",
";
";
";
";
";
";
";
";
#[should_panic(expected = "the level of an eliminator's motive")]
#[should_panic(expected = "the level of J's motive")]
#[should_panic(expected = "the level of J's type")]
#[should_panic(expected = "the level of the type of an Id")]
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
-- the clauses, stated of the hand-written term
// ---- 19.7: stops are sticky
// ---- 2.9: which answers are kept
// ---- 3.6, 3.7: target places and the block
// ---- 3.8: the initial state
// ---- a `mutual` signature (11.9)
// ---- cubical subtypes
// ---- cubical text, through the reader and the whole crate
// ---- dimensions, faces, extension types, path constructors ([`super::cube`])
// ---- Law 2 at dimensions, on the model: the shapes of the laws' set 'dim'
// ---- levels (9.5): the model holds each level that a builder is handed to its type
// ---- section 3: the state's operations
// ---- section 6: the worked example
// ---- the model's derived definitions (9.6), and its third answer
// ---- the model's eliminator
// ---- the reader
// ---- what nests deep (text::Kids)
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! both orders; stops; the state's operations; target places and the block; the initial state.
//! That a token cannot be forged is held by the doc tests of the crate's first page.
//! The interface's tests, on the model: 2.9's table on small values; section 6's worked example, in
/// **Law 2 at a dimension of Γ.** `decl` is a signature with its clauses, `@` for the function's name, over `oi : 𝕀` of
/// 14.2: the type of a path constructor's method has its boundary from the methods already given; and the
/// 14.5: the body of a path constructor's clause meets the end points' clauses on each face.
/// 2.2: `TB (p oi)`, p a path of Δ, has no head form, and at an end it is `Bool`: so the base is refused, and no law
/// 2.3's last line, held by the interface: at a type with one element the value's head form is not asked,
/// 2.3: `pathcon` is answered only at dimensions of Δ, and to 11.8 alone.
/// 3.8: a hypothesis `[φ]` that the match would bring in is refused whether or not its face can
/// `(A : Type 0) {n : ℕ} → Vec A n → ℕ → ℕ`
/// `data S¹ = base | loop (i : 𝕀) [ i = 0 ↦ base | i = 1 ↦ base ]`.
/// `f : ℕ → ⊤`, `g : ⊤ → ℕ`, made by `bind` in Γ or in Δ; then `g (f n)`.
/// `no_confusion` at an extension type, applied; on a face it must be the boundary's value, so the model has to know
/// A split at an indexed family INSIDE a cube (harness/terms/fx/walk4.U4-term): the term of the case is a stuck
/// base's type and term AT THAT σ convert with the instance's.
/// eliminator computes at the constructor by the method at the dimension, so that it meets that boundary.
/// harness/terms/fx/B.Zl's hand.antt: zip, written by hand by the rules, and its two clauses.
/// hold: here at an opening, with no split.
/// is owed. (Four rules once passed on there, and a flip was drawn through each.)
/// Reads `text` after [`CIRCLE`], every function compiled by the crate; what the reader or the crate says of it.
/// Runs `f` on a thread with 256 KiB of stack: the copy and the drop that the compiler writes for a tree
/// Section 15 from text: an entry at a pretype stays (15.2, 15.3), a goal at one is no motive's (15.4), and no pattern
/// stands at one (15.5): the harness's R.18.3 fixtures of those names.
/// take a frame or more for each level, and would overflow it long before `DEEP`.
/// that neutral's type.
/// That the comparison above is no empty one: the base at `oi := 0` does NOT convert with the instance at 1.
/// The head form of a value at its type; none at a type with one element, where it cannot be asked.
/// was said of the base; and for each end what was said of the instance, with, where both are admitted, whether the
/// whichever of the type's spellings is in hand: a live variable of Δ, a variable of Γ applied, the η-long form.
/// Γ. It is compiled at open `oi`, and at each end with the end written for `oi` in the text. What comes back: what
abbrev cl-1 : (A B : Type 0) → Id (Vec (Pr A B) zero) (zip·hand A B zero nil nil) nil
abbrev cl-2 : (A B : Type 0) (m : ℕ) (a : A) (t : Vec A m) (b : B) (u : Vec B m) → Id (Vec (Pr A B) (suc m)) (zip·hand A B (suc m) (cons m a t) (cons m b u)) (cons m (pr a b) (zip·hand A B m t u))
abbrev pub zip : (A B : Type 0) (n : ℕ) → Vec A n → Vec B n → Vec (Pr A B) n
abbrev pub zip·hand : (A B : Type 0) (n : ℕ) → Vec A n → Vec B n → Vec (Pr A B) n
at-base : Id ℕ (f base) zero
at-base = refl
at-loop : (j : 𝕀) → Id S¹ (id (loop j)) (loop j)
at-loop : (j : 𝕀) → Id ℕ (f (loop j)) zero
at-loop j = refl
at-loop j = refl
cl : (n : ℕ) → Id Bool (even (suc n)) (odd n)
cl n = refl
cl-1 A B = refl
cl-2 A B m a t b u = refl
const BY: Asked = Asked {
const CIRCLE: &str = "
const DEEP: usize = 200_000;
const KEPT: [Result<bool, String>; 2] = [Ok(true), Ok(true)];
const LINES: &str = "
const TREES: &str = "
const ZIP_HAND: &str = "
const ZIP_PRELUDE: &str = "
data Bool : Type 0 where
data Bool : Type 0 where
data D2 (s : S¹) : Type 0 where
data EE (A : Type 0) (a : A) : A → Type 0 where
data S¹ : Type 0 where
data Vec (A : Type 0) : ℕ → Type 0 where
data ℕ : Type 0 where
data ℕ : Type 0 where
data ℕ : Type 0 where
data ℕ : Type 0 where
e0 : Id Bool (even zero) true
e0 = refl
e3 : Id Bool (even (suc (suc (suc zero)))) false
e3 = refl
f (loop i) = suc zero
f (loop i) = zero
f : S¹ → ℕ
f : S¹ → ℕ
f base = zero
f base = zero
fn a_calls_text_that_nests_deep_is_copied_and_freed_on_a_small_stack() {
fn a_crossing_in_the_other_order() {
fn a_cubical_subtype_is_a_pretype_with_its_boundary() {
fn a_declared_target_that_nests_deep_is_read_copied_and_freed_on_a_small_stack() {
fn a_declared_type(p: &mut Prelude) -> Val {
fn a_definition_at_the_margin_ends_the_module() {
fn a_face_that_is_not_met_is_refused() {
fn a_field_that_is_opened_deep_is_read_changed_copied_and_freed_on_a_small_stack() {
fn a_function_on_the_circle_is_compiled() {
fn a_j(ty_level: u8, motive_level: u8) {
fn a_limit_is_a_stop() {
fn a_mutual_block_of_functions_is_read_compiled_and_computes() {
fn a_mutual_signature_is_declared_and_its_eliminator_computes() {
fn a_path_constructor_as_a_head() {
fn a_path_constructor_computes_where_a_face_holds() {
fn a_pattern_that_nests_deep_is_copied_and_freed_on_a_small_stack() {
fn a_records_value_in_a_declared_target_is_a_record_of_places() {
fn a_solution_takes_w_and_q_out_and_puts_what_it_bound_again_last() {
fn a_stuck_no_confusion_at_an_extension_type_meets_the_boundary() {
fn a_target_place_with_a_long_path_is_read_copied_and_freed_on_a_small_stack() {
fn a_term_that_names_a_binder_of_the_crates_that_nothing_above_binds_is_told() {
fn a_term_written_by_hand_is_read_and_its_clauses_hold_by_refl() {
fn a_types_head_form_is_kept_and_none_blocked_on_gamma_is_not() {
fn a_value_is_a_variable_up_to_eta_and_a_variable_of_gamma_is_other() {
fn a_wait_aside_is_forgotten_and_told() {
fn a_wrong_level_of_an_eliminators_motive_is_seen() {
fn a_wrong_level_of_an_id_is_seen() {
fn a_wrong_level_of_js_motive_is_seen() {
fn a_wrong_level_of_js_type_is_seen() {
fn after_the_first_stop_every_question_stops_and_finish_tells_the_first() {
fn an_emitted_eliminator_computes_and_a_stuck_one_converts_with_itself() {
fn an_extension_type_has_its_boundary_and_eta() {
fn at_a_type_with_one_element_no_head_form_is_asked() {
fn circle(p: &mut Prelude) -> Circle {
fn clause(id: u32, explicit: usize) -> Clause<M> {
fn clauses_are_read_to_the_crates_own_text() {
fn clauses_of_two_lengths_or_too_long_are_refused() {
fn faces_are_simplified() {
fn fresh(ty: Val, p: &mut Prelude) -> Bound<M> {
fn g_of_f_of_n(p: &mut Prelude, f: Val, g: Val, n: Val) -> Val {
fn head(value: Val, ty: Val, p: &mut Prelude) -> Ask<Option<Head<M>>> {
fn is_variable(value: Val, ty: Val, p: &mut Prelude) -> Option<VarId> {
fn law_2_a_body_that_names_a_dimension_of_gamma() {
fn law_2_a_hypothesis_among_the_binders_is_refused_at_the_base_and_at_both_ends() {
fn law_2_a_parameter_and_an_index_that_compute_on_a_dimension_of_gamma() {
fn law_2_a_type_that_computes_on_a_dimension_of_gamma_is_refused_at_the_base() {
fn law_2_at_the_ends(decl: &str) -> (Result<(), String>, Vec<Result<bool, String>>) {
fn law_2s_comparison_can_say_no() {
fn lives_before_though_the_read_back_names_n() {
fn no_serve() -> super::read::Serve {
fn ok<R>(answer: Result<R, crate::stop::Stop>) -> R {
fn on_a_small_stack(f: impl FnOnce() + Send + 'static) {
fn one_element() {
fn other_and_a_failed_conversion_are_turned_by_an_instance() {
fn places_and_the_block() {
fn section_15_from_text() {
fn segment(bounds: &[Bound<M>]) -> Segment<M> {
fn sorts_and_levels() {
fn the_derived_definitions_compute() {
fn the_eliminator_at_a_path_constructor() {
fn the_identity_on_the_circle() {
fn the_initial_state_has_the_binders_that_the_clauses_fill() {
fn the_pages_example() {
fn the_right_levels_pass() {
fn the_witness_of_a_type_and_of_a_value_at_a_type_with_one_element() {
fn through_the_crate(text: &str) -> (super::read::Program, Result<(), String>) {
fn types_of(p: &Prelude, st: &State<M>) -> Vec<String> {
fn types_of_model(m: &super::Model, st: &State<M>) -> Vec<String> {
fn variable(p: &mut Prelude, bound: Bound<M>, role: Role<M>) -> Entry<M> {
fn what_is_at_a_pretype_stays() {
fn what_is_declared_of_a_path_constructor() {
fn what_is_printed_reads_back_to_what_converts() {
fn what_is_stuck_on_a_metavariable_waits() {
holds : Id ℕ outside (suc zero)
holds = refl
id (loop i) = loop i
id : S¹ → S¹
id base = base
Lp : Type 0
Lp = (i : 𝕀) → S¹ [ i = 0 ↦ base | i = 1 ↦ base ]
mod _ (a : ℕ) where
mutual
mutual
o3 : Id Bool (odd (suc (suc (suc zero)))) true
o3 = refl
outside : ℕ
outside = inside zero
pub data Pr (A B : Type 0) : Type 0 where
pub data Vec (A : Type 0) : ℕ → Type 0 where
pub data ℕ : Type 0 where
Qn : Type 0
Qn = (i : 𝕀) → ℕ [ ]
struct Circle {
sv2 : (n : ℕ) (v : Vec ℕ (suc n)) (s : S¹) → ℕ
sv2 n (cons m a t) (loop i) = n
sv2 n v base = n
TB (loop i) = Bool
TB : S¹ → Type 0
TB base = Bool
use crate::judge::{self, AllStay, Elements, Head, TypeOrValue};
use crate::sem::{
use crate::state::{
use crate::stop::{Asking, finish};
use crate::text::{Body, Clause, ClauseId, Form, Function, FunctionId, Pat, PatVar, Plicity};
use crate::why::{Ended, Why};
use super::prelude::Prelude;
use super::{M, MetaId, Span, Val, VarId};
wrong : (A B : Type 0) (m : ℕ) (a : A) (t : Vec A m) (b : B) (u : Vec B m) → Id (Vec (Pr A B) (suc m)) (zip·hand A B (suc m) (cons m a t) (cons m b u)) (cons m (pr a b) (zip·hand A B m t t))
wrong : Id Bool (odd zero) true
wrong = refl
wrong A B m a t b u = refl
zip A B _ (cons m a t) (cons _ b u) = cons m (pr a b) (zip A B m t u)
zip A B _ nil nil = nil
zip·hand A B n v w = (elim v as (λ y x'. (n° : ℕ) (q : Id ℕ y n°) (w° : Vec B n°) → Vec (Pr A B) n°)
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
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
};
