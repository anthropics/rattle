










































                        ty: nat,
                        value: name(leaf, 0),
                    .push((ClauseId(id), Rc::new(move |m, _| m.quote(a))));
                    case(0, c(p.zero, vec![]), vec![]),
                    case(0, c(p.zero, vec![]), vec![]),
                    case(1, c(p.suc, vec![c(p.zero, vec![])]), vec![]),
                    case(1, c(p.suc, vec![v(0)]), vec![]),
                    case(2, c(p.suc, vec![c(p.suc, vec![v(0)])]), vec![]),
                    cod,
                    dom: Dom::Term(dom),
                    Err(_) => panic!("12.3 admits the inner form"),
                    expected: Some(nat),
                    let (_, x) = m.outer("x", dom);
                    let (a, b, at) = (ps[1].value, indices[0].value, ps[0].value);
                    m.quote(name(leaf, 0))?,
                    m.quote(name(leaf, 1))?,
                    m.quote(step)?,
                    Ok(term) => Ok(term),
                    return ok(judge::converts(m, a, b, at)).is_ok();
                    scrutinee: Typed {
                    ty = ok(m.inst(cod, x));
                    },
                (_, true) => (0, 5),
                (true, _) => (5, 0),
                );
                .push((ClauseId(id), Rc::new(move |m, _| m.quote(a))));
                .push((ClauseId(id), Rc::new(move |m, _| m.quote(a))));
                // Λ = x₀ h₀ h₁ ; and x₀ h₀ k h₁: the later column gets its copy.
                ],
                ],
                _ => (0, 0),
                _ => panic!("a question is a Π of an Id"),
                assert!(holds(&mut p.m, stated), "case {}", clause.0);
                at: Span(0),
                binders: vec![Plicity::Explicit],
                case(0, c(p.zero, vec![]), vec![]),
                case(0, c(p.zero, vec![]), vec![]),
                case(1, c(p.suc, vec![with(at_zero, 0)]), vec![]),
                case(1, c(p.suc, vec![with_a_name]), vec![the_name]),
                case(2, c(p.suc, vec![with(at_suc, 1)]), vec![]),
                clauses,
                Ended::Refused(failed) => failed.into_parts().0.name().to_owned(),
                Ended::Stopped(_) => "stopped".to_owned(),
                explicit: 1,
                false => assert!(stated.is_empty()),
                false => vec![
                id: FunctionId(0),
                let (f, x, h) = (
                let form = LocalForm::NoMotive {
                let stated = ok(p.m.eval(&stated));
                match local(m, form, &inner) {
                motive,
                Ok(Sem::app(m, f, vec![x, h]))
                others: Vec::new(),
                p.m.bodies
                scrutinee: Typed { value: e, ty: nat },
                std::cmp::Ordering::Equal => "zero".to_owned(),
                std::cmp::Ordering::Greater => format!("(suc {})", names[i]),
                std::cmp::Ordering::Less => names[i].clone(),
                true => assert_eq!(stated, [(1, 3), (2, 4)]),
                true => vec![
                ty: nat,
                ty: p.m.arrow(nat, p.type0),
                TypeHead::Data { ps, indices, .. } => {
                TypeHead::Pi {
                value: p.m.lam_value(x, nat),
                }
                }
                }
                } => {
                };
            "(b : ℕ) (n : ℕ) → E n (kk b n) → ℕ",
            "(b : ℕ) (n : ℕ) → E n b → ℕ",
            "(n : ℕ) → E n (cz n) → ℕ",
            "(n : ℕ) → E n zero → ℕ",
            "(u : Unit) (f : ℕ → Unit) (g : Unit → ℕ) (n : ℕ) → E (g (f n)) n → ℕ",
            "(u : Unit) (f : ℕ → Unit) (g : Unit → ℕ) (n : ℕ) → E (g u) n → ℕ",
            "(u : Unit) (f : ℕ → Unit) (g : Unit → ℕ) (n : ℕ) → E n (g (f n)) → ℕ",
            "(u : Unit) (f : ℕ → Unit) (g : Unit → ℕ) (n : ℕ) → E n (g u) → ℕ",
            "(u : Unit) (f : ℕ → Unit) (g : Unit → ℕ) (n k : ℕ) → E3 n k (g (f k)) → ℕ",
            "(u : Unit) (f : ℕ → Unit) (g : Unit → ℕ) (n k : ℕ) → E3 n k (g u) → ℕ",
            "h : (n : ℕ) → Vec ℕ (suc n) → ℕ\nh n (cons m a v) = a\n",
            "mod _ (A : Type 0) where\n  h : (n : ℕ) → Vec A (suc n) → A\n  h n (cons m a v) = a\n",
            "mod _ (f : ℕ → Unit) (g : Unit → ℕ) where\n  t : (n : ℕ) → E n (g (f n)) → ℕ\n  t n (c m) = m\n",
            "mod _ (g : ℕ → ℕ) where\n  t : (n : ℕ) → E (g zero) n → ℕ\n  t n (c m) = m\n",
            "mod _ (u : Unit) where\n  t : (n : ℕ) → E n (cz (kk zero n)) → ℕ\n  t n (c m) = m\n",
            "t : (n : ℕ) → E (suc zero) n → ℕ\nt n (c m) = m\n",
            "t1 b n (c m) = m",
            "t1 n (c m) = m",
            "t1 u f g n (c m) = m",
            "t1 u f g n (c m) = m",
            "t1 u f g n k (c3 m) = m",
            (p.confirmed.len(), p.leaves.len()),
            (p.m.bodies).push((ClauseId(2), Rc::new(|m, leaf| m.quote(name(leaf, 0)))));
            (p.m.states, p.m.tests_leaves) = (true, false);
            .collect();
            .map(|i| match i.cmp(&zero_at) {
            .push((ClauseId(0), Rc::new(move |m, _| m.quote(a))));
            .push((ClauseId(0), Rc::new(move |m, _| m.quote(a))));
            // With N opaque the second case's two sides are `N (suc m)` and `s m (N m)`: they do not convert.
            ],
            ],
            args: vec![CallArg::Variable(PatVar(0), 0)],
            assert!(!holds(&mut p.m, stated));
            assert!(holds(&mut p.m, stated), "case {}", clause.0);
            assert!(holds(&mut p.m, stated), "case {}", clause.0);
            assert!(holds(&mut p.m, stated), "case {}", clause.0);
            assert!(local(&mut p.m, form, &cases).is_ok(), "nested: {nested}");
            at: Span(0),
            at: Span(0),
            at: Span(0),
            at: Span(0),
            at: Span(0),
            at: Span(50),
            at: Span(50),
            at: Span(50),
            at: Span(n),
            binders: vec![Plicity::Explicit],
            binders: vec![Plicity::Explicit],
            binders: vec![Plicity::Explicit],
            body: Body::Term,
            calls,
            case(0, c(p.zero, vec![]), vec![]),
            case(0, c(p.zero, vec![]), vec![]),
            case(1, c(p.suc, vec![c(p.zero, vec![])]), vec![]),
            case(1, c(p.suc, vec![v(0)]), vec![]),
            case(10, c(p.zero, vec![]), vec![]),
            case(11, c(p.suc, vec![v(1)]), vec![]),
            case(2, c(p.suc, vec![c(p.suc, vec![v(0)])]), vec![]),
            ClauseId(1),
            ClauseId(1),
            clauses,
            clauses: vec![
            clauses: vec![
            compiled = 100_000_000 - m.fuel;
            cons: vec![con],
            Ended::Refused(failed) => failed.into_parts().0.name().to_owned(),
            Ended::Stopped(_) => "stopped".to_owned(),
            expected: Some(nat),
            expected: Some(to_nat),
            expected: Some(to_nat),
            explicit: 1,
            explicit: 1,
            explicit: 1,
            explicit: explicit.into(),
            explicit: vec![pattern],
            field: Rc::new(field),
            field: Rc::new(v(0)),
            for (clause, stated, ..) in questions {
            for id in [0, 1] {
            hypothesis: Some(PatVar(1)),
            hypothesis: Some(PatVar(h)),
            id: CallId(0),
            id: ClauseId(id),
            id: FunctionId(0),
            id: FunctionId(0),
            id: FunctionId(0),
            let (_, a) = p.m.outer("a", nat);
            let (_, e) = p.m.outer("e", nat);
            let (x, _) = p.m.generic("_", nat);
            let cases = Function {
            let clauses = match nested {
            let form = LocalForm::Motive {
            let motive = Typed {
            let mut p = Prelude::new();
            let nat = p.nat;
            let questions = std::mem::take(&mut p.m.questions);
            let stated = ok(p.m.eval(&stated));
            let stated = ok(p.m.eval(&stated));
            let stated = ok(p.m.eval(&stated));
            let stated = ok(p.m.instance(stated, &[(opaque.0, compiled)]));
            let stated = ok(p.m.instance(stated, &[(opaque.0, compiled)]));
            let stated: Vec<(u32, usize)> = questions.iter().map(|q| (q.0.0, q.2)).collect();
            let term = compile(m, f).map_err(|ended| match ended {
            match (states, leaves) {
            match nested {
            match ok(judge::type_head_or_none(m, ty)).0 {
            motive,
            motive,
            name: PatVar(n),
            named: Vec::new(),
            named: Vec::new().into(),
            of: FunctionId(0),
            others: Vec::new(),
            others: Vec::new(),
            p.m.bodies
            p.m.bodies
            panic!("12.2 admits the form")
            panic!("12.2 admits the nested patterns")
            Rc::new(move |m: &mut Model, leaf: &Leaf<M>| {
            Rc::new(move |m: &mut Model, leaf: &Leaf<M>| {
            scrutinee: Typed { value: e, ty: nat },
            scrutinee: Typed { value: e, ty: nat },
            scrutinee: Typed { value: e, ty: nat },
            term
            ty: nat,
            ty: nat,
            ty: nat,
            ty: p.m.arrow(nat, p.type0),
            ty: p.m.arrow(nat, p.type0),
            value: p.m.lam_value(x, nat),
            value: p.m.lam_value(x, nat),
            }
            }
            }
            }
            }
            })
            }),
            }),
            });
            };
            };
            };
            };
        !said.is_empty() && said.iter().all(|s| s.1 == "TooLong"),
        "{alone} {with_the_test}"
        "{said:?}"
        (
        (
        (
        (
        (
        (
        (
        (
        (Err(_), _, Some(call)) => Err(format!("a call: {}", call.into_parts().0.name())),
        (Err(_), Some(said), None) => Err(format!("a body: {said}")),
        (p.m.bodies).push((ClauseId(1), Rc::new(|m, leaf| m.quote(name(leaf, 0)))));
        (p.m.bodies).push((ClauseId(11), Rc::new(|m, leaf| m.quote(name(leaf, 1)))));
        (p.m.bodies).push((ClauseId(2), Rc::new(|m, leaf| m.quote(name(leaf, 0)))));
        (p.m.bodies).push((ClauseId(2), Rc::new(|m, leaf| m.quote(name(leaf, 1)))));
        (p.m.states, p.m.tests_leaves) = (states, leaves);
        (p.m.states, p.m.tests_leaves) = (true, false);
        (p.m.states, p.m.tests_leaves) = (true, false);
        (p.m.states, p.m.tests_leaves) = (true, false);
        (p.m.states, p.m.tests_leaves) = (true, false);
        (read, _, _) => read,
        ));
        ));
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        );
        // "leave the motive out": `elim e [ zero ↦ a | suc zero ↦ a | suc (suc k) ↦ k ] ⇐ ℕ` (12.3): three questions of N.
        // "match on the field inside the case's body": `elim e as (λ _. ℕ) [ zero ↦ a | suc m ↦ elim m [ zero ↦ a | suc k ↦ k ] ]`:
        // (the questions are of `λ x. N[x]`, so the λ form is what is asked for here: 12.3 is that form at e)
        // a parameter of Γ's
        // a solution that spells its variable, through functions of Γ's
        // an index over Γ: Binder solves n by a neutral, and by a constructor form
        // One path, and so one shape of Λ (13, "Stability").
        // the outer cases are flat and state nothing; the inner form's two are stated.
        [(0, 4)]
        [(0, 9)]
        ]);
        ]);
        ]);
        answer.unwrap_or_else(|_| panic!("a judgment stopped"))
        assert!(local(&mut p.m, form, &cases).is_ok());
        assert!(local(&mut p.m, form, &cases).is_ok());
        assert!(local(&mut p.m, form, &outer).is_ok());
        assert!(p.m.silent.is_empty());
        assert_eq!(
        assert_eq!(held(base), held(instance), "{base}");
        assert_eq!(p.read(text, &serve, &mut compile), Ok(()));
        assert_eq!(questions.len(), 2);
        assert_eq!(questions.len(), 2);
        assert_eq!(questions.len(), 3);
        assert_eq!(spelled, plain, "{clause}");
        assert_eq!(stated, [10, 11]);
        Body, Call, CallArg, CallId, Clause, ClauseId, Function, FunctionId, Pat, PatVar, Plicity,
        Clause {
        compile(m, f).map_err(|ended| match ended {
        for (clause, stated, ..) in questions {
        for (clause, stated, ..) in questions {
        for (clause, stated, ..) in questions {
        for id in [0, 10] {
        for id in [0, 1] {
        for nested in [false, true] {
        held("r1 : (p : ℕ × ℕ) → E2 p → ℕ\nr1 p (c2 m) = m\n"),
        held("r2 : (p : ℕ × ℕ) → D (p.0) → ℕ\nr2 p (d k) = k\n"),
        let (_, a) = p.m.outer("a", nat);
        let (_, a) = p.m.outer("a", nat);
        let (_, a) = p.m.outer("a", nat);
        let (_, a) = p.m.outer("a", nat);
        let (_, e) = p.m.outer("e", nat);
        let (_, e) = p.m.outer("e", nat);
        let (_, e) = p.m.outer("e", nat);
        let (_, step) = p.m.outer("s", binary);
        let (at_zero, at_suc) = (c(p.zero, vec![]), c(p.suc, vec![v(0)]));
        let (x, _) = p.m.generic("_", nat);
        let (x, _) = p.m.generic("_", nat);
        let binary = p.m.arrow(nat, to_nat);
        let cases = Function {
        let cases = Function {
        let cases = function(vec![
        let compiled = ok(p.m.eval(&term));
        let compiled = ok(p.m.eval(&term));
        let form = LocalForm::Lambda {
        let form = LocalForm::Lambda {
        let form = LocalForm::Motive {
        let form = LocalForm::Motive {
        let form = LocalForm::NoMotive {
        let function = |clauses| Function {
        let inner = function(vec![
        let motive = Typed {
        let motive = Typed {
        let mut compile = |m: &mut Model, f: &Function<M>| {
        let mut compiled = 0;
        let mut p = Prelude::new();
        let mut p = Prelude::new();
        let mut p = Prelude::new();
        let mut p = Prelude::new();
        let mut p = Program::new();
        let nat = p.nat;
        let nat = p.nat;
        let nat = p.nat;
        let nat = p.nat;
        let Ok(term) = local(&mut p.m, form, &cases) else {
        let Ok(term) = local(&mut p.m, form, &cases) else {
        let opaque = p.m.outer("N", to_nat);
        let opaque = p.m.outer("N", to_nat);
        let outer = function(vec![
        let plain = held(&format!("t1 : {plain}\n{clause}\n"));
        let questions = std::mem::take(&mut p.m.questions);
        let questions = std::mem::take(&mut p.m.questions);
        let questions = std::mem::take(&mut p.m.questions);
        let row = leaf.names.iter().find(|row| row.name == PatVar(n));
        let row: Vec<String> = (0..k)
        let serve: Serve = Rc::new(rec::serve::<Model>);
        let spelled = held(&format!("t1 : {spelled}\n{clause}\n"));
        let stated: Vec<u32> = p.m.questions.iter().map(|q| q.0.0).collect();
        let the_name = Call {
        let to_nat = p.m.arrow(nat, nat);
        let to_nat = p.m.arrow(nat, nat);
        let to_nat = p.m.arrow(nat, nat);
        let with = |field: Pat<M>, h: u32| Pat::WithHypothesis {
        let with_a_name = Pat::WithHypothesis {
        loop {
        p.m.bodies
        p.m.bodies
        p.m.bodies.push((
        p.m.bodies.push((
        p.m.fuel = 100_000_000;
        p.m.opaque = vec![opaque];
        p.m.opaque = vec![opaque];
        p.m.opaque = vec![p.m.outer("N", to_nat)];
        Pat::Con {
        Pat::Variable {
        read(&mut p, declarations).expect("the declarations are read");
        row.expect("the case binds the name").value
        steps.push(compiled);
        text.push_str(&format!("f {} = zero\n", row.join(" ")));
        unreachable!("three runs")
        with_the_test - alone < alone / 20,
        }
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
    (p.m.silent.iter()).map(|s| (s.1.0, s.2.clone())).collect()
    (p.m.states, p.m.tests_leaves) = (true, true);
    (said, p.confirmed)
    );
    );
    );
    );
    // (a statement brings every slot up to date at every step, where the compile carries a slot's value until it is read: [`crate::state::Carried`])
    // (the model asks a question by putting the whole compiled value for the opaque variable: dear at a long Λ)
    // 13's Open 2, as it stood until 6.3 had its third left-out. The tree: `n° ≔ m`, then Field with the copies left out. The
    // 13.3, "At a node with a reach they part"; δ̂ is the bridge (13.8), and its conversions are asked at each leaf.
    // 13.3, "Why the tree's order": `suc k ≃ pr n` has no step until the later pattern gives `n ≔ suc j`; the tree
    // 13.3, "Without it R1 fails": `f (suc n) v` at `(x : ℕ) → Vec ℕ x → ℕ`: x₀ v₀ n v₁, v₁ : Vec ℕ (suc n).
    // 13.3, 4: p₀ a b.
    // 13.4, "What copying by position costs": k columns give 2^(k+1) − 2 binders.
    // 13.7: `Id` cannot be formed at `(i : 𝕀) → ℕ`. Λᵍ = i; asked: `pf true i ≡ (λ i. zero) i : ℕ`.
    // 14.1 (b): the clauses write a pattern for i. Λ = b₀ i i' (the later column gets its copy); the faces are no part of
    // 20.7's test is made of the same clauses.
    // `n ≔ suc m₀` leaves its block m₀ out, and the copies k₁ x₁ v₁ stand after m₀; then `m₀ ≃ suc k₁` is Field's case 2, and
    // `suc k₁` does not live before m₀ (21.2.34's shape). It hangs on k₁ at every instance: Field leaves k₁ alone (7.5).
    // A dimension argument is a column.
    // A variable at a record type is solved whole: Binder at p.
    // An opening in the equations (13.4, 6): Binder at the component `p.0`.
    // instance, so z₀ is left alone, and the oracle speaks.
    // Into a higher inductive type, with a split beneath the cube's column.
    // So it does with z declared before n.
    // splits the vector first, because the first clause holds a variable at column 2.
    // Ten columns would give 2,046 binders. The oracle says nothing of such a clause; the text is admitted, and 20.7's test,
    // The harness's R.21.2.32, the remedy. The tree: `n° ≔ suc m`, then Field, `m ≔ suc k°`, with Σ° left out. The walk:
    // The notes' example 1: Λ = A n₀ b₀ v₀ m a₀ t₀ b₁ v₁ a₁ t₁.
    // The notes' example 2: Λ = f g n₀ x₀ m₀ x₁ m₁, σ : n , m ↦ g (f n₀). The unit type has η.
    // The notes' example 4: Λ = x₀ , i. The faces are no part of the statement.
    // the statement; the left side applies the function to i by the extension type's own application.
    // walk: `m ≔ n₀`; then `n₀ ≃ suc z₀` has Binder at n₀, and z₀ stands after it: a crossing. `suc z₀` hangs on z₀ at every
    // which has no Λ, confirms every clause.
    // With k declared before n it is not copied, and Field passes as it always did.
    // x₀ ; and x₀ n: the field is appended, and nothing stands after x₀ to be copied.
    // Λ = x₀ b₀ e₀ y₀ b₁ e₁ n b₂ e₂ m₀ e₃ m₁.
    /// `elim e as (λ _. ℕ) [ zero ↦ a | … ]`: flat, the cases are the kernel's own methods, and nothing is stated. With a nested
    /// `m zero h ≡ a` and `m (suc k) h ≡ k` (13.11). No function stands opaque: the questions hold as they are handed over.
    /// `N m`, N opaque; so what is asked is `N (suc m) ≡ s m (N m)`, of the form's own term.
    /// A name on a field whose own pattern is a constructor's: `suc ((suc k) → h) ↦ h`: h reads as the hypothesis's binder.
    /// pattern, `suc zero ↦ a | suc (suc k) ↦ k`, what is stated is suc's method, a function of the field and its hypothesis:
    /// Two other ways to write `elim e as (λ _. ℕ) [ zero ↦ a | suc zero ↦ a | suc (suc k) ↦ k ]`.
    /// Whether `(x̄ : Ā) → Id T a b` holds by `refl`, at variables of Γ for its binders.
    /// Γ⁺ = a : ℕ , s : ℕ → ℕ → ℕ; `elim [ zero ↦ a | suc (m → h) ↦ s m h ]`. In the case's statement h reads as the call
    ];
    ];
    assert!(
    assert!(
    assert!(!p.leaves.is_empty() && p.leaves.iter().all(|c| c.2));
    assert!(confirmed.iter().all(|c| c.2), "{confirmed:?}");
    assert!(p.m.silent.is_empty(), "{:?}", p.m.silent);
    assert!(p.m.silent.is_empty(), "{text}: {:?}", p.m.silent);
    assert!(p.m.silent.iter().all(|s| s.0 == Check::TheClause));
    assert!(with_the_oracle - alone < alone, "{alone} {with_the_oracle}");
    assert_eq!(
    assert_eq!(
    assert_eq!(at_the_leaves, stated, "{text}");
    assert_eq!(clauses, [1, 2]);
    assert_eq!(held("sw : ℕ × ℕ → ℕ\nsw (a , b) = b\n"), [(0, 3)]);
    assert_eq!(held(&format!("{declarations}{text}")).len(), 3);
    assert_eq!(held(&format!("{declarations}{text}")).len(), 3);
    assert_eq!(held(circle), [(0, 1), (1, 2)]);
    assert_eq!(held(column), [(0, 3), (1, 3)]);
    assert_eq!(held(four).last(), Some(&(4, 30)));
    assert_eq!(held(le_trans).len(), 2);
    assert_eq!(held(nested), [(0, 4), (1, 5)]);
    assert_eq!(held(text), [(0, 3), (1, 3)]);
    assert_eq!(held(text), [(0, 3), (1, 3)]);
    assert_eq!(held(text), [(0, 3), (1, 3)]);
    assert_eq!(held(text), [(0, 7)]);
    assert_eq!(held(text).len(), 2);
    assert_eq!(held(text).len(), 2);
    assert_eq!(held(text).len(), 2);
    assert_eq!(held(three).last(), Some(&(3, 14)));
    assert_eq!(held(zip).len(), 2);
    assert_eq!(lengths(text), [1, 2]);
    assert_eq!(lengths(text), [3, 4]);
    assert_eq!(lengths(text), [3, 4]);
    assert_eq!(lengths(text)[1], 11);
    assert_eq!(lengths(text)[2], 12);
    assert_eq!(read(&mut p, text), Ok(()), "{text}");
    assert_eq!(said, Ok(()));
    assert_eq!(silent(&format!("{declarations}{text}")), []);
    assert_eq!(silent(text), []);
    confirmed.iter().map(|c| c.3).collect()
    fn a_nested_case_with_the_motive_left_out_and_with_the_match_moved_into_the_body() {
    fn c(con: ConId, explicit: Vec<Pat<M>>) -> Pat<M> {
    fn case(id: u32, pattern: Pat<M>, calls: Vec<Call<M>>) -> Clause<M> {
    fn holds(m: &mut Model, mut ty: Val) -> bool {
    fn name(leaf: &Leaf<M>, n: u32) -> Val {
    fn ok<R>(answer: Ask<R>) -> R {
    fn the_cases_of_the_lambda_form_are_the_clauses_of_the_function_that_it_defines() {
    fn under_a_written_motive_a_flat_case_states_nothing_and_of_a_nested_one_the_method_is_stated()
    fn under_a_written_motive_a_named_hypothesis_reads_as_its_binder() {
    fn v(n: u32) -> Pat<M> {
    for (base, instance) in pairs {
    for (spelled, plain, clause) in pairs {
    for (states, leaves) in [(false, false), (false, true), (true, false)] {
    for zero_at in (0..k).rev() {
    let (said, confirmed) = stated(text);
    let [alone, with_the_test, with_the_oracle] = steps[..] else {
    let all: Vec<String> = names.iter().map(|n| format!("(suc {n})")).collect();
    let at_the_leaves: Vec<u32> = p.leaves.iter().map(|c| c.1).collect();
    let circle = "
    let clauses: Vec<u32> = held(text).iter().map(|c| c.0).collect();
    let column = "
    let declarations = "
    let declarations = "
    let four = "
    let k = 10;
    let le_trans = "
    let mut compile = |m: &mut Model, f: &Function<M>| {
    let mut p = Program::new();
    let mut p = Program::new();
    let mut steps = Vec::new();
    let mut text = format!("f : {}ℕ\n", "ℕ → ".repeat(k));
    let names: Vec<String> = (0..k).map(|i| format!("x{i}")).collect();
    let nested = "
    let p = with_more(text);
    let p = with_more(text);
    let pairs = [
    let pairs = [
    let read = p.read(text, &serve, &mut compile);
    let said = read(&mut p, text);
    let said = silent(&text);
    let serve: Serve = Rc::new(rec::serve::<Model>);
    let stated: Vec<u32> = p.confirmed.iter().map(|c| c.1).collect();
    let text = "
    let text = "
    let text = "
    let text = "
    let text = "
    let text = "
    let text = "
    let text = "
    let text = "
    let text = "
    let text = "
    let text = "
    let text = "
    let text = "
    let text = "
    let text = "
    let three = "
    let zip = "
    match (read, p.m.said_outside.take(), p.m.refused_call.take()) {
    p
    p.confirmed.clear();
    p.confirmed.iter().map(|c| (c.1, c.3)).collect()
    p.leaves.clear();
    p.m.fuel = 2_000_000_000;
    p.m.silent.clear();
    read(&mut p, DECLARATIONS).expect("the declarations are read");
    read(&mut p, DECLARATIONS).expect("the declarations are read");
    read(&mut p, MORE).expect("more declarations are read");
    text.push_str(&format!("f {} = zero\n", all.join(" ")));
    use crate::elim::{LocalForm, local};
    use crate::judge;
    use crate::model::prelude::Prelude;
    use crate::model::{ConId, M, Model, Span, Val};
    use crate::sem::{Ask, Dom, Leaf, Sem, TypeHead, Typed};
    use crate::text::{
    use std::rc::Rc;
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
    };
    };
    };
  base : S¹
  c : (m : ℕ) → E m m
  c2 : (m : ℕ) → E2 (zero , m)
  c3 : (m : ℕ) → E3 m m m
  cons : (n : ℕ) → A → Vec A n → Vec A (suc n)
  d : (k : ℕ) → D (suc k)
  d0 : (m : ℕ) → D2 m m
  d1 : (m k : ℕ) → D2 m k → D2 m k
  e : (k : ℕ) → E2 k k
  e' : (a b : ℕ) → E2 a b
  e0 : (m : ℕ) → D3 (suc m) m
  e1 : (m j : ℕ) → D3 m (suc j) → D3 (suc m) (suc j)
  false : Bool
  fs : (n : ℕ) → Fin n → Fin (suc n)
  fz : (n : ℕ) → Fin (suc n)
  l0 : L zero
  l1 : (k : ℕ) → L k → L (suc k)
  loop : (i : 𝕀) → S¹ [ i = 0 ↦ base | i = 1 ↦ base ]
  nil : Vec A zero
  suc : ℕ → ℕ
  suc : ℕ → ℕ
  s≤ : (m n : ℕ) → Le m n → Le (suc m) (suc n)
  true : Bool
  tt : ⊤
  zero : ℕ
  zero : ℕ
  z≤ : (n : ℕ) → Le zero n
";
";
";
";
";
";
";
";
";
";
";
";
";
";
";
";
";
";
";
";
";
";
";
";
";
";
";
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
// ---- 13.11: the cases of a local `elim`, made by hand: the reader reads no such form
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//!
//! (`Program::leaves`, `Program::confirmed`); a question that fails is an `Err`. What a check could not make is in
//! `Model::silent`, and refuses nothing.
//! clause is checked twice: over the leaf itself (20.7), and, walked from its text, over a Λ of its own, which is then held
//! Each function is compiled by the whole crate with [`Model::states`] and [`Model::tests_leaves`] set. So at each leaf the
//! Section 13 on the model, from antt's own surface text: the section's worked example, the examples of its notes, and
//! the texts by which the stand-in for this section was shown to flip.
//! to the leaf (13.8). Once the function is compiled the reader asks each question of the compiled term
/// body for one step, and asks its questions after the compile.)
/// Every clause of `text` is stated and holds; the lengths of the Λs, clause by clause.
/// holds, and the length of its Λ.
/// keeps what is solved. (The second reading of a body and the kernel's answer are not in these figures: the model reads a
/// Law 1 of a DECLARATION. The stand-in for this section asked of a normal form whether it MENTIONS a variable: it
/// Law 2 of a declaration's verdict, and 13's "Stability": "Which binders a solution copies goes by position, so Λ has one
/// No check is silent of `text`. For each clause that the oracle states: its number, and the length of its Λ.
/// not read.
/// noted of `text` alone.
/// Of which clauses of `text` the oracle is silent, and why; 20.7's test is silent of none, and holds of every clause.
/// reach. 20.7's test has no walk: some tens of steps a clause. The oracle walks each clause's whole path again, over a Λ that
/// Reads a text into the program, every clause stated. `Err` has the refusal's variant, or what the reader could
/// refused the first of each pair ("an index equation is cyclic") and admitted the second, though the types convert.
/// shape at every instance at which the steps are the same." Each text stands under outer variables; beside it
/// stands the same text at an instance of them.
/// The declarations and [`MORE`], then `text`, which is admitted with every question confirmed. The program, with what was
/// The declarations, then `text`; what was said, and for each clause: its function, its number, whether its question
/// What the two checks cost in the crate's own steps, beside the compile that they check: five clauses, two of them beneath a
const DECLARATIONS: &str = "
const MORE: &str = "
cz : ℕ → ℕ
cz n = zero
data Bool : Type 0 where
data D : ℕ → Type 0 where
data D2 : ℕ → ℕ → Type 0 where
data D3 : ℕ → ℕ → Type 0 where
data E : ℕ → ℕ → Type 0 where
data E2 : ℕ × ℕ → Type 0 where
data E2 : ℕ → ℕ → Type 0 where
data E3 : ℕ → ℕ → ℕ → Type 0 where
data Fin : ℕ → Type 0 where
data L : ℕ → Type 0 where
data Le : ℕ → ℕ → Type 0 where
data S¹ : Type 0 where
data Vec (A : Type 0) : ℕ → Type 0 where
data ℕ : Type 0 where
data ℕ : Type 0 where
data ⊤ : Type 0 where
f (suc a) (suc b) (suc x) (suc y) = zero
f (suc a) (suc b) (suc x) = zero
f (suc n) v = n
f : (k n : ℕ) (x : D3 n (suc k)) (v : Vec ℕ n) → ℕ
f : (n k : ℕ) (x : D3 n (suc k)) (v : Vec ℕ n) → ℕ
f : (n m x : ℕ) → E2 n m → L n → ℕ
f : (n z : ℕ) → D2 n (suc z) → ℕ
f : (x : ℕ) → Vec ℕ x → ℕ
f : (z n : ℕ) → D2 n (suc z) → ℕ
f : ℕ → ℕ → ℕ → ℕ
f : ℕ → ℕ → ℕ → ℕ → ℕ
f a b x zero = zero
f a b zero (suc y) = zero
f a b zero = zero
f a zero (suc x) (suc y) = zero
f a zero (suc x) = zero
f k n (e0 m) v = zero
f k n (e1 m j r) v = f j m r (tl m v)
f n (suc c) (suc b) (e k) (l1 j v) = zero
f n k (e0 m) v = zero
f n k (e1 m j r) v = f m j r (tl m v)
f n m x (e' a b) v = zero
f n m zero (e (suc k)) (l1 j v) = f j j zero (e j) v
f n m zero (e zero) l0 = zero
f n z (d0 m) = m
f n z (d1 m k t) = f n z t
f n zero (suc b) (e k) l0 = zero
f z n (d0 m) = m
f z n (d1 m k t) = f z n t
f zero (suc b) (suc x) (suc y) = zero
f zero (suc b) (suc x) = zero
f zero v = zero
fn a_binder_before_the_scrutinee_is_solved() {
fn a_function_with_no_index_is_stated_clause_by_clause() {
fn a_later_column_gets_a_copy_at_the_constructor() {
fn a_recursive_function_is_stated_with_its_calls_opaque() {
fn a_second_text_at_which_the_statement_passes_a_crossing_at_a_reach() {
fn a_solution_that_spells_its_own_variable_needs_no_witness() {
fn a_verdict_does_not_hang_on_how_an_index_is_spelled() {
fn a_walk_whose_lambda_grows_too_long_is_given_up() {
fn an_absurd_clause_is_walked_and_states_nothing() {
fn at_a_pretype_goal_both_sides_are_applied() {
fn at_a_reach_the_statement_passes_a_crossing_where_the_side_hangs_on_the_later_entry() {
fn at_an_instance_of_the_outer_variables_the_statement_has_the_same_shape() {
fn beneath_a_reach_the_bridge_holds() {
fn dimensions_are_binders_that_are_never_solved() {
fn held(text: &str) -> Vec<(u32, usize)> {
fn lengths(text: &str) -> Vec<usize> {
fn met_from_right_to_left_lambda_doubles() {
fn read(p: &mut Program, text: &str) -> Result<(), String> {
fn records_and_tuples() {
fn silent(text: &str) -> Vec<(u32, String)> {
fn stated(text: &str) -> (Result<(), String>, Vec<(String, u32, bool, usize)>) {
fn the_dimensions_of_the_declared_types_own_extension_type_are_columns() {
fn the_sections_worked_example() {
fn the_walk_goes_in_the_trees_order() {
fn what_the_two_checks_cost_beside_the_compile() {
fn with_more(text: &str) -> Program {
id (loop i) = loop i
id : S¹ → S¹
id base = base
k (suc (suc n)) b (c m) = m
k (suc zero) b e = zero
k : (x b : ℕ) → E b x → ℕ
k zero b e = zero
keep : (A : Type 0) (n : ℕ) (b : Fin n) → Vec A n → Fin n
keep A n b (cons m a t) = b
keep A n b nil = b
kk : ℕ → ℕ → ℕ
kk a n = a
l : (n : ℕ) → D (pr n) → Vec ℕ n → ℕ
l n (d k) (cons j y zs) = k
l n x nil = zero
le-trans : (a b e : ℕ) → Le a b → Le b e → Le a e
le-trans a b e (s≤ m n p) (s≤ m₂ n₂ r) = s≤ m n₂ (le-trans m n n₂ p r)
le-trans a b e (z≤ n) q = z≤ e
lookup : (A : Type 0) (n : ℕ) → Vec A n → Fin n → A
lookup A n (cons m x xs) (fs k i) = lookup A m xs i
lookup A n (cons m x xs) (fz k) = x
lookup A n nil i = elim i [ ]
mod local {
pf : Bool → (i : 𝕀) → ℕ
pf : Bool → (i : 𝕀) → ℕ
pf false = λ i. suc zero
pf false i = suc zero
pf true = λ i. zero
pf true i = zero
plus (suc n) m = suc (plus n m)
plus : ℕ → ℕ → ℕ
plus zero m = m
pr (suc n) = n
pr : ℕ → ℕ
pr zero = zero
pred (suc n) = n
pred : ℕ → ℕ
pred zero = zero
pth : Bool → (i : 𝕀) → ℕ [ i = 0 ↦ zero | i = 1 ↦ zero ]
pth false i = zero
pth true i = zero
sq : (b : Bool) → (i : 𝕀) → S¹ [ i = 0 ↦ base | i = 1 ↦ base ]
sq false i = base
sq true i = loop i
sw (suc a , b) = a
sw (zero , b) = b
sw : ℕ × ℕ → ℕ
t1 : (f : ℕ → Unit) (g : Unit → ℕ) (n : ℕ) → E n (g (f n)) → ℕ
t1 f g n (c m) = m
tl : (m : ℕ) → Vec ℕ (suc m) → Vec ℕ m
tl m (cons n a t) = t
use crate::model::read::{Program, Serve};
use crate::model::{M, Model};
use crate::rec;
use crate::sem::Check;
use crate::text::Function;
use crate::tree::compile;
use crate::why::Ended;
use std::rc::Rc;
zip : (A B : Type 0) (n : ℕ) → Vec A n → Vec B n → Vec (A × B) n
zip A B n (cons m a t) (cons k b u) = cons m (a , b) (zip A B m t u)
zip A B n nil nil = nil
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
