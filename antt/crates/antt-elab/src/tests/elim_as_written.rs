


































































































                        name: "l".into(),
                        told_by: Default::default(),
                     data D : Type 0 where\n  c : (l : ℕ) → At l → D\n\n";
                    "(lf p{} p{} p{} p{})",
                    k % 8
                    k / 512,
                    k / 64 % 8,
                    k / 8 % 8,
                    let l = Position::Implicit {
                    Some([l, Position::Explicit].into())
                    };
                "let a{i} : ℕ = elim (le a{0} k) [ yes _ ↦ k | Dec.no _ ↦ a{0} ] in ",
                )
                ..CheckOptions::on(stack)
                .each_child(t, &mut |child| todo.push(child));
                .terms()
                1 => "a".to_string(),
                1 => "a".to_string(),
                1 => "x".to_string(),
                _ => format!("z{}", i - 1),
                _ => format!("z{}", i - 1),
                _ => format!("z{}", i - 1),
                _ => None,
                allow_holes: true,
                format!(
                format!("(sep {left} {right})")
                i - 1
                let (left, right) = (tree(leaves.start..middle), tree(middle..leaves.end));
                let k = leaves.start;
                let middle = leaves.start + n / 2;
                matches!(w, "ℕ" | "zero" | "suc" | "At" | "at" | "D" | "c" | "g")
                Referent::Def(d) if globals.def(d).is_some_and(|def| &*def.name == "g") => {
                }
            "(f : ℕ → ℕ → ℕ) (x : ℕ) → ℕ",
            "(n : ℕ) (j : 𝕀)",
            "(x : D) → ℕ",
            "Box S¹ ((elim n as (λ x. (i : 𝕀) → S¹ [ i = 0 ↦ base | i = 1 ↦ base ]) [ zero ↦ λ i. base | suc m ↦ λ i. loop i ]) j)",
            "elim (eq @ x) [ yes _ ↦ x | Dec.no _ ↦ suc @ ]",
            "elim (le @ x) [ yes _ ↦ ? | Dec.no _ ↦ @ ]",
            "elim (le @ x) [ yes _ ↦ x | Dec.no _ ↦ @ ]",
            "flat",
            "from scratch.M use ℕ, zero, suc, T, tt, Box, box, pubz\n\np : (t : T zero) → Box ℕ (pubz t)\np t = ?\n{rest}"
            "goal",
            "n j",
            "path",
            "sketch",
            "un @ (elim (le @ x) [ yes _ ↦ box @ | Dec.no _ ↦ box @ ])",
            "{name}: {:?}",
            "{n}: {:?}",
            "{n}: {:?}",
            "{n}: {:?}",
            "{n}: {:?}",
            "λ f x. elim ℕ {0} (λ _. ℕ) zero f x"
            "λ x. elim D {0} (λ _. ℕ) g x"
            && unfolded.ends_with(" ]) refl)"),
            &format!("{D}g : (l : ℕ) (b : At l) → ℕ\ng = λ l b. l\n"),
            &format!("{D}g : {{l : ℕ}} → At l → ℕ\ng {{l = l}} b = l\n\n"),
            )
            ..CheckOptions::on(stack)
            .at_home(Default::default())
            .expect("the numbers");
            .knowing_implicits(Box::new(|item| match item {
            .knowing_what_a_pattern_reads_as_an_item(Box::new(|w| {
            .term(&[], body);
            1 => {
            1,
            200_000,
            200_000,
            400_000,
            600_000,
            allow_holes: true,
            c.globals
            check_with(&text, "scratch.App", modules, options)
            crate::session::Status::Admitted,
            crate::session::Status::Admitted,
            crate::session::Status::Admitted,
            crate::session::Status::Admitted,
            d.errors
            d.errors
            d.errors
            d.errors
            d.errors.first().map(|e| e.message.to_string())
            d.goals.len(),
            d.status,
            d.status,
            d.status,
            d.status,
            format!(
            format!("let z{i} : Foo m = hh {half} {half} in ")
            format!("let z{i} : Pr = sep {half} {half} in ")
            format!("let z{i} : Pr = sep {half} {half} in ")
            let files = [("scratch.M".to_string(), M.to_string())];
            let half = match i {
            let half = match i {
            let half = match i {
            let modules = &mut MemoryModules(files.into_iter().collect());
            let options = CheckOptions {
            n => {
            panic!("t has a body")
            panic!("t is a definition")
            }
            }
            }))
            }))
            };
            };
            };
            };
        "(A : Type 0) (n : ℕ) (v : IVec A n)",
        "(A : Type 0) (n : ℕ) (v : Vec A n)",
        "(A : Type 0) (s : Tr A)",
        "(i : ℕ) (x : Sus Empty)",
        "(n m : ℕ)",
        "(s : Tree)",
        "(s : Tree)",
        "(x : Sq Empty)",
        "(x : Sus Empty)",
        "(x : S¹)",
        "(x : S¹)",
        "a : (i : 𝕀) (s : ℕ [ i = 0 ↦ zero ]) → Box ℕ (let y : ℕ = s in elim y as (λ m. ℕ) [ zero ↦ zero | suc k ↦ k ])
        "a : (m : ℕ) (x : elim m as (λ k. Type 0) [ zero ↦ ℕ | suc n ↦ ℕ → ℕ ])
        "a : (n m : ℕ) → Box ℕ ((elim n as (λ x. ℕ → ℕ) [ zero ↦ λ k. k | suc (j → h) ↦ λ k. suc (h k) ]) m) → Box ℕ (plus n m)
        "A n v",
        "A n v",
        "A s",
        "a-large-component",
        "a-later-hypothesis",
        "a-solved-variable",
        "a-solved-variable-audited",
        "a-tuple",
        "a-where-function",
        "an-earlier-hypothesis",
        "Box (Path S¹ base base) (elim x as (λ y. Path S¹ base base) [ base ↦ λ k. base | loop i ↦ λ k. base ])",
        "Box (Tr A) (elim s as (λ y. Tr A) [ inc a ↦ inc a | squash (x → hx) (y → hy) i ↦ squash hx hy i ])",
        "Box (ℕ → ℕ) (λ n. elim n as (λ y. ℕ) [ zero ↦ elim s as (λ y. ℕ) [ leaf ↦ n | node l r ↦ 0 | sup f ↦ 0 ] | suc (m → h) ↦ suc h ])",
        "Box S¹ ((elim n as (λ x. Path S¹ base base) [ zero ↦ λ i. base | suc m ↦ λ i. loop i ]) j)"
        "Box S¹ (elim x as (λ y. S¹) [ base ↦ base | loop i ↦ loop i ])",
        "Box ℕ ((elim n as (λ x. ℕ → ℕ) [ zero ↦ λ k. k | suc (j → h) ↦ λ k. suc (h k) ]) m)",
        "Box ℕ (elim e as (λ x. ℕ) (λ x. ℕ) [ ez ↦ 0 | es (o → h) ↦ h | os (e' → h) ↦ suc h ])"
        "Box ℕ (elim e as (λ x. ℕ) [ ez ↦ 0 | es o ↦ 0 ])"
        "Box ℕ (elim s as (λ y. ℕ) [ leaf ↦ 0 | node (l → hl) r ↦ hl | sup (f → hf) ↦ hf 0 ])",
        "Box ℕ (elim v as (λ k w. ℕ) [ inil ↦ 0 | icons {n = k} a (w → h) ↦ plus k h ])",
        "Box ℕ (elim v as (λ k w. ℕ) [ nil ↦ 0 | cons k a (w → h) ↦ suc h ])",
        "Box ℕ (elim v as (λ m. ℕ) [ w k'' ↦ eat k'' ])"
        "Box ℕ (elim v as (λ m. ℕ) [ w tt' ↦ 0 ])"
        "Box ℕ (elim x as (λ x'. ℕ) [ no ↦ 0 | so ↦ 1 | mer a i ↦ (elim a as (λ a'. Path ℕ 0 1) [ ]) i ])",
        "Box ℕ (elim x as (λ x'. ℕ) [ no ↦ i | so ↦ i | mer a i' ↦ (elim a as (λ a'. Path ℕ i i) [ ]) i' ])",
        "Box ℕ (elim x as (λ x'. ℕ) [ pt ↦ 0 | sq a i i' ↦ (elim a as (λ a'. (i'' j : 𝕀) → ℕ [ i'' = 0 ↦ 0 | i'' = 1 ↦ 0 | j = 0 ↦ 0 | j = 1 ↦ 0 ]) [ ]) i i' ])",
        "Box ℕ (plus (suc n) m)"
        "d : (n : ℕ) → ℕ
        "data U : Type 0 where
        "data W : Type 0 where
        "g : (f : ℕ → ℕ) (m : ℕ) → ℕ
        "i x",
        "in-a-let",
        "let z0 : Pr = {} in sep (sep z0 z0) {}",
        "mod _ (Le : ℕ → ℕ → Type 0) (le : (a b : ℕ) → Dec (Le a b)) (eq : (a b : ℕ) → Dec ((i : 𝕀) → ℕ [ i = 0 ↦ a | i = 1 ↦ b ]))
        "mod _ (Le : ℕ → ℕ → Type 0) (le : (a b : ℕ) → Dec (Le a b)) where
        "mod _ (Pr : Type 0) (ent : Pr → Pr → Type 0) (a c : Pr) (kk : (P : Pr) → ent P c)
        "mod _ (Pr : Type 0) (ent : Pr → Pr → Type 0) (sep : Pr → Pr → Pr) (a c : Pr) (kk : (P : Pr) → ent P c) where
        "mod _ (Pr : Type 0) (ent : Pr → Pr → Type 0) (sep : Pr → Pr → Pr) (a c : Pr) (kk : (P : Pr) → ent P c) where
        "mod _ (Pr : Type 0) (ent : Pr → Pr → Type 0) (sep : Pr → Pr → Pr) (lf : Pr → Pr → Pr → Pr → Pr) (p0 p1 p2 p3 p4 p5 p6 p7 c : Pr) where
        "mutual
        "n m",
        "nested",
        "on-a-constructor",
        "on-a-variable",
        "over-the-scrutinee",
        "record R (Pr : Type 0) (x : Pr) : Type 0 where
        "recursive",
        "s",
        "s",
        "two-clauses",
        "written-out",
        "x",
        "x",
        "x",
        "x",
        "{said}"
        "{shown}: {}",
        "{unfolded}"
        "{}sep z12 z12",
        "λ f x. elim x as (λ x'. ℕ) [ zero ↦ 0 | suc (x' → h) ↦ f x' h ]"
        "λ k. k (λ x x' x'' x3. elim x3 as x [ zero ↦ x' | suc (x4 → h) ↦ x'' x4 h ])"
        "λ x x' x'' x3. elim x3 as x [ zero ↦ x' | suc (x4 → h) ↦ x'' x4 h ]"
        "λ x x'. elim x' as (λ x''. ℕ) [ zero ↦ 0 | suc (x'' → h) ↦ x x'' h ]"
        "λ x. elim x as (λ x'. ℕ) [ c l x' ↦ g {l = l} x' ]"
        &over_v[..over_v.find("let z13 ").expect("thirty")]
        (
        (
        (
        (
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        );
        );
        );
        );
        );
        );
        .collect();
        .collect();
        .collect();
        .collect();
        .collect();
        .collect();
        .map(|i| format!("let z{i} : Pr = sep z{0} z{0} in ", i - 1))
        .map(|i| format!("let z{i} : Pr = sep z{} z{} in ", i - 1, i - 1))
        .map(|i| {
        .map(|i| {
        .map(|i| {
        .map(|i| {
        // (at most 44,339 of elaboration, the same at 30 `let`s and at more: some nine readings are tried as a tree and cut at 4,096 steps each)
        abbrev usez : T zero → ℕ\nusez (tt _ v) = v\n\nabbrev pub pubz : T zero → ℕ\npubz t = usez t\n";
        again.errors.is_empty(),
        again.errors[0].message
        antt_terms::with_large_stack(move |stack| {
        assert!(d.errors.is_empty(), "{name}: {:?}", d.errors);
        assert!(d.errors.is_empty(), "{name}: {}", d.errors[0].message);
        assert!(d.errors.is_empty(), "{name}: {}", d.errors[0].message);
        assert!(d.errors.is_empty(), "{name}: {}", d.errors[0].message);
        assert!(d.errors.is_empty(), "{}", d.errors[0].message);
        assert!(e < 40_000 && k < 20_000, "{n}: {e} and {k} steps");
        assert!(e < 600_000 && k < 60_000, "{n}: {e} and {k} steps");
        assert!(e < 60_000 && k < 20_000, "{n}: {e} and {k} steps");
        assert!(steps < most, "{name}: {steps} steps");
        assert_eq!(
        assert_eq!(
        assert_eq!(
        assert_eq!(
        assert_eq!(
        assert_eq!(d.status, crate::session::Status::Admitted, "{name}");
        check_with(&src, "lib.App", modules, options)
        crate::message::antt_syntax::term(&term)
        d.goals[0].goal.as_ref().expect("a type").glued,
        d.goals[0].goal.as_ref().expect("a type").glued,
        d.goals[0].goal.as_ref().expect("a type").glued.clone()
        from_core_text(
        from_core_text("(ℕ → ℕ → ℕ) → ℕ → ℕ", "elim ℕ {0} (λ _. ℕ) zero"),
        from_core_text(&format!("(k : ({whole}) → ℕ) → ℕ"), "λ k. k (elim ℕ {0})"),
        from_core_text(whole, "elim ℕ {0}"),
        from_core_text_after(
        if met.insert(t) {
        let (e, k) = (d.steps.elaboration, d.steps.kernel);
        let (e, k) = (d.steps.elaboration, d.steps.kernel);
        let (e, k) = (d.steps.elaboration, d.steps.kernel);
        let antt_terms::globals::DefBody::Checked(body) = globals.def(t).expect("t").body else {
        let d = (c.decls.iter().find(|d| d.name == n)).expect("a report");
        let d = (c.decls.iter().find(|d| d.name == n)).expect("a report");
        let d = (c.decls.iter().find(|d| d.name == n)).expect("a report");
        let d = (c.decls.iter().find(|d| d.name == n)).expect("a report");
        let d = (c.decls.iter().find(|d| d.name == name)).expect("a report");
        let d = c.decls.iter().find(|d| d.name == name).expect("declared");
        let d = c.decls.iter().find(|d| d.name == name).expect(name);
        let d = c.decls.iter().find(|d| d.name == name).expect(name);
        let d = c.decls.iter().find(|d| d.name == name).expect(name);
        let d = c.decls.iter().find(|d| d.name == name).expect(name);
        let each = |i: u32| value.replace('@', &format!("a{}", i - 1));
        let globals = s.globals();
        let lets: String = ((1..=24).map(|i| format!("let a{i} : ℕ = {} in ", each(i)))).collect();
        let modules = &mut MemoryModules(Default::default());
        let mut s = crate::session::kernel::core_session(stack);
        let options = CheckOptions {
        let Some(antt_text::Item::Def(t)) = s.items().last().copied() else {
        let steps = d.steps.elaboration + d.steps.kernel;
        let term = antt_text::copy::Copier::of(globals, stack)
        let text = format!(
        match leaves.len() {
        printed(
        printed("(n m : ℕ)", "n m", "Box ℕ (plus (suc n) m)"),
        pub data Box (A : Type 0) : A → Type 0 where\n  box : (a : A) → Box A a\n\n\
        pub data T : ℕ → Type 0 where\n  tt : (n : ℕ) → ℕ → T n\n\n\
        s.load("data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n")
        s.load(&core).expect("t");
        said.contains("inferred only if its scrutinee and its motive are written"),
        shown("both"),
        shown("m"),
        text += &format!("\n  {name} : ℕ → ℕ\n  {name} a0 = {lets}a24\n");
        tree(0..4),
        tree(4..1280)
        unfolded.starts_with("Box ℕ ((elim t as (λ y x. Id ℕ y 0 → ℕ) [ tt n v ↦ λ q. ")
        }
        }
        })
        })
        })
        })
        })
        };
        };
        };
      h : ent ({goal}) c
      h = kk _
    (Foo : ℕ → Type 0) (toPr : (m : ℕ) → Foo m → Pr) where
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
    // (antt prints a type of paths as `Path A a b`)
    // (as an argument, where it is no application)
    // (beside a variable in view that has the dimension's name)
    // (the function's own split, which takes `i` in first. Measured: 62,343 and 6,549)
    ] {
    ] {
    ];
    antt_terms::with_large_stack(move |stack| {
    assert!(
    assert!(
    assert!(
    assert!(d.errors.is_empty(), "{:?}", d.errors[0].message.to_string());
    assert!(e < 90_000 && k < 20_000, "a-line: {e} and {k} steps");
    assert!(much < 2_000 && little < 20_000, "{much} and {little} nodes");
    assert!(q.errors.is_empty(), "{unfolded}: {}", q.errors[0].message);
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
    assert_eq!(d.errors[0].kind, EK::CannotInfer);
    assert_eq!(d.status, crate::session::Status::Admitted, "{:?}", d.errors);
    assert_eq!(d.status, crate::session::Status::Admitted, "{:?}", d.errors);
    assert_eq!(d.status, crate::session::Status::Admitted, "{:?}", d.errors);
    assert_eq!(normal.as_deref(), Some("Box ℕ (suc (plus n m))"));
    assert_eq!(printed(binders, names, goal), goal);
    assert_eq!(refused.errors[0].kind.name(), "TypeMismatch");
    comes_back(
    comes_back(
    comes_back(
    comes_back(
    comes_back(
    comes_back(
    comes_back(
    comes_back(
    comes_back(
    comes_back(
    comes_back(
    comes_back("(e : Empty)", "e", "Box ℕ (elim e as (λ y. ℕ) [ ])");
    const D: &str = "data At : ℕ → Type 0 where\n  at : (n : ℕ) → At n\n\n\
    const M: &str = "pub data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\n\
    d.goals[0].goal.as_ref().expect("a type").glued.clone()
    es : Od → Ev
    ez : Ev
    fn tree(leaves: std::ops::Range<usize>) -> String {
    for (name, _, most) in rows {
    for (name, value, _) in rows {
    for n in [
    for n in [
    for n in ["a-name", "a-pattern", "an-update", "a-blank"] {
    for n in ["much", "little"] {
    for name in ["a", "b", "c", "d", "e"] {
    for name in ["a", "b", "c"] {
    for name in ["a", "b", "c"] {
    for name in ["g", "h"] {
    from_core_text_after("", "", ty, body)
    let (e, k) = (d.steps.elaboration, d.steps.kernel);
    let (much, little) = (nodes_of(&c, "much"), nodes_of(&c, "little"));
    let (mut todo, mut met) = (vec![body], crate::hash::Set::<_>::default());
    let again = c.decls.iter().find(|d| d.name == "again").expect("again");
    let app = |rest: &str| {
    let body = (c.globals.def(d).and_then(|d| d.body.term())).expect("a body");
    let c = app("");
    let c = app(&format!("\nq : (t : T zero) → {unfolded}\nq t = p t\n"));
    let c = check(
    let c = check(
    let c = check(
    let c = check(
    let c = check(
    let c = check(
    let c = check(
    let c = check(
    let c = check("q : (n m : ℕ) → Box ℕ (plus (suc n) m)\nq n m = ?\n");
    let c = check(&format!(
    let c = check(&format!(
    let c = check(&format!(
    let c = check(&format!(
    let c = check(&format!(
    let c = check(&format!(
    let c = check(&format!("p : {binders} → {goal}\np {names} = ?\n"));
    let c = check(&format!("{surface}again : {ty}\nagain = {shown}\n"));
    let c = check(&text);
    let core = format!("{core}t : {ty}\nt = {body}\n");
    let d = (c.decls.iter().find(|d| d.name == "a-line")).expect("a report");
    let d = (c.decls.iter().find(|d| d.name == "f")).expect("a report");
    let d = (c.decls.iter().find(|d| d.name == "t")).expect("a report");
    let d = c.decls.iter().find(|d| d.name == "d").expect("d");
    let d = c.decls.iter().find(|d| d.name == "p").expect("p");
    let d = c.decls.iter().find(|d| d.name == "p").expect("p");
    let d = c.decls.iter().find(|d| d.name == "p").expect("p");
    let d = c.decls.iter().find(|d| d.name == "q").expect("q");
    let d = c.lookup_written(name).expect("declared");
    let doubled: String = (1..=12)
    let goal = format!("{lets}sep z30 z30");
    let goal = format!("{lets}sep z30 z30");
    let goal = p.goals[0].goal.as_ref().expect("a type");
    let lets: String = (1..=12)
    let lets: String = (1..=12)
    let lets: String = (1..=30)
    let lets: String = (1..=30)
    let lets: String = (1..=30)
    let little = format!(
    let much = format!("let z0 : Pr = {} in {doubled}z12", tree(0..64));
    let mut text = String::from(
    let normal = d.goals[0].goal.as_ref().expect("a type").normal.clone();
    let over_v = goal.replacen("sep a a", "sep (fv n v) (fv n v)", 1);
    let p = c.decls.iter().find(|d| d.name == "p").expect("p");
    let q = c.decls.iter().find(|d| d.name == "q").expect("q");
    let refused = c.decls.iter().find(|d| d.name == "b'").expect("b'");
    let rows = [
    let said = d.errors[0].message.to_string();
    let shown = antt_terms::with_large_stack(move |stack| {
    let shown = |name: &str| {
    let src = format!("{PRE}{text}");
    let twelve = format!(
    let unfolded = goal.normal.clone().expect("it unfolds");
    let whole = "(P : ℕ → Type 0) → P zero → ((n : ℕ) → P n → P (suc n)) → (n : ℕ) → P n";
    met.len()
    os : Ev → Od
    shown
    use antt_text::copy::{Position, Referent};
    where
    while let Some(t) = todo.pop() {
    }
    }
    }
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
  (un : (a : ℕ) → Box ℕ a → ℕ) (x : ℕ) where
  -- a `where` function is closed over its support and made a definition
  -- a component's own type
  -- a hypothesis's type, after the matched argument and before it
  -- a pattern solves a variable that the shared part names, so the solution is put into the type
  -- a pretype, which no motive lands in: the body is the function's own split, which takes `i` in first
  -- a tuple pattern: the goal is restated over the components
  -- no blank: the shared part is written out again
  -- the goal names the scrutinee, beside what is shared
  -- the goal, and a blank that is solved to the shared part
  -- the same at twelve doublings, past the bound too, where the audit of the read-back can still write the tree
  a-blank : ((P : Pr) → ent P → Pr) → Pr → Pr
  a-blank ut z0 = {lets}ut (?0 (kk z30)) (kk z0)
  a-large-component (e , suc k) = kk a
  a-large-component (e , zero) = kk a
  a-large-component : (p : ent ({goal}) c × ℕ) → ent a c
  a-later-hypothesis (suc m) h = kk a
  a-later-hypothesis : (n : ℕ) → ent ({goal}) c → ent a c
  a-later-hypothesis zero h = kk a
  a-line : (n : ℕ) → (i : 𝕀) → ent ({goal}) c
  a-line n = elim n [ zero ↦ λ i. kk _ | suc m ↦ λ i. kk _ ]
  a-name : Pr → Pr
  a-name z0 = {lets}let h = kk z30 in z0
  a-pattern : ((P : Pr) → ent P × ent P) → Pr → Pr
  a-pattern two z0 = {lets}let (h , g) = two z30 in z0
  a-solved-variable : (fv : (n : ℕ) → Vec ℕ n → Pr) (n : ℕ) (v : Vec ℕ n) → ent ({over_v}) c → ent a c
  a-solved-variable fv n (cons m x w) h = kk a
  a-solved-variable fv n nil h = kk a
  a-solved-variable-audited : (fv : (n : ℕ) → Vec ℕ n → Pr) (n : ℕ) (v : Vec ℕ n) → ent ({twelve}) c → ent a c
  a-solved-variable-audited fv n (cons m x w) h = kk a
  a-solved-variable-audited fv n nil h = kk a
  a-tuple (x , y) = kk _
  a-tuple : (p : ℕ × ℕ) → ent ({goal}) c
  a-where-function (suc m) = kk _
  a-where-function : (n : ℕ) → ent ({goal}) c
  a-where-function zero = h
  abbrev little : (n : ℕ) → ent ({little}) c → ent ({little}) c
  abbrev much : (n : ℕ) → ent ({much}) c → ent ({much}) c
  an-earlier-hypothesis : ent ({goal}) c → (n : ℕ) → ent a c
  an-earlier-hypothesis h (suc m) = kk a
  an-earlier-hypothesis h zero = kk a
  an-update : Pr → Pr
  an-update z0 = {lets}(record (rr z30) {{ it = z0 }}).it
  base : S¹
  box : (a : A) → Box A a
  cons : (n : ℕ) → A → Vec A n → Vec A (suc n)
  data Ev : Type 0 where
  data Od : Type 0 where
  f (suc k) a0 b (cons j h t) = {lets}f k a12 (box a12) t
  f : (n m : ℕ) → Box ℕ m → Vec ℕ n → ℕ
  f zero m b v = m
  icons : {n : ℕ} → A → IVec A n → IVec A (suc n)
  in zero
  in-a-let : ent a c
  in-a-let = let g : Pr = {goal} in let h : ent g c = elim zero [ zero ↦ kk _ | suc m ↦ kk _ ] in kk a
  inc : A → Tr A
  inil : IVec A zero
  it : Pr
  k' : U
  leaf : Tree
  let r = elim v as (λ k. elim k as (λ j. Vec A j → Type 0) [ zero ↦ λ w. ℕ | suc j ↦ λ w. ℕ ]) [ nil ↦ zero | cons k a w ↦ zero ]
  little n h = elim n [ zero ↦ h | suc m ↦ h ]
  loop : (i : 𝕀) → S¹ [ i = 0 ↦ base | i = 1 ↦ base ]
  mer : (a : A) (i : 𝕀) → Sus A [ i = 0 ↦ no | i = 1 ↦ so ]
  mk : At u
  much n h = elim n [ zero ↦ h | suc m ↦ h ]
  nested (suc (suc m)) = kk _
  nested (suc zero) = kk _
  nested : (n : ℕ) → ent ({goal}) c
  nested zero = kk _
  nil : Vec A zero
  no : Sus A
  node : Tree → Tree → Tree
  on-a-constructor : ent ({goal}) c
  on-a-constructor = elim zero [ zero ↦ kk _ | suc m ↦ kk _ ]
  on-a-variable : (n : ℕ) → ent ({goal}) c
  on-a-variable n = elim n [ zero ↦ kk _ | suc m ↦ kk _ ]
  over-the-scrutinee : (f : ℕ → Pr) (n : ℕ) → ent (sep (f n) ({goal})) c
  over-the-scrutinee f n = elim n [ zero ↦ kk _ | suc m ↦ kk _ ]
  pt : Sq A
  recursive (suc m) = recursive m
  recursive : (n : ℕ) → ent ({goal}) c
  recursive zero = kk _
  so : Sus A
  sq : (a : A) (i j : 𝕀) → Sq A [ i = 0 ↦ pt | i = 1 ↦ pt | j = 0 ↦ pt | j = 1 ↦ pt ]
  squash : (x y : Tr A) (i : 𝕀) → Tr A [ i = 0 ↦ x | i = 1 ↦ y ]
  suc : ℕ → ℕ
  sup : (ℕ → Tree) → Tree
  t : (m : ℕ) (hh : Foo m → Foo m → Foo m) (x : Foo m) (v : Vec ℕ m) (w : ent (toPr m ({lets}hh z12 z12)) c) → ent a c
  t m hh x (cons k y u) w = kk a
  t m hh x nil w = kk a
  two-clauses (suc m) = kk _
  two-clauses : (n : ℕ) → ent ({goal}) c
  two-clauses zero = kk _
  w : (tt : Unit {0}) → W
  w : U → W
  written-out (suc m) = kk ({goal})
  written-out : (n : ℕ) → ent ({goal}) c
  written-out zero = kk ({goal})
  zero : ℕ
  → Box ℕ (elim s as (λ m. ℕ) [ zero ↦ zero | suc k ↦ k ])
  → Box ℕ (plus (elim (f zero) as (λ k w. ℕ) [ nil ↦ zero | cons k a (w → h) ↦ suc h ]) zero)
  → Box ℕ (plus (elim (f zero) as (λ k w. ℕ) [ nil ↦ zero | cons k a (w → h) ↦ suc h ]) zero)
  → Box ℕ (plus (len A (plus n m) (f zero)) zero)
  → Box ℕ (plus (len' A (plus n m) (f zero)) zero)
  → Prim.Path (elim m as (λ k. Type 0) [ zero ↦ ℕ | suc n ↦ ℕ → ℕ ]) x x
"
"
"
"
"
"
",
",
",
",
",
",
",
",
",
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
#[track_caller]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! An eliminator that no call stands for is printed as one writes it, `elim e as P [ … ]`, and such an `elim` states its type.
//! Each text here is read, printed, and the print is the text.
/// [`from_core_text`], where `core` is read before `t` and `surface` before the print. If they declare a `g`, the copier is told that its first position is implicit, `{l}`,
/// `elim`. A function by clauses at an indexed family takes the index's equation, so its stuck call is another term: `b'` is refused.
/// `let`s kept, clause 1 could "not be stated as an equation over its pattern variables".)
/// `let`s, once it is too large to write as a tree. As a tree, thirty doublings would not fit in a task's steps, and at sixteen the elaborator and the
/// `much`: 64 unlike leaves, doubled twelve times by `let`s. `little`: 1,280 unlike leaves, four of which stand at two places as one part.
/// `p : binders → goal`, `p = ?` under its binders' names: the one goal as antt prints it. Nothing is refused.
/// `Prim.Path`, in `b` the universe of an outer `elim`'s motive. antt prints terms of both kinds. The other three were
/// A case that is no λ at all, here a variable: the pattern names the field and its hypothesis, and the variable is applied to both.
/// a constructor of the field's own type, with which `w k' ↦ eat k'` would be a nested match.
/// A hypothesis that the body does not mention is not named. An infinitary field has one too.
/// A path constructor's case at a field of an empty type, whose body is a path that the field's `elim` with no case gives, applied to the case's dimension: it is
/// A path constructor's case whose body is itself a path: the method is one run of abstractions over dimensions, of which the pattern names the
/// A private function that another module's goal comes to is shown unfolded, if antt reads the text. So too where it matches at an index that is a
/// A recursive call under such `let`s. Their values name the clause's variables, for which the compiler substitutes, so it must not hide them behind names.
/// admitted before, and their inner `elim`, which has no motive of its own, needs the universe from outside. In `c` a metavariable stands in the
/// An `elim` with no motive written makes its motive from the goal. A goal whose parts are shared in memory is written into the motive with its sharing kept, by
/// An eliminator that is not applied as far as what it eliminates is written as the function of all that it lacks: first its last case, then, with no argument at all, its
/// another context or to close something over the context; a large type keeps its sharing at each. At sixteen doublings the first of these took 44 million
/// antt writes neither an `out_s` nor a face's proof, so what it prints can have a scrutinee of a cubical subtype, or one that is a partial element. It is
/// As trees, thirty doublings would not fit in a task's steps.
/// At a path type, applied to a dimension: the motive is written, so the text fixes the type, and the boundary is left out.
/// be solved before the motive is read: `d` by reading the scrutinee; `e` has an implicit argument of the unit type beside it.
/// constructor, so that its eliminator takes the index's equation. The print is read again where the goal's own type is expected, so the two convert.
/// definition of the type `ty`, and nothing is refused. (A written `elim` elaborates to an eliminator at all its arguments whose every case binds all that its pattern names.)
/// Each `let` decides on the one before it, so the type of what it matches on names that `let`, whose value is a stuck eliminator. The compiler of matches names
/// elaboration and 18 million kernel steps, and at twenty all of them met the limit.
/// expected type, and the `elim` waits until the second argument tells `A`. In `d` and `e` the level is open when the `elim` is reached, and is to
/// first. The rest is the body's, and is written `λ k.` as any other is.
/// In a pattern a name that means an item is read as a constructor. So a case's binder is not spelled like one: `k` is taken by the context, and `k'` is
/// In parentheses where it is applied, and bare as a case's or a λ's body.
/// it). A plain `elim` on one sort gives the others the motive `Unit` and the cases `record {}`: the print leaves those out again.
/// kernel took six million steps each.
/// motive and both cases too.
/// Neither the scrutinee nor the motive is read twice: a hole in either is one goal.
/// Over a signature of several sorts the display writes `as P Q`, a motive for each sort, and the cases of every sort (it is read as the display writes
/// printed as it was written.
/// read: they are put in.
/// So too a function by clauses. The clause compiler reads a goal, and each hypothesis's type, back at some twenty places, to evaluate it again in
/// So with two dimensions.
/// solved a variable: `hh : Foo m → …`, and `nil` solves `m`. A clause's plan may name no solved variable, so such a type is written out, as it always was. (With the
/// the `let`s where it looks at such a type.
/// The body of `t : ty`, `t = body`, read from core text after the natural numbers, as the surface syntax writes it. The print is then checked as the body of a surface
/// The call that an eliminator was compiled from comes first.
/// The motive of an `elim` at a large goal is no larger than the goal as it is written, whether it shares much or little.
/// The nodes of the body of `name`, each once.
/// The prelude's names are open everywhere: `tt` is `Unit`'s constructor.
/// The reader that keeps what is shared types each `let` by the context's binders. Where the patterns are read, a binder's type dates from before a later pattern
/// The type that antt works out for a `let` with no type, a name of its pattern, an updated record and an argument of a printed blank keeps its sharing too.
/// was compiled to the same one. Also at a scrutinee that is no variable, whose type's index is none either: in `b` it converts with a function whose body is that
/// What is written comes back as it was written.
/// What the case is applied to is written as the case's own positions ask: `g` takes its first argument implicitly, so a plain `g l x` would be read as `g {l = _} l x`.
/// Where the type that is expected of an `elim` with its motive written lacks a level, the type that the `elim` states gives it: in `a` the level of
/// which core text cannot say.
/// With its motive written an `elim` states its type, so it may be applied. What is read is the eliminator: in `a` it converts with the function by clauses that
/// Without its motive, or without its scrutinee, it is still only checked.
a i s x = x
a m x = λ i. x
a n m x = x
abbrev len : (A : Type 0) (n : ℕ) → Vec A n → ℕ
abbrev len' : (A : Type 0) (n : ℕ) → Vec A n → ℕ
abbrev plus : ℕ → ℕ → ℕ
b : (A : Type 0) (n : ℕ) (v : Vec A n) → ℕ
b : (A : Type 0) (n m : ℕ) (f : ℕ → Vec A (plus n m))
b : (i : 𝕀) (s : ℕ [ i = 0 ↦ zero ]) → ℕ
b A n m f x = x
b A n v =
b i s = elim s [ zero ↦ zero | suc k ↦ k ]
b' : (A : Type 0) (n m : ℕ) (f : ℕ → Vec A (plus n m))
b' A n m f x = x
beside x y = zero
beside {ℓ} : {A : Type ℓ} → A → Type ℓ → ℕ
both : (e : Ev) → Box ℕ (elim e as (λ _. ℕ) (λ _. ℕ) [ ez ↦ zero | es (o → h) ↦ h | os (e' → h) ↦ suc h ])
both e = ?
c : (i : 𝕀) (p : [ i = 0 ] → ℕ) → [ i = 0 ] → ℕ
c : (n : ℕ) → ℕ
c : ℕ → ℕ
c i p = elim p as (λ m. ℕ) [ zero ↦ zero | suc k ↦ k ]
c n = let r = elim n as (λ x. ℕ) [ zero ↦ zero | suc j ↦ j ] in r
c y = pick (elim zero as (λ k. elim k [ zero ↦ ℕ | suc n ↦ ℕ ]) [ zero ↦ zero | suc n ↦ zero ]) y
const PRE: &str = "\
d : ℕ
d = over (λ x. elim (toZ x) as (λ k. elim zero [ zero ↦ Type 0 | suc n ↦ Type 0 ]) [ zero ↦ ℕ | suc n ↦ ℕ ])
d n = let r = elim n [ zero ↦ zero | suc j ↦ j ] in r
data At (u : Prim.Unit {0}) : Type 0 where
data Box (A : Type 0) : A → Type 0 where
data Empty : Type 0 where
data IVec (A : Type 0) : ℕ → Type 0 where
data Sq (A : Type 0) : Type 0 where
data Sus (A : Type 0) : Type 0 where
data S¹ : Type 0 where
data Tr (A : Type 0) : Type 0 where
data Tree : Type 0 where
data Vec (A : Type 0) : ℕ → Type 0 where
data W : Type 0 where
data ℕ : Type 0 where
e : ℕ
e = beside here (elim zero as (λ k. elim k [ zero ↦ Type 0 | suc n ↦ Type 0 ]) [ zero ↦ ℕ | suc n ↦ ℕ ])
eat : U → ℕ
eat u = zero
fn a_call_is_still_shown_as_the_call() {
fn a_call_under_a_chain_of_lets_is_served_at_their_values() {
fn a_case_is_applied_as_its_implicit_positions_ask() {
fn a_case_that_is_a_variable_is_applied_to_all_that_its_pattern_names() {
fn a_cases_binder_is_not_spelled_like_an_item() {
fn a_cases_binder_is_not_spelled_like_an_item_of_the_prelude() {
fn a_chain_of_lets_that_each_match_on_a_decision_writes_no_tree() {
fn a_data_type_with_no_constructor_has_no_case() {
fn a_hole_in_the_scrutinee_or_the_motive_is_one_goal() {
fn a_hypothesis_is_named_where_it_is_used() {
fn a_let_with_no_type_writes_no_tree() {
fn a_mutual_family_is_written_with_a_motive_for_each_sort() {
fn a_path_case_whose_body_is_a_path_from_an_empty_field_is_applied_to_its_dimension() {
fn a_path_case_whose_body_is_a_square_from_an_empty_field_is_applied_to_both_dimensions() {
fn a_path_cases_body_that_is_a_path_is_written_with_a_lambda() {
fn a_path_constructors_dimensions_follow_its_fields() {
fn a_private_function_that_matches_at_a_constructor_index_is_shown_unfolded() {
fn a_scrutinee_of_a_subtype_leaves_it() {
fn a_shared_part_whose_type_names_a_solved_variable_is_written_out() {
fn a_written_elim_is_printed_as_it_was_written() {
fn an_elim_at_a_goal_whose_parts_are_shared_writes_no_tree() {
fn an_elim_with_its_motive_determines_the_type_that_is_expected_of_it() {
fn an_elim_with_its_motive_states_its_type() {
fn an_elim_without_its_motive_is_still_only_checked() {
fn an_eliminator_that_lacks_a_case_or_its_motive_is_written_under_binders_for_them() {
fn an_implicit_field_is_given_by_its_name() {
fn applied_to_a_dimension_it_carries_no_boundary() {
fn check(text: &str) -> Checked {
fn clauses_at_types_whose_parts_are_shared_write_no_tree() {
fn comes_back(binders: &str, names: &str, goal: &str) {
fn from_core_text(ty: &str, body: &str) -> String {
fn from_core_text_after(core: &str, surface: &str, ty: &str, body: &str) -> String {
fn it_stands_in_parentheses_where_it_is_applied() {
fn nodes_of(c: &Checked, name: &str) -> usize {
fn printed(binders: &str, names: &str, goal: &str) -> String {
fn the_motive_at_a_large_goal_keeps_its_sharing() {
g f m = (elim (f ?) as (λ x. ℕ → ℕ) [ zero ↦ λ k. k | suc j ↦ λ k. j ]) m
h : (n m : ℕ) → ℕ
h n m = (elim n as (λ x. ℕ → ?) [ zero ↦ λ k. k | suc j ↦ λ k. j ]) m
here : {u : Prim.Unit {0}} → At u
here = mk
len A n (cons k a v) = suc (len A k v)
len A n nil = zero
len' A n v = elim v as (λ k w. ℕ) [ nil ↦ zero | cons k a (w → h) ↦ suc h ]
m : (e : Ev) → Box ℕ (elim e [ ez ↦ zero | es o ↦ zero ])
m e = ?
mod _ (Pr : Type 0) (ent : Pr → Type 0) (sep : Pr → Pr → Pr) (kk : (P : Pr) → ent P) (rr : (P : Pr) → R Pr P) where
over f = zero
over {ℓ} : {A : Type ℓ} → (A → Type ℓ) → ℕ
p : (k : ℕ) (v : W) → Box ℕ (elim v as (λ m. ℕ) [ w k ↦ eat k ])
p : (v : W) → Box ℕ (elim v as (λ m. ℕ) [ w _ ↦ zero ])
p k v = ?
p v = ?
pick : {A : Type 0} → A → A → ℕ
pick x y = zero
plus (suc j) k = suc (plus j k)
plus zero k = k
toZ : ℕ → ℕ
toZ n = zero
use crate::elab::error::ElabErrorKind as EK;
use crate::session::{CheckOptions, Checked, MemoryModules, check_with};
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
