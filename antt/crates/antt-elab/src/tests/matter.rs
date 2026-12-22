































                    ..CheckOptions::on(stack)
                    allow_holes: true,
                    out.push((whole.to_string(), item.module().map(str::to_string)));
                "A",
                "B",
                "from N use ℕ, zero, suc\n\nunfoldable mutual\n  pub f : ℕ → ℕ\n  f zero = zero\n  f (suc m) = a m\n  pub a : ℕ → ℕ\n  a zero = zero\n  a (suc m) = f m\n",
                "from N use ℕ, zero, suc\n\nunfoldable mutual\n  pub f : ℕ → ℕ\n  f zero = zero\n  f (suc m) = a' m\n  pub a' : ℕ → ℕ\n  a' zero = zero\n  a' (suc m) = f m\n",
                "N",
                "pub data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n",
                ..
                ..CheckOptions::on(stack)
                allow_holes: true,
                at.start as usize,
                blank.find("t _").expect("the clause") + 2
                CheckOptions {
                if let Some(whole) = item.whole() {
                intersected: true,
                text,
                why: WhyDropped::NothingWaits
                }
                },
            ")".repeat(40)
            ")".repeat(40)
            "a_cube_and_lines": null,
            "actual": {"term": 1},
            "code": "type-of-a-term",
            "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\ndata P : ℕ → Type 0 where\n  p : (n : ℕ) → P n\n\nm : ℕ\nm = ?\n\nt : P m → P zero\nt x = x\n",
            "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\ndata V2 : ℕ → ℕ → Type 0 where\n  v2 : (a b : ℕ) → V2 a b\n\nc : ℕ\nc = zero\n\nabbrev m : ℕ\nm = ?\n\nabbrev t : V2 c m → V2 zero zero\nt x = x\n"
            "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\ndata Vec (A : Type 0) : ℕ → Type 0 where\n  vnil : Vec A zero\n  vcons : {n : ℕ} → A → Vec A n → Vec A (suc n)\n\ndata M (A : Type 0) : Type 0 where\n  ret : A → M A\n\nabbrev ◌>>=◌ : {A B : Type 0} → M A → (A → M B) → M B\n◌>>=◌ (ret a) f = f a\n\nabbrev get : ℕ → M ℕ\nget n = ret n\n\nabbrev th : (n : ℕ) → Vec ℕ n → ℕ\nth n v = n\n\nabbrev t : Vec ℕ zero → M ℕ\nt v = do ret (th (← get zero) v)\n",
            "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\ndata Vec (A : Type 0) : ℕ → Type 0 where\n  vnil : Vec A zero\n  vcons : {n : ℕ} → A → Vec A n → Vec A (suc n)\n\ndata V2 : ℕ → ℕ → Type 0 where\n  v2 : (a b : ℕ) → V2 a b\n\nabbrev m : ℕ\nm = ?\n\nabbrev k : (a b : ℕ) → Vec ℕ a → V2 a m → V2 b zero → ℕ\nk a b v x y = a\n\nabbrev t : {n : ℕ} → Vec ℕ n → V2 zero zero → ℕ\nt v w = k _ _ v w w\n"
            "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\ndata W : ℕ → Type 0 where\n  w0 : (n : ℕ) → W n\n\ninfixl 6 ◌⊕◌\n◌⊕◌ : (x : ℕ) → W x → ℕ\nx ⊕ w = x\n\nt : W zero → ℕ → ℕ\nt v = (◌⊕ v)\n",
            "expected": {"term": 0},
            "GivenByAnAction",
            "PlaceOfASection",
            "Prim.Native.Nat.min.zero.@where.go",
            "quoted_so_far": false,
            "reason": [],
            "record R (A : Type 0) : Type 0 where\n  f : A\n\ninfixr 5 ◌⊠◌\nrecord ◌⊠◌ (A B : Type 0) : Type 0 where\n  l : A\n  r : B\n\ndata T : Type 0 where\n  leaf : T\n  node : {field} → T\n"
            "{field}"
            "{matter:?}"
            "{}{inmost}{}",
            "{}{inmost}{}",
            && said.contains("`a` (found)"),
            && said.contains("`b` (expected)")
            &*print(actual),
            &*print(expected),
            &entry,
            &found,
            &mut crate::session::MemoryModules(modules),
            (
            (
            (
            ("A", &plain(&["a", "a'"])),
            ("B", &plain(&["b", "b'"])),
            ("cons", Some("scratch.T.cons"))
            ("M", "pub data 𝔹 : Type 0 where\n  true : 𝔹\n  false : 𝔹\n"),
            ("N", N),
            ("N", N),
            ("nil", Some("scratch.T.nil")),
            (d.errors[0].message.matter()).unwrap_or_else(|| panic!("{}", d.errors[0].words()));
            (named.spelled(), named.whole()),
            (Some("A"), vec!["A.a'".to_string(), "A.a".to_string()]),
            (Some("A.f"), vec!["A.f".to_string(), "A.a".to_string()]),
            (Some("B"), vec!["B.b'".to_string(), "B.b".to_string()]),
            (Some("B.f"), vec!["B.f".to_string(), "B.a'".to_string()]),
            (spelled, Some(whole)),
            )
            ),
            ),
            ),
            );
            *a_cube_and_lines,
            *quoted_so_far
            ..
            .as_array()
            .collect()
            .contains("`m` stands by its signature alone"),
            .contains("expected type `ℕ`, but this has type `𝔹`"),
            .errors[0];
            .expect("declared")
            .expect("declared");
            .expect("declared");
            .find(|d| d.name == "bad")
            .find(|d| d.name == declaration)
            .find(|d| d.name == name)
            .is_some_and(|all| all.len() == old_entries),
            .map(|item| item.whole().expect("known").to_string())
            .starts_with("as printed, the two types differ only where"),
            .words()
            [crate::matter::Added::WhereTheSidesDiffer { .. }, ..]
            _ => None,
            _ => {}
            a_trial_unfolds,
            added,
            Added::HintsOnUnfoldingDropped {
            around: Around::Record { named },
            assert_eq!(
            assert_eq!(&blank[at.start as usize..at.end as usize], "_");
            barred,
            check_file_with(
            CheckOptions {
            CheckOptions::on(stack),
            Clause::NotInScope { variables } => Some(variables),
            constructors,
            crate::matter::Data::Many(items) => items.into_iter().for_each(|item| names(item, out)),
            crate::matter::Data::Name(item) => {
            crate::matter::Data::Shaped(shaped) => shaped.fields(&mut |_, field| names(field, out)),
            crate::session::TEXT_MODULE,
            declared.0.len(),
            declared.0[0].spelled(),
            declared.0[0].whole()
            e.message.added(),
            format!("({long} ").repeat(40),
            format!("({long} ").repeat(40),
            in_a_body,
            Internal::ImportedModuleStoppedOnAFaultOfAntt { refusal } => refusal.clone(),
            laws,
            let at = at.at();
            matches!(matter, Matter::ConstructorOfWrongType(f) if matches!(**f, Wrong::OfAnotherDataType { .. })),
            may_be_unfolded,
            message.added().first(),
            named,
            native,
            other => panic!("{other:?}"),
            panic!("no matter: {}", bad.errors[0].words())
            panic!("no matter: {}", e.words())
            panic!("no matter: {}", t.errors[0].words())
            panic!("no matter: {}", t.errors[0].words())
            panic!("{clauses:?}")
            panic!("{finding:?}")
            panic!("{finding:?}")
            panic!("{finding:?}")
            panic!("{}", e.words())
            Solvers::OutOfScope {
            Some("Prim.Native.Nat.min"),
            Some(Added::WhereTheSidesDifferFurtherOn { .. })
            }
            }
            }
            },
         abbrev at : (A : Type 0) → A → Ty\nat A a = base\n\n\
         data P : Ty → Type 0 where\n  p : P base\n\ndata Two (A B : Type 0) : Type 0 where\n  two : A → B → Two A B\n\n\
         fewer : Ty → List Ty → Ty\nfewer B G = (λ (x : _). at (search (Ty)) (lcons B x)) G\n\n\
         indexed : Ty → List Ty → Ty\nindexed B G = (λ (x : _). at (search (P base)) (lcons B x)) G\n",
         more : Ty → List Ty → Ty\nmore B G = (λ (x : _). at (search (Two Ty Ty)) (lcons B x)) G\n\n\
        !constructors.is_empty() && constructors.iter().all(|c| c["module"] == "scratch.T"),
        !listed.is_empty() && listed.len() < 1000,
        "data Dec (A : Type 0) : Type 0 where\n  ok : Dec A\n\ndata ℕ : Type 0 where\n  zero : ℕ\n\nt : Dec ℕ\nt = yes\n",
        "data P : 𝔹 → Type 0 where\n  mk : (b : 𝔹) → P b\n\n{sealed}x : ℕ × 𝔹 → K 𝔹 ({all}) × 𝔹\nx n = n\n"
        "data T : Type 0 where\n  a : T\n  b : T\n  {long} : T → T\n\ndata Q : T → Type 0 where\n  q : (x : T) → Q x\n\nt : Q {} → Q {}\nt x = x\n",
        "data T : Type 0 where\n  a : T\n  b : T\n  «x`y» : T\n  {long} : T → T\n\ndata W : T → T → Type 0 where\n  w : (x y : T) → W x y\n\nt : W a {0} → W b {0}\nt x = x\n",
        "data Ty : Type 0 where\n  base : Ty\n\ndata List (A : Type 0) : Type 0 where\n  lcons : A → List A → List A\n\n\
        "data W (A : Type 0) : Type 0 where\n{constructors}\ndata T : Type 0 where\n  leaf : T\n  node : W T → T\n"
        "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\nabbrev one : ℕ\none = suc zero\n\nabbrev two : ℕ\ntwo = suc one\n\ndata P : ℕ → Type 0 where\n  p : P one\n\nt : P two\nt = p\n",
        "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\ndata AFamilyOverTwoNaturalNumbersWithAVeryLongName : ℕ → ℕ → Type 0 where\n  mk : (n m : ℕ) → AFamilyOverTwoNaturalNumbersWithAVeryLongName n m\n\nabbrev takes : (n : ℕ) → AFamilyOverTwoNaturalNumbersWithAVeryLongName (suc (suc n)) (suc n) → ℕ\ntakes n p = zero\n\nabbrev only : (n : ℕ) → AFamilyOverTwoNaturalNumbersWithAVeryLongName (suc (suc n)) n → ℕ\nonly n p = takes n p\n",
        "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\ndata P : ℕ → Type 0 where\n  mk : (n : ℕ) → P n\n\nabbrev idP : (n : ℕ) → P n\nidP n = mk n\n\nabbrev both3 : {n : ℕ} → P n → P n → P n → ℕ\nboth3 p q r = zero\n\nabbrev hole : {n : ℕ} → P n\nhole {n} = mk n\n\nabbrev ap2 : (ℕ → ℕ → ℕ) → ℕ\nap2 g = g zero zero\n\nabbrev t : ℕ\nt = let g : (a : ℕ) → P _ = λ a. hole in ap2 (λ u v. both3 (g u) (g v) (idP u))\n",
        "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\ndata P : ℕ → Type 0 where\n  mk : (n : ℕ) → P n\n\ndata R : ℕ → Type 0 where\n  mkR : (n : ℕ) → R n\n\nabbrev idP : (n : ℕ) → P n\nidP n = mk n\n\nabbrev top : {j : ℕ} → ((x : ℕ) → R j → ℕ) → ℕ\ntop f = zero\n\nabbrev mid : {k : ℕ} → ((y : ℕ) → R k → ℕ) → ℕ\nmid f = zero\n\nabbrev low2 : {n : ℕ} → R (suc n) → R (suc n) → P n → ℕ\nlow2 r s p = zero\n\nabbrev t : ℕ\nt = top (λ x r. mid (λ y s. low2 s r (idP y)))\n",
        "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\ndata P : ℕ → Type 0 where\n  p : (n : ℕ) → P n\n\nabbrev one : ℕ\none = suc zero\n\nabbrev two : ℕ\ntwo = suc one\n\nt : P one → P two\nt x = x\n",
        "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\ndata P : ℕ → Type 0 where\n  p : (n : ℕ) → P n\n\ntwo : ℕ\ntwo = suc (suc zero)\n\nwants : P (suc zero) → ℕ\nwants x = zero\n\nt : P two → ℕ\nt x = wants x\n",
        "data 𝔹 : Type 0 where\n  true : 𝔹\n  false : 𝔹\n\nabbrev T : 𝔹 → Type 0\nT true = 𝔹\nT false = 𝔹 → 𝔹\n\naxiom any : {A : Type 0} → A → A\n\nx : T true\nx = any\n",
        "data 𝔹 : Type 0 where\n  true : 𝔹\n  false : 𝔹\n\ndata ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\nT : 𝔹 → Type 0\nT true = 𝔹\nT false = ℕ\n\nx : ℕ → T false\nx n = n\n",
        "field-not-of-the-form"
        "from N use ℕ, zero, V2\n\nbad : V2 (A.f zero) (B.f zero) → V2 zero zero\nbad x = x\n",
        "from N use ℕ, zero, V6\nfrom A use a, a'\nfrom B use b, b'\n\nbad : V6 a' a b b' zero zero → V6 zero zero zero zero zero zero\nbad x = x\n",
        "from N use ℕ, zero\nfrom M use 𝔹, true\n\ndata Own : Type 0 where\n  own : Own\n\na : 𝔹\na = zero\n\nb : ℕ\nb = true\n\nc : ℕ\nc = own\n",
        "imported-module-stopped-on-a-fault-of-antt"
        "{:?}",
        "{:?}",
        "{:?}",
        "{:?}",
        "{:?}",
        "{:?}",
        "{:?}",
        "{:?}",
        "{constructors:?}"
        "{found:?}"
        "{found:?}"
        "{own:?}"
        "{within}"
        "{within}"
        "{}",
        "{}",
        "{}",
        "{}",
        "{}",
        "{}",
        "{}",
        "{}",
        "{}",
        "{}",
        "{}",
        "{}: {:?}",
        &[
        &[
        &[
        (
        (
        (
        (
        (
        ("(T ⊠ T)", "◌⊠◌", "scratch.T.◌⊠◌"),
        ("fewer", "Ty"),
        ("indexed", "P base"),
        ("List", Some("scratch.T.List"), false)
        ("m", Some("scratch.T.m"), false)
        ("more", "Two Ty Ty"),
        ("nested-recursion", e.kind.clone())
        ("P 2", "P 1")
        ("Prim", None),
        ("Prim.Axiom.Lem", Some("Prim.Axiom")),
        ("Prim.Dec", Some("Prim")),
        ("Prim.Dec.elim", Some("Prim")),
        ("Prim.Derive.refl", Some("Prim.Derive")),
        ("Prim.Native.Nat.min", Some("Prim.Native.Nat")),
        ("Prim.Native.Nat.min.1", Some("Prim.Native.Nat.min")),
        ("Prim.Native.Nat.min.@1", Some("Prim.Native.Nat")),
        ("Prim.Native.Nat.min.@unfold-1", Some("Prim.Native.Nat")),
        ("Prim.Native.Nat.min.@where.go", Some("Prim.Native.Nat")),
        ("Prim.Native.Nat.min.zero", Some("Prim.Native.Nat.min")),
        ("Prim.Native.Nat.R.field", Some("Prim.Native.Nat")),
        ("Prim.Native.Nat.◌+◌", Some("Prim.Native.Nat")),
        ("R T", "R", "scratch.T.R"),
        ("two", Some("scratch.T.two"), 0)
        ("ℕ", "𝔹", None, false)
        (&*spelled(&one.term), &*spelled(&other.term)),
        (&one.is, &other.is),
        (&serde_json::json!("ℕ"), &serde_json::json!("𝔹"))
        (&SideIs::OfTheConstructor, &SideIs::OfTheExpectedType)
        (&written["terms"][0]["text"], &written["terms"][1]["text"]),
        (1, "T", None)
        (blank, "BoundAsABlank"),
        (e.message.added().iter()).any(|added| matches!(
        (e.message.found().iter()).any(|part| matches!(part, crate::message::Part::ToDo(_))),
        (items.iter())
        (m.since(), m.changed_by()),
        (m.spelled(), m.whole(), m.is_out_of_reach()),
        (matter.code(), matter.kind()),
        (named.spelled(), named.whole(), named.is_out_of_reach()),
        (old.span, &old.related, &old.sides)
        (reason.0.iter()).any(|clause| matches!(clause, Clause::DoNotUnfold { .. }))
        (Since::SaysMore, &[Door::Append][..])
        (told.span, &told.related, &told.sides),
        (two.named.spelled(), two.named.whole(), two.block.len()),
        )
        )
        )
        )
        )),
        )),
        )),
        ),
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
        ..
        ..
        ..
        ..
        .as_array()
        .as_array()
        .collect();
        .collect();
        .collect();
        .collect();
        .collect();
        .expect("a list");
        .expect("a list");
        .expect("declared");
        .find(|d| d.name == "only")
        .map(|(name, text)| (name.to_string(), text.to_string()))
        .map(|c| (c.spelled(), c.whole()))
        .map(|k| format!("{0} : 𝔹\n{0} = true\n\n", name(k)))
        .map(|one| (one.module.whole(), wholes(&one.definitions)))
        .map(|one| (one.named.whole(), wholes(&one.block)))
        [
        [
        [
        ["StandBySignature", "DoNotUnfold"]
        ["WhatIsShown", "NotInScope", "StandBySignature"]
        ]
        ]
        ]
        ],
        ],
        ],
        _ => None,
        _ => None,
        _ => panic!("no matter of Internal's"),
        a_cube_and_lines,
        a_cube_and_lines,
        a_cube_and_lines,
        a_trial_unfolds,
        a_trial_unfolds,
        actual,
        actual,
        actual,
        actual: expected,
        actual_further,
        Added::TheLineOfATrialThatPassed { line } => Some(line),
        around: Around::Data {
        around: Around::Data { constructors, .. },
        assert!(
        assert!(crate::message::LOOKS_WITH_AN_ADDITION.load(Relaxed) > before);
        assert!(e.words().contains(&both), "{}", e.words());
        assert_eq!(
        assert_eq!(code, Some("type-of-a-term"), "{}", e.words());
        assert_eq!(crate::matter::Shaped::variant(one), wanted);
        assert_eq!(found, module, "{whole}");
        barred,
        barred,
        c.stopped.as_ref().map(|e| e.words().into_owned())
        c.stopped.is_none(),
        check_file_with(
        Clause::DoNotUnfold {
        clauses.iter().map(crate::matter::Shaped::variant).collect()
        compared: Compared::Indices,
        compared: Compared::Types,
        crate::elab::error::ElabError::new(x.errors[0].kind.clone(), x.errors[0].span, "words");
        crate::matter::reason::Clause::StandBySignature { definitions, .. } => Some(definitions),
        crate::matter::ShownTerm::Term(t) => crate::message::antt_syntax::term(t),
        crate::message::antt_syntax::part(&term.part()).to_string()
        crate::message::antt_syntax::part(&term.part()).to_string()
        crate::session::check_with(
        declared,
        e.message.added()
        e.message.added()
        e.message.changed_by()
        e.message.changed_by()
        e.message.changed_by()
        e.message.found()
        e.message.matter().expect("above").code(),
        e.message.since(),
        e.message.since(),
        e.message.since(),
        e.told_anew(|refusal| Internal::ImportedModuleStoppedOnAFaultOfAntt { refusal })
        e.words()
        e.words()
        e.words()
        e.words()
        e.words()
        e.words()
        e.words()
        e.words(),
        ElabError::of_checked(at, NotPositive::LeftOfAnArrow, || "other words".into())
        else {
        end -= 1;
        expected,
        expected,
        expected,
        expected: actual,
        expected_further,
        format!(
        format!(
        format!("from N use ℕ, zero\n\n{}", each.collect::<String>())
        format!("P {} × ({rest})", name(k))
        format!("{} two: ", crate::report::AS_PRINTED),
        forms(&reason(
        forms(&reason(
        found.expect("told").clone()
        hinted(&e) && !e.words().contains("does not unfold here"),
        hinted(&e) && e.words().contains("does not unfold here"),
        if let Unnamed::BoundAsABlank { at, .. } = one {
        in_the_report(&twice)["matter"]["refusal"]["matter"],
        inner.message().matter().map(Matter::code),
        laws,
        let [one] = variables.expect("told").as_slice() else {
        let _ = e.words();
        let bad = (c.decls.iter())
        let before = crate::message::LOOKS_WITH_AN_ADDITION.load(Relaxed);
        let both = format!("expected type `{given}`, but this has type `List Ty`");
        let c = antt_terms::with_large_stack(move |stack| {
        let c = check(Box::leak(format!("{HEAD}{rest}").into_boxed_str()));
        let c = check(Box::leak(text.into_boxed_str()));
        let clauses = reason(text);
        let code = e.message.matter().map(|matter| matter.code());
        let d = (c.decls.iter())
        let e = &(c.decls.iter())
        let each = (names.iter()).map(|n| format!("pub {n} : ℕ\n{n} = zero\n\n"));
        let found = (reason.0.iter()).find(|clause| matches!(clause, Clause::DoNotUnfold { .. }));
        let found = crate::session::builtin_module_of(whole, &["Prim.Native.Nat.min"]);
        let matter =
        let Mismatch::OfATerm { reason, .. } = &**finding else {
        let Mismatch::OfATerm { reason, .. } = &**finding else {
        let Mismatch::OfATerm { reason, .. } = &**finding else {
        let mut out = Vec::new();
        let Nested::InsideAnotherType {
        let Some(Matter::NestedRecursion(finding)) = t.errors[0].message.matter() else {
        let Some(Matter::TypeMismatch(finding)) = bad.errors[0].message.matter() else {
        let Some(Matter::TypeMismatch(finding)) = e.message.matter() else {
        let Some(Matter::TypeMismatch(finding)) = t.errors[0].message.matter() else {
        let t = (c.decls.iter()).find(|d| d.name == "T").expect("declared");
        let t = (c.decls.iter()).find(|d| d.name == "t").expect("declared");
        let text = format!(
        let variables = (clauses.iter()).find_map(|clause| match clause {
        let x = (c.decls.iter()).find(|d| d.name == "x").expect("declared");
        listed.len()
        match datum.data() {
        matches!(
        matches!(
        matches!(
        matches!(&found, Solvers::OutOfScope { seen_also_by, intersected: false, .. } if seen_also_by.len() == 2),
        matches!(e.message.matter(), Some(Matter::TypeMismatch(_))),
        matches!(m.matter(), Some(Matter::NotStrictlyPositive(f)) if **f == NotPositive::LeftOfAnArrow)
        matter.fields(&mut |_, field| names(field, &mut out));
        may_be_unfolded,
        may_be_unfolded,
        message.changed_by()
        message.changed_by()
        message.matter().map(|matter| matter.code()),
        message.since(),
        native,
        native_laws(["Prim.Native.Nat.div", "Prim.Native.Text.length"]),
        native_laws(["Prim.Native.Nat.◌+◌", "Prim.Native.Nat.div"]),
        native_laws(["Prim.Native.Text.length"]),
        NativeLaws::OfItsModule
        NativeLaws::OfTheNumbers
        NativeLaws::UnaryClauses
        nest("a"),
        nest("b")
        nest("«x`y»")
        of_each,
        one,
        one,
        other => panic!("{other:?}"),
        other => panic!("{other:?}"),
        other,
        other,
        out
        own.contains(&of(crate::session::TEXT_MODULE, "Own")),
        panic!("no matter")
        panic!("no matter")
        panic!("no matter: {}", e.words())
        panic!("no matter: {}", e.words())
        panic!("no matter: {}", e.words())
        panic!("no matter: {}", t.errors[0].words())
        panic!("no matter: {}", t.errors[0].words())
        panic!("{:?}", e.message.added())
        panic!("{:?}", message.changed_by())
        panic!("{:?}: {}", message.added(), t.errors[0].words())
        panic!("{:?}: {}", message.added(), t.errors[0].words())
        panic!("{:?}: {}", x.errors[0].message.added(), x.errors[0].words())
        panic!("{finding:?}")
        panic!("{finding:?}")
        panic!("{finding:?}")
        panic!("{finding:?}")
        panic!("{finding:?}")
        panic!("{finding:?}")
        panic!("{may_be_unfolded:?}")
        panic!("{reason:?}")
        panic!("{reason:?}")
        panic!("{}", t.errors[0].words())
        preview_of(&said)
        quoted_so_far,
        quoted_so_far,
        quoted_so_far,
        reason,
        reason,
        reason,
        reason.0.clone()
        said.contains("; as printed, ")
        serde_json::json!([at.start, at.end])
        serde_json::json!({
        serde_json::json!({"spelled": "List", "whole": "scratch.T.List", "module": "scratch.T"})
        serde_json::Value::Null
        Since::SaysMore,
        Since::Whole,
        Since::Whole,
        Since::Whole,
        Some("index-of-a-constructor")
        Some("type-of-a-term")
        Some(Clause::WhyDifferent { why }) => (**why).clone(),
        Some(Matter::Internal(finding)) => match &**finding {
        String::new(),
        t.errors[0]
        t.errors[0].words()
        t.errors[0].words()
        t.errors[0].words()
        t.errors[0].words().contains("`two` does not unfold here"),
        t.errors[0].words().starts_with("as printed, "),
        told,
        told,
        told,
        unreachable!()
        unreachable!()
        use std::sync::atomic::Ordering::Relaxed;
        within["added"]
        within["expected"]["term"].is_u64() && within["actual"]["term"].is_u64(),
        written,
        written["matter"],
        written["matter"]["added"]
        written["matter"]["around"]["named"],
        written["matter"]["code"],
        x.errors[0].clone()
        { added }.any(|entry| entry["form"] == "hints-on-unfolding-dropped"),
        }
        }
        } = &**finding
        })
        });
        });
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
        };
    &said[..end]
    (x.errors[0].message.added().last().expect("above")).apply(&mut emptied);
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
    // ("`f` and `a'`" comes before "`f` and `a`": an apostrophe sorts before a backtick)
    // (a message that was made of words)
    // (a mismatch with a hint that a trial bears out: so the old message has a matter, entries, and a part that leads the lines)
    // (a side that holds something undetermined is not computed: it is told as it is quoted, and the datum says so)
    // (and an ordinary one is not cut)
    // (and as the report writes it)
    // (and as the report writes it: the two are among the error's terms)
    // (and on a real text: the data type that declares `yes`)
    // (as they are quoted the two read alike; printed further they part, at `b` and `a`)
    // (both are long, so the pair at which conversion parts them leads)
    // (each name of the list has its module too)
    // (in a build that does not audit, nothing looks, and nothing panics)
    // (In the report the entry that takes the hint back is not what a long field crowds out of the key's budget: here the hint names 120 long names.)
    // (in the report: the old matter under the field, and its terms are among the error's own)
    // (of two short types there is nothing to say on where they differ as printed: nothing was added, and nothing is noted)
    // (replayed, it follows an emptied clause)
    // (spelled, so that the audit makes the message again of its matter and entries)
    // (spelled: so the audit makes the message again of its matter)
    // (the author's tokens, joined anew on one line: `Elab::source_of`)
    // (the budget is of text; the keys and brackets around it are some few times as much)
    // (the other form, the one pair in which two long normal forms differ: `tests::unlike`)
    // (the type as it is quoted shows `T`; computed, the two are `𝔹 × 𝔹` and `ℕ × 𝔹`, and no line helps)
    // (what a trial run adds to the line, in the order in which the walk over the terms meets them)
    // (which term stands at which label: the expected type has `b`, the text's has `a`. That the replay has them so too is held by the audit, since the error was spelled)
    // (with `T` unfolded the declaration is admitted)
    // (words that are no data were added: the key says so, and the matter stays)
    // a definition with holes, told among other clauses: after two that are text, and before another hint, each of the two a part of its own
    // a message of code that is not converted has none
    // and says the same as the converted one
    // nor does a call that was given nothing, or finds nothing to take out, mark anything
    // the plain reading of a message that shows no call is the reading: nothing has changed, and nothing is marked
    // TWICE: what the second holds has a matter that holds a message, so it is held with its words alone
    // two prunings, each for another metavariable's sake
    // two uses of one metavariable at different arguments had to be equal
    // what a nested action gave; the open place of a section; what the text binds as `_`
    // WHERE THE LONGER PRINTS SAY NOTHING, here for a name with a backtick further on, the clause is made of the two as they are quoted, the expected one first.
    ] = reason.0.as_slice()
    ] {
    ] {
    ] {
    ] {
    antt_terms::with_large_stack(move |stack| check_file_with(src, CheckOptions::on(stack)))
    antt_terms::with_large_stack(move |stack| {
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
    assert!(!e.reclassed());
    assert!(!e.reclassed());
    assert!(!told.reclassed());
    assert!(*in_a_body && native.is_empty() && laws.is_none() && barred.is_empty());
    assert!(a.contains(&of("N", "ℕ")), "{a:?}");
    assert!(b.contains(&of("M", "𝔹")), "{b:?}");
    assert!(barred.is_empty());
    assert!(e.message.added().is_empty(), "{:?}", e.message.added());
    assert!(e.message.matter().is_some());
    assert!(held(&twice).message().matter().is_none());
    assert!(hinted(&e), "{}", e.words());
    assert!(in_the_report(&plain).get("matter").is_none());
    assert!(in_the_report(&x.errors[0])["matter"].get("cut").is_none());
    assert!(last["one"]["term"]["term"].is_u64() && last["other"]["term"]["term"].is_u64());
    assert!(may_be_unfolded.is_empty() && a_trial_unfolds.is_empty());
    assert!(native.is_empty() && laws.is_none());
    assert!(old.matter().is_none() && old.since() == Since::Whole);
    assert!(old_entries > 0, "{old_words}");
    assert!(one.computed && other.computed);
    assert!(reason.0.is_empty(), "{reason:?}");
    assert!(spelled(expected_further).len() > spelled(expected).len());
    assert!(twice.words().ends_with(&said), "{}", twice.words());
    assert!(written["matter"].get("since").is_none() && written["matter"].get("added").is_none());
    assert!(written["matter"].get("since").is_none());
    assert!(written["matter"].to_string().len() < 8 * crate::report::MATTER_CAP);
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
    assert_eq!((&one.is, &other.is), (&SideIs::Expected, &SideIs::Found));
    assert_eq!((one.computed, other.computed), (true, false));
    assert_eq!((t.spelled(), t.whole()), ("T", Some("scratch.T.T")));
    assert_eq!(*inner.kind(), old.kind);
    assert_eq!(*inner.message(), old.message);
    assert_eq!(*told, Told::Whole);
    assert_eq!(caught.is_err(), crate::message::AUDITED);
    assert_eq!(caught.is_err(), crate::message::AUDITED);
    assert_eq!(caught.is_err(), crate::message::AUDITED);
    assert_eq!(constructors.len(), 1000);
    assert_eq!(crate::message::Message::of(NotPositive::LeftOfAnArrow), old);
    assert_eq!(declared.0[0].spelled(), "T");
    assert_eq!(e.message.matter().expect("above").code(), "type-of-a-term");
    assert_eq!(e.message.since(), Since::Whole);
    assert_eq!(emptied.found()[0], nothing);
    assert_eq!(in_the_report(&more)["matter"]["since"], "says-more");
    assert_eq!(inner.message().added().len(), old_entries);
    assert_eq!(last["compared"]["form"], "types");
    assert_eq!(last["form"], "what-they-compute");
    assert_eq!(m.since(), Since::Whole);
    assert_eq!(m.to_string(), format!("{before} — and more"));
    assert_eq!(message.since(), Since::Whole, "{:?}", message.changed_by());
    assert_eq!(message.since(), Since::Whole, "{}", t.errors[0].words());
    assert_eq!(message.since(), Since::Whole, "{}", t.errors[0].words());
    assert_eq!(owners[0]["module"], "Prim", "{owners}");
    assert_eq!(owners[0]["whole"], "Prim.Dec", "{owners}");
    assert_eq!(plain.since(), Since::Whole);
    assert_eq!(said, old_words);
    assert_eq!(spelled(&one.term), "𝔹");
    assert_eq!(spelled(expected), spelled(actual));
    assert_eq!(told.kind, crate::elab::error::ElabErrorKind::Internal);
    assert_eq!(told.message.advice(), old.message.advice());
    assert_eq!(told.message.since(), Since::Whole);
    assert_eq!(tried, [Some("scratch.T.two")]);
    assert_eq!(untouched.since(), Since::Whole);
    assert_eq!(wholes(&a_trial_unfolds), ["B.f", "A.f"]);
    assert_eq!(within["code"], "type-of-a-term");
    assert_eq!(written.text(), Some("(T, T)"));
    assert_eq!(written.text(), Some("List T"));
    assert_eq!(written["matter"]["around"]["form"], "data");
    assert_eq!(written["matter"]["code"], "nested-recursion");
    assert_eq!(written["matter"]["cut"], true);
    assert_eq!(written["matter"]["cut"], true);
    assert_eq!(written["matter"]["refusal"]["kind"], "TypeMismatch");
    assert_eq!(written["matter"]["written"], "List T");
    assert_ne!(spelled(expected_further), spelled(actual_further));
    const HEAD: &str = "data 𝔹 : Type 0 where\n  true : 𝔹\n  false : 𝔹\n\ndata ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\nT : 𝔹 → Type 0\nT true = 𝔹\nT false = ℕ\n\nabbrev K : Type 0 → Type 0 → Type 0\nK a b = a\n\n";
    const N: &str = "pub data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\npub data V2 : ℕ → ℕ → Type 0 where\n  v2 : (a b : ℕ) → V2 a b\n\npub data V6 : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Type 0 where\n  v6 : (a b c d e f : ℕ) → V6 a b c d e f\n";
    crate::report::matter_json(&mut o, &e.message, &|at| {
    crate::report::terms_json(&mut o, &e.message);
    else {
    else {
    else {
    else {
    else {
    else {
    else {
    else {
    else {
    else {
    else {
    emptied.begin_as_printed(
    emptied.begin_otherwise_as_printed(String::new());
    fn names(datum: &dyn crate::matter::Datum, out: &mut Vec<(String, Option<String>)>) {
    for (field, spelled, whole) in [
    for (name, given) in [
    for (text, wanted) in [
    for (whole, module) in [
    if crate::message::AUDITED && e.message.since() == Since::Whole {
    let (a, b, own) = (named("a"), named("b"), named("c"));
    let (old_words, old_entries) = (old.words().into_owned(), old.message.added().len());
    let [
    let [m] = holed.expect("told").as_slice() else {
    let [t] = borne.expect("noted").as_slice() else {
    let [two] = may_be_unfolded.as_slice() else {
    let _ = good.words();
    let added = written["matter"]["added"].as_array().expect("a list");
    let added = written["matter"]["added"].as_array().into_iter().flatten();
    let all = (0..120).fold("𝔹".to_string(), |rest, k| {
    let anew = |e: crate::elab::error::ElabError| {
    let at = crate::span::Span::new(0, 1);
    let before = m.to_string();
    let blank = "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\ndata P : ℕ → Type 0 where\n  mk : (n : ℕ) → P n\n\nabbrev idP : (n : ℕ) → P n\nidP n = mk n\n\nt : (n : ℕ) → P (suc n)\nt _ = idP zero\n";
    let borne = (e.message.added().iter()).find_map(|added| match added {
    let c = antt_terms::with_large_stack(move |stack| {
    let c = check(
    let c = check(
    let c = check(
    let c = check(
    let c = check(
    let c = check(
    let c = check(
    let c = check(
    let c = check("data T : Type 0 where\n  leaf : T\n  node : (T , T) → T\n");
    let c = check(Box::leak(text.into_boxed_str()));
    let c = check(Box::leak(text.into_boxed_str()));
    let c = check(Box::leak(text.into_boxed_str()));
    let c = check(MISMATCH);
    let c = check(MISMATCH);
    let c = check(MISMATCH);
    let c = check(MISMATCH);
    let c = check(ROSE);
    let c = check_beside(
    let c = check_beside(
    let c = check_beside(
    let caught = std::panic::catch_unwind(move || m.to_string());
    let caught = std::panic::catch_unwind(move || swapped.words().into_owned());
    let caught = std::panic::catch_unwind(move || {
    let Clause::DoNotUnfold {
    let Clause::DoNotUnfold {
    let constructors = written["matter"]["around"]["constructors"]
    let constructors: String = (0..1000).map(|k| format!("  c{k} : W A\n")).collect();
    let crate::matter::not_a_signature::Finding::NotAFieldsForm { declared, written } = &**finding
    let e = &only.errors[0];
    let e = &t.errors[0];
    let e = &t.errors[0];
    let e = &x.errors[0];
    let e = ElabError::of_checked(at, NotPositive::LeftOfAnArrow, || same.into());
    let e = refusal("x : ℕ × 𝔹 → K 𝔹 (T true) × 𝔹\nx n = n\n");
    let e = refusal("x : ℕ → T false\nx n = n\n");
    let e = refusal(&format!(
    let entry = entry.to_string();
    let forms = |clauses: &[Clause]| -> Vec<&'static str> {
    let found = solvers(&reason(
    let found = solvers(&reason(
    let good = x.errors[0].clone();
    let held = |e: &crate::elab::error::ElabError| match e.message.matter() {
    let hinted = |e: &crate::elab::error::ElabError| {
    let holed = (reason.0.iter()).find_map(|clause| match clause {
    let inner = held(&told);
    let last = added.last().expect("one");
    let listed = written["matter"]["around"]["constructors"]
    let long = "l".repeat(200);
    let matter = e.message.matter().expect("above");
    let message = &t.errors[0].message;
    let message = &t.errors[0].message;
    let message = &t.errors[0].message;
    let message = &t.errors[0].message;
    let Mismatch::OfATerm {
    let Mismatch::OfATerm {
    let Mismatch::OfATerm { reason, .. } = &**finding else {
    let Mismatch::OfATerm { reason, .. } = &**finding else {
    let modules: crate::hash::Map<String, String> = (modules.iter())
    let mut emptied = crate::message::Message::of(NotPositive::LeftOfAnArrow);
    let mut end = said.len().min(400);
    let mut m = crate::message::Message::of(NotPositive::LeftOfAnArrow);
    let mut m = crate::message::Message::of(NotPositive::LeftOfAnArrow);
    let mut more = x.errors[0].clone();
    let mut o = serde_json::json!({});
    let mut swapped = good.clone();
    let mut untouched = crate::message::Message::of(NotPositive::LeftOfAnArrow);
    let name = |k: usize| format!("d{k}{}", "x".repeat(150));
    let named = |declaration: &str| -> Vec<(String, Option<String>)> {
    let nest = |inmost: &str| {
    let nest = |inmost: &str| {
    let Nested::InsideAnotherType {
    let Nested::InsideAnotherType {
    let nothing = crate::message::Part::AsPrinted(String::new());
    let of = |module: &str, name: &str| (format!("{module}.{name}"), Some(module.to_string()));
    let of_each: Vec<_> = (constructors.iter())
    let old = crate::message::Message::from(before.clone());
    let old = x.errors[0].clone();
    let only = (c.decls.iter())
    let owners = &in_the_report(&t.errors[0])["matter"]["of"];
    let plain =
    let plain = crate::message::Message::of(NotPositive::LeftOfAnArrow).plain();
    let plain = |names: &[&str]| -> String {
    let print = |t: &crate::matter::ShownTerm| match t {
    let reason = |text: &'static str| -> Vec<Clause> {
    let refusal = |rest: &str| {
    let said = t.errors[0].words();
    let said = told.words().into_owned();
    let same = crate::message::Message::of(NotPositive::LeftOfAnArrow).to_string();
    let sealed: String = (0..120)
    let shut = |c: &Checked| -> Clause {
    let solvers = |clauses: &[Clause]| match clauses.first() {
    let Some(Added::WhatTheyCompute {
    let Some(Added::WhatTheyCompute {
    let Some(Added::WhatTheyCompute { one, other, .. }) = x.errors[0].message.added().last() else {
    let Some(Added::WhereTheSidesDifferFurtherOn {
    let Some(Matter::NestedRecursion(finding)) = e.message.matter() else {
    let Some(Matter::NestedRecursion(finding)) = t.errors[0].message.matter() else {
    let Some(Matter::NotASignature(finding)) = e.message.matter() else {
    let Some(Matter::TypeMismatch(finding)) = e.message.matter() else {
    let Some(Matter::TypeMismatch(finding)) = good.message.matter() else {
    let Some(Matter::TypeMismatch(finding)) = t.errors[0].message.matter() else {
    let Some(Matter::TypeMismatch(finding)) = t.errors[0].message.matter() else {
    let spelled = |term: &crate::matter::ShownTerm| -> String {
    let spelled = |term: &crate::matter::ShownTerm| -> String {
    let t = (c.decls.iter()).find(|d| d.name == "T").expect("declared");
    let t = (c.decls.iter()).find(|d| d.name == "T").expect("declared");
    let t = (c.decls.iter()).find(|d| d.name == "T").expect("declared");
    let t = (c.decls.iter()).find(|d| d.name == "t").expect("declared");
    let t = (c.decls.iter()).find(|d| d.name == "t").expect("declared");
    let t = (c.decls.iter()).find(|d| d.name == "t").expect("declared");
    let t = (c.decls.iter()).find(|d| d.name == "t").expect("declared");
    let t = (c.decls.iter()).find(|d| d.name == "t").expect("declared");
    let t = (c.decls.iter()).find(|d| d.name == "t").expect("declared");
    let t = (c.decls.iter()).find(|d| d.name == "t").expect("declared");
    let text = format!(
    let text = format!(
    let text = format!(
    let told = anew(old.clone());
    let told: Vec<(Option<&str>, Vec<String>)> = (barred.iter())
    let told: Vec<(Option<&str>, Vec<String>)> = (may_be_unfolded.iter())
    let tried: Vec<_> = a_trial_unfolds.iter().map(|item| item.whole()).collect();
    let twice = anew(told.clone());
    let wholes = |items: &[crate::matter::NamedItem]| -> Vec<String> {
    let within = &written["matter"]["refusal"]["matter"];
    let written = in_the_report(&e);
    let written = in_the_report(&t.errors[0]);
    let written = in_the_report(&t.errors[0]);
    let written = in_the_report(&told);
    let written = in_the_report(&x.errors[0]);
    let written = in_the_report(e);
    let x = (c.decls.iter()).find(|d| d.name == "x").expect("declared");
    let x = (c.decls.iter()).find(|d| d.name == "x").expect("declared");
    let x = (c.decls.iter()).find(|d| d.name == "x").expect("declared");
    let x = (c.decls.iter()).find(|d| d.name == "x").expect("declared");
    let x = (c.decls.iter()).find(|d| d.name == "x").expect("declared");
    let x = (c.decls.iter()).find(|d| d.name == "x").expect("declared");
    m.append(" — and more");
    m.change_unseen();
    more.message.append(" and more");
    o
    swapped.message = crate::message::Message::of(Mismatch::OfATerm {
    untouched.append(crate::message::Parts::default());
    untouched.drop_the_hints_on_unfolding();
    use crate::elab::error::ElabError;
    use crate::matter::Added;
    use crate::matter::constructor_of_wrong_type::Finding as Wrong;
    use crate::matter::internal::Finding as Internal;
    use crate::matter::reason::Clause;
    use crate::matter::reason::Clause;
    use crate::matter::reason::Clause;
    use crate::matter::reason::NativeLaws;
    use crate::matter::reason::{Clause, Solvers, Unnamed};
    use crate::matter::{Added, Compared, SideIs, Told};
    use crate::matter::{Added, Compared, SideIs};
    use crate::matter::{Added, WhyDropped};
    use crate::report::native_laws;
    while !said.is_char_boundary(end) {
    }
    }
    }
    }
    }
    }
    }
    } = &**finding
    } = &**finding
    } = &**finding
    } = (**finding).clone()
    } = shut(&c)
    } = shut(&c)
    })
    }) = message.added().first()
    }) = message.added().last()
    }) = message.added().last()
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
//! A message as data (`crate::matter`): what a Rust caller gets, and the audits that hold the words and the error to it.
/// [`check`] of `entry` beside other modules, each by its name and its text.
/// A call that changes a finished message says so, and by which door; the matter stays what was found.
/// A caller matches on the value and reads no word. EVERY FIELD IS ASSERTED: nothing else reads those that no word prints.
/// A constructor's argument lets a call give the expected type: where that is another data type, no index is named.
/// A definition that does not unfold behind a mismatch: the hint names it, and the finding's reason has it as an item, with what a trial run adds to the line and where the refusal
/// A definition with holes behind a mismatch: the hint names it, and the finding's reason has it as an item, with the whole name that no word prints.
/// A refusal that is told anew, as antt's own fault, is a finding that HOLDS the old message, whole: its words stand in the new sentence, all else that it held is the new
/// A value as large as its declaration: the report's `matter` keeps to its budget, ends the list early and says so. The value itself is whole. A name is never cut.
/// An error's `terms` and `matter` as the report writes them, a place as its two bytes.
/// fields by which the forms differ.
/// Forms of a reason that few texts reach, each through a plain mismatch of the declaration `t`: which clauses the reason has, in which order, and the
/// message's, and its own matter is there to be read. Told anew a second time, the innermost keeps its words alone: two levels and no more.
/// Of an item of antt's built-in modules the module is told by the name, and by the children that the native extensions list.
/// Old beside new: a converted place whose words differ from what the old expression made is caught, by a second source.
/// refused no more, so its line leads; or, computed, the two sides differ whatever unfolds, so the hint is taken out of the words, while the matter still has its clause.
/// stands, which no word prints as such.
/// The audit is seen to fire: words that were changed with no word of it are caught where the message is spelled.
/// The commonest error: a typed root.
/// The elaborator's names say which module declares the item: another module's, or the checked text's own.
/// The first 400 bytes of a long sentence, for a failing assert.
/// The other finding of the family, with its fields.
/// the refusal's own fields do not have.
/// The report's `matter`: a term is a place in the error's `terms`; a clause has its form, hyphened; what later code added is told; and a message with no matter has no key.
/// THE TWO SIDES SWAPPED IN THE DATA, while the sentence reads right: the audit of the error catches it, since the error has its own two sides.
/// them, each with its block's whole names; and what this module may not unfold is told by the module, in the order of the names between their backticks.
/// Two long types that differ in one argument: the clause in front is an addition that is data too, and the audit makes it again.
/// Two types that the message's cap cuts, and that part beyond it: the clause in front is made of the two printed further, and the entry holds those, which no word prints whole.
/// What does not unfold, over several modules, where the words show less than the data: two functions that read alike, from two `mutual` blocks, are told in the order of what is said of
/// What stands around the type, where no word prints its name: a record is named as a data type is, by its whole name, and as an operator by the operator.
/// What the session does afterward to a mismatch's hint on a definition that does not unfold is data too, and the message stays whole: a trial run with the definition unfolded is
/// What the session puts before a mismatch's sentence, on what the two types compute to, is data: the message stays whole, and the two normal forms are terms of the addition, which
/// What the session says of a constructor's index and the expected type's is data too, as in the test below of two types.
/// Which laws a native operation that does not compute is to be rewritten by.
const MISMATCH: &str = "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\ndata 𝔹 : Type 0 where\n  tt : 𝔹\n\nb : 𝔹\nb = tt\n\nx : ℕ\nx = b\n";
const ROSE: &str = "data List (A : Type 0) : Type 0 where\n  nil : List A\n  cons : A → List A → List A\n\ndata T : Type 0 where\n  leaf : T\n  node : List T → T\n";
fn a_caller_gets_the_finding_as_a_value() {
fn a_converted_place_that_says_other_than_it_did_is_caught() {
fn a_definition_that_does_not_unfold_is_an_item_of_the_reason() {
fn a_definition_with_holes_behind_a_mismatch_is_an_item_of_the_reason() {
fn a_message_that_was_added_to_says_so() {
fn a_name_of_the_elaborators_has_the_module_that_declares_the_item() {
fn a_record_around_the_type_is_named_as_a_data_type_is() {
fn a_refusal_told_anew_holds_the_old_message() {
fn a_type_mismatch_has_its_two_types_as_data() {
fn another_data_type_that_a_call_gives_late_is_told_as_two_types() {
fn check(src: &'static str) -> Checked {
fn check_beside(modules: &[(&str, &str)], entry: &str) -> Checked {
fn in_the_report(e: &crate::elab::error::ElabError) -> serde_json::Value {
fn preview_of(said: &str) -> &str {
fn the_audit_catches_words_that_were_changed_unseen() {
fn the_clause_on_where_two_types_differ_is_an_addition_that_is_data() {
fn the_forms_of_a_reason_that_few_texts_reach() {
fn the_laws_of_a_native_operation_go_by_the_operations() {
fn the_module_of_a_built_in_item() {
fn the_report_writes_a_matter_with_its_terms_by_their_places() {
fn the_reports_matter_keeps_to_its_budget() {
fn two_types_swapped_in_the_data_are_caught() {
fn what_becomes_of_a_hint_on_unfolding_is_an_addition() {
fn what_does_not_unfold_is_told_by_block_and_by_module() {
fn what_is_headed_by_no_type_is_told_with_its_fields() {
fn what_the_two_indices_compute_to_is_an_addition() {
fn what_the_two_types_compute_to_is_an_addition() {
fn where_two_long_types_part_further_on_is_an_addition() {
use crate::matter::Matter;
use crate::matter::nested_recursion::{Around, Finding as Nested};
use crate::matter::not_strictly_positive::Finding as NotPositive;
use crate::matter::type_mismatch::Finding as Mismatch;
use crate::message::{Door, Since};
use crate::session::{CheckOptions, Checked, check_file_with};
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
