










































































                  abbrev t : (a : ℕ) → Eq (op ε a) (op ε a)\n  t a = same'\n";
                  mod _ (M : ℕ × S) where\n  open M.1 use ε, op\n\n  \
                 abbrev t : (r : R) (a : ℕ) → Eq (r.id a) (r.id a)\nt r a = same'\n";
                 f (_ , p) rfl = λ (q : Eq («use» _ p) («use» _ p)). zero\n"
                 f (p ∷ d) = f {{m = _}} d\n"
                 mutual\n  ev : E → ℕ\n  ev e0 = zero\n  ev (e1 o) = suc (od o)\n  od : O → ℕ\n  od (o1 e) = suc (ev e)\n\n";
                "infixr 20 ◌∷◌\n{W}◌∷◌ : {{m : ℕ}} → Eq m m → W m → W m\n\n{F}\
                "{PR}abbrev f : {{r₀ : ℕ}} → (r : (m : ℕ) × Eq m m) → Eq (pr r) r₀ → Eq r₀ r₀ → ℕ\n\
                &text,
                .next()
                .split_whitespace()
                .to_string(),
                .to_string(),
                .to_string(),
                .to_string(),
                .unwrap_or_default()
                abbrev f : {n : ℕ} → W n → ℕ\nf w0 = zero\nf {n = m} (w1 d) = f d\n";
                abbrev q : (i : 𝕀) → ℕ [ i = 0 ↦ zero ]\nq = idf p\n";
                abbrev u : Eq cst cst\n  u = same {A = X} _\n";
                cons : {n : ℕ} → ℕ → Vec n → Vec (suc n)\n\nabbrev t : Vec (suc zero)\nt = cons zero nil\n";
                dirs.push((of_lib, p));
                files.push((of_lib, p));
                if *of_lib { p } else { super::scratch_path() },
                stack,
               g : {A : Type 0} → A → R A\ng {A} a = d {A = A}\n\ntwo : (ℕ → ℕ) → {B : Type 0} → B → B\ntwo f b = b\n\nt : ℕ\nt = ";
             f p _ rfl = λ (q : Eq («use» _ p) («use» _ p)). zero\n"
             f p _ rfl = λ (q : Eq («use» _ p) («use» _ p)). zero\n"
             go : (let u : ℕ = k in let v : ℕ = «use» _ p in ℕ) → ℕ\n  go x = zero\n"
             go : (y : ℕ) → Eq («use» _ p) y → Eq y y → ℕ\n  \
             go x rfl = λ (q : Eq («use» _ p) x). zero\n"
            "_ d"
            "_ e"
            "_ k)"
            "_ p in",
            "_ p) («use»",
            "_ p) («use»",
            "_ p) («use»",
            "_ p) x",
            "_} d",
            "_} d",
            "_} d",
            "abbrev pub f : {k : ℕ} → Eq k k → ℕ\nf p = go zero\n  where\n  \
            "abbrev pub f : {x : ℕ} → (p : Eq x x) → ((x : ℕ) → Eq x («use» _ p) → Eq x x → ℕ)\n\
            "abbrev pub f : {x : ℕ} → (p : Eq x x) → (x : ℕ) → Eq x («use» _ p) → Eq x x → ℕ\n\
            "abbrev pub t : {x : ℕ} → Eq x x → Eq x x → ℕ\nt p = go _ rfl\n  where\n  \
            "answers from the names noted that differ from writable_in's"
            "coe 0 1 (i. Eq one one) (same' {a = one})",
            "coe 0 1 (i. Eq one one) same'",
            "hcom 0 1 (same' {a = one}) [ i = 0 ↦ j. rfl ]",
            "hcom 0 1 same' [ i = 0 ↦ j. rfl ]",
            "mod _ (k : ℕ) where\n  h : ℕ → ℕ\n  h x = k\n\n  q : Eq (h zero) k\n  unfolding h\n  q = {body}\n"
            "of {noted} answers from the names noted, those that differ from writable_in's"
            "t : (a : ℕ) (p : Path ℕ a (suc a)) (i : 𝕀) → ℕ\nt a p i = let y : ℕ = _ in let e : Eq y ({how} ({tube}) [ i = 0 ∨ i = 1 ↦ k. {tube} ]) = rfl in y\n"
            "{K}abbrev {name} : ℕ\n{name} = go\n  where\n  k : ℕ\n  k = zero\n  go : ℕ\n  go = «use» _ e\n"
            "{w}abbrev u : (a : ℕ) → (W {both} → ℕ) → W {both} → ℕ\nu a e = idf {{A = {ty} → ℕ}} e\n"
            ),
            ),
            );
            .all(|f| src[f.ask as usize..].starts_with("t : ℕ")),
            .contains("cannot name (antt calls it `X`)"),
            .why()
            at,
            cache: None,
            differing, 0,
            differing, 0,
            fill(
            format!(
            format!(
            format!("abbrev one : ℕ\none = suc zero\n\nt : 𝕀 → Eq one one\nt i = {written}\n");
            format!("{K}abbrev {name} : let k : ℕ = zero in Eq («use» _ e) zero\n{name} = ?\n");
            format!("{W}w1 : (m : ℕ) → Eq m m → W m → W m\n\n{F}f (w1 _ p d) = f {{m = _}} d\n"),
            format!("{W}w1 : {{m : ℕ}} → Eq m m → W m → W m\n\n{F}f (w1 p d) = f {{m = _}} d\n"),
            if p.is_dir() {
            let p = e.expect("an entry").path();
            let text = std::fs::read_to_string(p).expect("readable");
            limits: antt_terms::store::Limits::on(stack),
            natives: Default::default(),
            path: super::scratch_path(),
            rounds,
            src[f.ask as usize..]
            text: &s,
            }
            } else if p.extension().is_some_and(|x| x == "antt") {
         abbrev Fun : Type 0\nFun = (x : ℕ) → ℕ → ℕ\n\n\
         c : (x : T) → Eq («use» _ p) zero → T\n"
         f n w0 = zero\nf n (w1 d) = let k : ℕ = zero in f _ d\n",
         go : (y : ℕ) → Eq x y → Eq x x → ℕ\n  go x rfl = λ (q : Eq («use» _ p) x). zero\n"
         go : {{x : ℕ}} → Eq («use» _ p) x → ℕ → Eq x x → ℕ\n  \
         go rfl z = λ (q : Eq («use» _ p) («use» x p)). zero\n"
         go x = zero\n",
         k : (F : Fun) → ((y : ℕ) → Path (ℕ → ℕ) (F y) (λ (x : ℕ). three x' x y)) → ℕ\nk F e = zero\n\n\
         t : ℕ → ℕ\nt x = app {A = _} (R x) (record { x = x ; y = rfl })\n",
         t : ℕ\nt = k _ (λ x i z. three x' z x)\n",
        "abbrev pub t : ℕ\nt = go zero\n  where\n  go : (let k : ℕ = zero in let u : ℕ = «use» _ e in ℕ) → ℕ\n  \
        "abbrev t : (n : ℕ) → Eq n n\nt _ = same {A = ℕ} _\n",
        "abbrev t : (n : ℕ) → ℕ → Eq n n\nt n = λ n. same {A = ℕ} _\n",
        "abbrev t : Eq (suc zero) (suc zero)\nt = same {A = ℕ} (suc zero)\n"
        "abbrev t : Eq (suc zero) (suc zero)\nt = same {A = ℕ} _\n",
        "abbrev t : Eq (suc zero) (suc zero)\nt = same' {a = _}\n",
        "abbrev t : Eq (suc zero) (suc zero)\nt = same' {a = suc zero}\n"
        "abbrev t : Eq k k → ℕ\nt = let k : ℕ = zero in λ (x : Eq _ k). zero\n",
        "abbrev t : {X : Type 0} → X → X\nt x = idf x\n",
        "abbrev t : {X : Type 0} → X → X\nt {X = X} x = idf x\n",
        "abbrev t : ℕ\nt = (◌⊕◌ {A = ℕ} (zero) (suc zero)) ⊕ zero\n"
        "abbrev t : ℕ\nt = app {A = ℕ} {B = ℕ} (idf {A = ℕ}) zero\n"
        "abbrev t : ℕ\nt = app {A = ℕ} {B = ℕ} idf zero\n",
        "abbrev t : ℕ\nt = app {A = ℕ} {B = ℕ} suc zero\n"
        "abbrev t : ℕ\nt = app {A = ℕ} {B = ℕ} suc zero\n"
        "abbrev t : ℕ\nt = idf (idf zero)\nabbrev u : ℕ\nu = idf zero\n",
        "abbrev t : ℕ\nt = idf zero\nabbrev u : ℕ\nu = idf zero\n",
        "abbrev t : ℕ\nt = idf {A = ℕ} (idf {A = ℕ} zero)\nabbrev u : ℕ\nu = idf zero\n"
        "abbrev t : ℕ\nt = zero -- left\n  ⊕ -- op\n  suc zero -- right\n",
        "abbrev t : ℕ\nt = zero\n\nabbrev t : ℕ\nt = idf {A = _} zero\n",
        "abbrev t : ℕ\nt = ◌⊕◌ {A = ℕ} ((◌⊕◌ {A = ℕ} (zero) (suc zero))) (zero)\n"
        "abbrev t : ℕ\nt = ◌⊕◌ {A = ℕ} (idf {A = ℕ} zero) (idf {A = ℕ} zero)\n"
        "abbrev t : ℕ\nt = ◌⊕◌ {A = ℕ} (zero ⊕ suc zero) (zero)\n"
        "abbrev t : ℕ\nt = ◌⊕◌ {A = ℕ} (zero) (suc zero)\n"
        "abbrev t : ℕ\nt = ◌⊕◌ {A = ℕ} (zero) -- left\n  -- op\n  (suc zero) -- right\n"
        "abbrev t : ℕ\nt = ◌⊕◌ {A = ℕ} (◌⊕◌ {A = ℕ} zero zero) (zero)\n"
        "abbrev u : (x- : ℕ) → Eq x- x-\nu x- = same' {a = x- }\n"
        "abbrev u : (x- : ℕ) → Eq x- x-\nu x- = same'\n",
        "data W : ℕ → Type 0 where\n  w0 : W k\n  w1 : W k → W zero\n\nabbrev f : (n : ℕ) → W n → ℕ\n\
        "h : ℕ → ℕ → ℕ\nh m n = m\n",
        "R : (n : ℕ) → record { x : ℕ ; y : Eq n x } → ℕ\nR n r = n\n\n\
        "x' : ℕ\nx' = zero\n\nthree : ℕ → ℕ → ℕ → ℕ\nthree a b c = a\n\n\
        "{:?}",
        "{:?}",
        "{:?}",
        "{:?}",
        "{:?}",
        "{:?}",
        "{:?}",
        "{:?}",
        "{:?}",
        "{:?}",
        "{K}abbrev f : (x : ℕ) → Eq x x → ℕ → ℕ\nf a p zero = zero\nf a p (suc n) = «use» _ p\n"
        "{K}abbrev t : (x : ℕ) → Eq x x → Eq x x → ℕ\nt x p = go x rfl\n  where\n  \
        "{K}abbrev t : (x : ℕ) → Eq x x → ℕ\nt x = let x : ℕ = x in λ (q : Eq _ x). zero\n"
        "{K}abbrev t : (x : ℕ) → Eq x x → ℕ\nt x p = go rfl zero p\n  where\n  \
        "{K}mod _ (x : ℕ) (p : Eq x x) where\n  pub data T : Type 0 where\n    \
        "{K}mod _ (y : let k : ℕ = zero in Eq («use» _ e) zero) where\n  abbrev pub t : ℕ\n  t = ?\n"
        "{mine:?}"
        "{noted} from the names noted, {through_every_binder} by going through every binder in scope"
        "{noted} from the names noted, {through_every_binder} by going through every binder in scope"
        "{text}"
        "{}",
        &format!("abbrev t : Eq {big} {big}\nt = same {{A = ℕ}} _\n"),
        &format!("{idm}abbrev t : ℕ\nt = idm zero\n"),
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        ("(d).x zero", "(d {A = ℕ}).x zero"),
        ("(g zero).x zero", "(g {A = ℕ} zero).x zero"),
        ("d.x zero", "(d {A = ℕ}).x zero"),
        ("scratch.T.d.x zero", "(scratch.T.d {A = ℕ}).x zero"),
        ("two (g zero).x zero", "two (g {A = ℕ} zero).x {B = ℕ} zero"),
        ("two d.x zero", "two (d {A = ℕ}).x {B = ℕ} zero"),
        (Blank::Implicit, "idf", "A")
        (f, "Eq (f zero) (f zero)", "", "f zero"),
        (f, "Eq (f zero) (f zero)", "unfolding f\n", "f zero"),
        (f, "Eq (f zero) (suc zero)", "unfolding f\n", "f zero"),
        (f.blank, f.of.as_str(), f.binder.name.as_str()),
        (false, root.join("fixtures/surface/accept")),
        (field, "same'", "t r a = same' {a = r.id a}\n"),
        (g, "Eq (f zero) (g zero)", "unfolding g\n", "f zero"),
        (g, "Eq (g zero) (suc zero)", "unfolding g\n", "g zero"),
        (noted, through_every_binder)
        (opened, "same'", "t a = same' {a = op ε a}\n"),
        (path, "idf", "q = idf {A = (i : 𝕀) → ℕ [ i = 0 ↦ 0 ]} p\n"),
        (true, root.join("lib/src")),
        )
        )
        ),
        ),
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
        );
        .and_then(|f| f.outcome.as_ref().err())
        .collect();
        .collect();
        .collect();
        .fillings
        .filter(|f| f.at.start as usize >= PRE.len())
        .filter(|f| src[f.ask as usize..].starts_with("idf u"));
        .iter()
        .map(Declined::kind);
        .map(|f| f.outcome.as_ref().map_err(Declined::kind))
        .map(|f| {
        .map(|i| format!("  let x{i} = idf x{} in\n", i - 1))
        .next()
        // (what `g`'s own line names unfolds with it)
        // (where nothing unfolds it)
        // a matched constructor has a field of the name: implicit, explicit, between operands
        // antt calls a tuple pattern's unnamed component `r₀`
        // at the blank `x` is `go`'s
        // the file's `k` is named under a clause that does not bind its `k`
        // the signature has the name twice: plainly, and behind a parenthesis
        [Err("unadmitted"), Err("unadmitted")],
        a
        a.fillings
        a.fillings
        a.fillings
        a.fillings
        a.fillings
        a.fillings
        a.fillings
        a.fillings
        a.fillings
        a.fillings
        after(&src, &a),
        after(&src, &a),
        after(&src, &a),
        after(&src, &a),
        after(&src, &a),
        after(&src, &a),
        after(&src, &a),
        after(&src, &a),
        after(&src, &a),
        after(&src, &a),
        after(&src, &a),
        after(&src, &a),
        after(&src, &a),
        after(&src, &a),
        after(&src, &a),
        after(&src, &a).contains("Eq {A = ℕ} (idf {A = ℕ} zero) zero"),
        after(&src, &a).ends_with("f a p (suc n) = «use» a p\n"),
        after(&src, &a).ends_with("f {n = m} (w1 d) = f {n = m} d\n"),
        after(&src, &a).ends_with("f {n = m} (w1 d) = f {n = m} d\n"),
        after(&src, &a).ends_with("go rfl z = λ (q : Eq («use» x p) («use» x p)). zero\n"),
        after(&src, &a).ends_with("t = cons {n = zero} zero nil\n"),
        after(&src, &a).ends_with("t {X = X} x = idf {A = X} x\n"),
        after(&src, &a).ends_with("u = same {A = X} cst\n"),
        assert!(a.fillings[0].outcome.is_ok(), "{:?}", a.fillings);
        assert!(after(&src, &a).ends_with(ends), "{:?}", a.fillings);
        assert!(why.contains("the text here cannot name"), "{text}: {why}");
        assert_eq!(
        assert_eq!(
        assert_eq!(a.fillings[0].outcome, Ok("scratch.T.k".into()), "{name}");
        assert_eq!(a.fillings[0].outcome, Ok("scratch.T.k".into()), "{text}");
        assert_eq!(after(&src, &a), p(&written), "{:?}", a.fillings);
        assert_eq!(all.lines().last(), Some(&*format!("t = {filled}")));
        assert_eq!(all.lines().last(), Some(&*format!("t i = {filled}")));
        assert_eq!(declined(&a).kind(), "unadmitted", "{name}");
        at: None,
        cache: None,
        crate::elab::WAYS_TO_THE_NAMES.set((0, 0, 0));
        crate::elab::WAYS_TO_THE_NAMES.set((0, 0, 0));
        declined(&a)
        declined(&a).why()
        edited(&src, &a.changes).ends_with("v = idf {A = ℕ} zero\n"),
        for (of_lib, p) in &files {
        for e in std::fs::read_dir(dir).expect("a directory") {
        format!(
        format!(
        format!("(h ({part}) ({part}))"),
        format!("{idm}abbrev t : ℕ\nt = idm {{ -A = ℕ}} zero\n")
        let (_, a) = ask(&format!("{K}{text}"), Some(at));
        let (_, a) = ask(&format!("{K}{text}"), Some(at));
        let (_, a) = ask(&text, Some("_ e"));
        let (_, a) = ask(&text, Some("_ e) zero"));
        let (_, a) = ask(&text, Some("_ in"));
        let (noted, through_every_binder, differing) = crate::elab::WAYS_TO_THE_NAMES.get();
        let (src, a) = ask(&format!("{pre}{written}\n"), None);
        let (src, a) = ask(&p("same'"), Some("same'"));
        let (src, a) = ask(&text, Some("same'"));
        let (src, a) = ask(text, Some(at));
        let a = answer(&Request {
        let all = edited(&src, &a.changes);
        let all = edited(&src, &a.changes);
        let at = if text.contains("Eq _ k") {
        let differing = crate::elab::WAYS_TO_THE_NAMES.get().2;
        let p = |body: &str| format!("{before}p : {claim}\n{line}p = {body}\n");
        let text =
        let text =
        let text = format!(
        let text = format!(
        let why = declined(&a).why();
        let written = format!("same' {{a = {text}}}");
        limits: antt_terms::store::Limits::on(stack),
        mine,
        mine.iter()
        natives: Default::default(),
        None,
        noted >= N && through_every_binder == 0,
        Ok("record { x as x' : ℕ ; y : Eq x x' }".to_string())
        panic!("one filling was expected: {:?}", a.fillings)
        path,
        rounds: 0,
        run(stack);
        Some("_ (λ"),
        Some("_\n"),
        Some("_\n"),
        Some("_\n"),
        Some("_\n"),
        Some("_}"),
        Some("_}"),
        Some("_}"),
        Some("idf"),
        Some("idf"),
        Some("idf"),
        Some("idm zero"),
        Some("same'"),
        Some("t :"),
        Some("⊕"),
        text,
        text.ends_with("abbrev t : ℕ\nt = idf {A = ℕ} zero\nabbrev u : ℕ\nu = idf {A = ℕ} zero\n"),
        ways_to_the_names(move |stack| fill(super::scratch_path(), &text, stack));
        written,
        |body: &str| format!("{block}p : Eq (od (o1 e0)) (suc zero)\nunfolding ev\np = {body}\n");
        }
        }
        } else if text.contains("f _ d") {
        } else {
        })
        });
        };
    (src, a)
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
    // (`infixl`: the second operator heads the whole, the first its left operand)
    // (`x` is `t`'s; `go` does not bind its own)
    // (bound, as the reason says to, it is written)
    // (in a function that splits, the solution calls the argument by the signature's name, `x`)
    // (the `_` is `t`'s `x`; written there, `x` is `go`'s)
    // (the `_` is the block's `x`; written there, `x` is the field)
    // (the `_` is the file's `k`; written there, `k` is the `where` block's)
    // (the match makes `m` equal to `w1`'s unnamed field. A blank of a recursive call has no metavariable in the clause
    // (written there, `k` would be the `let`'s; with a hole there is no item to show it)
    // a `where`-bound function's signature
    // before an arrow
    // builds the cure, not yet built, needs these: each got a wrong name printed by the
    // compiler's reading, and both are answered from the reading of the clause as written)
    // form that bound such arguments by an edit.)
    // In each text the solution is a variable that the text at the blank cannot name, while the name
    // that it was bound with means something else there, or would if the clause bound it. (Whoever
    // the type at a λ's binder; an argument of a recursive call that its hypothesis does not take;
    ] {
    ] {
    ] {
    ] {
    ];
    ];
    ];
    answer(&Request {
    antt_terms::with_large_stack(move |stack| {
    ask_with(text, at, ROUNDS)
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
    assert!(a.changes.is_empty(), "{:?}", a.changes);
    assert!(files.len() > 200, "{} files", files.len());
    assert!(noted > 1_000, "only {noted} came from the names noted");
    assert!(why.contains("would mean something else"), "{why}");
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
    assert_eq!((a.elaborations, a.fillings.len()), (0, 0));
    assert_eq!(a.fillings.len(), 1);
    assert_eq!(a.fillings.len(), 1);
    assert_eq!(a.fillings.len(), 1, "{:?}", a.fillings);
    assert_eq!(a.fillings.len(), 1, "{:?}", a.fillings);
    assert_eq!(a.fillings.len(), 1, "{:?}", a.fillings);
    assert_eq!(a.fillings.len(), 2, "{:?}", a.fillings);
    assert_eq!(a.fillings.len(), 3, "{:?}", a.fillings);
    assert_eq!(a.fillings[0].binder.shown(), "⦃a⦄");
    assert_eq!(a.fillings[0].blank, Blank::Field);
    assert_eq!(a.fillings[0].blank, Blank::Underscore);
    assert_eq!(a.fillings[0].outcome, Ok("h".to_string()));
    assert_eq!(a.fillings[0].outcome, Ok("suc zero".to_string()));
    assert_eq!(a.fillings[0].outcome, Ok("ℕ → Pr ℕ ℕ".to_string()));
    assert_eq!(a.stopped, None);
    assert_eq!(a.stopped, None);
    assert_eq!(a.stopped, None);
    assert_eq!(a.stopped, None);
    assert_eq!(after(&src, &a), "abbrev t : ℕ\nt = idf {A = ℕ} zero\n");
    assert_eq!(after(&src, &a), format!("{both}t e = at ⦃a = z⦄ e\n"));
    assert_eq!(after(&src, &a), format!("{t}  t = idf {{A = T}} c\n"));
    assert_eq!(after(&src, &a), format!("{x}  t = c {{n = zero}}\n"));
    assert_eq!(after(&src, &a), q("same' {a = h zero}"), "{:?}", a.fillings);
    assert_eq!(after(&src, &a), t(&written));
    assert_eq!(after(&src, &a), u(&written));
    assert_eq!(after(&src, &a), written, "{:?}", a.fillings);
    assert_eq!(asked, ["idf", "⊕", "_}"]);
    assert_eq!(declined(&a).kind(), "budget");
    assert_eq!(declined(&a).kind(), "long");
    assert_eq!(declined(&a).kind(), "name");
    assert_eq!(declined(&a).kind(), "name");
    assert_eq!(declined(&a).kind(), "name");
    assert_eq!(declined(&a).kind(), "name");
    assert_eq!(declined(&a).kind(), "place");
    assert_eq!(declined(&a).kind(), "unadmitted");
    assert_eq!(declined(&a).kind(), "unadmitted");
    assert_eq!(declined(&a).kind(), "unadmitted");
    assert_eq!(heads, ["idf"]);
    assert_eq!(mine.len(), 2, "{:?}", a.fillings);
    assert_eq!(why, Some("refused"), "{:?}", a.fillings);
    assert_eq!(written, Ok("(λ x. λ x''. three x' x'' x)".to_string()));
    const F: &str = "abbrev f : {m : ℕ} → W m → ℕ\nf w0 = zero\n";
    const N: u64 = 500;
    const PR: &str = "abbrev pr : ((m : ℕ) × Eq m m) → ℕ\npr (a , b) = a\n\n";
    const W: &str = "data W : ℕ → Type 0 where\n  w0 : W zero\n  ";
    edited(src, &a.changes)[PRE.len()..].to_string()
    f.outcome.as_ref().expect_err("a reason was expected")
    files.sort();
    for (before, claim, line, text) in [
    for (text, at) in texts {
    for (text, at, ends) in [
    for (tube, how) in [one, by_side, ("a", "com 0 1 (j. ℕ)")] {
    for (written, filled) in [
    for (written, filled) in [
    for name in ["t", "Prim"] {
    for name in ["t", "«t»"] {
    for text in texts {
    let (_, a) = ask(
    let (_, a) = ask(
    let (_, a) = ask(
    let (_, a) = ask(
    let (_, a) = ask(
    let (_, a) = ask(
    let (_, a) = ask(
    let (_, a) = ask("abbrev t : _\nt = _\n", None);
    let (_, a) = ask("abbrev t : ℕ\nt = idf (idf {A = _} rfl)\n", Some("_}"));
    let (_, a) = ask("abbrev t : ℕ\nt = idf zero ⊕ zero\n", Some("idf"));
    let (_, a) = ask("abbrev t : ℕ\nt = idf zero\n", Some("="));
    let (_, a) = ask(&text, Some("_ e) zero"));
    let (_, a) = ask(&text, Some("_ p) x"));
    let (_, a) = ask(&text, Some("_ p) zero"));
    let (_, a) = ask(&text, Some("_ x)"));
    let (_, a) = ask(text, Some("_ refl"));
    let (_, a) = ask(text, Some("idf (pr"));
    let (_, a) = ask(text, Some("idf x"));
    let (_, a) = ask(text, Some("t :"));
    let (_, a) = ask_with("abbrev t : ℕ\nt = idf zero\n", Some("idf"), 0);
    let (h, both) = (
    let (noted, through_every_binder) =
    let (noted, through_every_binder) = ways_to_the_names(move |stack| {
    let (src, a) = ask(
    let (src, a) = ask(
    let (src, a) = ask(
    let (src, a) = ask(
    let (src, a) = ask(
    let (src, a) = ask(
    let (src, a) = ask(
    let (src, a) = ask(
    let (src, a) = ask(
    let (src, a) = ask("abbrev t : ℕ\nt = app suc zero\n", Some("app"));
    let (src, a) = ask("abbrev t : ℕ\nt = app {B = ℕ} suc zero\n", Some("app"));
    let (src, a) = ask("abbrev t : ℕ\nt = idf zero ⊕ idf zero\n", Some("t :"));
    let (src, a) = ask("abbrev t : ℕ\nt = idf zero\n", Some("idf"));
    let (src, a) = ask("abbrev t : ℕ\nt = zero ⊕ suc zero\n", Some("⊕"));
    let (src, a) = ask("abbrev t : ℕ\nt = ◌⊕◌ zero zero ⊕ zero\n", Some("t :"));
    let (src, a) = ask(&format!("{both}t e = at e\n"), Some("at e\n"));
    let (src, a) = ask(&format!("{t}  t = idf c\n"), Some("t :"));
    let (src, a) = ask(&format!("{x}  t = c\n"), Some("t :"));
    let (src, a) = ask(&p("same'"), Some("same'"));
    let (src, a) = ask(&q("same'"), Some("same'"));
    let (src, a) = ask(&t("same'"), Some("same'\n"));
    let (src, a) = ask(&text, Some("_ p"));
    let (src, a) = ask(&text, Some("_ p) («use»"));
    let (src, a) = ask(&text.replace("= f d", "= f {n = _} d"), Some("_} d"));
    let (src, a) = ask(&u("_"), Some("_ → ℕ}"));
    let (src, a) = ask(text, None);
    let (src, a) = ask(text, None);
    let (src, a) = ask(text, Some("_\n"));
    let (src, a) = ask(text, Some("cons zero"));
    let (src, a) = ask(text, Some("D :"));
    let (src, a) = ask(text, Some("f d"));
    let (src, a) = ask(text, Some("t :"));
    let (src, a) = ask(text, Some("t :"));
    let (src, a) = ask(text, Some("⊕ suc"));
    let (src, a) = ask(text, Some("⊕ zero"));
    let [f] = &a.fillings[..] else {
    let a = antt_terms::with_large_stack(move |stack| {
    let asked: Vec<&str> = (a.fillings.iter())
    let at = at.map(|w| (PRE.len() + text.find(w).expect("the word stands in the text")) as u32);
    let big = format!("{}zero{}", "(idf ".repeat(900), ")".repeat(900));
    let block = "mutual\n  data E : Type 0 where\n    e0 : E\n    e1 : O → E\n  data O : Type 0 where\n    o1 : E → O\n\n\
    let both = "instance abbrev z : ℕ\nz = zero\n\nabbrev at : ⦃a : ℕ⦄ → Eq a a → ℕ\nat e = zero\n\nabbrev t : Eq zero zero → ℕ\n";
    let by_side = ("idf {A = Eq (p i) (p i) → ℕ} (λ _. a) (same _)", one.1);
    let f = "f : ℕ → ℕ\nf x = suc x\n\n";
    let f = &a.fillings[0];
    let field = "record R : Type 1 where\n  id : {A : Type 0} → A → A\n\n\
    let g: &str = &format!("{f}g : ℕ → ℕ\nunfolding f\ng x = f x\n\n");
    let heads: Vec<&str> = a.fillings.iter().map(|f| f.of.as_str()).collect();
    let idm = "abbrev idm : { -A : Type 0} → -A → -A\nidm x = x\n\n";
    let lets: String = (1..=N)
    let mine: Vec<_> = (a.fillings.iter())
    let mine: Vec<_> = a.fillings.iter().filter(|f| f.of == "◌⊗◌").collect();
    let mut broke = a
    let mut dirs = vec![
    let mut files: Vec<(bool, std::path::PathBuf)> = Vec::new();
    let one = ("a", "hcom 0 1");
    let opened = "record S : Type 0 where\n  ε : ℕ\n  op : ℕ → ℕ → ℕ\n\n\
    let p =
    let part = format!("{}a{}", "h a (".repeat(20), ")".repeat(20));
    let part = part.replace("(a)", "a");
    let path = "abbrev p : (i : 𝕀) → ℕ [ i = 0 ↦ zero ]\np = λ i. zero\n\
    let pre = "record R (A : Type 0) : Type 0 where\n  x : A → A\n\nd : {A : Type 0} → R A\nd {A} = record { x = λ a. a }\n\n\
    let q = |body: &str| {
    let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    let s = src.clone();
    let src = format!("{PRE}{text}");
    let t = "mod T where\n  data T : Type 0 where\n    c : T\n\n  t : T\n";
    let t = |body: &str| format!("{h}abbrev t : (a : ℕ) → Eq {both} {both}\nt a = {body}\n");
    let text = "abbrev averyverylongname : ℕ\naveryverylongname = go (idf zero)\n  where\n  go : ℕ → ℕ\n  go x = idf x\n";
    let text = "abbrev t : ℕ\nt = idf u where u : ℕ\n                u = zero\nabbrev v : ℕ\nv = idf zero\n";
    let text = "abbrev t : ℕ\nt = idf zero ⊕ idf {A = _} zero\n";
    let text = "abbrev t : ℕ\nt = zero ⊕ suc zero ⊕ zero\n";
    let text = "data D : Type 0 where\n  c : Eq (idf zero) zero → D\n";
    let text = "data Pr (A B : Type 0) : Type 0 where\n  pr : A → B → Pr A B\n\nt : Pr ℕ ℕ\nt = idf (pr zero) zero\n";
    let text = "data Vec : ℕ → Type 0 where\n  nil : Vec zero\n  \
    let text = "data W : ℕ → Type 0 where\n  w0 : W zero\n  w1 : {m : ℕ} → W m → W m\n\n\
    let text = "infixl 20 ◌⊗◌\nabbrev ◌⊗◌ : ℕ → {A : Type 0} → A → A\nn ⊗ a = a\n\nabbrev t : ℕ\nt = zero ⊗ zero\n";
    let text = "infixl 20 ◌⊗◌\nabbrev ◌⊗◌ : ℕ → {A : Type 0} → A → ℕ\nn ⊗ a = n\n\nabbrev t : ℕ\nt = zero ⊗ zero ⊗ zero\n";
    let text = "mod _ {X : Type 0} (x0 : X) where\n  abbrev cst : X\n  cst = x0\n\n  \
    let text = "pin : (a b : ℕ) → Id ℕ a b → ℕ\npin a b e = a\n\nabbrev d : ℕ → ℕ\nd a = let h : ℕ = let x : ℕ = a in zero in pin h _ refl\n";
    let text = edited(&src, &a.changes);
    let text = format!(
    let text = format!(
    let text = format!(
    let text = format!(
    let text = format!(
    let text = format!(
    let text = format!("{PRE}f : ℕ → ℕ\nf x0 =\n{lets}  x{N}\n");
    let texts = [
    let texts = [
    let u = |ty: &str| {
    let w = format!("{h}data W : ℕ → Type 0 where\n  w : W zero\n");
    let why = broke
    let why = declined(&a).why();
    let written = a.fillings[0].outcome.clone();
    let written = a.fillings[0].outcome.clone();
    let written = format!("same' {{a = h ({part}) ({part})}}");
    let written = format!("W (h ({part}) ({part}))");
    let written = p("same' {a = od (o1 e0)}");
    let x = "mod X (k : ℕ) where\n  data V : ℕ → Type 0 where\n    c : {n : ℕ} → V n\n\n  u : V k\n  u = c\n\n  t : V zero\n";
    println!(
    while let Some((of_lib, dir)) = dirs.pop() {
    }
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
    });
    });
    };
    };
    };
  rfl : Eq a a
  suc : ℕ → ℕ
  zero : ℕ
";
#[ignore = "a minute or more: devloop.sh runs it without --landing"]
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
#[test]
#[test]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! `crate::fillings`: what is printed for a blank, and most of the reasons for printing nothing.
/// A solution that mentions an abstract definition is written with the definition's name. It makes no difference whether
/// After these, `«use» _ e` solves its `_` to the file's `k`.
/// Asks for every blank of the file, with no elaboration of edited text (`rounds: 0`), for the counts that the elaboration leaves. The answer
/// Braces go before the dot of a projection, in parentheses with their head, and behind a tight projection that ends an argument.
/// build).
/// How often, while `run` ran on this thread, the names at a blank came from the names noted, and how often from going through every binder
/// in scope. Asserts that no answer of the first kind differed from `Cx::writable_in`'s (`Cx::writable_at_levels` compares them in a test
/// in the blank's context.)
/// in, which is written without the block's parameters. (Under an `unfolding` line a proof stands before those parameters
/// is dropped.
/// Its rows are read again under each side of the face, whether they are one term or not.
/// noted.
/// Over `lib` and the accepted fixtures every answer from the names noted is `Cx::writable_in`'s, and more than 1,000 come from the names
/// text written in, and declines a text with which the file does not come out as before.)
/// The answer for `PRE` followed by `text`; `at`: the byte of `text` where this word first stands.
/// the blank stands under an `unfolding` line that unfolds the definition. (The driver elaborates the file again with each
/// The one filling's reason.
/// The part of the edited file after `PRE`.
/// The same holds for a function of a `mutual` block, and for a definition of the `mod _` block that the blank stands
/// Under 500 `let`s every blank's names come from the names noted, never from going through every binder in scope.
/// What cannot be written otherwise is written as a goal shows it: an extension type, a field's implicit argument, a name that an `open` line brings.
a ⊕ b = a
abbrev app : {A B : Type 0} → (A → B) → A → B
abbrev idf : {A : Type 0} → A → A
abbrev same : {A : Type 0} → (a : A) → Eq a a
abbrev same' : {a : ℕ} → Eq a a
abbrev ◌⊕◌ : {A : Type 0} → A → A → A
app f x = f x
const K: &str = "abbrev pub «use» : (a : ℕ) → Eq a a → ℕ\n«use» a p = a\n\nabbrev pub k : ℕ\nk = zero\n\nabbrev pub e : Eq k k\ne = rfl\n\n";
const PRE: &str = "\
fn a_binder_that_gets_a_prime_is_kept_from_a_declared_name() {
fn a_blank_that_meets_a_let_whose_value_holds_a_let_has_its_text() {
fn a_blank_under_many_lets_looks_at_its_own_telescope_alone() {
fn a_brace_is_kept_from_a_dash() {
fn a_comment_between_an_operators_operands_stays() {
fn a_constructors_implicit_field_is_written() {
fn a_data_type_is_asked_about_at_its_name() {
fn a_definition_that_unfolds_where_the_blank_stands_is_written_by_its_name() {
fn a_head_that_is_an_argument_gets_parentheses() {
fn a_head_that_is_projected_from_gets_parentheses() {
fn a_label_that_would_hide_a_variable_gives_up_its_binder() {
fn a_name_of_the_same_module_block_is_written_without_the_blocks_parameters() {
fn a_name_that_begins_an_operand_answers_for_itself_only() {
fn a_name_that_means_something_else_where_it_would_stand_is_written_whole() {
fn a_named_blocks_blanks_are_given_by_declaration() {
fn a_solution_that_shares_a_part_is_written_out() {
fn a_tube_on_a_face_with_two_sides_has_its_text() {
fn a_variable_is_written_by_the_clauses_name_for_it() {
fn a_variable_is_written_where_a_nearer_signature_has_an_unbound_implicit_argument_of_its_name() {
fn a_variable_that_a_match_determines_is_written_where_the_solution_is_that_variable() {
fn a_written_blank_that_no_elaboration_reached_is_listed() {
fn after(src: &str, a: &Answer) -> String {
fn an_argument_of_a_keyword_form_gets_parentheses() {
fn an_edit_that_breaks_the_layout_costs_its_own_blank_only() {
fn an_omitted_implicit_goes_in_braces_after_the_head() {
fn an_omitted_instance_argument_is_written_in_its_brackets() {
fn an_operator_in_operator_form_is_written_before_its_operands() {
fn an_operators_application_that_begins_with_the_operator_in_prefix_form_is_answered_for() {
fn an_underscore_is_replaced_by_what_it_was_solved_to() {
fn an_underscore_that_is_an_argument_gets_parentheses() {
fn ask(text: &str, at: Option<&str>) -> (String, Answer) {
fn ask_with(text: &str, at: Option<&str>, rounds: u32) -> (String, Answer) {
fn asked_at_a_blank_near_the_start_of_a_where_bound_clause_that_blank_is_answered_for() {
fn asked_at_a_declarations_name_all_its_blanks_are_given() {
fn asked_of_the_file_all_blanks_are_given() {
fn blanks_without_a_place_that_begin_at_one_byte_are_all_listed_and_asked_for_at_the_declaration() {
fn declined(a: &Answer) -> &Declined {
fn declined_a_blocks_header_over_a_declaration_that_is_not_admitted() {
fn declined_a_variables_name_is_a_nearer_lets() {
fn declined_a_variables_name_is_a_pattern_variables_that_the_match_determines() {
fn declined_a_variables_name_resolves_to_another_binder_than_the_elaborator_knew_it_by() {
fn declined_an_unbound_implicit_argument_whatever_else_has_its_name() {
fn declined_the_declaration_is_not_admitted() {
fn declined_the_declaration_is_not_admitted_however_its_name_is_written() {
fn declined_the_second_declaration_of_a_name() {
fn declined_the_solution_names_a_variable_that_is_shadowed() {
fn declined_the_solution_names_a_variable_that_the_clause_does_not_name() {
fn declined_the_solution_names_an_implicit_argument_that_the_clause_does_not_bind() {
fn declined_the_text_would_be_too_long() {
fn declined_there_is_no_place_after_an_operators_operand() {
fn declined_within_no_rounds_nothing_is_settled() {
fn each_operator_of_a_chain_is_asked_at_and_answered_for_alone() {
fn fill(path: &std::path::Path, text: &str, stack: antt_terms::StackBudget) {
fn nothing_is_elaborated_for_a_place_that_can_hold_no_blank() {
fn one_that_is_written_is_left_alone() {
fn several_at_one_head_go_in_the_signatures_order() {
fn so_is_a_function_of_a_mutual_block_and_a_definition_of_the_same_module_block() {
fn so_is_one_in_text_that_no_kernel_item_keeps() {
fn the_last_spelling_is_a_goals() {
fn the_names_noted_are_those_of_the_binders_in_scope() {
fn the_place_to_ask_at_is_the_blank_the_head_or_the_operator() {
fn the_type_of_a_short_constructor_has_its_text() {
fn two_applications_that_begin_at_one_byte_are_both_answered_for() {
fn ways_to_the_names(run: impl FnOnce(antt_terms::StackBudget) + Send + 'static) -> (u64, u64) {
idf x = x
infixl 20 ◌⊕◌
pub data Eq {A : Type 0} (a : A) : A → Type 0 where
pub data ℕ : Type 0 where
same a = rfl
same' = rfl
use crate::elab::Blank;
use crate::fillings::{Answer, Declined, ROUNDS, Request, answer, edited};
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
