



































                 let u : {} = h in let r : Eq (ℕ → ℕ) q f = rfl in zero\n",
                "{PLAIN}{head}\n\ntest : (f : ℕ → ℕ) (x : ℕ) → {} → ℕ\ntest f x h = let q : ℕ → ℕ = _ in let a : ℕ = _ in \
                "{told}"
                "{}ℕ",
                &wrapped_chain(100, wrapper),
                antt_terms::StackBudget::UNLIMITED,
                assert!(text.contains(&format!("{sixth}{seventh}")));
                each(&|k| format!("(x{k} : K zero (E3 (suc (suc zero)) zero)) → "))
                format!("E3 {open}({f} {x}){close} zero")
                let (open, close) = ("(S ".repeat(n), format!(" {x})").repeat(n));
                let seventh = "let e7 : Eq ℕ k7 zero = rfl in ";
                let sixth = "let e6 : Eq ℕ k6 (suc zero) = rfl in ";
                nest("f", "x"),
                nest("q", "a")
                text = text.replace(&format!("{sixth}{seventh}"), &format!("{seventh}{sixth}"));
                told.contains("TypeMismatch") && !told.contains("internal"),
             abbrev sel : B → N → N\nsel tt n = n\nsel ff n = n\n\nabbrev tower : N → N\ntower a0 = {lets}a30\n\n\
             needs : (b : B) (n : N) → {of} (tower (sel b n)) → Id B b b → N\nneeds b n p e = ze\n\n\
             test : (y : B) (n : N) → {of} (tower (sel y n)) → Id B y y → N\ntest y n p e = needs _ n p e\n",
            "abbrev test : ℕ\ntest = ",
            "data N : Type 0 where\n  ze : N\n\ndata B : Type 0 where\n  tt ff : B\n\naxiom Q : N → Type 0\naxiom c : N → N → N\n\n\
            "of a variable: {variable}: 40 places took {small} elaboration steps, 160 took {large}: more than 8 times"
            "{former}, nested: {nested}: 50 took {small} elaboration steps, 200 took {large}: more than 8 times"
            "{head}: 80 layers took {small} elaboration steps, 320 took {large}: more than 6 times"
            "{told}"
            "{}ℕ{close}",
            &a_part_waits_twice("suc zero"),
            &a_part_waits_twice("zero"),
            &format!(
            &format!("abbrev test : {binder}→ ℕ\ntest g = "),
            ))
            ),
            );
            );
            .collect::<String>()
            .expect("test");
            .find(|x| x.name == "test")
            .map(|k| format!("(a{k} : Fm a{}) → ", k - 1))
            antt_terms::StackBudget::UNLIMITED,
            antt_terms::StackBudget::UNLIMITED,
            assert!(
            assert!(test.steps.elaboration < 20_000, "{of}: {:?}", test.steps);
            assert_eq!(test.status, Status::Admitted, "{:?}", test.errors);
            assert_eq!(test.status, Status::Admitted, "{:?}", test.errors);
            assert_eq!(test.status, Status::Admitted, "{of}: {:?}", test.errors);
            assert_eq!(test.status, Status::Rejected, "{:?}", test.errors);
            dear: 0,
            dear: 9,
            dear: 9,
            each(&|k| format!("{} {former} {open}", link(k)))
            first_to_last,
            first_to_last,
            first_to_last: true,
            format!("(x{k} : L zero) → {wrapper} x{k} ({t})")
            format!("let e{k} : Eq ℕ k{k} {value} = rfl in ")
            former: "×",
            former: "→",
            former: "→",
            if early {
            large < small * 6,
            large < small * 8,
            large < small * 8,
            let c = check_file(
            let c = check_file(&a_dear_codomain(first), antt_terms::StackBudget::UNLIMITED);
            let c = check_file(&text, antt_terms::StackBudget::UNLIMITED);
            let c = check_file(&text, stack);
            let mut text = dependent_places(12, variable, 7);
            let nest = |f: &str, x: &str| {
            let test = c.decls.iter().find(|x| x.name == "test").expect("test");
            let test = c.decls.iter().find(|x| x.name == "test").expect("test");
            let test = c.decls.iter().find(|x| x.name == "test").expect("test");
            let test = c.decls.iter().find(|x| x.name == "test").expect("test");
            let told = format!("{:?} {:?}", test.errors, test.notes);
            let value = if k == wrong { "zero" } else { "(suc zero)" };
            links,
            links: 40,
            links: 60,
            n
            n,
            steps_of(format!(
            tail: 0,
            tail: 0,
            tail: 12,
            test.steps.elaboration
            test.steps.elaboration
            told.contains("TypeMismatch") && !told.contains("internal"),
            }
            };
         (λ (f : (e : E3 (suc (suc zero)) (suc zero)) → L (slowN (p2 ({dear})) zero)). zero) in zero\n"
         abbrev all : N → R\nall n = record {{ {}}}\n\n\
         abbrev dbl : ℕ → ℕ\ndbl zero = zero\ndbl (suc n) = suc (suc (dbl n))\n\n\
         abbrev dbl : ℕ → ℕ\ndbl zero = zero\ndbl (suc n) = suc (suc (dbl n))\n\n\
         abbrev dbl : ℕ → ℕ\ndbl zero = zero\ndbl (suc n) = suc (suc (dbl n))\n\n\
         abbrev K : {{A : Type 0}} → A → Type 0 → Type 0\nK a B = B\n\n\
         abbrev L : ℕ → Type 0\nL zero = ℕ\nL (suc n) = ℕ\n\n\
         abbrev L : ℕ → Type 0\nL zero = ℕ\nL (suc n) = ℕ\n\n\
         abbrev L : ℕ → Type 0\nL zero = ℕ\nL (suc n) = ℕ\n\nabbrev K : {{A : Type 0}} → A → Type 0 → Type 0\nK a B = B\n\n\
         abbrev P : Type 0 → Type 0 → Type 0\nP A B = A\n\n\
         abbrev p2 : ℕ → ℕ\np2 zero = suc zero\np2 (suc n) = dbl (p2 n)\n\n\
         abbrev p2 : ℕ → ℕ\np2 zero = suc zero\np2 (suc n) = dbl (p2 n)\n\n\
         abbrev pick : (m : ℕ) → (b : ℕ) → (({}) → ℕ) → ℕ\npick m b f = zero\n\n\
         abbrev pick : (m : ℕ) → (n : ℕ) → (((e : E3 m n) → L (slowN (p2 ({dear})) zero)) → ℕ) → ℕ\npick m n f = zero\n\n\
         abbrev pick : ({}: ℕ) → (({}ℕ) → ℕ) → ℕ\npick {}f = zero\n\n{}",
         abbrev pick : {binder}({ms}: ℕ) → (({head} {ms}→ ℕ) → ℕ) → ℕ\npick {argument}{ms}f = zero\n\n{test}",
         abbrev pick : {}(({}{end}) → ℕ) → ℕ\npick {}f = zero\n\n\
         abbrev pub B : ℕ → ℕ → (a : A) → ℕ → Type 0\nB zero k a b = a.p k\nB (suc n) k a b = B n (dbl k) a b × B n (suc (dbl k)) a b\n\n\
         abbrev pub B {{ℓ}} : ℕ → ℕ → (a : A) → Type 0\nB zero k a = a.p k\nB (suc n) k a = B {{ℓ}} n (dbl k) a × B {{ℓ}} n (suc (dbl k)) a\n\n\
         abbrev pub D : ℕ → ℕ → (a : A) → G a → Type 0\nD zero k a w = a.p k\nD (suc n) k a w = D n (dbl k) a w × D n (suc (dbl k)) a w\n\n\
         abbrev pub F : ℕ → Type 0\nF zero = ℕ → ℕ\nF (suc n) = ℕ\n\n\
         abbrev pub plus : ℕ → ℕ → ℕ\nplus zero m = m\nplus (suc n) m = suc (plus n m)\n\n\
         abbrev pub pz : Pair ℕ ℕ\npz = mkp zero zero\n\n\
         abbrev pub sndp : {{A B : Type 0}} → Pair A B → B\nsndp (mkp a b) = b\n\n\
         abbrev pub T : (a : A) → G a → Type 0\nT a w = (x : a.q zero) → K x (D ({depth}) zero a w)\n\n\
         abbrev pub T : (a : A) → ℕ → Type 0\nT a b = (x : a.q zero) → K x (E b)\n\n\
         abbrev pub T {{ℓ}} : (a : A) → Type 0\nT a = (x : a.q zero) → K x (E {{ℓ}})\n\n\
         abbrev pub test : (a : A) (b : ℕ) → T a b → S a (B ({depth}) zero a b) → ℕ\ntest a b t s = «use» t s\n"
         abbrev pub test : (a : A) (w : G a) → T a w → S a w → ℕ\ntest a w t s = «use» t s\n"
         abbrev pub test : ℕ\ntest = let k : ℕ = _ in let j : ℕ = _ in let t : Pair ℕ (F (plus k j)) = pz in \
         abbrev pub test {{ℓ}} : (a : A) → T {{ℓ}} a → S a (B {{ℓ}} ({depth}) zero a) → ℕ\ntest a t s = «use» t s\n"
         abbrev pub «use» : (n : ℕ) → F n → ℕ\n«use» zero g = g zero\n«use» (suc n) y = y\n\n\
         abbrev pub «use» : {{a : A}} {{b : ℕ}} → T a b → S a (B ({depth}) zero a b) → ℕ\n«use» t s = zero\n\n\
         abbrev pub «use» : {{a : A}} {{w : G a}} → T a w → S a w → ℕ\n«use» t s = zero\n\n\
         abbrev pub «use» {{ℓ}} : {{a : A}} → T {{ℓ}} a → S a (B {{ℓ}} ({depth}) zero a) → ℕ\n«use» t s = zero\n\n\
         abbrev slowN : ℕ → ℕ → ℕ\nslowN zero a = a\nslowN (suc n) a = slowN n a\n\n\
         abbrev slowN : ℕ → ℕ → ℕ\nslowN zero a = a\nslowN (suc n) a = slowN n a\n\n\
         abbrev T : B → Type 0\nT tt = N → N\nT ff = N\n\nabbrev and : B → B → B\nand tt x = x\nand ff x = ff\n\n\
         abbrev test : (k : (b : B) → T b) → N\ntest k =\n{}    let i : B = {index} in\n{}{}    f1 ze\n",
         abbrev test : ℕ\ntest = let k : ℕ = _ in let b : ℕ = _ in let r : ℕ = pick (dbl k) b (λ (f : {}). zero) in \
         abbrev test : ℕ\ntest = let k : ℕ = _ in let r : ℕ = pick ({first}) k \
         abbrev test : ℕ\ntest = {}let r : ℕ = pick {}(λ (f : {}{end}). zero) in {decisions}r\n",
         axiom Q : R → Type 0\naxiom c : R → R\n\nabbrev sel : B → N → N\nsel tt n = n\nsel ff n = n\n\n\
         data E3 : ℕ → ℕ → Type 0 where\n  mk3 : (a b : ℕ) → E3 a b\n\n\
         data E3 : ℕ → ℕ → Type 0 where\n  mk3 : (a b : ℕ) → E3 a b\n\n\
         data Eq (A : Type 0) (a : A) : A → Type 0 where\n  rfl : Eq A a a\n\n\
         data Eq (A : Type 0) (a : A) : A → Type 0 where\n  rfl : Eq A a a\n\n\
         data KD {{A : Type 0}} (a : A) (B : Type 0) : Type 0 where\n  mkKD : B → KD a B\n\n\
         data W : B → Type 0 where\n  wtt : W tt\n  wff : W ff\n\n\
         let e : Eq ℕ k (suc zero) = rfl in zero\n",
         let e3 : Eq ℕ r zero = rfl in r\n"
         let r : ℕ = «use» (plus k j) (sndp t) in let e1 : Eq ℕ k zero = rfl in let e2 : Eq ℕ j ({j}) = rfl in \
         needs : (b : B) (n : N) → Q (c (c (c (all (sel b n))))) → Id B b b → N\nneeds b n p e = ze\n\n\
         pub data Eq (A : Type 0) (a : A) : A → Type 0 where\n  rfl : Eq A a a\n\n\
         pub data Pair (A B : Type 0) : Type 0 where\n  mkp : A → B → Pair A B\n\n\
         pub record A : Type 1 where\n  pub p : ℕ → Type 0\n  pub q : ℕ → Type 0\n\npub data E (n : ℕ) : Type 0 where\n  mk : E n\n\n\
         pub record A : Type 1 where\n  pub p : ℕ → Type 0\n  pub q : ℕ → Type 0\n\npub data E {{ℓ}} : Type 0 where\n  mk : E\n\n\
         pub record A : Type 1 where\n  pub p : ℕ → Type 0\n  pub q : ℕ → Type 0\n\npub record G (a : A) : Type 0 where\n  pub g : ℕ\n\n\
         pub record S (a : A) (w : G a) : Type 0 where\n  pub s : ℕ\n\n\
         pub record S (a : A) (X : Type 0) : Type 0 where\n  pub s : ℕ\n\n\
         pub record S (a : A) (X : Type 0) : Type 0 where\n  pub s : ℕ\n\n\
         test : (y : B) (n : N) → Q (c (c (c (all (sel y n))))) → Id B y y → N\ntest y n p e = needs _ n p e\n",
        "(a0 : ℕ) → {}Type 0",
        "25 links took {small} elaboration steps, 100 took {large}: more than 20 times"
        "32 blanks and waits took {small} elaboration steps, 128 took {large}: more than 24 times"
        "a chain of 10 took {small} elaboration steps, one of 40 took {large}: more than 8 times"
        "a depth of 4 took {small} elaboration steps, a depth of 12 took {large}: the leaves were compared"
        "a depth of 4 took {small} elaboration steps, a depth of 12 took {large}: the leaves were compared"
        "a depth of 4 took {small} elaboration steps, a depth of 12 took {large}: the leaves were compared"
        "abbrev test : ℕ\ntest = {}let r : ℕ = pick {}(λ (f : {wanted}). zero) in {}r\n",
        "data B : Type 0 where\n  tt ff : B\n\ndata N : Type 0 where\n  ze : N\n  su : N → N\n\n\
        "data N : Type 0 where\n  ze : N\n\ndata B : Type 0 where\n  tt ff : B\n\nrecord R : Type 0 where\n{}\n\
        "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\n\
        "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\n\
        "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\n\
        "decided first to last: {forward} elaboration steps; last to first: {backward}: more than 4 times"
        "decided first to last: {forward} elaboration steps; last to first: {backward}: more than twice"
        "pub data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\n\
        "under a definition: {folded} elaboration steps; under a data type: {data}: more than 3 times"
        "with a wait in the domains: {waits} elaboration steps; without: {plain}: over 2,000 more"
        "zero ".repeat(n),
        "{PLAIN}abbrev Fm : ℕ → Type 0\nFm n = ℕ\n\ndata DN : {kind} where\n  mkN : DN {}\n\n\
        "{PLAIN}abbrev K : {{A : Type 0}} → A → Type 0 → Type 0\nK a B = B\n\n\
        "{PLAIN}abbrev K : {{X : Type 0}} → X → Type 0 → Type 0\nK x B = B\n\n\
        "{PLAIN}abbrev K : {{X : Type 0}} → X → Type 0 → Type 0\nK x B = B\n\n\
        "{PLAIN}abbrev K : {{X : Type 0}} → X → Type 0 → Type 0\nK x B = B\n\n\
        "{PLAIN}abbrev pick : ({}: ℕ) → (({}) → ℕ) → ℕ\npick {}f = zero\n\n{}",
        &format!("{head} {}→ ℕ", "(suc (suc zero)) ".repeat(n)),
        ("", String::new())
        ("(", ")".repeat(n))
        ("DN", String::new(), "")
        ("g", format!("(g : {kind}) "), "g ")
        (1..=n).map(decided).collect()
        (1..=n).rev().fold(end.to_string(), |t, k| {
        (1..=n).rev().map(decided).collect()
        (1..n)
        )
        )
        ),
        );
        );
        );
        );
        );
        );
        );
        .collect();
        .fold(format!("c{d}"), |rest, k| format!("and c{k} ({rest})"));
        .map(|k| format!("let a{} : N = c a{k} a{k} in ", k + 1))
        .rev()
        antt_terms::with_large_stack(move |_| {
        antt_terms::with_large_stack(move |_| {
        antt_terms::with_large_stack(move |_| {
        antt_terms::with_large_stack(move |stack| {
        assert!(
        assert!(
        assert!(
        assert!(
        assert!(test.steps.elaboration < 10_000, "{:?}", test.steps);
        assert_eq!(test.status, Status::Admitted, "{:?}", test.errors);
        assert_eq!(test.status, Status::Admitted, "{:?}", test.errors);
        assert_eq!(test.status, Status::Admitted, "{:?}", test.errors);
        assert_eq!(test.status, Status::Admitted, "{:?}", test.errors);
        assert_eq!(test.status, Status::Admitted, "{d}: {:?}", test.errors);
        assert_eq!(test.status, Status::Rejected, "{:?}", test.errors);
        blanks_then_decisions(
        blanks_then_decisions(n, &chain(&|_| "E3 (suc (suc zero)) zero".to_string()), n),
        chain("E3 (suc (suc zero)) (suc zero)"),
        chain("E3 m b"),
        chain(&|k| format!("E3 m{k} zero")),
        each(&|k| format!("    let c{k} : B = _ in\n")),
        each(&|k| format!("    let f{k} : N → N = k i in\n")),
        each(&|k| format!("    let w{k} : W c{k} = wtt in\n")),
        each(&|k| format!("  f{k} : N\n")),
        each(&|k| format!("(a{k} : ℕ) → ")),
        each(&|k| format!("(dbl k{k}) ")),
        each(&|k| format!("(dbl k{k}) ")),
        each(&|k| format!("(x{k} : E3 m{k} zero) → ")),
        each(&|k| format!("(x{k} : L (slowN (p2 ({dear})) zero)) {former} ")),
        each(&|k| format!("(x{k} : L a{k}) {former} ")),
        each(&|k| format!("a{k} ")),
        each(&|k| format!("f{k} = n; ")),
        each(&|k| format!("let k{k} : ℕ = _ in ")),
        each(&|k| format!("let k{k} : ℕ = _ in ")),
        each(&|k| format!("m{k} ")),
        each(&|k| format!("m{k} ")),
        each(&|k| format!("m{k} ")),
        each(&|k| format!("m{k} ")),
        each(&|k| {
        folded < data * 3,
        format!(
        forward < backward * 2,
        forward < backward * 4,
        large < small * 2,
        large < small * 2,
        large < small * 20,
        large < small * 24,
        large < small * 8,
        large < small + 100,
        let (small, large) = (steps(40), steps(160));
        let (small, large) = (steps(50), steps(200));
        let (small, large) = (steps(80), steps(320));
        let c = check_file(
        let c = check_file(
        let c = check_file(&storm(d), antt_terms::StackBudget::UNLIMITED);
        let c = check_file(&text, antt_terms::StackBudget::UNLIMITED);
        let c = check_file(&text, stack);
        let checked = check_file(&chain(&c), antt_terms::StackBudget::UNLIMITED);
        let steps = |n: usize| {
        let steps = |n| steps_of(dependent_places(n, variable, n));
        let steps = |n| steps_of(plain_chain(n, former, nested));
        let test = (checked.decls.iter())
        let test = c.decls.iter().find(|x| x.name == "test").expect("test");
        let test = c.decls.iter().find(|x| x.name == "test").expect("test");
        let test = c.decls.iter().find(|x| x.name == "test").expect("test");
        let test = c.decls.iter().find(|x| x.name == "test").expect("test");
        let test = c.decls.iter().find(|x| x.name == "test").expect("test");
        let text = format!(
        let told = format!("{:?} {:?}", test.errors, test.notes);
        n,
        steps_of_a_chain(Chain {
        steps_of_a_chain(Chain {
        steps_of_a_chain(Chain {
        test
        test.replace(
        test.steps.elaboration
        test.steps.elaboration
        test.steps.elaboration
        waits < plain + 2_000,
        wrong,
        })
        })
        })
        })
        })
        })
        }),
        });
        });
        };
     abbrev pub dbl : ℕ → ℕ\ndbl zero = zero\ndbl (suc n) = suc (suc (dbl n))\n\n\
     pub data E3 : ℕ → ℕ → Type 0 where\n  mk3 : (a b : ℕ) → E3 a b\n\n";
     pub data Eq (A : Type 0) (a : A) : A → Type 0 where\n  rfl : Eq A a a\n\n\
    )
    )
    )
    )
    )
    )
    )
    )
    )
    )
    )
    )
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
    .replace("pick ", &format!("pick {argument}"));
    /// `→` or `×`
    /// the annotation's domains take some 2 to this power steps each to compute
    /// the chain ends in a closed type, written out, of some 2 to this power nodes
    antt_terms::with_large_stack(move |_| {
    antt_terms::with_large_stack(move |_| {
    antt_terms::with_large_stack(move |_| {
    antt_terms::with_large_stack(move |stack| {
    antt_terms::with_large_stack(|_| {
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
    dear: usize,
    first_to_last: bool,
    for (former, nested) in [("→", false), ("×", false), ("×", true)] {
    for (variable, early) in [(false, false), (true, false), (false, true), (true, true)] {
    for head in ["axiom S : ℕ → ℕ → ℕ", "S : ℕ → ℕ → ℕ\nS a b = a"] {
    for of in ["Q", "Path N ze"] {
    for variable in [false, true] {
    format!(
    format!(
    format!(
    format!(
    format!(
    format!(
    format!(
    format!(
    format!(
    format!(
    format!(
    format!(
    former: &'static str,
    let (folded, data) = (steps("K"), steps("KD"));
    let (forward, backward) = (steps(true), steps(false));
    let (forward, backward) = (steps(true), steps(false));
    let (head, binder, argument) = if variable {
    let (n, former) = (c.links, c.former);
    let (open, close) = if nested {
    let (small, large) = (steps(10), steps(40));
    let (small, large) = (steps(25), steps(100));
    let (small, large) = (steps(4), steps(12));
    let (small, large) = (steps(4), steps(12));
    let (small, large) = (steps(4), steps(12));
    let (small, large) = (steps_of_a_storm(32), steps_of_a_storm(128));
    let (waits, plain) = (steps("dbl k"), steps("suc (suc zero)"));
    let chain = |end: &str| {
    let chain = |link: &dyn Fn(usize) -> String| {
    let dear = format!("{}zero{}", "suc (".repeat(12), ")".repeat(12));
    let dear = format!("{}zero{}", "suc (".repeat(c.dear), ")".repeat(c.dear));
    let decided = |k: usize| format!("let e{k} : Eq ℕ k{k} zero = rfl in ");
    let decisions: String = if c.first_to_last {
    let depth = format!("{}zero{}", "suc (".repeat(n), ")".repeat(n));
    let depth = format!("{}zero{}", "suc (".repeat(n), ")".repeat(n));
    let depth = format!("{}zero{}", "suc (".repeat(n), ")".repeat(n));
    let each = |f: &dyn Fn(usize) -> String| (0..24).map(f).collect::<String>();
    let each = |f: &dyn Fn(usize) -> String| (0..n).map(f).collect::<String>();
    let each = |f: &dyn Fn(usize) -> String| (0..n).map(f).collect::<String>();
    let each = |f: &dyn Fn(usize) -> String| (0..n).map(f).collect::<String>();
    let each = |f: &dyn Fn(usize) -> String| (0..n).map(f).collect::<String>();
    let each = |f: &dyn Fn(usize) -> String| (1..=d).map(f).collect::<String>();
    let each = |f: &dyn Fn(usize) -> String| (1..=n).map(f).collect::<String>();
    let end = format!("{}{tail}{}", each(&|k| format!("K x{k} (")), ")".repeat(n));
    let index = (1..d)
    let kind = format!(
    let lets: String = (0..30)
    let ms = each(&|k| format!("m{k} "));
    let steps = |first: &'static str| {
    let steps = |first_to_last| {
    let steps = |first_to_last| {
    let steps = |links| {
    let steps = |n| steps_of(a_blank_that_nothing_looks_at_is_handed_down(n));
    let steps = |n| steps_of(chain_with_solved_metavariables(n));
    let steps = |n| steps_of(the_walk_lacks_a_level_that_a_kept_pair_solves(n));
    let steps = |n| steps_of(the_walk_lacks_what_a_kept_pair_solves(n));
    let steps = |wrapper: &'static str| {
    let tail = (0..c.tail).fold("ℕ".to_string(), |t, _| format!("P ({t}) ({t})"));
    let test = blanks_then_decisions(
    let test = if variable {
    let text = format!(
    links: usize,
    tail: usize,
    }
    }
    }
    }
    }
    } else {
    } else {
    } else {
    } else {
    })
    })
    })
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
//! (`NoSolutionIsGivenPastAPlaceThatWaits` and its kin); here, what it costs, and one verdict that needs a part to wait twice.
//! A comparison stops where it must wait, and is taken apart (spec §5.3). The verdicts are held by fixtures
/// [`the_walk_lacks_what_a_kept_pair_solves`] with the level argument of `B` itself in the blank's place.
/// `d` blanks under one index, `T (and c1 (and c2 (… cd)))`, and `d` terms whose type check waits for that index. The blanks are then
/// `D` hands `w` down to each of its 2ⁿ leaves and never looks at it.
/// `n` blanks, a call of `pick` at `dbl` of each, with a λ whose annotation is `wanted`, and then a line that decides each blank, first to last:
/// `n` types `E3 mₖ zero`, each of which waits for a blank of its own, and then `ℕ`, joined by `former`. `→` gives a chain of plain arrows. `×`
/// `pz : Pair ℕ ℕ` is wanted at `Pair ℕ (F (plus ?k ?j))`. The comparison of the two types is taken apart: the first place holds, and
/// `sndp pz zero`, a number applied, and the evaluator would break.
/// `T`s is kept, and run again when that walk has ended: both blanks are solved, and conversion tells the two
/// `use`'s blanks `a` and `w` are decided by `S a w`, a record type, whose parameters conversion compares in turn. `T a w` is a definition, so it
/// `ℕ ≟ F (plus ?k ?j)` is posted by itself. `e1` decides `k`, and that part is run again and waits again, for `j`. The argument `j` is the term that `e2` sets the blank `j` to.
/// A chain of `n` Πs in which every domain holds at once and each codomain stands under `wrapper`: `K`, a definition that throws its first
/// A chain of `n` Πs with named binders that nothing mentions. In the annotation each domain stands under `K`, whose implicit argument is a
/// A chain of Σs costs more than one of Πs: each field type is computed some eleven times. But four times the chain is about five
/// A nest of a constant's calls, each in the first place of the next, is taken apart with no run of conversion over the rest at each layer.
/// A part in which conversion is known to stop is taken apart without conversion being run on it first, through a folded call too.
/// A place that differs is found when the spine, taken up several times by then, comes to it: as a part that waited and fails, or, with
/// A spine of `n` places, each of whose types mentions the place before it, and each of which waits for a blank of its own: of the type
/// A λ's annotation, a chain of Πs or of Σs, meets the domain that `pick` gives it. Each domain in `pick`'s waits for a blank of its own, and
/// and the chain costs what it cost before that was asked: four times the links are some fourteen times
/// are run again, compute one step and wait again.
/// argument away, or `KD`, a data type. The one wait, `2 ≟ dbl ?k`, is at the chain's end.
/// argument takes some 2¹² steps to compute. `first` is what is written for `dbl k`.
/// as `suc zero`, whose double is the 2 of the annotations below, but for the blank at `wrong` (if there is one), as `zero`.
/// as it was unfolded. Were it posted as the caller wrote it, each re-run would compute the index from its
/// be computed again under a fresh variable: at 40 that took over seven times the steps of the other order.
/// beginning, which is another factor of four.
/// calls equal from their arguments. Run again as soon as its last part held, with `?w` open, no two calls of `D` could be told equal from
/// codomain, and the walk over `S`'s parameters comes next to `B`, which hands `b` down to each of its 2ⁿ leaves and never looks at it.
/// Conversion stopped in the domains and never came to the codomains, so these are not marked as a pair in which it stops.
/// Conversion tries to tell the two calls of `B` equal from their arguments and asks about `?b`, which the unifier may not solve there. Before
/// decided in the order 1 … d. Each decision unsticks the index by one step and sticks it on the next blank, so all `d` comparisons
/// Decided last to first, nothing moves until the last decision, and the comparison is run again once. Decided first to last, each decision
/// decides neither: it is compared unfolded, its domain waits for the field `q` of `a`, and its codomain, which mentions its variable, is left.
/// domains hold by now, both calls would be unfolded to their head forms. The other text has no wait at all.
/// each codomain mentions its variable, through the chain of `K`s. The blanks are then decided first to last, or last to first.
/// Each decision lets one place hold, and the places that have held are passed at a look each (a known cost): four times the places are some seven times the
/// field, they cost 24⁴ places.
/// follows, a word each: a known cost, n² / 2 words.)
/// former `DN`, or, with `variable`, of a variable `g` of `DN`'s type. The blank at `wrong` is decided so that its place differs.
/// Four times the blanks and the waits are sixteen times the re-runs, and about that in steps. A pair that has no parts is posted as far
/// gives ONE record type of n + 1 fields, and with `nested`, which brackets each rest, a chain of pair types.
/// its blank decided `early`, a line before the place before it has its own decided, as a place that differs when the spine is taken up.
/// lets one domain hold, and what was left of that layer, the codomains, is run from there: some two and a half
/// level, and conversion reads the two level arguments once more: one head, equal from its arguments. Before the unifier's answer could have conversion read the levels again, all 2ⁿ leaves
/// No codomain, and no later field, mentions a variable, on either side. So every place of each layer is run, and no layer but the rule's
/// no further than the first mention. Here each `K xᵢ` shows its variable outright, before the tail of 2¹² nodes. Were the
/// one wait: at 100 links that took seventeen times the steps of the chain under a data type.
/// own comparison is run again, and that once. That nothing mentions a binder is learned by one walk: of the whole chain of arrows or of
/// pairs, or of the record type's fields. So four times the chain is four times the steps.
/// solutions put in place first, each layer would walk that tail: that took 4.6 times the steps of the last-to-first order.
/// solved metavariable, applied, as every metavariable is, to all the variables in scope.
/// steps. Run again from its first place at each decision, a type former's took fourteen times.
/// tells the unifier first (`Flex::same_definition_at_levels_apart`), the unifier runs what was kept, the pair of the two `T`s solves the
/// The definitions that the two texts below share.
/// The domains `E3 2 1` and `E3 (dbl ?k) ?k` hold once the second place has decided `k`. The codomains are one folded call, written twice, whose
/// The elaboration steps of `test` in [`chain`], which is admitted.
/// The elaboration steps of `test` in [`storm`], which is admitted.
/// The elaboration steps of `test` in `text`, which is admitted.
/// The mirror image of [`a_blank_that_nothing_looks_at_is_handed_down`]. Here the parked pair of the two `T`s is what solves `b`, in its
/// the pair kept until the walk had ended, the two calls would be compared unfolded: 321,263 steps at 12, where 792 are taken now.
/// The run of check whose comparison was taken apart waits for every part, and for a part that waits again: `t` is stood for until the
/// the steps. With the solutions put in place at every link it was thirty-two times.
/// the unifier gives that attempt up, it runs what was kept: the pair of the two `T`s, which solves `?b`. Were
/// The walk over `S a w ≡ S ?a ?w` solves `?a`'s fields, which lets the domains of `T` hold, and then comes to `?w`. The parked pair of the two
/// their arguments, and all 2ⁿ leaves were compared: 320,245 steps at 12, where 593 are taken now.
/// They go to conversion, which finds the two spines equal and unfolds nothing. Were they marked because the
/// Thirty calls of an axiom, each on the one before twice, over a blank that waits. As a tree the pair has 2³⁰ places. It stands as an argument, and as a side of an equation.
/// Three calls of an axiom, one inside the other, at a record type of 24 fields, and a blank that waits in each field of the innermost argument. Taken apart field by
/// times the steps of the other order. Were it run from the top of the comparison at each decision, every domain that had held would
/// times the steps, not sixteen.
/// Two calls of `B` at level arguments that are not yet known to agree are not one head for conversion, which is about to unfold both. It
/// were compared: 321,090 steps at 12, where 667 are taken now.
/// Were conversion run on each codomain under `K`, each run would walk the rest of the chain down to the
/// What a chain is made of ([`chain`]).
/// Whether the LEFT codomain mentions its variable too is asked only to spare a run. So the solutions are not put in place for it,
/// Whether the rest of a layer mentions a place is read off the text as it is written where that settles it, and
/// whole has held. With `j` decided as `zero` the type is `Pair ℕ (ℕ → ℕ)`, and the part fails. Were `t` let through before that, `r` would be
/// With each layer run again over all beneath it, and each asked by a walk of its own, the arrows took fourteen times. (Nested pair types hold the variables of what
const PLAIN: &str = "pub data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\n\
fn a_blank_that_nothing_looks_at_is_handed_down(n: usize) -> String {
fn a_chain_of_folded_calls_is_not_walked_once_for_each_link() {
fn a_chain_of_plain_arrows_or_pairs_costs_about_its_length() {
fn a_chain_of_sigmas_costs_about_its_length() {
fn a_dear_codomain(first: &str) -> String {
fn a_nest_of_a_constants_calls_costs_about_its_depth() {
fn a_pair_that_is_run_again_waits_until_the_walk_has_ended() {
fn a_pair_that_waits_again_is_not_run_from_its_beginning() {
fn a_part_waits_twice(j: &str) -> String {
fn a_place_that_conversion_never_came_to_is_not_unfolded() {
fn a_question_that_only_spares_a_run_puts_no_solutions_in_place() {
fn a_shared_pair_is_taken_apart_once() {
fn a_spine_is_taken_up_where_it_left_off() {
fn a_spine_that_was_taken_up_is_refused_where_a_later_place_differs() {
fn a_term_is_stood_for_until_every_part_of_its_comparison_has_held() {
fn blanks_then_decisions(n: usize, wanted: &str, wrong: usize) -> String {
fn chain(c: &Chain) -> String {
fn chain_with_solved_metavariables(n: usize) -> String {
fn dependent_places(n: usize, variable: bool, wrong: usize) -> String {
fn plain_chain(n: usize, former: &str, nested: bool) -> String {
fn steps_of(text: String) -> u64 {
fn steps_of_a_chain(c: Chain) -> u64 {
fn steps_of_a_storm(d: usize) -> u64 {
fn storm(d: usize) -> String {
fn the_walk_lacks_a_level_that_a_kept_pair_solves(n: usize) -> String {
fn the_walk_lacks_what_a_kept_pair_solves(n: usize) -> String {
fn to_ask_whether_the_rest_mentions_a_place_does_not_walk_the_rest() {
fn two_spines_on_one_head_are_taken_apart_once_at_a_record_type() {
fn what_a_layer_left_is_run_from_that_layer() {
fn what_was_kept_is_run_before_an_attempt_is_given_up() {
fn what_was_kept_is_run_before_two_calls_at_an_open_level_are_unfolded() {
fn wrapped_chain(n: usize, wrapper: &str) -> String {
struct Chain {
use crate::session::{Status, check_file};
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
