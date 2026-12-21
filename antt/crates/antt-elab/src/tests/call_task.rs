









































                "let a{} : ℕ = suc a{k} in let p{k} : Path ℕ (suc a0) (suc y) = {call} in ",
                "t : Q big → let m : ℕ = add big zero in {first} × Q m\nt h = ({beside}, search steps {steps})\n"
                k + 1
             data Both (A : Type 0) : Type 0 where\n  both : ℕ → Tree A → Both A\n\ndata S (x : Both ℕ) : Type 0 where\n\n\
             data Tree (A : Type 0) : Type 0 where\n  leaf : Tree A\n  node : Tree A → Tree A → Tree A\n\ndata R (x : Tree ℕ) : Type 0 where\n\n\
             join : Both ℕ → Both ℕ → Tree ℕ\njoin a b = leaf\n\n\
             let unused : {named} → Path ℕ zero zero = λ x i. zero in simp (used, unused)\n"
             t : (f : ℕ → ℕ → ℕ) (v0 : {of}) (n : ℕ) → Path ℕ (add n zero) n\nt f v0 n = {lets}\
             used : (n : ℕ) → Path ℕ (add n zero) n\nused zero = λ i. zero\nused (suc n) = λ i. suc (used n i)\n\n\
            "",
            "",
            ", search steps 1000".repeat(calls)
            "abbrev E : ℕ → ℕ → Type 0\nE a b = (i : 𝕀) → ℕ [ i = 0 ↦ a | i = 1 ↦ b ]\n
            "abbrev Eq : ℕ → ℕ → Type 0\nEq a b = (i : 𝕀) → ℕ [ i = 0 ↦ a | i = 1 ↦ b ]\n\ntwo : ℕ → ℕ → ℕ\ntwo a b = a\n\n\
            "abbrev Path : (A : Type 0) → A → A → Type 0\nPath A a b = (i : 𝕀) → A [ i = 0 ↦ a | i = 1 ↦ b ]\n\n\
            "first_of (search (h, same ok) steps 3000, search)".into(),
            "is not a constructor",
            "let u{} : ℕ = {value} in let p{k} : P x = search ok in ",
            "more than 3000 steps",
            "Q (add big zero) × ".repeat(16),
            "same : Q (add big zero) → Q (add big zero)\nsame q = q\n\nt : Q big → Q (add big zero)\nt h = {call}\n"
            "search, ".repeat(16)
            "t : (n : ℕ) → Q big → Q (add (dbl big) zero) → Q (dbl big)\nt zero h k = k\nt (suc n) h k = search ({entry})\n"
            "t : Q big → {first} × {}P zero\nt h = (search ok, {}ok)\n",
            "t n a b c d k e = DEAR let f = λ (q : {q})⋅ let x : a ≡ b = rw e (keep {listed} (λ _⋅ b)) in x in e"
            "unfold lemma in ok",
            "{before}t : Far (dbl (dbl (dbl (dbl big)))) × P zero → ℕ → P zero\nt c zero = {first}\nt c (suc n) = {second}\n"
            "{call}: {said}"
            "{twice}: {:?}",
            )
            );
            ..CheckOptions::on(stack)
            .errors
            .errors
            .first()
            .first()
            .map(|e| e.words().into_owned())
            .map_or(String::new(), |e| e.words().into());
            .replace("zero", &format!("n{k}"))
            [Some(def.ty), def.body.term()].map(|t| t.map(|t| printer.term(&[], t)))
            assert_eq!(the_last(&c).status, status, "{beside}, {steps}");
            c
            d.steps
            d.steps.elaboration + d.steps.kernel < 100_000,
            format!(
            format!("first_of ({dear}, search steps 2000)"),
            format!("first_of ({dear}, {dear}, {dear}, {dear}, {dear}, search)"),
            format!("let v{} : {of} = {value} in ", k + 1)
            format!("rw same at (let x : P zero = {call} in x)"),
            format!("unfold big in first_of ({dear}, {dear}, {dear}, {dear}, search)"),
            k + 1
            let c = check_file_with(&text, CheckOptions::on(stack));
            let c = under(50_000_000, &text);
            let text = format!(
            let value = twice.replace('v', &format!("v{k}"));
            record_info: true,
            said.contains(told) && said.is_empty() == told.is_empty(),
            SPOIL_THE_CLAUSES_OF.set(None);
            SPOIL_THE_CLAUSES_OF.set(Some("t".to_string()));
            t : (u0 x : ℕ) (f : ℕ × ℕ → ℕ) (p : ℕ × ℕ) → ((a b : ℕ) → Eq (f (a, b)) a) → Eq (f p) p.0\nt u0 x f p l = {before}rw l\n"
         abbrev f : ℕ → ℕ\nf zero = zero\nf (suc n) = suc (suc n)\n\n\
         let dear : ℕ = e ({}suc zero{}) in search\n",
         t : (a b : ℕ) → a ≡ b → b ≡ a → P a\nt a b e f = {}a{}\n",
         t : (v0 : Type 0) (n : ℕ) → P zero\nt v0 n = {lets}let a : W ℕ = w n in let u : v20 × C (w n) × C (w n) → Q zero = search in ok\n"
         t : (y c : ℕ) → Q (f (suc y)) → c ≡ c → P c → P c\nt y c w e g = {}g{}\n",
         usef : (x : ℕ) → Q (f x) → (c : ℕ) → P c → P c\nusef x w c g = g\n\n\
        " in x) (λ _⋅ b))".repeat(12)
        "(two x ".repeat(8_000),
        "(two x ".repeat(8_000),
        ")".repeat(12)
        ")".repeat(22)
        ")".repeat(30)
        ")".repeat(8_000),
        ")".repeat(8_000),
        "))".repeat(16)
        "))".repeat(20)
        "abbrev Eq : ℕ → ℕ → Type 0\nEq a b = (i : 𝕀) → ℕ [ i = 0 ↦ a | i = 1 ↦ b ]\n\ntwo : ℕ → ℕ → ℕ\ntwo a b = a\n\nat : {{B G : Type 0}} → (B → G) → B → G\nat f b = f b\n\n\
        "d (".repeat(22),
        "data Of (A : Type 0) (a : A) : Type 0 where\n\nabbrev Eq : ℕ → ℕ → Type 0\nEq a b = (i : 𝕀) → ℕ [ i = 0 ↦ a | i = 1 ↦ b ]\n\n\
        "data W (A : Type 0) : Type 0 where\n  w : ℕ → W A\n\ndata C (x : W (P zero)) : Type 0 where\n\n\
        "dup (".repeat(12),
        "first_of (search steps 1, search), ".repeat(16)
        "infix 4 ◌≡◌\nabbrev ◌≡◌ : ℕ → ℕ → Type 0\na ≡ b = (i : 𝕀) → ℕ [ i = 0 ↦ a | i = 1 ↦ b ]\n\n\
        "infix 4 ◌≡◌\nabbrev ◌≡◌ : ℕ → ℕ → Type 0\na ≡ b = (i : 𝕀) → ℕ [ i = 0 ↦ a | i = 1 ↦ b ]\n\n\
        "let p : P x = search ok in ".repeat(60)
        "let p : P x = search ok in ".repeat(60),
        "let q : Eq (two (f u) x) (two x x) = at (λ z. simp (z, l)) e in ".repeat(20)
        "let u1 : ℕ = {} in {}",
        "let y : P _ = ok in let x : P zero = {call} in let e : Id (P zero) y y = refl in x"
        "P x × ".repeat(200),
        "P x × ".repeat(60),
        "Q (add big zero) × ".repeat(16),
        "Q (add big zero) × ".repeat(16),
        "rw e (keep (let x : a ≡ b = ".repeat(12),
        "rw e (rw f (".repeat(20),
        "rw e (usef _ w c (".repeat(16),
        "search ok, ".repeat(200)
        "search ok, ".repeat(60)
        "search, ".repeat(16)
        "step (".repeat(30),
        "step : {{m : ℕ}} → P m → P (add m (add m m))\nstep p = ok\n
        "t : ((A : Type 0) → A → A) × (ℕ → ℕ)\nt = (search, elim [ zero ↦ zero | suc zero ↦ zero | suc (suc n) ↦ n ])\n",
        "t : (x y : G search) → ℕ\nt x y = zero\n",
        "t : Q big → {}P zero\nt h = ({}ok)\n",
        "t : Q big → {}P zero\nt h = unfold big in ({}ok)\n",
        "t : Q zero → Q zero\nt h = let d : ℕ → ℕ = {twice} in let e : ℕ → ℕ = λ x. elim x [ zero ↦ zero | suc (j → hj) ↦ elim hj [ zero ↦ zero | suc _ ↦ zero ] ] in \
        "t : ℕ → ℕ\nt = let f : ℕ → ℕ = λ y. y in search f\n",
        "t n a b c d k e = DEAR app (λ _⋅ rw e (keep (app (λ y⋅ PAIRS y.) a) (λ _⋅ b))) n",
        "t n a b c d k e = DEAR let p = PAIRS n. in rw e (keep (PAIRS p.) (λ _⋅ b))",
        "t n a b c d k e = DEAR rw e (keep (PAIRS a.) (λ _⋅ b))",
        "t n a b c d k e = DEAR rw e (keep (PAIRS h.) (λ _⋅ b))\n  where\n    h : P b\n    h = ok",
        "t n a b c d k e = DEAR {}rw e (keep (PAIRS a.) (λ _⋅ b)){}",
        "t zero a b c d k e = DEAR e\nt (suc n) a b c d k e = let ih : a ≡ b = t n a b c d k e in rw ih (keep (PAIRS r ih.) (λ _⋅ b))",
        "t zero a b c d k e = DEAR e\nt (suc n) a b c d k e = rw e (keep (PAIRS n.) (λ _⋅ b))",
        "two : ℕ → ℕ → ℕ\ntwo a b = a\n\nt : (u0 : ℕ) → {levels}P u40{close}\nt u = {calls}search ok{close}\n"
        "two : ℕ → ℕ → ℕ\ntwo a b = a\n\nt : (x : ℕ) → P {}x{} → {}P x\nt x h = ({}ok)\n",
        "two : ℕ → ℕ → ℕ\ntwo a b = a\n\nt : (x : ℕ) → {hypotheses}{}P x\nt x {names}= ({}ok)\n",
        "unfolding M N\nt n a b c d k e = DEAR rw e (keep (PAIRS app {A = M} {G = N} (λ x⋅ x) c.) (λ _⋅ b))",
        "unfolding N M\nt n a b c d k e = DEAR rw e (keep (PAIRS app {A = N} {G = M} (λ x⋅ x) d.) (λ _⋅ b))",
        "unfolding N M\nt n a b c d k e = rw e (keep ({}app {{A = N}} {{G = M}} (λ x. x) d{}) (λ _. b))\n",
        "{:?}",
        "{:?}",
        "{:?}",
        "{:?}",
        "{path}{tuple} × Q zero × Q (plus zero big)\nt two a b n u v p e q = at (λ z. (first_of (simp (z, p), simp p), q, q)) e\n"
        "{said}"
        &nest,
        &under(format!("S {}", dups(14, "a")), dups(30, "q")),
        &under(format!("S {}", dups(24, "a")), dups(4, "(s q)")),
        &under(large, dups(30, "q")),
        (
        (
        (
        (
        (
        ("abbrev plus : ℕ → ℕ → ℕ\nplus n zero = n\nplus n (suc m) = suc (plus n m)\n\nt : (a b m : ℕ) → Eq a b → Eq (plus a (suc m)) (plus b (suc m))\nt a b m p = first_of (rw p, assumption)\n".to_string(), 300, 400),
        ("Both ℕ", "both zero (join v v)", "S v20"),
        ("t : (a b c : ℕ) → Eq (add a b) (add c c) → Eq (add b a) c → Eq (add b a) c\nt a b c p q = first_of (rw (let e : Eq (add a b) (add c c) = elim a [ zero ↦ p | suc k ↦ p ] in e), assumption)\n".to_string(), 200, 20),
        ("Tree ℕ", "node v v", "R v20 × R v20"),
        ("Type 0", "(v → v) × (v → v)", "v12"),
        ("Type 0", "v × v", "v20"),
        ("ℕ", "f v v", "P v20 × P v20"),
        (4_500, a_blank),
        (50_000_000, a_blank),
        (50_000_000, by_cases),
        (call.replace("lemma", listed), "ok"),
        (call.to_string(), "unfold lemma in ok"),
        (format!("first_of (first_of ({dear}, {dear}), search)"), ""),
        (format!("first_of (search (same ({dear})), search)"), ""),
        (format!("t : ({many} m n : ℕ) → Eq (add n (suc m)) (suc (add n m))\nt {many} m zero = λ _. suc m\nt {many} m (suc n) = rw (t {many} _ n)\n"), 2_200, 25),
        (format!("unfold lemma in {call}"), "ok"),
        (format!("{around}  t : (G → Q (add big big)) → Q (dbl big)\n  t f = f (rw (L _, b))\n"), 2_000, 500),
        (format!("{around}  t : G\n  t = rw (L _, b)\n"), 700, 40),
        (format!("{tuple} × Q (plus zero big) × Eq u v\nt two a b n u v p e q = at (λ z. rw e (simp (z, p), q, λ _. v)) e\n"), 1_500, 250),
        (open, "ok"),
        )
        )
        )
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
        );
        );
        .collect();
        .expect("a limit is met");
        .find_map(stopped)
        .into_iter()
        .map(|k| format!("(n{k} : ℕ) → P {} → ", deep(k)))
        .replace("DEAR", "let w : Q (add big zero) = search in");
        .replace("t zero = ", "t zero = unfold shut in ");
        .replace('⋅', ".")
        // (a call that waits for a blank which its list names, while the tuple's next part is read)
        // (a reading under binders)
        // (beside what the call was handed by name)
        // (the check of the written clauses takes the term)
        // (the next call of a list, where the calls stand)
        // (the reading of a recursive call's blank)
        // (the same, where the kernel has met the limit in the last comparison)
        // (under a variable whose type holds such a nest, or is large)
        // (under symbols that a blank's telescope leaves out, in either order)
        \x20   first : Q n\n    first = h\n\n    second : Q n\n    second = first\n\n    twice : ℕ → ℕ\n    twice m = dbl m\n";
        assert!(
        assert!(
        assert_eq!(blamed, [0; 0], "{text}");
        assert_eq!(d.status, Status::Admitted, "{:?}", d.errors);
        assert_eq!(d.status, Status::Admitted, "{:?}", d.errors);
        assert_eq!(d.status, Status::Admitted, "{first}: {:?}", d.errors);
        assert_eq!(d.status, Status::Admitted, "{text}{:?}", d.errors);
        assert_eq!(d.status, Status::Admitted, "{twice}: {:?}", d.errors);
        assert_eq!(the_last(&c).status, Status::Admitted);
        assert_eq!(the_last(&c).status, Status::Admitted);
        assert_eq!(the_last(&c).status, Status::Admitted, "{limit}: {text}");
        assert_eq!(the_last(&c).status, Status::Rejected);
        assert_eq!(the_last(&under(50_000_000, &text)).errors, [], "{text}");
        assert_eq!(told, Some(at), "{:?}", the_last(&c).errors);
        at_g : {u : Unit {0}} → (x : E u) → P (g x)\nat_g x = ok\n\n\
        cheap(clauses);
        cheap(clauses);
        check_file_with(&text, CheckOptions::under(limits))
        check_file_with(&text, options)
        d.errors
        d.errors[0].words().contains("do not join"),
        d.steps
        d.steps
        d.steps.elaboration + d.steps.kernel < 200_000,
        d.steps.elaboration < right.steps.elaboration * 5 / 4,
        data L {ℓ} (A : Type ℓ) : Type ℓ where\n  nil : L A\n\n\
        data T (C : Cat) (x : C.Ob) (h : C.Hom x x) : Type 0 where\n\n\
        for (steps, status) in [(3_000, Status::Rejected), (30_000, Status::Admitted)] {
        format!(
        format!(
        format!(
        format!("P u{k} × ((x{k} : P u{k}) → let u{next} : ℕ = two u{k} u{k} in ")
        format!("t : (a0 y : ℕ) → Path ℕ a0 y → ℕ\nt a0 y h = {steps}y\n")
        format!("{PRE}t : Q big → Q (add big zero) × P zero\nt h = (search steps 3000, ok)\n");
        format!("{}x{}", "(two zero ".repeat(4_000), ")".repeat(4_000))
        let at = text.find("\nt zero").expect("that clause") as u32 + 1;
        let before = SHARES.replace(&format!("{n}{m}"), &format!("{first}{second}"));
        let blamed: Vec<u64> = (0..30).map(|k| from + k * by).filter(blames).collect();
        let blames = |steps: &u64| the_last(&under(*steps, &text)).blame() == Blame::User;
        let c = antt_terms::with_large_stack(move |stack| {
        let c = under(1_000_000, &format!("{before}{clause}"));
        let c = under(1_000_000, &text);
        let c = under(50_000_000, &format!("{family}{text}"));
        let c = under(50_000_000, &text);
        let c = under(50_000_000, &text);
        let c = under(50_000_000, &text);
        let c = under(50_000_000, &text);
        let c = under(50_000_000, &text);
        let c = under(50_000_000, text);
        let c = under(limit, text);
        let d = the_last(&c);
        let d = the_last(&c);
        let d = the_last(&c);
        let d = the_last(&c);
        let d = the_last(&c);
        let lets: String = (0..20).map(link).collect();
        let limits = antt_terms::store::Limits::on(stack).with_max_steps(max_steps);
        let link = |k: u32| {
        let next = k + 1;
        let options = CheckOptions {
        let ours = (c.globals.defs().iter().flatten()).filter(|def| def.name.contains("t.@"));
        let printer = antt_text::print::Printer::of(&c.globals, antt_terms::StackBudget::UNLIMITED);
        let said = the_last(&c)
        let step = |k: usize| {
        let steps: String = (0..n).map(step).collect();
        let text = format!(
        let text = format!(
        let text = format!(
        let text = format!(
        let text = format!(
        let text = format!(
        let text = format!("{path}{text}");
        let text = format!("{PRE}{text}");
        let told = the_last(&c).errors.first().map(|e| e.span.start);
        let value = wide(40).replace('u', &format!("u{k}"));
        let whole = |def: &antt_terms::globals::Def| {
        record T3 : Type 0 where\n  a : ℕ\n  b : ℕ\n  c : ℕ\n\nidi : {{A : Type 0}} → A → A\nidi x = x\n\n\
        s {u} : (ℕ → Type u) → Both (Type u)\ns h = (search, zero)\n\n\
        said.contains("no proof of") && !said.contains("C a"),
        t : (a b : ℕ) (h : ℕ → T3) → ((A : Type 0) (x : A) → Of A x) → ((p : T3) → Of ℕ p.a → Of T3 p → Eq a b) → Eq (suc a) (suc b)\n\
        t : (C D : Cat) (x : C.Ob) → T C x (C.id {X = x})\nt C D x = search\n";
        t : (u x : ℕ) (f : ℕ → ℕ) → Eq u x → ((n : ℕ) → Eq (f n) n) → P x\nt u x f e l = let w : ℕ = {}u{} in {}{}ok\n",
        t : ℕ → (x : E tt) → P (g x)\nt zero x = search at_g\nt (suc m) e0 = unfold g in ok\nt (suc m) (e1 y) = let z = t (suc m) y in ok\n";
        t : ℕ → P zero\nt zero = k ok (λ i. search ok) (let z : P zero = ok in z)\nt (suc n) = ok\n";
        t a b h o L = rw (L _ (o ℕ {long}.a) (o T3 {long}))\n"
        t {u v} : (B : Type v) → (ℕ → L B) → Both (L B)\nt B h = (search, zero)\n";
        the_last(&c)
        the_last(&c).steps.elaboration
        the_last(&c).steps.elaboration
        the_last(&c).steps.elaboration < 300_000,
        the_last(&under(most, &text(500, "cc")))
        under(40_000, &text("P zero")),
        under(40_000, &text("Q zero")),
        Vec::from_iter(ours.map(|def| (def.name.clone(), whole(def))))
        wide(8_000).replace('u', "u0"),
        }
        });
        };
        };
        };
        };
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
    // (another part's fault is told all the same)
    ] {
    ] {
    ] {
    ] {
    ] {
    ] {
    ] {
    ] {
    abbrev add : ℕ → ℕ → ℕ\nadd zero m = m\nadd (suc n) m = suc (add n m)\n\n\
    abbrev big : ℕ\nbig = dbl (dbl (dbl (dbl (dbl (dbl (dbl (dbl (dbl (dbl (suc zero))))))))))\n\n";
    antt_terms::with_large_stack(move |stack| {
    app : {A G : Type 0} → (A → G) → A → G\napp f a = f a\n\nN : Type 0\nN = ℕ\n\nM : Type 0\nM = ℕ\n\n\
    assert!(
    assert!(
    assert!(
    assert!(
    assert!(
    assert!(!terms(n, m).is_empty());
    assert!((c.info.iter()).any(|it| it.span.start > d.errors[0].span.end));
    assert!(c.decls.iter().all(|d| d.status == Status::Admitted));
    assert!(d.errors.len() == 1 && d.noted.iter().all(|note| note.kind != lost));
    assert!(d.steps.elaboration < 200_000, "{:?}", d.steps);
    assert!(d.steps.elaboration < 400_000, "{clauses}{:?}", d.steps);
    assert!(d.steps.elaboration < 60 * 80_000, "{:?}", d.steps);
    assert!(d.steps.elaboration > 2 * limit, "{limit}: {:?}", d.steps);
    assert!(d.steps.kernel < 100_000, "{clauses}{:?}", d.steps);
    assert!(eight < four * 5 / 2, "{four}, {eight}");
    assert!(said.contains("(C.id {X = x})"), "{said}");
    assert!(said.contains("what this call of `cc` sees"), "{said}");
    assert!(twice < 2 * once, "{twice}, {once}");
    assert_eq!((d.errors.len(), d.errors[0].limit.is_some()), (1, false));
    assert_eq!(d.auxiliary.len(), 4, "{:?}", d.auxiliary);
    assert_eq!(d.status, Status::Admitted, "{:?}", d.errors);
    assert_eq!(d.status, Status::Admitted, "{:?}", d.errors);
    assert_eq!(d.status, Status::Admitted, "{:?}", d.errors);
    assert_eq!(d.status, Status::Admitted, "{:?}", d.errors);
    assert_eq!(d.status, Status::Admitted, "{:?}", d.errors);
    assert_eq!(d.status, Status::Admitted, "{:?}", d.errors);
    assert_eq!(d.status, Status::Admitted, "{:?}", d.errors);
    assert_eq!(d.status, Status::Admitted, "{clauses}{:?}", d.errors);
    assert_eq!(d.status, Status::Rejected);
    assert_eq!(right.status, Status::Admitted, "{:?}", right.errors);
    assert_eq!(terms(n, m), terms(m, n));
    assert_eq!(the_last(&c).status, Status::Admitted);
    assert_eq!(the_last(&c).status, Status::Admitted);
    assert_eq!(the_last(&c).status, Status::Admitted);
    assert_eq!(the_last(&c).status, Status::Admitted);
    assert_eq!(the_last(&under(50_000_000, text)).errors.len(), 3);
    assert_eq!(the_last(&under(6_000, &wrong)).blame(), Blame::User);
    c.decls.last().expect("a declaration")
    data Q (n : ℕ) : Type 0 where\n\nabbrev dbl : ℕ → ℕ\ndbl zero = zero\ndbl (suc n) = suc (suc (dbl n))\n\n\
    data R {a b : ℕ} (e : a ≡ b) : Type 0 where\n  mk : R e\n\nr : {a b : ℕ} (e : a ≡ b) → R e\nr e = mk\n\ndata S {A : Type 0} (x : A) : Type 0 where\n  ms : S x\n\ns : {A : Type 0} (x : A) → S x\ns x = ms\n\nt : (n a b : ℕ) → N → M → Q big → a ≡ b → a ≡ b\n";
    dup : {A : Type 0} → A → A × A\ndup x = (x, x)\n\nkeep : {A G : Type 0} → A → G → G\nkeep _ g = g\n\n\
    for (call, told) in [
    for (first, beside) in [("Q m", "search"), ("Q big", "h")] {
    for (first, second) in [
    for (limit, text) in [
    for (of, twice, named) in [
    for (text, from, by) in [
    for before in [booked, paid] {
    for clauses in [
    for clauses in [
    for entry in ["t n h k", "λ (m : ℕ). t n h k"] {
    for text in [
    for text in [settles, &in_a_form, no_place, face] {
    let (four, eight) = (steps(4), steps(8));
    let (n, m) = ("N : Type 0\nN = ℕ\n\n", "M : Type 0\nM = ℕ\n\n");
    let (open, close) = ("dup (".repeat(30), ")".repeat(30));
    let (right, d) = (the_last(&right), the_last(&wrong));
    let (right, wrong) = (
    let (twice, once) = (steps(&text), steps(&text.replace("search steps 1, ", "")));
    let a_blank = "abbrev T : ℕ → Type 0\nT zero = ℕ\nT (suc n) = P n\n
    let around = "mod _ (M : (ℕ → ℕ) → ℕ) (k : ℕ → ℕ → ℕ) (L : (c : ℕ) → Eq (M (λ x. k x c)) c) (a b : ℕ) where\n  abbrev G : Type 0\n  G = Eq (k (M (λ x. k x a)) (M (λ x. k x b))) (k a (M (λ x. k x b)))\n\n";
    let before = "abbrev Far : ℕ → Type 0\nFar zero = ℕ\nFar (suc n) = Far n\n\nlemma : P zero\nlemma = ok\n\nsame : Path ℕ zero zero\nsame = λ i. zero\n\n";
    let booked: String = (0..40).map(step).collect();
    let by_cases = "data B : Type 0 where\n  t1 : B\n  t2 : B\n  t3 : B\n
    let c = antt_terms::with_large_stack(move |stack| {
    let c = under(1_000_000, &format!("{SHARES}{clauses}\n"));
    let c = under(1_000_000, &text);
    let c = under(1_500_000, &text);
    let c = under(2_000_000, &text(500, "rw h (λ _. suc y)"));
    let c = under(3_250_000, &text);
    let c = under(50_000_000, &text);
    let c = under(50_000_000, &text);
    let c = under(50_000_000, &text);
    let c = under(50_000_000, &text);
    let c = under(50_000_000, &text);
    let c = under(50_000_000, &text);
    let c = under(50_000_000, &text);
    let c = under(50_000_000, text);
    let c = under(50_000_000, text);
    let c = under(50_000_000, text);
    let c = under(50_000_000, text);
    let c = under(50_000_000, text);
    let c = under(limit, &text);
    let call = "first_of (search fits 50, search lemma)";
    let calls: String = (0..40).map(|k| format!("(search ok, λ x{k}. ")).collect();
    let clause = format!(
    let clauses = (clauses.replace("PAIRS", &open).replace('.', &close))
    let close = ")".repeat(40);
    let d = the_last(&c);
    let d = the_last(&c);
    let d = the_last(&c);
    let d = the_last(&c);
    let d = the_last(&c);
    let d = the_last(&c);
    let d = the_last(&c);
    let d = the_last(&c);
    let d = the_last(&c);
    let d = the_last(&c);
    let d = the_last(&c);
    let dear = "search steps 3000";
    let deep = |k: u32| {
    let dups = |n, of: &str| format!("{}{of}{}", "(dup ".repeat(n), ")".repeat(n));
    let face = "k : {n : ℕ} → P n → ((i : 𝕀) → [ i = 0 ] → P zero) → P n → P zero\nk a b c = ok\n\n\
    let family = "data G (f : (A : Type 0) → A → A) : Type 0 where\n\n";
    let hypotheses: String = (0..8)
    let in_a_form = format!("shut : ℕ\nshut = zero\n\n{settles}")
    let large = format!("P {}a{}", "(add a ".repeat(300), ")".repeat(300));
    let lets: String = (0..20).map(link).collect();
    let level = |k: u32| {
    let levels: String = (0..40).map(level).collect();
    let limit = 2 * most.elaboration.max(most.kernel);
    let link = |k: u32| format!("let v{} : Type 0 = v{k} × v{k} in ", k + 1);
    let listed = "(let k : P zero = elim big [ zero ↦ lemma | suc _ ↦ lemma ] in k)";
    let long = format!("(h (idi {}a{}))", "(suc ".repeat(500), ")".repeat(500));
    let lost = crate::report::NoteKind::NoTypesRecorded;
    let many = "a b c d e f g h i j k l o p q r s u v w x y z";
    let most = the_last(&under(50_000_000, &text)).steps.largest_task;
    let names: String = (0..8).map(|k| format!("n{k} h{k} ")).collect();
    let nest = format!(
    let no_place = "data E : Unit {0} → Type 0 where\n  e0 : E tt\n  e1 : E tt → E tt\n\ng : {u : Unit {0}} → E u → ℕ\ng x = zero\n\n\
    let open = format!(
    let paid = format!(
    let path = "abbrev Eq : ℕ → ℕ → Type 0\nEq a b = (i : 𝕀) → ℕ [ i = 0 ↦ a | i = 1 ↦ b ]\n\n";
    let said = [1_000_000, 500_000, 250_000, 125_000]
    let said = the_last(&c).errors[0].words();
    let said = the_last(&c).errors[0].words();
    let settles = "same : P zero → P zero\nsame p = p\n\nt : ℕ → P zero\nt zero = let y : P _ = ok in search (same y)\nt (suc n) = ok\n";
    let step = |k: u32| {
    let steps = |calls: usize| {
    let steps = |text: &str| {
    let stopped = |most| {
    let terms = |first: &str, second: &str| {
    let text =
    let text = "abbrev Both {ℓ} : (X : Type ℓ) → Type ℓ\nBoth X = (ℕ → X) × ℕ\n\n\
    let text = "abbrev E : ℕ → ℕ → Type 0\nE a b = (i : 𝕀) → ℕ [ i = 0 ↦ a | i = 1 ↦ b ]\n
    let text = "record Cat : Type 1 where\n  Ob : Type 0\n  Hom : Ob → Ob → Type 0\n  id : {X : Ob} → Hom X X\n\n\
    let text = "t : (n : ℕ) → Q n → Q n × P n\nt n h = (search second, let p : P (twice n) = search ok in ok)\n  where\n\
    let text = "t : Q big → Q (add (dbl big) zero) → Q (dbl big)\nt h k = search again\n  where\n    again : Q big\n    again = h\n";
    let text = "t : Q big → Q (add big zero) × Q zero × Q (suc zero)\nt h = (search steps 3000, search, search)\n";
    let text = format!(
    let text = format!(
    let text = format!(
    let text = format!(
    let text = format!(
    let text = format!(
    let text = format!(
    let text = format!(
    let text = format!(
    let text = format!(
    let text = format!(
    let text = format!(
    let text = format!("{PRE}{text}");
    let text = |first: &str| {
    let text = |n: usize, call: &str| {
    let tuple = "abbrev plus : ℕ → ℕ → ℕ\nplus n zero = n\nplus n (suc m) = suc (plus n m)\n\nat : {B G : Type 0} → (B → G) → B → G\nat f b = f b\n\nt : (two : ℕ → ℕ → ℕ) (a b n u v : ℕ) → Eq a b → Eq u v → Q big → Eq (two (plus a (suc n)) a) (two (plus b (suc n)) b)";
    let twice = "λ x. elim x [ zero ↦ zero | suc (j → hj) ↦ suc (suc hj) ]";
    let under = |q: String, listed: String| {
    let wide = |n: usize| format!("{}u{}", "(two x ".repeat(n), ")".repeat(n));
    let wrong = format!(
    use crate::session::hooks::SPOIL_THE_CLAUSES_OF;
    }
    }
    }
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
    };
    };
    };
    };
    };
    };
    };
    };
  where\n    w : ℕ → ℕ\n    w m = m\n";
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
//! A call of a tactic as a task of its own.
/// `clauses`, after [`SHARES`], are admitted cheaply. `PAIRS x.` is a nest of `dup`, whose implicit types double, and `⋅` is the dot of a λ.
/// A `let` whose value takes long to compute is not computed to its end for a call that stands under it.
/// A `search` beside it computes `m`, and `h` does not.
/// A call that breaks off has nothing read again.
/// A call's text may name the function in hand, under a binder of that text too.
/// A mismatch in the innermost text of a nest of calls is worded by one further reading, and not by two at each level.
/// A plain "no" stands where the call sees a `where` function too. Made again, this call would find computed what `f k` has computed.
/// A term with a binder, where nothing is bound around it: the call's own term, read again for the check of an `elim` or for a group's next name, and a first `let`.
/// Also under `unfold … in`, and after a call inside a listed term; the terms that the call lists are read all the same.
/// An equal term at another type is no mention of the `let`.
/// Beside a recursive call, each call of the list is made once, and once more for the words.
/// Calls × context is paid for, and the limit says so.
/// Definitions are numbered in the order in which they come in, and threads and the cache change that order.
/// Each `let` names the one before twice, and the type of an entry that `simp` never applies names the last: beside a binder and under one.
/// Each `simp` waits for the type of `z`, so it is not handed over in vain.
/// Each text is proved after a first refusal. A limit that cuts the way there is told, and the text is not blamed.
/// If the check made the call again, `search fits 50` would find `Far` computed, and so another proof. The call stands in an `unfold … in`, beside one, sees an open type, stands in a call with no goal, or lists an `elim`.
/// One text may be tried at two goals: in each case of a catch-all, and before and after a blank is solved.
/// One that can be handed over is not paid for without end.
/// Sixteen calls take more than the limit together. The report counts them all the same.
/// Sixty calls stand under a context of 32,000 nodes. Each pays for it in a line.
/// The calls before the last `rw` stand under entries that are dear to hand over.
/// The kernel's answer is spoiled, so the check refuses the first clause that it states. It passes over none: not where the call's text settles the type of `y` (also in an `unfold … in`),
/// The proof that comes back names the `where` functions as the declaration does: one through another, and one in the goal alone.
/// The second run for a blank under an eliminator does not double at each level of a nest.
/// The states stand in the type alone, and each names the one before twice: as a tree the last goal has 2⁴⁰ nodes.
/// Two fields of the blank are solved from one reading of a long term.
/// What a closure holds keeps the levels of the context, and not those at which the closure's code runs.
/// What is read only to tell more makes each call once.
/// where its term names an index that has no place in the clause, or where the call stands under a face.
/// Written out, the goal that the first `search` does not prove is a tree of 3³⁰ nodes.
abbrev G : B → Type 0\nG t1 = P zero\nG t2 = P zero\nG t3 = Q (add big zero)\n
abbrev huge : ℕ\nhuge = dbl (dbl (dbl (dbl (dbl (dbl big)))))\n
axiom W : ℕ → Type 0 → Type 0\naxiom mk : (y : ℕ) → W (add big zero) (T y)\n
beside : {x y : ℕ} → E x y → P zero → P zero\nbeside e p = p\n
const PRE: &str = "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\ndata P (n : ℕ) : Type 0 where\n  ok : P n\n\n\
const SHARES: &str = "infix 4 ◌≡◌\nabbrev ◌≡◌ : ℕ → ℕ → Type 0\na ≡ b = (i : 𝕀) → ℕ [ i = 0 ↦ a | i = 1 ↦ b ]\n\n\
data R {{n : ℕ}} (p : P n) : Type 0 where\n  r : R p\n
fn a_call_ends_alike_whatever_stands_beside_it() {
fn a_call_hands_back_what_its_term_shares() {
fn a_call_may_list_a_recursive_call_under_a_binder() {
fn a_call_may_name_a_where_function() {
fn a_call_passes_whatever_the_calls_before_it_have_cost() {
fn a_call_solves_two_fields_of_a_blank_from_one_term() {
fn a_call_that_broke_off_is_made_at_another_goal() {
fn a_call_that_broke_off_is_not_made_again_and_again() {
fn a_call_that_may_wait_is_not_handed_over_after_all() {
fn a_call_where_nothing_is_bound_yet() {
fn a_closure_keeps_its_levels_and_those_of_what_it_holds() {
fn a_context_that_shares_is_handed_over_as_a_graph() {
fn a_dear_let_is_not_computed_for_a_call() {
fn a_goal_over_a_long_chain_of_solved_blanks_is_not_written_out_for_a_refusal() {
fn a_large_context_costs_each_call_its_size() {
fn a_let_is_not_named_at_another_type() {
fn a_let_keeps_its_name_in_a_calls_task() {
fn a_refusal_deep_in_a_nest_of_calls_costs_little() {
fn a_refusal_knows_the_record_of_a_variable() {
fn a_refusal_that_sees_a_where_function_is_taken() {
fn a_try_that_a_limit_cuts_blames_no_text() {
fn after_a_refusal_each_call_is_made_once() {
fn calls_do_not_spend_their_declarations_limit() {
fn calls_that_break_off_cost_their_own_steps_alone() {
fn cheap(clauses: &str) {
fn first_of_goes_on_after_a_call_that_broke_off() {
fn many_calls_under_many_lets_end_soon() {
fn second_runs_in_a_nest_do_not_double() {
fn the_check_states_a_clause_whatever_call_it_holds() {
fn the_check_takes_the_term_that_a_call_gave() {
fn the_editor_shows_types_beside_a_call_that_broke_off() {
fn the_last(c: &Checked) -> &DeclReport {
fn under(max_steps: u64, text: &str) -> Checked {
fn what_a_call_hands_back_does_not_turn_on_how_definitions_are_numbered() {
fn what_a_call_shares_may_stand_under_a_binder_or_beside_a_recursive_call() {
fn what_a_declaration_pays_for_handing_over_is_bounded() {
fn what_follows_a_call_that_broke_off_is_read() {
fn where_functions_come_back_under_their_names() {
t (suc n) x y k f = let r = t n x y k f in let s : E (suc x) y = first_of (cc{}) in ok\n",
t : (n x y : ℕ) → Q huge → (Q (add huge zero) → E (suc x) y) → P n\nt zero x y k f = ok
t : (x : ℕ) → P x → ℕ\nt x h = let p : P _ = {}h{} in let e : R p = first_of (search, search r) in x\n",
t : (x y : ℕ) → Q big → (Q (add big zero) → E x y) → P zero
t : (y : ℕ) → W big (T y) → W (add big zero) (T y)
t : Q big → (b : B) → G b\nt h t1 = ok\nt h _ = unfold big in first_of (search ok steps 3000, search)\n";
t x y k f = beside (f k) (let b : E (w x) y = first_of (cc, search steps 3000) in ok)
t y h = let x : W (add big zero) (T _) = mk y in unfold big in first_of (search steps 3000, search steps 2000)\n";
use crate::session::{Blame, CheckOptions, Checked, DeclReport, Status, check_file_with};
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
