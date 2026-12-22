











































                    abbrev same : {A : Type 0} {a : A} → a ≡ a\nsame {a = a} = λ _. a\n\n";
                "{text}"
                && no.words().contains("true`: does not hold"),
                (&e.kind, e.span),
                (&with_room.kind, with_room.span),
                .any(|e| e.at_a_limit());
                .decls
                .flat_map(|d| &d.errors)
                .iter()
             a : P\na = unfold shut in refl\n\nl : ℕ\nl = let e : P = unfold shut in refl in zero\n\n\
             abbrev box : Box Bool\nbox = record {{ out = true }}\n\naxiom of2 : Ok 2\naxiom bt : Id Bool true true\n\
             axiom F : ℕ → Type 0\naxiom h : Id Bool (even big) {side} → (l : L) → F (len l)\n\nt : F zero\nt = h refl _\n"
             axiom s : (j n : ℕ) {{A : Type 0}} {{b : Bool}} → Box (F (even n)) → A → Id Bool b true → Tri A (H b) (even (mul j 60))\n\n\
             h : P × ℕ\nh = (unfold shut in refl, ?)\n"
             l : (i : 𝕀) → P\nl i = refl\n\nf : (φ : 𝔽) → [ φ ] → P\nf φ = refl\n\nm : (i : 𝕀) → P\nm = λ i. refl\n"
             p : Tri ℕ (Ok 2) true × ℕ\np = let n : ℕ = _ in (s 60 {n} box 3 bt, let o : Ok n = of2 in zero)\n"
             record Box (A : Type 0) : Type 0 where\n  out : A\n\ndata Tri (A B : Type 0) (b : Bool) : Type 0 where\n\n\
             s : ℕ → P × ℕ\ns n = (unfold shut in refl, search n)\n\n\
             w : P\nw = unfold shut in refl\n  where\n    idle : ℕ\n    idle = zero\n\n\
            "data L : Type 0 where\n  nil : L\n  cons : L → L\n\nabbrev len : L → ℕ\nlen nil = zero\nlen (cons l) = suc (len l)\n\n\
            "data Ok (n : ℕ) : Type 0 where\n\nabbrev F : Bool → Type 0\nF true = Bool\nF false = ℕ → ℕ\n\nabbrev H : Bool → Type 0\nH true = Ok 2\nH false = Ok 1\n\n\
            "unfoldable shut : Bool\nshut = even big\n\nabbrev P : Type 0\nP = Id Bool shut {side}\n\n\
            "{d:#?}"
            "{name}: {:?}",
            "{name}: {:?}",
            "{name}: {:?}",
            "{name}: {steps:?}"
            "{no:?}"
            "{no:?}"
            "{no:?}"
            && said.contains(" — of that elaboration's "),
            && said.contains(&named)
            &text,
            (!limited).then(|| decl(&c, "u").errors[0].clone())
            );
            .decls
            .expect("declarations");
            .iter()
            .map(|d| d.steps.elaboration)
            .max()
            .replace('P', &format!("Id Bool (even big) {side}")))
            assert!(!e.words().contains("judge:"), "{}", e.words());
            assert_eq!(
            check_file_with(&text, CheckOptions::under(limits))
            CheckOptions::under(antt_terms::store::Limits::on(stack).with_max_steps(steps)),
            d.counters
            d.counters.kernel_micros >= d.steps.kernel / 1_000,
            d.status == Status::Admitted && d.steps.elaboration < SHORT,
            d.steps
            d.steps.elaboration < SHORT && d.steps.kernel > LONG,
            d.steps.largest_task.elaboration
            decl(&c, name).errors
            decl(&c, name).status,
            let _lies = super::TheDoorLies::in_the_clause_check();
            let c = lied_to(text, Some(limit));
            let d: &DeclReport = decl(c, name);
            let limited = c
            let limits = antt_terms::store::Limits::on(stack);
            let limits = steps.map_or(limits, |n| limits.with_max_steps(n));
            no.words().contains("even (suc big)` ≟ `")
            no.words().contains("this `refl` lands at index `even big`"),
            no.words().contains("this `refl` lands at index `shut`"),
            Status::Admitted,
            steps.kernel == 0 && steps.elaboration < steps.largest_task.elaboration + SHORT,
         a : Id Bool true false × (Id Bool v true × Id Bool u true)\na = (refl, unfold u in (unfold v in refl, refl))\n",
         a : ℕ\na = same refl refl\n\ni : ℕ\ni = at (takes refl) refl\n\nv : ℕ\nv = let p : P = refl in zero\n\n\
         a : ℕ\na = takes refl\n\nl : ℕ → P\nl = λ n. refl\n\nb : P\nb = let n = zero in refl\n\n\
         a : ℕ\na = takes refl\n\nt : ℕ × P\nt = (ends, refl)\n\nl : ℕ → ℕ\nl = on (λ n. n) refl\n\ne : ℕ\ne = over refl\n\n\
         abbrev below : ℕ → ℕ\nbelow zero = zero\nbelow (suc n) = below n\n\nabbrev rec_below : ℕ → ℕ\nrec_below n = n\n\n\
         abbrev ends : {u : Unit {0}} → ℕ\nends = zero\n\nabbrev on : {A : Type 0} {u : Unit {0}} → (A → ℕ) → P → A → ℕ\non f p = f\n\n\
         abbrev F : Bool → Type 0\nF true = Bool\nF false = ℕ → ℕ\n\naxiom w : {{n : ℕ}} → F (even n) × ℕ → Ok n\naxiom u : (n : ℕ) → Ok n → ℕ\n\n"
         abbrev g : ([ 0 = 0 ] → ℕ) → ℕ\ng f = f\n");
         abbrev late : {A : Type 0} → (A → ℕ) → {u : Unit {0}} → A → ℕ\nlate f = f\n\n\
         abbrev m : (e : even big ≡ true) → e ≡ e → ℕ\nm e f = zero\n\nr : ℕ\nr = m same same\n"
         abbrev mutual\n  one : ℕ → ℕ\n  one zero = zero\n  one (suc n) = two n\n  two : ℕ → ℕ\n  two zero = zero\n  two (suc n) = two n\n\n\
         abbrev plain : ℕ → ℕ\nplain n = rec_below n\n\ns : Id ℕ (plain (below big)) zero\ns = refl\n";
         abbrev same : (p : P) → Id P p p → ℕ\nsame p e = zero\n\nabbrev at : (n : ℕ) → Id ℕ n n → ℕ\nat n e = n\n\n\
         axiom F : ℕ → Type 0\naxiom f0 : F zero\naxiom kk : P → (l : L) → F (len l) → Id L l nil → ℕ\n\nt : ℕ\nt = kk refl _ f0 refl\n",
         axiom l : {{n : ℕ}} → even n ≡ true → Ok n → ℕ\naxiom m : {{n : ℕ}} (e : even n ≡ true) → e ≡ e → Ok n\naxiom of_big : Ok big\n\n\
         axiom late : {{n : ℕ}} → even n ≡ true → (ℕ → Ok n) → ℕ\n\nv : (even big ≡ true) × ℕ\nv = (same, late same λ _. of_big)\n"
         both a = (λ x. x, λ b x. x)\n\np : (Q : ℕ → Type 0) (a : ℕ) → W (Q a → Q a) ((b : ℕ) → Q b → Q b)\np Q a = both a\n",
         data L : Type 0 where\n  nil : L\n  cons : L → L\n\nabbrev len : L → ℕ\nlen nil = zero\nlen (cons l) = suc (len l)\n\n\
         e : (i : 𝕀) → (ℕ → ℕ) [ i = 0 ↦ idN | i = 1 ↦ idN ]\ne i = fz\n\n\
         f : (pick (even big)).at\nf = tt\n",
         i : ℕ → P × ℕ\ni n = (refl, search (elim n as (λ _. ℕ) [ zero ↦ n | suc m ↦ m ]))\n\n\
         infixl 6 ◌⊕◌\nabbrev ◌⊕◌ : ℕ → ℕ → Bool\n◌⊕◌ a b = false\n\n\
         m : ℕ\nm = wants refl zero\n\nw : ℕ\nw = wants refl (zero zero)\n\no : ℕ\no = takes refl (zero zero)\n\nu : ℕ\nu = takes refl _\n",
         mutual\n  r : ℕ → Id Bool (even big) true\n  r zero = {! refl !}\n  r (suc n) = s n\n  s : ℕ → Id Bool (even big) true\n  s zero = refl\n  s (suc n) = r n\n",
         o : (i : 𝕀) → ℕ → ((ℕ → ℕ) [ i = 0 ↦ idN ])\no i = (◌⊕ zero)\n");
         p : Id Bool (even (idN big)) true\np = refl\n\nq : Id ℕ (up 20 (idN 1)) (suc (up 20 zero))\nq = refl\n\n\
         r : Id ℕ (two big) zero\nr = refl\n\n\
         r : ℕ\nr = k refl refl refl\n\nw : ℕ\nw = k fz refl refl\n",
         record E (A : Type 0) : Type 0 where\n\nabbrev over : {u : E ℕ} → P → ℕ\nover p = zero\n\n\
         record R : Type 0 where\n  n : ℕ\n  p : P\n\n\
         record R : Type 1 where\n  at : Type 0\n\nabbrev pick : Bool → R\npick true = record { at = Unit {0} }\npick false = record { at = ℕ }\n\n\
         right : ℕ → ℕ\nright = late (λ n. n) {u = tt}\n\nwrong : ℕ → ℕ\nwrong = late (λ n. n) {u = zero}\n",
         s : (i : 𝕀) → ((ℕ → ℕ) [ i = 0 ↦ idN ])\ns i = fz\n\n\
         s : Ok (suc zero)\ns = w (fz, zero)\n\nt : ℕ\nt = u _ (k same refl)\n\n\
         t : (p : P) × Id P p p\nt = (refl, refl)\n",
         t : P × ℕ\nt = (refl, zero)\n\nr : R\nr = record { n = zero; p = refl }\n\nd : ℕ → ℕ × ℕ\nd = λ n. (n, takes refl)\n",
         x : (i : 𝕀) → ℕ → (ℕ → ℕ) [ i = 0 ↦ λ _. idN | i = 1 ↦ λ _. idN ]\nx i n = fz\n\n\
        "abbrev k : Id ℕ zero zero → (p : Id Bool (even big) true) → Id (Id Bool (even big) true) p p → ℕ\nk a p e = zero\n\n\
        "abbrev P : Type 0\nP = Id Bool (even big) true\n\nabbrev takes : P → ℕ\ntakes p = zero\n\n\
        "abbrev P : Type 0\nP = Id Bool (even big) true\n\nabbrev takes : P → ℕ\ntakes p = zero\n\n\
        "abbrev P : Type 0\nP = Id Bool (even big) true\n\nabbrev takes : {u : Unit {0}} → P → ℕ\ntakes p = zero\n\n\
        "abbrev P : Type 0\nP = Id Bool (even big) true\n\ns : ℕ → P × ℕ\ns n = (refl, search n)\n\n\
        "abbrev U {ℓ} : Bool → Type ℓ\nU true = Unit {ℓ}\nU false = Unit {ℓ} × Unit {ℓ}\n\nq {ℓ} : U {ℓ} (even big)\nq = tt\n\n\
        "abbrev W : Type 0 → Type 0 → Type 0\nW A B = A × B\n\nabbrev both : {P : ℕ → Type 0} (a : ℕ) → W (P a → P a) ((b : ℕ) → P b → P b)\n\
        "abbrev wants : Id Bool (even big) false → ℕ → ℕ\nwants p n = n\n\nabbrev takes : Id Bool (even big) true → ℕ → ℕ\ntakes p n = n\n\n\
        "mutual\n  r : ℕ → ℕ\n  r zero = ?\n  r (suc n) = s n\n  s : ℕ → ℕ\n  s zero = ?\n  s (suc n) = r n\n",
        "n : Id Bool (honest true (even big)) true\nn = refl\n",
        "p : Id Bool (even big) false\np = refl\n\nq : Id Bool (even big) true\nq = {! refl !}\n\n\
        "p : Id Bool (even big) true\np = refl\n\nq : (n : ℕ) → Id Bool (even big) true\nq n = refl\n",
        "t : Id Bool (honest (even big) true) false\nt = refl\n",
        "unfoldable u : Bool\nu = true\n\nunfoldable v : Bool\nv = true\n\n\
        "{:?}",
        "{:?}",
        "{:?}",
        "{:?}",
        "{:?}",
        "{:?}",
        "{h:?}"
        "{pre}p : Ok big\np = k same refl\n\nq : ℕ → ℕ × ℕ\nq x = (x, l same of_big)\n\nr : Ok big\nr = m same same\n\n\
        "{right:#?}"
        "{said}"
        "{said}"
        "{said}"
        "{said}"
        "{SAME}data Ok (n : ℕ) : Type 0 where\n  ok : Ok n\n\naxiom k : {{n : ℕ}} → even n ≡ true → Id Bool (even n) true → Ok n\n\
        "{SAME}p : even big ≡ true\np = same\n\nabbrev k : {{n : ℕ}} → even big ≡ true → n ≡ zero → ℕ\nk e f = zero\n\nq : ℕ\nq = k same same\n\n\
        "{T}p : T (even big)\np = tt\n\nabbrev m : (e : T (even big)) → Id (T (even big)) e e → ℕ\nm e f = zero\n\nr : ℕ\nr = m tt refl\n"
        "{wrong:?}"
        (&crate::report::HelpOutcome::Admitted, 1),
        (&h.outcome, h.runs),
        )
        )
        )
        ));
        );
        );
        );
        );
        );
        );
        );
        );
        // (no machine takes a step in under a nanosecond)
        // (one kernel task only: no first run, lacking the coercion, was refused)
        admitted(decl(&c, name), false);
        admitted(decl(&c, name), false);
        admitted(decl(&c, name), true);
        antt_terms::with_large_stack(move |stack| {
        assert!(
        assert!(
        assert!(
        assert!(
        assert!(
        assert!(
        assert!(
        assert!(!refused.is_empty(), "{text}");
        assert!(d.steps.kernel > LONG, "{name}: {:?}", d.steps);
        assert!(said.contains("this `refl` lands at index"), "{said}");
        assert!(unifying(&right) < SHORT, "{:#?}", decl(&right, name));
        assert_eq!(
        assert_eq!(d.status, Status::Admitted, "{:?}", d.errors);
        assert_eq!(decl(&c, "p").status, Status::Admitted);
        assert_eq!(no.kind, ElabErrorKind::TypeMismatch);
        assert_eq!(no.kind, ElabErrorKind::TypeMismatch, "{name}: {no:?}");
        assert_eq!(no.kind, ElabErrorKind::TypeMismatch, "{name}: {no:?}");
        assert_eq!(steps.kernel, steps.largest_task.kernel, "{name}: {steps:?}");
        assert_eq!(with_room.kind, ElabErrorKind::ClauseNotConfirmed);
        check_file_with(
        check_file_with(&text, CheckOptions::under(limits))
        crate::session::Verdict::of_file(&c.decls, None, &[]),
        crate::session::Verdict::RejectedUser
        d.errors
        d.errors
        d.errors
        d.errors
        d.errors[0].kind,
        d.errors[0].kind,
        d.errors[0].kind,
        d.errors[0].words().contains("expected type `Id Bool "),
        d.steps
        d.steps.elaboration > LONG && d.steps.kernel > LONG,
        decl(&c, "p").steps.elaboration
        decl(&wrong, "t").errors[0].kind,
        ElabErrorKind::TypeMismatch
        ElabErrorKind::TypeMismatch,
        ElabErrorKind::TypeMismatch,
        ElabErrorKind::TypeMismatch,
        for e in refused {
        format!(
        format!(
        let (d, no) = (decl(&right, name), &decl(&wrong, name).errors[0]);
        let _lies = super::TheDoorLies::here();
        let c = lied_to(text, None);
        let c = run(&format!(
        let d = decl(&c, name);
        let d = decl(&c, name);
        let limits = antt_terms::store::Limits::on(stack).with_max_steps(steps);
        let most = c
        let no = &decl(&wrong, name).errors[0];
        let refused = (most / 4..3 * most).step_by(7).filter_map(|limit| {
        let refused = Vec::from_iter(refused);
        let said = decl(&c, name).errors[0].words();
        let steps = &decl(&c, name).steps;
        let steps = &decl(&c, name).steps;
        let text = format!("{PRE}{}{text}", super::HONEST_AND_LIAR);
        let unifying = |c| {
        let with_room = &decl(&c, "u").errors[0];
        let words = decl(c, "p").errors[0].words();
        limit,
        limit,
        LONG / 2,
        refused_at_once(decl(&c, name));
        right.errors[0].words().contains("in its elaboration"),
        right.steps
        right.steps.elaboration < limit + limit / 2,
        run(&"data Box : Type 0 where\n  box : ℕ → Box\n\nb : Box → P\nb (box n) = refl\n\nw : P\nw = refl\n  where\n    h : ℕ\n    h = zero\n\n\
        run(&text("k same refl")),
        run(&text("let e : even big ≡ false = same in e")),
        run(&text("let e : Ok (suc big) = k same refl in e")),
        run(&text("let e : T (even (suc big)) = tt in e")),
        run(&text("same")),
        run(&text("tt")),
        said.contains("this `refl` lands at index `even big`"),
        said.contains("this `refl` lands at index `even big`"),
        said.contains("too many arguments for this constructor"),
        said.starts_with("in the kernel's check of it (a second elaboration, cut short, found no fault: it was elaborating the text at ")
        words.split(" (introduced at").next().map(str::to_string)
        wrong.words().contains("expected type `Id Bool "),
        |(_, note): &(_, String)| note.starts_with("the kernel's check of this declaration met");
        }
        })
        });
        };
    "data Never : Type 0 where\n\nabbrev T : Bool → Type 0\nT true = Unit {0}\nT false = Never\n\n";
    (c.decls.iter().find(|d| d.name == name)).unwrap_or_else(|| panic!("no {name}"))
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
    // (one that is written after the look-ahead has passed it is still checked)
    // (the kernel alone is handed the computation)
    // (the kernel is handed `true` for the computation)
    admitted(decl(&c, "f"), false);
    admitted(decl(&c, "i"), false);
    admitted(decl(&c, "p"), false);
    admitted(decl(&c, "p"), false);
    admitted(decl(&c, "p"), false);
    admitted(decl(&c, "q"), false);
    admitted(decl(&c, "q"), false);
    admitted(decl(&c, "q"), false);
    admitted(decl(&c, "r"), true);
    admitted(decl(&c, "r"), true);
    admitted(decl(&c, "r"), true);
    admitted(decl(&c, "s"), false);
    admitted(decl(&c, "t"), false);
    admitted(decl(&c, "v"), false);
    antt_terms::with_large_stack(move |stack| check_file_with(&text, CheckOptions::on(stack)))
    antt_terms::with_large_stack(move |stack| {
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
    assert!(!d.errors[0].at_a_limit(), "{:?}", d.errors);
    assert!(c.stopped.is_none(), "{:?}", c.stopped);
    assert!(d.errors[0].at_a_limit(), "{:?}", d.errors);
    assert!(d.notes.iter().any(told), "{:?}", d.notes);
    assert!(d.status == Status::Rejected && !d.errors[0].at_a_limit());
    assert!(d.steps.elaboration < limit / 2, "{:?}", d.steps);
    assert!(d.steps.elaboration < most, "{:?}", d.steps);
    assert!(d.steps.kernel < limit + limit / 2, "{:?}", d.steps);
    assert!(decl(&c, "r").steps.elaboration > 0);
    assert!(decl(&left, "p").steps.kernel > LONG);
    assert!(decl(&left, "p").steps.kernel > LONG);
    assert!(decl(&left, "p").steps.kernel > LONG);
    assert!(decl(&right, "t").steps.elaboration > LONG);
    assert!(made && kernels > LONG, "{}: {:?}", d.name, d.steps);
    assert!(said("p").contains(of_p), "{}", said("p"));
    assert!(said("q").contains(of_q), "{}", said("q"));
    assert!(said("r").contains(of_r), "{}", said("r"));
    assert!(said("s").contains(of_s), "{}", said("s"));
    assert!(said.contains("elaboration had ended"), "{said}");
    assert!(steps("n") < steps("2") + SHORT);
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!((&left.kind, left.words()), (&read.kind, read.words()));
    assert_eq!((s.steps.elaboration, s.counters.elab_micros), (0, 0));
    assert_eq!(d.status, Status::Admitted, "{:?}", d.errors);
    assert_eq!(d.status, Status::HasHoles, "{d:#?}");
    assert_eq!(d.status, Status::Rejected);
    assert_eq!(d.status, Status::Rejected);
    assert_eq!(d.status, Status::Rejected, "{d:#?}");
    assert_eq!(d.status, Status::Rejected, "{d:#?}");
    assert_eq!(d.steps.kernel, 0, "{:?}", d.steps);
    assert_eq!(decl(&c, "o").status, Status::Rejected);
    assert_eq!(decl(&c, "p").status, Status::Admitted);
    assert_eq!(decl(&c, "right").status, Status::Admitted);
    assert_eq!(decl(&c, "s").errors[0].kind, ElabErrorKind::TypeMismatch);
    assert_eq!(decl(&c, "u").status, Status::Unsolved);
    assert_eq!(decl(&c, "wrong").status, Status::Rejected);
    assert_eq!(h.line.as_deref(), Some("unfolding yes"));
    assert_eq!(left.kind, ElabErrorKind::TypeMismatch);
    assert_eq!(no.kind, ElabErrorKind::TypeMismatch, "{no:?}");
    assert_eq!(s.status, Status::HasHoles);
    assert_eq!(said(&left), said(&read));
    assert_eq!(wrong.errors[0].kind, ElabErrorKind::TypeMismatch);
    assert_eq!(wrong.kind, ElabErrorKind::TypeMismatch, "{wrong:?}");
    assert_ne!(decl(&c, "t").status, Status::Admitted);
    for name in ["a", "i", "v", "t"] {
    for name in ["a", "l", "b", "t", "r", "d"] {
    for name in ["a", "l", "s", "w", "h"] {
    for name in ["a", "t", "l", "e"] {
    for name in ["b", "w", "l", "f", "m"] {
    for name in ["c", "s", "e", "x", "o"] {
    for name in ["h", "g"] {
    for name in ["m", "w"] {
    for name in ["p", "q", "r"] {
    for name in ["p", "q"] {
    for no in [&left, &read].map(|c| &decl(c, "p").errors[0]) {
    for text in [alone, block] {
    let (left, read) = (
    let (left, read) = (
    let (left, read) = (
    let (left, read) = (&decl(&left, "p").errors[0], &decl(&read, "p").errors[0]);
    let (mine, kernels) = (d.steps.elaboration, d.steps.kernel);
    let (right, wrong) = (decl(&c, "r"), decl(&c, "w"));
    let (right, wrong) = (run(&text("true")), run(&text("false")));
    let (right, wrong) = (run(&text("true")), run(&text("false")));
    let (right, wrong) = (text("true"), text("false"));
    let alone = "abbrev u : ℕ → Bool\nu zero = honest true false\nu (suc n) = u n\n";
    let block = "abbrev mutual\n  ev : ℕ → Bool\n  ev zero = true\n  ev (suc n) = u n\n  u : ℕ → Bool\n  u zero = honest true false\n  u (suc n) = ev n\n";
    let c = lied_to_within(
    let c = lied_to_within(
    let c = lied_to_within(text, LONG / 2);
    let c = run(
    let c = run(
    let c = run(
    let c = run(
    let c = run(
    let c = run(
    let c = run(
    let c = run(
    let c = run(
    let c = run(
    let c = run(
    let c = run("abbrev h : ℕ [ 0 = 0 ↦ zero ] → ℕ\nh x = x\n\n\
    let c = run("c : (ℕ → ℕ) [ 0 = 0 ↦ idN ]\nc = fz\n\n\
    let c = run("p : Id Bool (even big) false\np = refl\n");
    let c = run("p : Id Bool (even big) false\np = {! refl !}\n");
    let c = run("yes : Bool\nyes = true\n\nu : Id Bool yes true\nu = refl\n");
    let c = run(&format!(
    let c = run(&format!(
    let c = run(&format!(
    let c = run_within(
    let c = run_within("p : Id Bool (even big) true\np = refl\n", limit);
    let c = run_within(text, LONG / 2);
    let c = run_within(text, LONG / 2);
    let c = run_within(text, u64::MAX / 64);
    let d = decl(&c, "n");
    let d = decl(&c, "p");
    let d = decl(&c, "p");
    let d = decl(&c, "p");
    let d = decl(&c, "t");
    let d = decl(&c, "t");
    let d = decl(&c, "u");
    let h = d.unfolding_help.as_deref().expect("help");
    let lied_to = |text: &str, steps: Option<u64>| {
    let limit = LONG / 2;
    let limit = LONG / 2;
    let limit = LONG / 2;
    let made = if twice { mine > LONG } else { mine < SHORT };
    let most = 2 * antt_terms::store::Limits::STEPS_FOR_WORDS;
    let named = format!("({limit} steps a task");
    let no = &decl(&c, "a").errors[0];
    let of_p = " — the kernel had unfolded `even`, `mul` and `add`, whose bodies as compiled hold a recursion — ";
    let of_q = " — the kernel had unfolded `up`, whose body as compiled holds a recursion — ";
    let of_r = " — the kernel had unfolded `two`, `mul` and `add`, whose bodies ";
    let of_s = " — the kernel had unfolded `below`, `mul` and `add`, whose bodies ";
    let once = |name| {
    let pre = format!(
    let s = decl(&c, "s");
    let said = d.errors[0].words();
    let said = d.errors[0].words();
    let said = d.errors[0].words();
    let said = d.goals[0].probe_error().expect("it does not fit");
    let said = decl(&c, "o").errors[0].words();
    let said = |c| {
    let said = |name| decl(&c, name).errors[0].words();
    let steps = |n: &str| {
    let text = "abbrev pred : ℕ → ℕ\npred zero = zero\npred (suc n) = n\n\nabbrev up : ℕ → ℕ → ℕ\nup zero k = suc (pred (suc k))\nup (suc n) k = up n (up n k)\n\n\
    let text = "abbrev takes : Id Bool (even big) true → ℕ → ℕ\ntakes p n = n\n\no : ℕ\no = takes refl (zero zero)\n";
    let text = "m : (Id Bool (honest (even big) true) false → ℕ) → ℕ\nm wants = wants refl\n";
    let text = "t : Id Bool (even (mul 1600 1600)) false\nt = refl\n";
    let text = format!("{PRE}{text}");
    let text = format!("{PRE}{text}");
    let text = format!("{PRE}{}{text}", super::HONEST_AND_LIAR);
    let text = |given| format!("{pre}p : Ok (suc big)\np = {given}\n");
    let text = |given| format!("{SAME}p : even big ≡ false\np = {given}\n");
    let text = |given| format!("{T}p : T (even (suc big))\np = {given}\n");
    let text = |side: &str| {
    let text = |side: &str| {
    let text = |side| {
    let told =
    let wrong = &decl(&c, "m").errors[0];
    once("o");
    once("u");
    }
    }
    }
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
    })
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
//! A definition's last comparison is left to the kernel (spec §4.1, "The last comparison"): where, where not, and what a
//! refusal then reads and costs.
/// `d` was admitted, and who computed `even big`: the kernel always, the elaborator if `twice`.
/// `d` was refused by the elaborator's own comparison, in one run: the kernel was not asked.
/// `P` must wait at its first place and is solved at a later one, when the parts are compared one by one: nothing is left there.
/// `same`, a path from a value to itself, with the value implicit.
/// `T`, which turns a Boolean into a type.
/// `tt`'s level is read off the universe of the type expected, so the check is run once; a wrong one is told as if nothing were left.
/// A block with holes in two members reports what it took once.
/// A comparison that begins with blanks open is left from where the last of them is solved; not if a type mentions the term.
/// A fault after what was left is told, though the limit stops the run that leaves nothing.
/// A form drops what it left itself, and not what was left before it: here a wrong `refl`, before a form that holds another.
/// A part that a later type mentions may be evaluated there, and so may a `let`'s value and whatever stands inside such a part.
/// A part that is wrong is told where it stands, in the words of the run that leaves nothing. A run that ends in another refusal makes what it
/// A part that no type mentions is only built into the term, so its comparison is left too: an argument, a λ's and a `let`'s
/// A probe is judged as the text would be.
/// A wrong one goes to the kernel, and is then told in the words of the elaborator's own comparison.
/// A wrong one is told as if nothing were left.
/// After a look-ahead whose comparison has held since, a part that still waits does not have the result type compared again.
/// An argument's comparison waits for a blank that the goal or a later argument decides, and is left then; not if a type mentions the argument.
/// An identity type as a data family, Booleans, unary numbers, and `even big`, which takes some 50,000 steps to compute.
/// An omitted implicit argument at a record type with no field is no blank, so it holds no comparison back: before an argument, at the end of a
/// At a limit that the kernel's check met, the definitions that it had unfolded and that hold a recursion are named; not one that only goes by cases, or passes on.
/// At the step limit the refusal says first that the kernel's check met it, then where in the text the second run stood; that run stops at an eighth of the limit.
/// body, a part of a tuple or of a record.
/// call or a hole, and beside a `where` block. A wrong one is told as if nothing were left.
/// for the abstract definition, and the run with it unfolded is admitted.
/// function is wanted, and to evaluate it there would apply `false` to an argument: at a cubical subtype, with and without a dimension bound;
/// However high the limit is, the runs that word the kernel's refusal have a bound of their own.
/// in a path by a clause over a dimension, alone and with another argument; in an operator section into a subtype.
/// left: if that holds, the run stands, and the kernel is not asked; if not, the first fault in the text is told.
/// makes the words.
/// member whose clause it is, not with the first.
/// Of a `mutual` block it is the member that was called, and a text's own `below` is no data type's.
/// One that fails reads as it did when the elaborator made the comparison, and is run twice: by the kernel, and then by the elaboration that
/// partial element where its total type is.
/// spine, and where the spine looks ahead.
/// The computation is run by the kernel and not by the elaborator: with no argument, and under arguments that are variables.
/// The computation is run once too in a clause that matches, beside a `where` block, and under a dimension or a proof; a wrong one is told in the elaborator's words.
/// The elaboration meets the limit after it has left a comparison. If that one is right the stop stands, and if it is wrong it is told.
/// The kernel meets the step limit, and the elaboration that follows ends clean, with the same term: the kernel is not asked again.
/// The kernel refuses in fewer steps than the comparison takes in the elaboration that makes the words. Under a limit between the two, the refusal stands,
/// The same where the kernel does not confirm a written clause: under each limit that the first run passes, the refusal has the clause's kind and place. In a `mutual` block it stands with the
/// The times hold every run that the steps hold: the kernel's check before the run that makes the words, and that of a probe's run.
/// The trial runs behind the advice on an `unfolding` line are told by the elaborator what stands in the way, so they leave nothing: the refusal asks
/// Under a limit that would stop the elaboration which makes the words, and not the kernel, a wrong part is told by its two types.
/// What `even big` takes at the least, and what a declaration that does not compute it takes at the most.
/// What follows the `in` of an `unfold … in` is checked by the kernel at once, so its comparison is left also in a `let`'s value, before a tactic's
/// What the term itself left is made before a metavariable stands for it, and a wrong part is told.
/// What was left is not made before a tactic's call, nor for a metavariable that stands for another term: here `f0`, whose type waits for the blank.
/// Where a coercion can apply the comparison is made, since the term turns on its answer: a subtype's element where the base is wanted, and a
/// Where the elaborator goes on to evaluate the right-hand side, at the faces of a boundary, nothing is left. Each of these has a Boolean where a
/// With the kernel handed `liar` for `honest`.
/// with the two types of that comparison. The limit's own refusal would say that nothing was found wrong.
const LONG: u64 = 20_000;
const PRE: &str = "data Id (A : Type 0) (a : A) : A → Type 0 where\n  refl : Id A a a\n\ndata Bool : Type 0 where\n  false true : Bool\n\ndata ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\nabbrev add : ℕ → ℕ → ℕ\nadd zero n = n\nadd (suc m) n = suc (add m n)\n\nabbrev mul : ℕ → ℕ → ℕ\nmul zero n = zero\nmul (suc m) n = add n (mul m n)\n\nabbrev even : ℕ → Bool\neven zero = true\neven (suc zero) = false\neven (suc (suc n)) = even n\n\nabbrev big : ℕ\nbig = mul 180 180\n\nabbrev idN : ℕ → ℕ\nidN n = n\n\nabbrev fz : Bool\nfz = false\n\n";
const SAME: &str = "infix 4 ◌≡◌\nabbrev ◌≡◌ : {A : Type 0} → A → A → Type 0\n◌≡◌ {A = A} a b = (i : 𝕀) → A [ i = 0 ↦ a | i = 1 ↦ b ]\n\n\
const SHORT: u64 = 1_000;
const T: &str =
fn a_block_with_two_holes_reports_its_figures_once() {
fn a_clause_that_the_kernel_does_not_confirm_stays_refused_at_its_place() {
fn a_fault_after_what_was_left_is_told_under_a_limit() {
fn a_form_in_a_form_drops_nothing_that_was_left_before_it() {
fn a_level_that_the_universes_give_is_not_computed_for() {
fn a_part_that_a_type_mentions_is_compared() {
fn a_part_that_no_type_mentions_is_left_too() {
fn a_part_that_waits_costs_no_second_comparison() {
fn a_probe_is_refused_in_the_elaborators_words() {
fn a_proof_by_computation_is_run_once() {
fn a_right_hand_side_that_is_coerced_is_compared() {
fn a_stand_in_makes_what_its_own_term_left() {
fn a_stop_after_a_left_comparison_stands_unless_that_is_wrong() {
fn a_wrong_one_is_told_as_if_nothing_were_left() {
fn a_wrong_part_is_told_as_if_nothing_were_left() {
fn admitted(d: &DeclReport, twice: bool) {
fn an_omitted_unit_holds_nothing_back() {
fn an_unfold_in_leaves_its_comparison_to_the_kernels_check_of_it() {
fn at_a_limit_a_wrong_part_is_told_by_the_kernel() {
fn at_a_limit_the_kernel_met_its_recursions_are_named() {
fn at_the_step_limit_the_second_run_stops_at_an_eighth() {
fn decl<'c>(c: &'c Checked, name: &str) -> &'c DeclReport {
fn it_is_left_in_a_match_beside_a_where_block_and_under_a_dimension() {
fn lied_to_within(text: &str, steps: u64) -> Checked {
fn nothing_is_left_after_a_wait() {
fn nothing_is_left_where_a_boundary_is_compared_afterward() {
fn one_that_fails_is_told_in_the_elaborators_words_and_is_run_twice() {
fn refused_at_once(d: &DeclReport) {
fn run(text: &str) -> Checked {
fn run_within(text: &str, steps: u64) -> Checked {
fn the_advice_on_an_unfolding_line_names_the_definition_to_unfold() {
fn the_kernel_is_not_run_to_the_limit_twice() {
fn the_times_add_up_as_the_steps_do() {
fn the_words_of_a_refusal_are_bounded_under_any_limit() {
fn what_remains_after_the_last_blank_is_left() {
fn what_waited_for_a_blank_is_left_when_it_is_woken() {
fn what_was_left_is_not_made_before_a_call() {
fn where_a_limit_stops_the_run_that_makes_the_words_the_kernels_refusal_stands() {
use crate::elab::error::ElabErrorKind;
use crate::session::{CheckOptions, Checked, DeclReport, Status, check_file_with};
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
