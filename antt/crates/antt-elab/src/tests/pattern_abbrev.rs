











































































































































                "from Low use ℕ, Bit, i\n\n{one}f : Bit → ℕ → ℕ\nf i m = assumption\nf one n = n\n"
                "{head}[] : Bit\n[] = i\n\ninfixr 5 ◌∷◌\n◌∷◌ : ℕ → Bit → ℕ\na ∷ b = a\n\n{}",
                "{head}{one}{}",
                "{name}"
                cached.module("Top").expect("reported").verdict().builds(),
                edited == low,
                f("[]", "[ n ]")
                f("one", "elim one as (λ _. ℕ) [ Bit.o ↦ n | i ↦ n ]")
            "",
            "",
            "`; to name its parts, write it as a case of its own",
            "`it (Next (suc _) r) = …`",
            "`it A (Low.bin _ _) = …`",
            "abbrev k : Bit → ℕ → ℕ\nk i n = n\nk _ n = suc n\n\ndata I : ℕ → ℕ → Type 0 where\n  same : (n : ℕ) → I n n\n\ndata P : Bit → Type 0 where\n  mk : {b : Bit} (m n : ℕ) → I m (k b m) → P b\n\npattern abbrev it : ℕ → P i\nit n = mk n n (same n)",
            "abbrev s : ℕ → ℕ\ns n = suc n\n\nit : ℕ → ℕ\nit (s n) = n",
            "all_fine",
            "all_fine",
            "cases:\n  O _ _ ↦ …\n  I _ _ _ ↦ …",
            "d",
            "d",
            "data Bx (k : ℕ) (A : Type 0) : Type 0 where\n  bx : A → Bx k A\n\npattern abbrev F : (p : ℕ → ℕ) → Bx (p zero) (ℕ → ℕ)\nF p = bx p\n\nit : Bx zero Bit → ℕ\nit (bx i) = zero\nit (F y) = zero",
            "data D (A : Type 0) : Type 0 where\n  mk : {n : ℕ} → T Bit n → A → D A\n\npattern abbrev Z : {A : Type 0} → T Bit zero → A → D A\nZ x a = mk x a\n\nit : D Bit → ℕ\nit (Z x a) = zero",
            "data D : Type 0 where\n  mk : {n : ℕ} → T Bit n → D\n\npattern abbrev Z : T Bit zero → D\nZ x = mk x\n\nit : D → ℕ\nit d = elim d [ Z x ↦ zero ]",
            "data it : Type 0 where\n  c : ℕ → it\n  p : (x : it) (b : Bit) (r : 𝕀) → it [ r = 0 ↦ c (elim b [ Off ↦ zero ]) | r = 1 ↦ x ]",
            "does not hold argument 2",
            "empty_case_alone",
            "empty_method_alone",
            "Here nothing does: the pattern would match",
            "Here nothing does: the pattern would match",
            "in_part",
            "it : (A : Type 0) → T A → ℕ\nit A Low.tip = zero",
            "it : (x : ℕ) (l : L) → Id L l {} → ℕ\nit x (One a) p = ?\nit x l p = zero",
            "it : T (L × L) → ℕ\nit t = elim t [ Low.tip ↦ zero ]",
            "it : T Bit (suc (suc zero)) → ℕ\nit (Two a b) = zero",
            "it : T ℕ (suc (suc zero)) → ℕ\nit (Two a) = a",
            "it : T ℕ → ℕ\nit Done = zero\nit (Next zero r) = zero",
            "it : ℕ → L → ℕ\nit x (One a) = let l : L = {} in let p : Id L l l = refl in ?\nit x l = zero",
            "it : ℕ → L → ℕ\nit x (One a) = let p : Id L nil {} → ℕ = λ q. x in ?\nit x l = zero",
            "mutual\n  it : (b : Bit) → (elim b as (λ _. Type 0) [ Off x ↦ ℕ | i ↦ ℕ ]) → ℕ\n  it Off n = zero\n  it i n = zero\n  other : Bit → ℕ\n  other Off = zero\n  other i = zero",
            "name it on this declaration's `unfolding` line",
            "no case of the `elim` covers",
            "no further than `p.0`",
            "no further than",
            "no further than",
            "nor declared `pattern abbrev`",
            "outside any `mutual` block",
            "pattern abbrev it : (r : 𝕀) → [ r = 0 ∧ r = 1 ] → ℕ\nit r = zero",
            "pattern abbrev it : (r : 𝕀) → [ r = 0 ∨ r = 1 ] → ℕ\nit r = zero",
            "pattern abbrev it : ℕ × ℕ → ℕ\nit p = suc p.0",
            "pattern abbrev it : ℕ → T ℕ (suc (suc zero))\nit n = Two n n",
            "pattern abbrev it : ℕ → ℕ → ℕ\nit n m = suc n",
            "pattern abbrev mutual\n  it : ℕ\n  it = zero",
            "pattern abbrev P : ℕ → ℕ → ℕ × ℕ\nP a b = (a, b)\n\nit : ℕ × ℕ → ℕ\nit p = elim p [ P a b ↦ a ]",
            "pattern abbrev U : Unit {0}\nU = tt\n\nit : ℕ → ℕ\nit U = zero",
            "record it (b : Bit) : Type 0 where\n  n : (elim b as (λ _. Type 0) [ Off x ↦ ℕ | i ↦ ℕ ])",
            "s : ℕ → ℕ\ns n = suc n\n\npattern abbrev S : ℕ → ℕ\nunfolding s\nS n = s n\n\nit : ℕ → ℕ\nit zero = zero\nit (S n) = n",
            "takes 0 here",
            "takes 0 here",
            "takes 2 here",
            "use Other\nuse Specs",
            "use Specs\nuse Twin",
            "what is matched here has the type `Bx",
            "what is matched here has the type `T Bit",
            "what is matched here has the type `U b`",
            "what is matched here has the type `U b`",
            "what is matched here has the type `ℕ`",
            "which heads no case",
            "which is no call of it",
            "which is no call of it",
            "{head}\nfrom Specs use K, wrap\n{above}\n{margin}f : K → K → K\n{margin}f k d = elim k [ wrap {x} ↦ {body} | _ ↦ d ]\n"
            "{name}: {said}"
            "{text}: {said}"
            ("Other", other),
            ("Specs", SPECS),
            ("Top", &top),
            ("Top.C", child),
            ("Twin", "pub from Specs use all_fine\n"),
            (status, said.trim_start_matches('ℕ')),
            (Status::HasHoles, "")
            ),
            ),
            ),
            );
            ..GuestScope::default()
            .collect();
            .into_iter()
            .map(|it| (entry.term(&mut names, &mut g, place(it), &scope)).expect("it is read"));
            assert_eq!(
            format!(
            format!(
            format!(
            format!("`{x}` is {is} here, and the pattern of a λ or a `let` only binds names");
            format!("{head}¬b : Bit\n¬b = i\n\ng : Bit → Bit\ng ¬b = ¬b\n"),
            format!("{head}𝟙 : Bit\n𝟙 = i\n\ng : Bit → Bit → Bit\ng 𝟙 i = 𝟙\ng a b = b\n"),
            format!("{head}𝟙 : Bit\n𝟙 = i\n\n{}", f("𝟙", "assumption")),
            format!("{head}𝟙 : Bit\n𝟙 = i\n\n{}", f("𝟙", "n")),
            let at = src.find(what).expect("in the text");
            let cached = run_over(&texts, &["Top"], over(room.0.join(name), false));
            let texts = [("Low", edited.as_str()), ("Top", top)];
            long("(cons ? nil)")
            long("(cons ? nil)")
            long("nil")
            low.clone(),
            low.clone(),
            low.replace(&marked, &format!("abbrev pub {name}")),
            low.replace(body, other),
            Some("Specs.all_fine"),
            Some("Specs.all_fine"),
            Span::new(at, at + what.len())
            status == Status::Rejected && said.contains(words),
            status == Status::Rejected && said.contains(words),
            uses: super::leaves(&["Specs"]),
            vec!["[]"],
            vec!["one"],
            vec!["𝟙"],
            vec!["𝟙"],
            vec!["𝟙"],
            vec![],
            vec![],
        "abbrev flip : Bit → Bit\nflip b = b\n\npattern abbrev Wrap : ℕ → ℕ\nWrap n = suc n\n\n";
        "abbrev Of : Type 0 → Type 0\nOf A = T A zero\n
        "abbrev second : T ℕ (suc (suc zero)) → ℕ\nsecond (Two _ (suc b)) = b\nsecond (Two a zero) = a
        "abbrev swap : T ℕ (suc (suc zero)) → T ℕ (suc (suc zero))\nswap (Two a b) = Two b (suc a)
        "bare",
        "Beside",
        "by-a-motive",
        "computes",
        "data P : Type 0 where\n  mk : (a b : ℕ) → Id ℕ a b → P
        "data Part : Type 0 where\n  whole : Part\n  several : ℕ → Part
        "from Low use ℕ, zero, Bit\nfrom Bad use Off, few\n\nf : Bit → ℕ\nf Off = zero\n\ng : ℕ\nunfolding few\ng = zero\n",
        "from Specs use K\n\npattern abbrev pub all_fine : K → K\nall_fine k = Specs.wrap k\n";
        "in-a-case",
        "it : (P : (A : Type 0) → T A (suc (suc zero)) → Type 0) (t : T ℕ (suc (suc zero))) (u : T Bit (suc (suc zero))) → P ℕ t → P Bit u
        "mod _ (f : T ℕ (suc (suc zero)) → ℕ) where
        "none", "another", "nested", "helper", "even", "odd", "opened", "passed",
        "one",
        "pattern abbrev S : ℕ → ℕ\nS x = suc x
        "pattern",
        "second",
        "sorted",
        "{:?}",
        "{AT_ONE_INDEX}
        "{formatted}"
        "{goal}"
        "{said:?}"
        &["Top"],
        &[("Low", LOW), ("Bad", bad), ("Top", top)],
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
        (
        (
        (
        (
        ("alone", "what is matched here has the type `U b`"),
        ("another_type", "what is matched here has the type `W`"),
        ("bare", "differ only where one has `1` (expected)"),
        ("by_names", "`on` has the type"),
        ("chosen", "give it as `app {F = …}`"),
        ("early", "clauses 2, 3 all match"),
        ("elsewhere", "`o` is not a constructor of `ℕ`"),
        ("empty_alone", "what is matched here has the type `U b`"),
        ("empty_at_o", "what is matched here has the type `U o`"),
        ("empty_in_part", "This is the case `empty_in_part o (mk"),
        ("in_part", "what is matched here has the type `U o`"),
        ("inner", "`Tag (Three a b a) 0` (found)"),
        ("it : T L → ℕ\nit Low.tip = zero", "`it (Low.bin _ _) = …`"),
        ("it : T ℕ → ℕ\nit Done = zero", "`it (Next _ _) = …`"),
        ("mod C", names_it, "C.kid", "d", None),
        ("mod C", names_it, "kid", "d", Some("C.kid")),
        ("Off", in_a_pattern, "Off = o", "Off = i"),
        ("opened_apart", "`on` has the type"),
        ("pattern abbrev it : ℕ → ℕ\nit n = n", "no further than `n`"),
        ("reached", "what is matched here has the type `U b`"),
        ("S", in_a_call, "S x = suc x", "S x = suc (suc x)"),
        ("t", "are `Two b (suc a)` (the constructor's)"),
        ("takes_more", "which is no call of it"),
        ("twice", "clauses 2, 3 all match"),
        ("use Specs as s", "", "all_fine", "d", Some("s.all_fine")),
        ("use Specs as s", "", "s.all_fine", "d", None),
        ("use Specs as s", hides_it, "all_fine", "d", None),
        ("use Specs", "", "all_fine", "all_fine", None),
        ("use Specs", "", "all_fine", "d", Some("Specs.all_fine")),
        ("use Specs", "", "plain", "d", None),
        ("use Specs", "", "twice", "d", None),
        (format!("from Low use ℕ, Bit\n\n{}", f("Off", "n")), vec![]),
        (format!("{head}b : Bit\nb = i\n\n{}", f("b", "n")), vec![]),
        (format!("{head}g : Bit → Bit\ng 𝟙 = 𝟙\n"), vec![]),
        (format!("{head}{one}{}", f("one", "n")), vec!["one"]),
        (format!("{head}{one}{}", f("one", "search")), vec![]),
        (format!("{head}{on}{}", f("Lit2", "n")), vec!["Lit2"]),
        (format!("{head}{takes}{}", f("flip", "n")), vec![]),
        (format!("{head}{takes}{}", f("wrap", "n")), vec![]),
        (format!("{head}{}", f("Nane", "n")), vec!["Nane"]),
        (format!("{head}{}", f("Off", "n")), vec!["Off"]),
        (format!("{head}{}", f("tr", "n")), vec![]),
        (format!("{head}{}\n{on}", f("Lit1", "n")), vec!["Lit1"]),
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
        // (`Last` leaves the longer ones)
        // (a sign also where it is used, or a tactic follows; not where it hides nothing, or has a letter)
        // (an argument that lies under another pattern's call is computed)
        // (beside a recursive field)
        // (the argument is a function where it is declared, and is not applied where it is a `Bit`)
        ] {
        ];
        antt_terms::StackBudget::UNLIMITED,
        assert!(
        assert!(
        assert!(c.accepted(), "{text}");
        assert!(c.accepted(), "{top}");
        assert!(h(x).1.contains(&words), "{x}: {:?}", h(x));
        assert!(said.contains("names something else"), "{said}");
        assert!(said.contains(words), "{said}");
        assert!(said.contains(words), "{text}: {said}");
        assert!(words.contains("is not structural"), "{name}: {words}");
        assert!(words.contains("is not structural"), "{name}: {words}");
        assert!(write.map_or(said.is_empty(), advised), "{top}: {said:?}");
        assert_eq!(
        assert_eq!(at, warnings, "{text}");
        assert_eq!(said(&c, name), (Status::Admitted, String::new()), "{name}");
        assert_eq!(said(&c, name), (Status::Admitted, String::new()), "{name}");
        assert_eq!(said(&c, name), (Status::Admitted, String::new()), "{name}");
        assert_eq!(said(&c, name), (Status::Admitted, String::new()), "{name}");
        assert_eq!(said(&c, name), (Status::Admitted, String::new()), "{name}");
        assert_eq!(status, Status::Rejected);
        assert_eq!(status, Status::Rejected);
        assert_eq!(submitted.reports[0].status, Status::Admitted);
        for edited in [
        format!(
        format!(
        format!(
        formatted.contains("pattern abbrev pub Two : "),
        g.clause(crate::build::Lhs::Alias, body, Vec::new(), place("f"));
        goal.starts_with("P ℕ (Two a b) → P Bit ") && goal.contains("(cons "),
        let (_, said) = said(&c, name);
        let (c, at) = warned(&text);
        let (status, said) = said(&c, name);
        let (status, said) = said(&check(&format!("{own}{text}")), "it");
        let (status, said) = said(&check(text), "it");
        let (status, words) = said(&c, name);
        let (status, words) = said(&c, name);
        let (ty, body) = src[2..].split_once('|').expect("two terms");
        let [ty, body] = [ty, body]
        let advised = |path| said.len() == 1 && said[0].contains(&format!("write `{path}`;"));
        let c = run_over(&[("Low", LOW), ("Top", &top)], &["Top"], |opts| opts);
        let c = run_over(&[("Low", low), ("Top", &top)], &["Top"], |opts| opts);
        let c = run_over(&texts, &["Top"], |opts| opts);
        let f = names.name(&super::nm("f"), place("f")).expect("a name");
        let files = [("Specs".to_string(), SPECS.to_string())]
        let lines = [ImportLine::new("Specs", Span::default())];
        let margin = if above == hides_it { "  " } else { "" };
        let marked = format!("pattern abbrev pub {name}");
        let mut entry = Entry::open("Mine", &lines, &mut files, opts).expect("it opens");
        let mut files = crate::session::MemoryModules(files);
        let mut g = entry.builder().group(&[], &[]);
        let mut names = crate::names::NameTable::unbranded(src);
        let noted = (rows.iter().flat_map(|d| &d.noted)).filter(|n| n.kind.is_a_warning());
        let opts = crate::session::CheckOptions::on(stack);
        let place = |what: &str| {
        let rows = &c.module("Top").expect("reported").decls;
        let said = said(&c, "it").1;
        let said = stopped.expect("refused").words();
        let said: Vec<String> = noted.map(|n| n.words()).collect();
        let scope = GuestScope {
        let src = "f|Specs.K → Specs.K|λ k. elim k [ Specs.wrap all_fine ↦ Specs.good | r ↦ r ]";
        let stopped = c.module("Top").and_then(|top| top.stopped.as_ref());
        let submitted = entry.submit(&names, &g.function(f, ty).expect("closes"));
        let text = format!("h : {{n : ℕ}} → T ℕ n → ℕ\nh = λ {{n = {x}}} t. zero\n");
        let texts = [
        let top = format!(
        let top = format!("from Low use None as K, {second}\n");
        let top = format!("{own}{text}");
        let words =
        matches!(&said[..], [(_, one)] if one.contains("write `Specs.all_fine`;")),
        opts
        opts.allow_holes = true;
        pattern abbrev more : {n : N} → V n → V (s n)\nmore r = vc r\nf : {n : N} → V n → N\nf vn = z\n";
        said(&c, "g")
        said(&c, "g").1.contains("was not admitted"),
        said(&check(&text), "h")
        std::path::Path::new("Main.antt"),
        submitted.reports[0].notes.clone()
        |e: &crate::report::Entry| (e.ty.as_ref()).map(|ty| format!("{} : {}", e.name, ty.glued));
        |opts| opts,
        }
        };
        };
    (c, at)
    (d.status, errors.chain(goals).collect())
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
    // (a constructor that is being declared, and hides a definition of the prelude)
    ] {
    ] {
    ] {
    ] {
    ] {
    ] {
    ] {
    ] {
    ] {
    ] {
    assert!(
    assert!(
    assert!(
    assert!(
    assert!(driven && rebuilt == 7, "{rebuilt} groups were built again");
    assert!(refused.contains("`f (Two a b)`"), "{refused}");
    assert!(said(&c, "swaps").1.contains(inside));
    assert!(said.contains("`f (more _) = …`"), "{said}");
    assert!(words.contains("`absurd` is a constructor here"), "{words}");
    assert_eq!(goal.computed, None, "it named the blank that has no line");
    assert_eq!(h("m").0, Status::Admitted);
    assert_eq!(lines, ["Q : Unit {0} → Type 0", "t : Of Bit"]);
    assert_eq!(said(&c, "by-the-lemma"), (Status::Admitted, String::new()));
    assert_eq!(said(&c, "f").0, Status::Skipped);
    assert_eq!(said(&c, "told-later"), (Status::Admitted, String::new()));
    for (head, above, x, body, write) in [
    for (name, top, body, other) in [
    for (name, words) in [
    for (name, words) in [
    for (text, warnings) in [
    for (text, words) in [
    for (text, words) in [
    for (x, is) in [("zero", "a constructor"), ("Off", "a `pattern abbrev`")] {
    for name in [
    for name in [
    for name in ["again", "swaps"] {
    for name in ["both", "tuple", "f", "computes"] {
    for name in ["last", "outside", "merge", "computes"] {
    for name in ["shut", "again"] {
    for name in admitted.split(' ') {
    for second in ["Off as K", "i as K"] {
    for text in [
    k (suc (suc x)) = k (S x)
    k (suc zero) = zero
    k : ℕ → ℕ
    k zero = zero
    let (_, goal) = said(&c, "it");
    let (_, refused) = said(&c, "end");
    let (c, _) = warned(
    let (rebuilt, driven) = super::entry::replayed_through_the_builder(path, &src, stack, None);
    let (stack, path) = (
    let admitted = "by_clauses by_cases with_a_motive unnamed left_out absurd empty empty_case empty_method forced told_later opened another_domain late";
    let at = warnings.map(|n| n.at.text(top).to_string()).collect();
    let bad = "from Low use Bit, ℕ\n\npattern abbrev pub Off : Bit\nOff = nowhere\n\nabbrev pub few : ℕ\nfew = nowhere\n";
    let c = antt_terms::with_large_stack(move |stack| crate::session::check_file(src, stack));
    let c = check(
    let c = check(
    let c = check(
    let c = check(
    let c = check(
    let c = check(
    let c = check(
    let c = check(
    let c = check(&format!(
    let c = run_over(
    let child = "from Specs use K\n\npattern abbrev pub kid : K\nkid = Specs.bad\n";
    let d = (top.decls.iter().find(|d| d.name == name)).expect("a row");
    let errors = d.errors.iter().map(|e| e.words().into_owned());
    let f = |x: &str, body: &str| format!("f : Bit → ℕ → ℕ\nf {x} n = {body}\n");
    let formatted = crate::fmt::format(&src, stack).expect("it parses");
    let goal = &top.decls.last().expect("a row").goals[0];
    let goals = (d.goals.iter().flat_map(|g| &g.goal)).map(|g| g.glued.clone());
    let h = |x: &str| {
    let head = "from Low use ℕ, suc, Bit, i, None\n\n";
    let hides_it = "\nmod _ (s : K) where";
    let in_a_call = "from Low use ℕ, zero, suc, S
    let in_a_pattern = "from Low use Bit, Off, i\n\nf : Bit → Bit\nf Off = i\nf i = i\n";
    let inside = "only at a field inside the pattern of argument 1";
    let line =
    let lines: Vec<_> = goal.context.iter().filter_map(line).collect();
    let long = |last: &str| format!("{}{last}{}", "(cons x ".repeat(3_000), ")".repeat(3_000));
    let low = "pub data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n
    let low = format!("{LOW}\npattern abbrev pub S : ℕ → ℕ\nS x = suc x\n");
    let names_it = "\nk : K\nk = C.kid\n";
    let on = "pattern abbrev Lit1 : Bit\nLit1 = i\n\n";
    let one = "abbrev one : Bit\none = i\n\n";
    let other =
    let own = "data L : Type 0 where\n  nil : L\n  cons : ℕ → L → L\n\npattern abbrev One : ℕ → L\nOne a = cons a nil\n\n";
    let own = "from Low use ℕ, zero, suc, T, L, End, More, Done, Next\n
    let room = Room::new("pattern");
    let rows = &c.module("Top").expect("reported").decls;
    let said = antt_terms::with_large_stack(|stack| {
    let said = c.decls.last().expect("f").errors[0].message.to_string();
    let src = "data N : Type 0 where\n  z : N\n  s : N → N\ndata V : N → Type 0 where\n  vn : V z\n  vc : {n : N} → V n → V (s n)\n\
    let src = format!("{LOW}\nf : T ℕ (suc (suc zero)) → ℕ\nf (Two a b) = a\n");
    let takes =
    let text = "data G : Type 0 where\n  absurd : G\n  hh : (λ (absurd, b). b) (ℕ, G) → G\n";
    let top = c.module("Top").expect("reported");
    let top = c.module("Top").expect("reported");
    let top = format!("from Low use ℕ, zero, suc, T, None, Two, Bit, Off, i\n\n{top}");
    let warnings = (rows.iter().flat_map(|d| &d.noted)).filter(|n| n.kind.is_a_warning());
    let words = said(&check(text), "G").1;
    run_over(&[("Low", LOW), ("Top", &top)], &["Top"], |mut opts| {
    use crate::session::entry::{Entry, GuestScope, ImportLine};
    use crate::span::Span;
    }
    }
    }
    }
    }
    }
    }
    }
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
  abbrev Same : ℕ → ℕ → Type 0
  by-the-lemma : ((a b : ℕ) → Same (f (Two a b)) zero) → (t : T ℕ (suc (suc zero))) → (n : ℕ) → Same (f t) n → Same n zero
  by-the-lemma e (Two a b) n h = cc (e a b)
  cons : {n : ℕ} → A × Unit {0} → T A n → T A (suc n)
  end (Two a b) = λ i. zero
  end : (t : T ℕ (suc (suc zero))) → Same (f t) (f t)
  end : Tree (several zero)
  even (suc (suc x)) = odd (S x)
  even (suc zero) = zero
  even : ℕ → ℕ
  even zero = zero
  more : {n : ℕ} → Tree whole → Tree (several n) → Tree (several (suc n))
  nil : T A zero
  odd (suc x) = even x
  odd : ℕ → ℕ
  odd zero = zero
  Same a b = (i : 𝕀) → ℕ [ i = 0 ↦ a | i = 1 ↦ b ]
  sup : (a : Bit × (ℕ × Unit {0})) → Tree (several (arity a.0)) → Tree whole
  where
"
",
",
",
",
",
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
#[test]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! `pattern abbrev`: a marked definition heads a pattern, which is read as what its call computes to.
/// (`= o` is a wrong body: the words show which refusal is told first.)
/// A clause with a name where one above it has a constructor stands for its copies, and `on` is held to its call in each, whatever the body is.
/// A missing case is proposed by a definition whose implicit argument an index tells.
/// In the argument of a recursive call a marked name is read as in a pattern.
/// Only where the kernel finds the call equal to the constructors, at the type of their place.
/// So is one that no pattern of the function names: the call fares as the one that writes the constructors.
/// The mark and the body are both read: a user follows either from the cache as it does without.
/// The text at the place of each warning of the module `Top`, over `Low` and `Bad`.
/// Two do not share a name, nor one with a constructor: the second import is refused, as for any two items.
abbrev arity : Bit → ℕ\narity Off = zero\narity i = suc zero
abbrev either : ℕ → ℕ → ℕ → ℕ\neither zero a b = a\neither (suc n) a b = b
abbrev El : Bit → Type 0\nEl o = Bit\nEl i = ℕ
abbrev f : P → (a : ℕ) × (b : ℕ) × Id ℕ a b → ℕ\nf (both zero) (tuple y) = y\nf (both (suc x)) (tuple y) = x
abbrev last : Tree whole → ℕ
abbrev merge : Tree whole → Tree whole → ℕ
abbrev next : (b : Bit) → Of b → ℕ\nnext Off n = n\nnext i _ = zero
abbrev Of : Bit → Type 0\nOf Off = Unit {0}\nOf i = ℕ
abbrev Of : Bit → Type 0\nOf Off = ℕ\nOf i = Bit
abbrev pub plain : K\nplain = good
abbrev same : ℕ → ℕ\nsame n = n
absurd : (b : Bit) → U b → T ℕ zero → Id Bit b o → ℕ\nabsurd o u x q = zero\nabsurd b u None q = elim q [ ]
again : Tree whole → ℕ\nagain (Nil x) = x\nagain (Cons x r) = again (Cons x r)
again : ℕ → ℕ\nagain zero = zero\nagain (suc x) = again (S x)
alone : (b : Bit) → U b → ℕ\nalone b (on n) = n
another : ℕ → ℕ\nanother zero = zero\nanother (suc zero) = zero\nanother (two+ x) = another (S x)
another_domain : (b : Bit) → S b → ℕ\nanother_domain o (s x) = zero\nanother_domain b (s_i n) = n
another_type : (b : Bit) → W → ℕ\nanother_type o x = zero\nanother_type b (on n) = n
app : {{F : Bit → Bit}} → (WF F → ℕ) → ℕ\napp k = zero
app_by : {{A : Type 0}} → (By A → ℕ) → ℕ\napp_by k = zero
bare : (a b : ℕ) → Tag (Three a b a) zero → Tag (Low.cons (a, tt) (Low.cons (b, tt) (Low.cons (a, tt) None))) (suc zero)\nbare a b x = x",
bare : Bit → ℕ\nbare Off = zero\nbare i = suc zero
by-a-motive : (n : ℕ) → T ℕ n → ℕ\nby-a-motive n x = elim x as (λ m _. ℕ) [ None ↦ zero | Low.cons y z ↦ zero ]
by_cases : W → ℕ\nby_cases x = elim x [ w o (mk n) ↦ n | w b (on n) ↦ n ]
by_clauses : (b : Bit) → U b → ℕ\nby_clauses o (mk n) = n\nby_clauses b (on n) = n
by_names : (b : Bit) → U b → ℕ\nby_names b (on n) = n\nby_names b (mk n) = n
chosen : ℕ\nchosen = app (elim [ wf o (mk n) ↦ n | wf b (on n) ↦ n ])
computes : (a b : ℕ) → Id ℕ (last (Cons a (Cons b (Nil a)))) b\ncomputes a b = refl
computes : (a b : ℕ) → Id ℕ (second (Two a (suc b))) b\ncomputes a b = refl
computes : (x y : ℕ) → Id ℕ (f (both (suc x)) (tuple y)) x\ncomputes x y = refl
const AT_ONE_INDEX: &str = "from Low use o
const LOW: &str = "pub data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ
const SPECS: &str = "pub data K : Type 0 where\n  good bad : K\n  wrap : K → K
data Beside : Type 0 where\n  c : ℕ → Beside\n  p : (x : Beside) (t : T ℕ zero) (r : 𝕀) → Beside [ r = 0 ↦ c (elim t [ None ↦ zero ]) | r = 1 ↦ x ]
data Box (A : Type 0) : Type 0 where\n  box : T A zero × Unit {0} → Box A\n
data By (A : Type 0) : Type 0 where\n  by : A → By A\n  y0 : By A
data D : Type 0 where\n  mk : {b : Bit} → Of b → Id Bit Off b → D
data Empty : Type 0 where
data L (A : Type 0) : Type 0 where\n  none : L A\n  some : A → L A → L A
data M : Bit → Type 0 where\n  sup : {b : Bit} → (a : Of b) → T ℕ (next b a) → M b
data P : Bit → Type 0 where\n  p : P i
data S : Bit → Type 0 where\n  s : {{b : Bit}} → El b → S b
data Tag : T ℕ (suc (suc (suc zero))) → ℕ → Type 0 where
data Tree : Part → Type 0 where
data U : Bit → Type 0 where\n  mk : {b : Bit} → ℕ → U b
data V : Type 0 where\n  v : ⦃b : Bit⦄ → U b → V
data W : Type 0 where\n  w : (b : Bit) → U b → W
data WE : Type 0 where\n  we : (b : Bit) → U b → Empty → WE
data WF (F : Bit → Bit) : Type 0 where\n  wf : (b : Bit) → U (F b) → WF F
data X : Type 0 where\n  x0 : X\n  x1 : ⦃b : Bit⦄ → ℕ → X
early : (b : Bit) → U b → ℕ\nearly o (mk n) = n\nearly b (on n) = n\nearly b (mk zero) = zero
elsewhere : (b : Bit) → U b → ℕ\nelsewhere o (mk n) = o\nelsewhere b (on n) = n
empty : (b : Bit) → U b → Empty → ℕ\nempty o (mk n) e = n\nempty b (on n) e = elim e [ ]
empty_alone : (b : Bit) → U b → Empty → ℕ\nempty_alone b (on n) e = elim e [ ]
empty_at_o : U o → Empty → ℕ\nempty_at_o (on n) e = elim e [ ]
empty_case : WE → ℕ\nempty_case x = elim x [ we o (mk n) e ↦ n | we b (on n) e ↦ elim e [ ] ]
empty_case_alone : WE → ℕ\nempty_case_alone x = elim x [ we b (on n) e ↦ elim e [ ] ]
empty_in_part : (b : Bit) → U b → Empty → ℕ\nempty_in_part i (mk n) e = n\nempty_in_part b (on n) e = elim e [ ]
empty_method : WE → ℕ\nempty_method x = elim x as (λ _. ℕ) [ we o (mk n) e ↦ n | we b (on n) e ↦ elim e [ ] ]
empty_method_alone : WE → ℕ\nempty_method_alone x = elim x as (λ _. ℕ) [ we b (on n) e ↦ elim e [ ] ]
f : ℕ → ℕ\nf zero = zero\nf (suc zero) = zero\nf (suc (suc x)) = f (S x)
fn a_case_is_proposed_by_a_definition_with_an_implicit_argument() {
fn a_clause_has_the_call_itself() {
fn a_definition_that_does_not_scope_keeps_its_marks() {
fn a_goal_lists_an_argument_at_its_declared_type() {
fn a_goal_shows_the_name_at_its_own_type() {
fn a_hosts_unused_variable_behind_a_lent_module_is_warned_of() {
fn a_lambdas_named_implicit_takes_no_name_that_would_match() {
fn a_missing_case_is_proposed_by_names_that_share_it_out() {
fn a_recursive_call_may_write_it() {
fn a_recursive_call_may_write_one_that_no_pattern_names() {
fn a_refusals_computed_sides_show_the_name() {
fn a_user_follows_the_mark_and_the_body() {
fn an_argument_stands_again_where_matching_forces_it() {
fn an_unused_variable_spelled_like_a_pattern_behind_a_modules_name_is_warned_of() {
fn an_unused_variable_that_may_have_been_meant_as_a_pattern_is_warned_of() {
fn check(top: &str) -> LibraryChecked {
fn goals_are_shown_beside_a_long_list() {
fn it_is_held_to_its_call_in_each_case_that_its_clause_covers() {
fn it_matches_in_clauses_blocks_and_cases_and_its_clause_computes() {
fn said(c: &LibraryChecked, name: &str) -> (Status, String) {
fn the_builder_and_the_formatter_say_what_the_text_says() {
fn two_of_one_name_clash() {
fn warned(top: &str) -> (LibraryChecked, Vec<String>) {
fn what_is_no_pattern_is_refused_in_words() {
forced : ℕ\nforced = app_by (elim [ y0 ↦ zero | pn a ↦ a ])
helper : ℕ → ℕ
helper n = k n
in-a-case : Bit → ℕ\nin-a-case x = elim x [ Off ↦ zero | i ↦ go None ]\n  where\n    go : T Bit zero → ℕ\n    go None = zero
in_part : (b : Bit) → U b → ℕ\nin_part o (mk zero) = zero\nin_part b (on n) = n
inner : (a b : ℕ) → Tag (Three a (same b) a) zero → Tag (Three a b b) (suc zero)\ninner a b x = x
it : (Q : Unit {0} → Type 0) (b : Box Bit) → Q (un b)\nit Q (B t) = ?",
it P (Two a b) (Low.cons (x, _) (Low.cons (y, _) None)) = ?",
last (Cons x (Cons y r)) = last (Cons y r)\nlast (Cons x (Nil y)) = x\nlast (Nil x) = x
late : (b : Bit) → U i → El b → ℕ\nlate o u x = zero\nlate b (on n) (suc m) = m\nlate b (on n) zero = n
left_out : V → ℕ\nleft_out (v ⦃b = o⦄ (mk n)) = n\nleft_out (v (on n)) = n
merge (Cons x r) (Cons y s) = either x (merge r (Cons y s)) (merge (Cons x r) s)
merge (Cons x r) (Nil y) = suc (merge r (Nil y))
merge (Nil x) (Cons y s) = suc (merge (Nil x) s)
merge (Nil x) (Nil y) = zero
mod _ (A : Type 0) where\n  pattern abbrev K : A → L A → L A\n  K x r = some x r
mutual
mutual\n  one : Bit → ℕ\n  one Off = zero\n  one i = zero\n\n  other : Bit → ℕ\n  other Off = zero\n  other i = zero
nested (suc (suc (suc x))) = nested (S (S x))
nested : ℕ → ℕ
nested zero = zero\nnested (suc zero) = zero\nnested (suc (suc zero)) = zero
none : ℕ → ℕ\nnone zero = zero\nnone (suc zero) = zero\nnone (suc (suc x)) = none (S x)
None = nil
Off = o
opened : (r : Bit × Bit) → P r.0 → U r.0 → ℕ\nopened r p (on n) = n
opened : ℕ → ℕ
opened zero = zero\nopened (suc zero) = zero\nopened (suc (suc x)) = opened (Up x)
opened_apart : (r : Bit × Bit) → P r.0 → U r.1 → ℕ\nopened_apart r p (on n) = n
outside (K x (K y r)) = outside (K ℕ y r)\noutside (K x none) = x\noutside none = zero
outside : L ℕ → ℕ
passed : ℕ → ℕ → ℕ\npassed zero a = a\npassed (suc n) a = passed n (Up a)
pattern : ℕ → ℕ\npattern n = n
pattern abbrev at_o : ℕ → X\nat_o n = x1 ⦃b = o⦄ n
pattern abbrev B : {A : Type 0} → Of A → Box A\nB t = box (t, tt)\n
pattern abbrev both : ℕ → P\nboth x = mk x x refl
pattern abbrev Cons : ℕ → Tree whole → Tree whole\nCons x r = sup (i, (x, tt)) (more r end)
pattern abbrev E : D\nE = mk tt refl
pattern abbrev I : L → L → T (L × L) → T (L × L)\nI k l r = Low.bin (More k, l) r\n
pattern abbrev Last : L → T L\nLast l = Low.bin l Low.tip\n
pattern abbrev Nil : ℕ → Tree whole\nNil x = sup (Off, (x, tt)) end
pattern abbrev O : L → T (L × L) → T (L × L)\nO l r = Low.bin (End, l) r\n
pattern abbrev off : ℕ → U o\noff n = mk n
pattern abbrev on : ℕ → U i\non n = mk n
pattern abbrev One : T ℕ → T ℕ\nOne r = Low.bin (suc zero) r\n
pattern abbrev pb : {{A : Type 0}} → A → By A\npb a = by a
pattern abbrev pn : ℕ → By ℕ\npn a = by a
pattern abbrev pub all_fine : K\nall_fine = good
pattern abbrev pub Done : T ℕ\nDone = tip\n
pattern abbrev pub Next : ℕ → T ℕ → T ℕ\nNext n r = bin n r\n
pattern abbrev pub None : {A : Type 0} → T A zero
pattern abbrev pub Off : Bit
pattern abbrev pub twice : K → K\ntwice k = wrap (wrap k)
pattern abbrev pub Two : ℕ → ℕ → T ℕ (suc (suc zero))
pattern abbrev Refused : T ℕ\nRefused = zero\n\n";
pattern abbrev s_i : ℕ → S i\ns_i n = s n
pattern abbrev Three : ℕ → ℕ → ℕ → T ℕ (suc (suc (suc zero)))\nThree a b c = Low.cons (a, tt) (Two b c)
pattern abbrev Tip : M Off\nTip = sup zero None
pattern abbrev tuple : ℕ → (a : ℕ) × (b : ℕ) × Id ℕ a b\ntuple x = (x, x, refl)
pattern abbrev two+ : ℕ → ℕ\ntwo+ n = suc (suc n)
pattern abbrev Up : ℕ → ℕ\nunfolding up\nUp x = up x
pub data Bit : Type 0 where\n  o i : Bit
pub data L : Type 0 where\n  End : L\n  More : L → L\n";
pub data T (A : Type 0) : Type 0 where\n  tip : T A\n  bin : A → T A → T A\n
pub data T (A : Type 0) : ℕ → Type 0 where
reached : (b : Bit) → U b → Empty → ℕ\nreached b (on n) = elim [ ]
shut : ℕ → ℕ\nshut zero = zero\nshut (suc zero) = zero\nshut (suc (suc x)) = shut (Up x)
sorted : M Off → ℕ\nsorted Tip = zero\nsorted (sup (suc n) _) = n
swaps (Nil x) = x\nswaps (Cons x (Nil y)) = x\nswaps (Cons x (Cons y r)) = swaps (Cons x r)
swaps : Tree whole → ℕ
t : (a b : ℕ) → Id (T ℕ (suc (suc zero))) (swap (Two a b)) (Two a b)\nt a b = refl
takes_more : X → (ℕ → Empty) → ℕ\ntakes_more (at_o n) h = elim (h n) [ ]\ntakes_more _ h = zero
told-later : D → ℕ\ntold-later E = zero
told_later : By ℕ → ℕ\ntold_later x = let k : By _ → ℕ = elim [ y0 ↦ zero | pb a ↦ zero ] in k x
twice : (b : Bit) → U b → ℕ\ntwice o (off n) = n\ntwice b (on n) = n\ntwice i (mk n) = n
Two a b = cons (a, tt) (cons (b, tt) None)
un : Box Bit → Unit {0}\nun b = tt\n
unfolding up
unnamed : ⦃b : Bit⦄ → U b → ℕ\nunnamed ⦃b = o⦄ (mk n) = n\nunnamed (on n) = n
up : ℕ → ℕ\nup x = suc x
use crate::session::{LibraryChecked, Status};
use super::axioms::{Room, over, run_over};
with_a_motive : W → ℕ\nwith_a_motive x = elim x as (λ _. ℕ) [ w o (mk n) ↦ n | w b (on n) ↦ n ]
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
