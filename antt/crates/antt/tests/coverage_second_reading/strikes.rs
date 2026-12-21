




























                "abbrev g : ℕ → ℕ\ng n = zero where\n  f : Bool → Id ℕ n ({index}) → ℕ\n  f true e = zero\n  f false e = elim e [ ]\n"
                "mod _ (n : ℕ) where\n  abbrev f : Bool → Id ℕ n ({index}) → ℕ\n  f true e = zero\n  f false e = elim e [ ]\n"
                .get(&why)
                .map(|(n, first)| (*n, first.as_str()));
                .undecided
                missing
                why_not = Some(why);
            "abbrev D{k} : Type 0\nD{k} = Pr D{} D{}\n",
            "antt on:\n{functions}"
            "antt on:\n{program}"
            "f",
            "f",
            "{boxed}  f : Box → Bool → ℕ\n  f (box a) true = zero\n  f (box a) false = zero\n"
            "{nest}abbrev T : Type 0\nT = D40 → D40\nabbrev f : Bool → T\nf true x = x\nf false x = x\n"
            "{program}"
            "{twice}abbrev f : Bool → Fin (twice zero) → ℕ\nf true i = zero\nf false i = elim i [ ]\n"
            &format!(
            &format!(
            (false, None) => panic!("{}: the reading finds {name} covered", path.display()),
            (false, Some(why)) => undecided.push(format!("{name}: {}", why.words())),
            (true, _) => found.push(name),
            ),
            ),
            .and_then(|l| l.strip_prefix("-- expect: reject [MissingCases] "));
            .chain(readings.elims.into_iter().map(|(_, r)| r))
            .chain(readings.elims.into_iter().map(|(_, r)| r));
            .clauses
            .clauses
            .into_iter()
            .into_iter()
            .lines()
            .next()
            .to_string();
            asked.clauses.red.is_empty() && asked.elims.red.is_empty(),
            asked.clauses.red.is_empty() && asked.elims.red.is_empty(),
            assert!(!red, "{functions}\n{:?}", tally.red);
            assert_eq!(counted, Some((1, name)), "{functions}");
            continue;
            k - 1
            k - 1,
            let counted = tally
            let red = tally.red.iter().any(|r| r.starts_with(&format!("{name}:")));
            let tally = pretend(functions, antt);
            pretended.red.is_empty() && pretended.undecided.contains_key(&why),
            tally.compare(f.spelled(), antt, reading);
            Verdict::Covered => missing,
            Verdict::Missing(_) => true,
            Verdict::Undecided(why) => {
            Why::FixedVariable,
            Why::FixedVariable,
            }
        "(suc _)",
        "abbrev B : Type 0\nB = Bool\nabbrev f : B → ℕ\nf true = zero\n",
        "abbrev B : Type 0\nB = Bool\nabbrev f : B → ℕ\nf true = zero\nf false = zero\n",
        "abbrev f : (A : Type 0) → ℕ → ℕ\nf A n = zero where\n  go : A → Bool → ℕ\n  go a true = n\n  go a false = n\n",
        "abbrev f : (A : Type 0) → ℕ → ℕ\nf A n = zero where\n  go : A → Bool → ℕ\n  go a true = n\n",
        "abbrev f : (n : ℕ) × Fin n → ℕ\nf (suc n , i) = n\n",
        "abbrev f : (n : ℕ) × Fin n → ℕ\nf (zero , i) = elim i [ ]\nf (suc n , i) = n\n",
        "abbrev f : (n : ℕ) → Fin (suc n) → ℕ\nf zero i = elim i [ ]\nf (suc n) i = n\n",
        "abbrev f : (n : ℕ) → Fin n → ℕ\nf (suc n) i = n\n",
        "abbrev f : (n : ℕ) → Fin n → ℕ\nf zero i = elim i [ ]\nf (suc n) i = n\n",
        "abbrev f : (n : ℕ) → Fin n → ℕ\nf zero i = elim i [ ]\nf (suc n) i = n\n",
        "abbrev f : (n : ℕ) → Vec ℕ (suc n) → Bool → ℕ\nf n = elim [ cons x xs ↦ elim [ true ↦ x ] ]\n",
        "abbrev f : (n : ℕ) → Vec ℕ (suc n) → Bool → ℕ\nf n = elim [ cons x xs ↦ elim [ true ↦ x | false ↦ x ] ]\n",
        "abbrev f : (n : ℕ) → Vec ℕ (suc n) → ℕ\nf n (cons x xs) = x\n",
        "abbrev f : (n : ℕ) → Vec ℕ n → ℕ\nf n = elim [ nil ↦ n ]\n",
        "abbrev f : (n : ℕ) → Vec ℕ n → ℕ\nf n nil = elim n [ zero ↦ zero ]\nf n (cons x xs) = x\n",
        "abbrev f : (n : ℕ) → Vec ℕ n → ℕ\nf n nil = elim n [ zero ↦ zero | suc k ↦ k ]\nf n (cons x xs) = x\n",
        "abbrev f : (n : ℕ) → Vec ℕ n → ℕ\nf n nil = go nil where\n  go : Vec ℕ n → ℕ\n  go nil = zero\nf n (cons x xs) = x\n",
        "abbrev f : (n : ℕ) → Vec ℕ n → ℕ\nf n nil = zero\n",
        "abbrev f : At left → ℕ\nf atL = zero\n",
        "abbrev f : At left → ℕ\nf atL = zero\nf atR = zero\n",
        "abbrev f : Bool × ℕ → ℕ\nf (true , n) = n\n",
        "abbrev f : Bool × ℕ → ℕ\nf (true , n) = n\nf (false , n) = n\n",
        "abbrev f : Bool → (m n : ℕ) → Id ℕ n (suc m) → ℕ\nf true m n e = zero\nf false m n e = elim e [ ]\n",
        "abbrev f : Bool → (n : ℕ) → Id ℕ n (suc (suc n)) → ℕ\nf true n e = zero\nf false n e = elim e [ ]\n",
        "abbrev f : Bool → ℕ\nf true = zero\n",
        "abbrev f : Bool → ℕ\nf true = zero\nf false = zero\n",
        "abbrev f : Bool → ⊥ → ℕ\nf true e = zero\n",
        "abbrev f : Bool → ⊥ → ℕ\nf true e = zero\nf false e = elim e [ ]\n",
        "abbrev f : Color → ℕ → ℕ\nf zero zero = zero\nf red n = n\n",
        "abbrev f : Color → ℕ → ℕ\nf zero zero = zero\nf zero (suc n) = n\nf red n = n\n",
        "abbrev f : Maybe (Maybe Bool) → ℕ\nf nothing = zero\nf (just nothing) = zero\nf (just (just b)) = zero\n",
        "abbrev f : Maybe (Maybe Bool) → ℕ\nf nothing = zero\nf (just nothing) = zero\nf (just (just true)) = zero\n",
        "abbrev f : S¹ → S¹\nf base = base\n",
        "abbrev f : S¹ → S¹\nf base = base\nf (loop i) = loop i\n",
        "abbrev f : Vec ℕ (suc (suc zero)) → Bool → ℕ\nf (cons x (cons y nil)) true = x\n",
        "abbrev f : Vec ℕ (suc (suc zero)) → Bool → ℕ\nf (cons x (cons y nil)) true = x\nf (cons x (cons y nil)) false = y\n",
        "abbrev f : {b : Bool} → Tag b → ℕ\nf {b = true} t = zero\n",
        "abbrev f : {b : Bool} → Tag b → ℕ\nf {b = true} t = zero\nf {b = false} t = zero\n",
        "abbrev f : {n : ℕ} → Vec ℕ n → Fin n → ℕ\nf = elim [ nil ↦ elim [ ] | cons x xs ↦ elim [ fz ↦ x | fs i ↦ x ] ]\n",
        "abbrev f : {n : ℕ} → Vec ℕ n → ℕ\nf (cons x xs) = x\n",
        "abbrev f : {n : ℕ} → Vec ℕ n → ℕ\nf nil = zero\nf (cons {n = m} x xs) = m\n",
        "abbrev f : ℕ → Bool → ℕ\nf n b = elim b [ true ↦ n ]\n",
        "abbrev f : ℕ → Bool → ℕ\nf n b = elim b [ true ↦ n | false ↦ n ]\n",
        "abbrev f : ℕ → ℕ → ℕ\nf zero n = n\nf (suc m) (suc k) = m\n",
        "abbrev f : ℕ → ℕ → ℕ\nf zero n = n\nf (suc m) zero = m\nf (suc m) (suc k) = m\n",
        "abbrev f : ℕ → ℕ\nf = elim [ zero ↦ zero | suc n ↦ suc (elim n [ suc m ↦ m ]) ]\n",
        "abbrev f : ℕ → ℕ\nf = elim [ zero ↦ zero | suc n ↦ suc (elim n [ zero ↦ zero | suc m ↦ m ]) ]\n",
        "abbrev f : ℕ → ℕ\nf n = go true where\n  go : Bool → ℕ\n  go true = n\n  go false = n\n",
        "abbrev f : ℕ → ℕ\nf n = go true where\n  go : Bool → ℕ\n  go true = n\n",
        "abbrev f : ℕ → ℕ\nf zero = zero\nf (suc (suc n)) = n\n",
        "abbrev f : ℕ → ℕ\nf zero = zero\nf (suc zero) = zero\nf (suc (suc n)) = n\n",
        "abbrev f : ⊥ → Maybe Bool → ℕ\nf e nothing = elim e [ ]\nf e (just b) = elim b [ ]\n",
        "abbrev f : ⊥ → Maybe Bool → ℕ\nf e nothing = elim e [ ]\nf e (just b) = elim e [ ]\n",
        "abbrev mutual\n  e : {n : ℕ} → Even n → ℕ\n  e ezero = zero\n  e (esuc x) = o x\n  o : {n : ℕ} → Odd n → ℕ\n  o (osuc x) = e x\n",
        "abbrev mutual\n  e : {n : ℕ} → Even n → ℕ\n  e ezero = zero\n  o : {n : ℕ} → Odd n → ℕ\n  o (osuc x) = e x\n",
        "abbrev T : Type 0\nT = Bool → ℕ\nabbrev f : ℕ → T\nf n true = n\n",
        "abbrev T : Type 0\nT = Bool → ℕ\nabbrev f : ℕ → T\nf n true = n\nf n false = n\n",
        "abbrev W : Bool → Type 0\nW true = {b c : Bool} → ℕ → ℕ\nW false = ℕ\nabbrev f : W true\nf {b = true} x = zero\nf {c = false} x = zero\n",
        "antt on:\n{honest}"
        "COVERAGE positive control: {} fixture(s) pinned MissingCases; found missing: {found:?}; undecided: {undecided:?}",
        "data D (n : ℕ) : ℕ → Type 0 where\n  d : Fin n → D n zero\nabbrev f : (n : ℕ) → D n n → ℕ\nf n x = elim x [ d i ↦ elim i [ ] ]\n",
        "data IH : ℕ → Type 0 where\n  ip : IH zero\n  il : (i : 𝕀) → IH zero [ i = 0 ↦ ip | i = 1 ↦ ip ]\nabbrev f : Bool → IH (suc zero) → Bool\nf true x = true\nf false x = elim x [ ]\n",
        "data IH : ℕ → Type 0 where\n  ip : IH zero\n  il : (i : 𝕀) → IH zero [ i = 0 ↦ ip | i = 1 ↦ ip ]\nabbrev f : IH (suc zero) → Bool\nf x = elim x [ ]\n",
        "data On : (n : ℕ) → Fin n → Type 0 where\n  on : On (suc (suc zero)) fz\nabbrev f : Bool → On (suc (suc zero)) (fs fz) → ℕ\nf true x = zero\nf false x = elim x [ ]\n",
        "data Pr (A B : Type 0) : Type 0 where\n  pr : A → B → Pr A B\nabbrev D0 : Type 0\nD0 = Bool\n"
        "e {n = (suc _)} (esuc _)",
        "f (box _) false",
        "f (cons {n = (suc zero)} _ (cons {n = zero} _ nil)) false",
        "f (cons {n = (suc zero)} _ _) false",
        "f (false , _)",
        "f (just (just false))",
        "f (loop _)",
        "f (suc _) (cons _ _)",
        "f (suc _) zero",
        "f (suc zero)",
        "f (zero , _)",
        "f _ (just true)",
        "f _ false",
        "f _ false",
        "f _ false",
        "f _ false",
        "f atR",
        "f false _ (suc _) refl",
        "f false _",
        "f false",
        "f false",
        "f zero (fz {n = zero})",
        "f zero (suc _)",
        "f zero _",
        "f {b = false} _",
        "f {n = zero} nil",
        "f",
        "f",
        "f",
        "f",
        "f",
        "f",
        "f",
        "f",
        "false",
        "false",
        "go _ false",
        "go false",
        "go",
        "mod _ (A : Type 0) (k : ℕ) where\n  abbrev f : A → Bool → ℕ\n  f a true = k\n  f a false = k\n",
        "mod _ (A : Type 0) (k : ℕ) where\n  abbrev f : A → Bool → ℕ\n  f a true = k\n",
        "mod _ (A : Type 0) where\n  data Box : Type 0 where\n    box : A → Box\nabbrev f : Box ⊥ → Bool → ℕ\nf (box a) true = zero\nf (box a) false = elim a [ ]\n",
        "one function is struck in:\n{struck}\n{red:?}"
        "zero",
        "{functions}\n{:?} {:?}",
        "{honest}"
        "{honest}\n{:?}",
        "{struck}"
        "{struck}"
        "{}",
        &format!(
        &format!(
        &format!(
        &format!("{boxed}  f : Box → Bool → ℕ\n  f (box a) true = zero\n"),
        &format!("{defs}abbrev f : Not ℕ → Bool → ℕ\nf h true = zero\n"),
        &format!("{defs}abbrev f : Not ℕ → Bool → ℕ\nf h true = zero\nf h false = zero\n"),
        &format!("{defs}abbrev f : Pred ℕ\nf n true = n\n"),
        &format!("{defs}abbrev f : Pred ℕ\nf n true = n\nf n false = n\n"),
        &format!("{defs}abbrev f : Vec ℕ two → Bool → ℕ\nf (cons x xs) true = x\n"),
        &format!("{defs}abbrev f : Vec ℕ two → ℕ\nf (cons x xs) = x\n"),
        &format!("{nest}abbrev f : D40 → Bool → Bool\nf x true = true\nf x false = elim x [ ]\n"),
        &format!("{twice}abbrev f : Vec ℕ (twice (suc zero)) → ℕ\nf (cons x xs) = x\n"),
        (name.to_string(), text)
        ));
        ),
        ),
        ),
        );
        );
        );
        );
        );
        .collect();
        .filter(|p| p.extension().is_some_and(|e| e == "antt"))
        .iter()
        .map(|u| u.split(':').next().expect("a name"))
        1,
        1,
        agreed,
        Antt::Admits,
        assert!(
        assert!(
        assert!(
        crate::compare_text(&mut tree, &reader, "", &module, &checked.decls, false);
        for antt in [Antt::Admits, Antt::MissingCases] {
        for reading in readings
        found.len() + undecided.len()
        let (module, _) = reader.text("", src, &mut NoModules);
        let (module, _) = reader.text("", src, &mut NoModules);
        let (pretended, asked) = (pretend(program, Antt::Admits), really(program));
        let (readings, _) = module.readings(&reader.prog).swap_remove(at);
        let all = readings
        let asked = really(functions);
        let at = named.unwrap_or_else(|| panic!("{}: no function {name}", path.display()));
        let checked = session::check_file_with(&src, CheckOptions::under(limits));
        let limits = antt_terms::store::Limits::on(stack);
        let missing = all.fold(false, |missing, reading| match reading.verdict {
        let mut reader = Reader::new();
        let mut reader = Reader::new();
        let mut tree = Tree::default();
        let mut why_not = None;
        let named = module.functions.iter().position(|f| f.spelled() == name);
        let pin = src
        let Some(name) = pin.map(|name| name.trim().to_string()) else {
        let src = std::fs::read_to_string(path).unwrap();
        let text = "pub data N : Type 0 where\n  z : N\n".to_string();
        let why = Why::VariableFromBeforeTheElim;
        match (missing, why_not) {
        module.stopped,
        module.stopped.is_none() && module.unscoped.is_empty(),
        module.unscoped
        nest.push_str(&format!(
        pretend(honest, Antt::MissingCases).red.len(),
        pretend(struck, Antt::MissingCases).agreed_missing,
        red.len(),
        red[0]
        red[0].ends_with(&format!("nothing for: {missing}")),
        struck_one.clauses.red.is_empty() && struck_one.elims.red.is_empty(),
        tree
        twin.clauses.read + twin.elims.read,
        twin.read,
        twin.red
        twin.red.is_empty() && twin.undecided.is_empty(),
        undecided(
        undecided(
        Why::Definition,
        Why::Definition,
        Why::EmptyHigherFamily,
        Why::IndexNotPlain,
        Why::NamedArgumentNotFound,
        Why::OuterVariable,
        Why::OuterVariable,
        Why::TooManyUnfoldings,
        Why::TooManyUnfoldings,
        {
        }
        }
        }
        });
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
    // (a definition by cases is not unfolded: there is no evaluator here)
    // (an absurd clause is a split of the function's own, so the case that it claims away is the function's)
    // (antt is not asked: it cannot solve the index equations of either case, and since every clause must hold by `refl` it refuses
    // (the fixtures come and go: what is held is that most are found missing, and which are not decided)
    // `zero` there and `cons` cannot occur
    // a clause that stands under such an equation, `IndexEquationNotSolved`, whatever the clauses cover)
    // a cycle refutes, an equation that can be solved does not
    // a data type of a `mod _` block seen from outside it: to antt `a : ⊥`, and the absurd clause holds
    // a data type of the block, seen from inside the block, is at the block's own parameters
    // a dependent component: its type follows the match on the first
    // a nest of definitions that doubles at each level: the reading gives up, and soon
    // a variable of the enclosing clause that nothing there determines is a variable here too
    // a variable of the enclosing clause that the clause's own match has determined: to antt `n` is
    // an absent constructor against an index that antt evaluates
    // an absurd clause holds only where every constructor is ruled out: `Fin zero` has none that fits, `Fin (suc zero)` has one
    // an absurd clause on an argument whose type might be empty
    // an equation that could hold look alike from here
    // an index equation at a variable bound outside the function, which nothing solves: a cycle and
    // and past the end of the written type
    // and the other way round: MissingCases said of the honest twin is RED, of the struck one not
    // at a variable index both constructors fit; at `suc n` only `cons` does
    // cases; in the third the goal IS refined, to `Fin zero → ℕ`, and `elim [ ]` is complete.
    // constructors of an indexed family as indices
    // definitions of one clause with variables only are unfolded: `Not A` is a function type, so no
    // empty argument; `two` is `suc (suc zero)`, so `nil` cannot occur; `Pred` ends in a function type
    // every constructor of an indexed higher inductive type refuted: this reading does not say what antt makes of that
    // in the first; in the second `n` is not `zero` to it in the case of `d`, so `elim i [ ]` lacks
    // Inside an `elim` expression, an index equation at a variable from before it. antt wants `cons`
    // left out, an implicit argument is a variable; the match on the vector determines it
    // no other argument is searched for an empty type: the case is missing until an absurd clause says which argument shows it
    // on a variable of the clause, as the function's next argument, and deep inside a body
    // on a variable that the clause's own match has determined: every case is wanted all the same
    // past the end of the type that can be read, a pattern by name has no place
    // the column's sort is the one sort that has the constructors named
    // the same nest behind `T`: finding `f`'s arguments uses up the unfoldings, so `T` cannot be
    // third `cons` need no clause
    // two deep: each tail's length is solved by the match above it, so `nil`, `cons x nil` and a
    // unfolded a second time to introduce them
    // … nor take an `elim` with no case on one for complete
    ] {
    antt_terms::with_large_stack(move |stack| {
    assert!(
    assert!(
    assert!(
    assert!(
    assert!(found.len() >= 9, "found missing: {found:?}");
    assert!(no_case.red.is_empty() && no_case.undecided.contains_key(&Why::EmptyHigherFamily));
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!((module.functions.len(), module.unscoped), (1, Vec::new()));
    assert_eq!(counted[0].panicked, ["/no/such/file.antt"]);
    assert_eq!(missing, 1, "antt on:\n{struck}");
    assert_eq!(not_decided, ["c", "f"], "{undecided:?}");
    assert_eq!(twin.agreed_covered, twin.read, "{honest}");
    crate::walk(&root, &mut files);
    eprintln!(
    esuc : {n : ℕ} → Odd n → Even (suc n)
    ezero : Even zero
    for (f, (readings, _)) in module.functions.iter().zip(module.readings(&reader.prog)) {
    for index in ["suc n", "suc zero"] {
    for k in 1..=40 {
    for path in files
    for program in [
    let (module, _) = reader.text("", format!("{DATA}{functions}"), &mut NoModules);
    let (module, _) = Reader::new().text("lib.C", text, &mut modules);
    let (mut found, mut undecided) = (Vec::new(), Vec::new());
    let (twin, struck_one) = (really(honest), really(struck));
    let agreed = twin.clauses.agreed_covered + twin.elims.agreed_covered;
    let boxed = "mod _ (A : Type 0) where\n  data Box : Type 0 where\n    box : A → Box\n";
    let counted = crate::work(&[Path::new("/no/such").to_path_buf()], queue, false);
    let defs = "abbrev Not : Type 0 → Type 0\nNot A = A → ⊥\nabbrev two : ℕ\ntwo = suc (suc zero)\nabbrev Pred : Type 0 → Type 0\nPred A = A → Bool → ℕ\n";
    let low = |name: &str| {
    let missing = struck_one.clauses.agreed_missing + struck_one.elims.agreed_missing;
    let mut files = Vec::new();
    let mut modules = session::MemoryModules([low("lib.A"), low("lib.B")].into_iter().collect());
    let mut nest =
    let mut reader = Reader::new();
    let mut tally = Tally::default();
    let no_case = pretend(
    let no_such_file = Path::new("/no/such/file.antt").to_path_buf();
    let not_decided: Vec<&str> = (undecided.iter())
    let queue = [(0, Job::File(no_such_file))].into_iter().collect();
    let red = pretend(struck, Antt::Admits).red;
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../fixtures/surface/reject");
    let src = format!("{DATA}{functions}");
    let text = "f : lib.A.N → package.lib.B.N\nf lib.A.z = lib.B.z\n".to_string();
    let twice = "abbrev twice : ℕ → ℕ\ntwice zero = zero\ntwice (suc n) = suc (suc (twice n))\n";
    let twin = pretend(honest, Antt::Admits);
    let undecided = |functions: &str, name: &str, why: Why| {
    osuc : {n : ℕ} → Even n → Odd (suc n)
    strike(
    strike(
    strike(
    strike(
    strike(
    strike(
    strike(
    strike(
    strike(
    strike(
    strike(
    strike(
    strike(
    strike(
    strike(
    strike(
    strike(
    strike(
    strike(
    strike(
    strike(
    strike(
    strike(
    strike(
    strike(
    strike(
    strike(
    strike(
    strike(
    strike(
    strike(
    strike_on_the_reading(
    strike_on_the_reading(struck, missing, honest);
    tally
    undecided(
    undecided(
    undecided(
    undecided(
    undecided(
    undecided(
    undecided(
    undecided(
    undecided(
    {
    }
    }
    }
    }
    }
    })
    };
    };
  atL : At left
  atR : At right
  base : S¹
  cons : {n : ℕ} → A → Vec A n → Vec A (suc n)
  data Even : ℕ → Type 0 where
  data Odd : ℕ → Type 0 where
  fs : {n : ℕ} → Fin n → Fin (suc n)
  fz : {n : ℕ} → Fin (suc n)
  just : A → Maybe A
  left right : Interval
  loop : (i : 𝕀) → S¹ [ i = 0 ↦ base | i = 1 ↦ base ]
  nil : Vec A zero
  nothing : Maybe A
  seg : (i : 𝕀) → Interval [ i = 0 ↦ left | i = 1 ↦ right ]
  suc : ℕ → ℕ
  tag : (b : Bool) → Tag b
  true false : Bool
  zero : ℕ
  zero red : Color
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
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! texts are, with antt's verdict PRETENDED to be "admitted": the comparison must turn RED and name
//! That the test bites. Each strike is a small program with a case left out, read as the trees'
//! the missing case. Its honest twin, the same declarations with the clauses complete, must not.
//! Then the positive control: the reject fixtures pinned `MissingCases`.
/// [`strike`] without asking antt: for texts that antt refuses for another reason than their coverage.
/// `honest` whole and reports `struck`'s missing case.
/// `struck` admitted is RED for want of exactly `missing`; `honest` admitted is agreed covered. And antt itself, asked, admits
/// A declaration with a path that no `use` line names is read, also where a second path shows only once the first is followed.
/// A job that panics, antt's session or this reading, is named and fails the test; the other workers
/// cannot decide; it must not find them all covered.
/// clauses and `elim` expressions the reading must find one with a case missing, or say why it
/// Declarations the strikes share.
/// do not wait for it for ever.
/// each pretended to be `antt`.
/// The comparison over every function by clauses of `DATA` followed by `functions`, antt's verdict on
/// The comparison over the same text with antt's own verdicts, not pretended ones.
/// The positive control: every reject fixture pinned `-- expect: reject [MissingCases] f`. Of `f`'s
/// Where the reading cannot see, it says so, whatever antt says: never RED, never agreed.
const DATA: &str = "
data At : Interval → Type 0 where
data Bool : Type 0 where
data Color : Type 0 where
data Fin : ℕ → Type 0 where
data Interval : Type 0 where
data Maybe (A : Type 0) : Type 0 where
data S¹ : Type 0 where
data Tag : Bool → Type 0 where
data Vec (A : Type 0) : ℕ → Type 0 where
data ℕ : Type 0 where
fn a_case_left_out_at_a_type_that_is_a_definition() {
fn a_case_left_out_at_an_implicit_argument() {
fn a_case_left_out_in_a_mutual_block() {
fn a_case_left_out_in_a_where_bound_function() {
fn a_case_left_out_inside_a_parametrized_module() {
fn a_case_left_out_inside_a_tuple() {
fn a_case_left_out_of_an_elim_expression() {
fn a_case_that_only_an_empty_argument_rules_out_is_written() {
fn a_case_that_only_an_unfolded_definition_shows() {
fn a_constructor_at_an_index_of_a_higher_inductive_type_is_never_impossible() {
fn a_job_that_panics_is_named_and_nothing_hangs() {
fn a_nested_case_left_out() {
fn a_path_constructor_left_out() {
fn a_path_that_no_line_names_is_followed() {
fn a_plain_case_left_out() {
fn an_empty_elim_written_on_an_inhabited_variable() {
fn an_indexed_case_left_out_where_the_constructor_is_possible() {
fn constructors_that_share_a_name_are_told_apart_by_the_columns_sort() {
fn pretend(functions: &str, antt: Antt) -> Tally {
fn really(functions: &str) -> Tree {
fn strike(struck: &str, missing: &str, honest: &str) {
fn strike_on_the_reading(struck: &str, missing: &str, honest: &str) {
fn the_fixtures_pinned_missing_cases_are_found_missing() {
fn what_cannot_be_seen_is_counted_and_not_guessed() {
mutual
use antt_elab::session::{self, CheckOptions, NoModules};
use crate::decide::{Verdict, Why};
use crate::read::Reader;
use crate::{Antt, Job, Tally, Tree};
use std::path::Path;
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
