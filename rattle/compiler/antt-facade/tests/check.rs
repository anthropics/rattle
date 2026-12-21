



















































































































                folder.join(file),
                format!("{header}\nit : Unit {{0}}\nit = {value}\n"),
            "-- The model's module.\nmod Below -- why\n  where\n    from Host.types use dot",
            "It",
            "mod -- why\n  Below where\n    pub from Host.types use both as pair",
            "mod Below (it : Type 0) where\n  own : Type 0\n  own = it",
            "mod Below where pub from Host.types use both as pair",
            "mod Below\n-- why\n  where\n    pub from Host.types use both as pair",
            "pub   mod   Below\n\n  where\n    pub from Host.types use both as pair",
            "pub mod Below (it : do Type 0) where\n  pub from Host.types use both as pair",
            "pub mod Below where\n  pub from Host.types use both as pair",
            "pub proof : claim\nproof n = ?",
            "this hole needs `n + 1 ≤ n",
            "{broken}: {outcome:?}"
            &text[product.start(index)..product.end(index)],
            )
            .unwrap();
            assert!(error.message().contains("a file of its own"), "{error:?}");
            assert!(error.message().contains("binds a variable"), "{error:?}");
            assert!(error.message().contains(expected), "{error:?}");
            assert_eq!(error.location_id(), PROOF_FILE);
            assert_eq!(error.location_id(), PROOF_FILE, "{error:?}");
            broken == files.len(),
            false,
            format!("pub Kept : Type 0\nKept = Unit\n\npub {other} : Type 0\n{other} = Unit");
            let error = check_beside(specs, &matching(name)).unwrap_err();
            let error = check_passing_on(library, lines).unwrap_err();
            let error = prove("First", &claims, text).unwrap_err();
            let value = if index == broken { "?" } else { "tt" };
            NO_LOCATION,
            outcome.is_ok(),
            product.head(index),
            project.add_interface(below);
            std::env::temp_dir().join(format!("antt-facade-{}-{step}", std::process::id()));
            std::fs::write(
            Term::global(path(&["Bottom"]), item),
            Term::Universe(0),
        "abbrev pub f : (g : _) → f-given g
        "antt-facade-{}-{:?}",
        "elim specs.seven [ specs.ℕ.suc n ↦ n | _ ↦ 0 ]",
        "from Host.types use both as pair",
        "it",
        "Lib.antt",
        "Lib.antt",
        "mod M {𝓁} where
        "mod M {𝓁} where
        "pub from Host.types use both as pair",
        "pub from Host.types use both, dot as point",
        "pub from Host.types use «both» as pair",
        "pub from Host.types.Shape use both as pair",
        &format!("from Host.claims use claim\n{text}\n"),
        &format!("pub from Prim.Native.Nat use ℕ\n{specs}\n"),
        (
        (
        ("axiom pub proof : claim", "axiom"),
        ("infix 5 ◌⊞◌\npub ◌⊞◌ : ℕ → ℕ → ℕ\na ⊞ _ = a", "1 ⊞ 2"),
        ("Lib.antt", "pub mod Sub"),
        ("pub 42u8 : ℕ\n42u8 = 7", "42u8"),
        ("pub from First.theorems use theorem as proof", "not found"),
        ("pub proof : claim\nproof = _", "can't infer"),
        ("pub proof : claim\nproof n = {! n !}", "doesn't fit"),
        ("pub seven : ℕ\nseven = 7", "seven"),
        ("Sub/Leaf.antt", ""),
        ("Sub/Lib.antt", "pub mod Leaf"),
        (0..1, &[theorem[0] ^ 1][..]),
        (CLAIM, 4, 5)
        (error.location_id(), error.start(), error.end()),
        (floors_end..floors_end, b"1 0 claim Host claims\n"),
        (floors_end..length - 32, &other[floors_end..length - 32]),
        (length - 1..length, &[]),
        (length - 32..length, &other[length - 32..]),
        (length / 2..length / 2 + 1, &[theorem[length / 2] ^ 1]),
        (lowered, CLAIM),
        (open(), CLAIM),
        (Term::RecordType(fields), THEOREM),
        )
        ),
        );
        );
        // The second check finds the first one's work in the cache.
        // The second check finds the module in the cache.
        ["(g b)", "c"]
        ["_", "x", "_", "data"]
        ] {
        antt_facade::check(project, cache.to_str().unwrap(), 1).is_accepted()
        assert!(error.message().contains("declared name"), "{error:?}");
        assert!(error.message().contains("level open"), "{error:?}");
        assert!(error.message().contains("match anything"), "{error:?}");
        assert!(has(text), "{text}");
        assert_eq!(
        assert_eq!(check(below_a_number(text, number), "below").unwrap_err(), first);
        assert_eq!(error.location_id(), CLAIM, "{error:?}");
        assert_eq!(error.location_id(), expected);
        assert_eq!(error.location_id(), PROOF_FILE, "{error:?}");
        assert_eq!(error.message(), "an interface is damaged");
        assert_eq!(factor(0), "first run");
        assert_eq!(factor(1), format!("second{line_start}  run"));
        assert_eq!(product.count(), 2);
        binders("(λ _ (x _ : ℕ) «data». λ y. x)"),
        check(below_a_number("v.x", 0), "edits").unwrap();
        check(below_a_number(text, 0), "edits").unwrap_err();
        check(below_a_number(text, 1), "edits").unwrap_err();
        check(project, &format!("citing-{item}"))
        check(project, &format!("passing-{other}")).unwrap()
        check_beside(specs, &matching(&format!("specs.{name}"))).unwrap();
        check_beside(specs, &text)
        check_passing_on("specs", line).unwrap();
        constructor,
        damaged.splice(range, bytes.iter().copied());
        false,
        files.add("Lib.antt", "pub it : Unit {0}\nit = tt\n", NO_LOCATION);
        files.add("Lib.antt", &text, NO_LOCATION);
        files.add("Lib.antt", lines, NO_LOCATION);
        for (index, (file, header)) in files.iter().enumerate() {
        for _ in 0..2 {
        for _ in 0..2 {
        for lines in [
        if !below.is_empty() {
        let (mut project, mut files) = (Project::default(), Files::default());
        let error = check(project, "levels").unwrap_err();
        let error = check_beside(specs, text).unwrap_err();
        let error = check_passing_on("specs", line).unwrap_err();
        let error = matching(names).unwrap_err();
        let error = restate(&claims, &damaged).unwrap_err();
        let factor = |index| &text[product.start(index)..product.end(index)];
        let folder =
        let lines = "abbrev pub Lowered {κ} : Type κ → Type 0\nLowered _ = Unit {0}\n";
        let mut damaged = theorem.clone();
        let mut files = Files::default();
        let mut files = Files::default();
        let mut module = Module::default();
        let mut passing = Module::default();
        let mut project = Project::default();
        let mut project = Project::default();
        let mut project = Project::default();
        let mut project = Project::default();
        let mut project = Project::default();
        let mut top = Module::default();
        let mut user = Module::default();
        let outcome = check(project, &step);
        let product = antt_facade::Product::new(&text);
        let step = format!("whole-{broken}");
        let text =
        let text = "\nλ run. first run\n× second\n  run\n".replace('\n', line_start);
        let text = format!("let $it = tt in elim (specs.both $it tt) [ specs.both {names} ↦ 1 ]");
        module.define("claim", Term::universe_of_body(), body, false, THEOREM);
        NO_LOCATION,
        NO_LOCATION,
        number,
        passing.pass_on(path(&["Bottom"]), "Kept");
        project
        project.add_files(&names, files);
        project.add_files(&path(&["Bottom"]), files);
        project.add_files(&path(&["Twice"]), files);
        project.add_folder("Whole", folder.to_str().unwrap());
        project.add_interface(&interface("Left"));
        project.add_module(&path(&["Host", "claims"]), module);
        project.add_module(&path(&["Host", "contracts"]), user);
        project.add_module(&path(&["Middle"]), passing);
        project.add_module(&path(&["Own"]), Module::default());
        project.add_module(&path(&["Top"]), top);
        project.check_whole("Whole");
        project.export(&path(&["Middle"]));
        project.export(&path(&["Twice"]));
        project.redirect(path(&["Bottom"]), path(&["Middle"]));
        PROOF_FILE,
        return Ok(report.interface().to_vec());
        second("m.f a (g b) × m.«f» _ «c» -- m.f d e"),
        std::fs::create_dir_all(folder.join("Sub")).unwrap();
        std::process::id(),
        std::thread::current().id()
        Term::snippet(text, 4, CLAIM, ""),
        top.define(
        user.use_module(path(&["Host", library]));
        }
        }
        }
        }
        }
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
    .unwrap();
    // A constructor in scope would stop this pattern from binding a variable.
    // Each replaces some of the theorem's bytes, at either end, in the floors, or in antt's parts.
    // The last round has no hole.
    ] {
    ] {
    ] {
    ] {
    ] {
    ] {
    ];
    assert!(!has("m.f × fg.a × g-f -- f"));
    assert!(!is_accepted());
    assert!(!is_misplaced("f (λ _ x y. x) λ (a x : ℕ). x -- λ x. x"));
    assert!(binders("(λ x. x) y").is_empty());
    assert!(called_b("a {- c, b, d -}, b as e").is_empty());
    assert!(error.is_undefined());
    assert!(error.message().contains("and given by an interface"), "{error:?}");
    assert!(error.message().contains("begins a library's path"), "{error:?}");
    assert!(error.message().contains("binds a variable"), "{error:?}");
    assert!(error.message().contains("binds a variable"), "{error:?}");
    assert!(error.message().contains("one build"), "{error:?}");
    assert!(first.message().contains("binds a variable"), "{first:?}");
    assert!(is_accepted());
    assert!(is_misplaced("f (λ _ x y. x) λ _ y x. x"));
    assert!(is_misplaced("f\n× g λ (x : ℕ). x"));
    assert!(is_misplaced("λ «x». x"));
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(binders("λ (a, b) {c}. a"), ["", ""]);
    assert_eq!(called_b("c, -- first\n «a» as\n b"), ["M.a"]);
    assert_eq!(called_b("«b»"), ["M.b"]);
    assert_eq!(error.location_id(), PROOF_FILE);
    assert_eq!(error.location_id(), PROOF_FILE, "{error:?}");
    assert_eq!(error.location_id(), THEOREM);
    assert_eq!(error.message(), "two files define `First.A`");
    assert_eq!(factors, [("total", "(total (a × b) run)"), ("", "(e × f)")]);
    assert_eq!(first("(f a"), ["f", "", ""]);
    assert_eq!(first("f a × m.«f» b × m.gf c"), ["f", "", "a", "m.f", "", "b"]);
    assert_eq!(first("λ f. a"), ["f", "", ""]);
    assert_eq!(found, ["f.loop-i", "f.loop-j"]);
    assert_eq!(found, ["first", "f-label"]);
    assert_eq!(found, expected);
    assert_eq!(interface("Left"), interface("Renamed"));
    assert_eq!(mark("elim (f x) [ a ↦ b ]"), "");
    assert_eq!(mark("elim x [ ((f a)) c ↦ b ]"), "");
    assert_eq!(mark("elim x [ (f a, c) ↦ b ]"), "↦");
    assert_eq!(mark("elim x [ a ↦ f b ]"), "");
    assert_eq!(mark("elim x [ f a ↦ b ]"), "↦");
    assert_eq!(mark("elim x [ g ((f a)) ↦ b ]"), "↦");
    assert_eq!(product.variable(), "run");
    assert_eq!(second("(m.f a) b"), [""]);
    assert_eq!(second("elim x [ m.f a _ ↦ a ]"), ["_"]);
    assert_eq!(second("m.f a λ x. x"), ["λ x. x"]);
    assert_eq!(second("m.f {0} a b"), ["b"]);
    assert_eq!(second("outer.m.f a b × mm.f c d"), ["b"]);
    assert_eq!(with_more.count(), 0);
    check(project, "beside")
    check(project, "claims")
    check(project, "last")
    check(project, "passing")
    check(project, library)
    check_beside(
    check_beside("pub seven : ℕ\nseven = 7", "specs.seven").unwrap();
    check_beside(specs, &binding("_")).unwrap();
    check_passing_on("proofs", "pub from Host.types use both as pair").unwrap();
    check_passing_on("specs", "mod _ (it : Type 0) where\n  own : Type 0\n  own = it").unwrap();
    check_passing_on("specs", "mod Inner where\nfrom Host.types use dot").unwrap();
    cite("Kept").unwrap();
    cite("Left").unwrap_err();
    constructors.push("both", Term::pi("a", shape(), Term::pi("b", shape(), shape())));
    constructors.push("dot", shape());
    Err(report.error(0))
    fields.push("first", Term::snippet("Unit {0}", 0, PROOF_FILE, ""));
    fields.push("second", open());
    files.add(
    files.add(
    files.add("A.antt", "", 0);
    files.add("A/Lib.antt", "", 1);
    files.add("Host.antt", "", PROOF_FILE);
    files.add("Inner.antt", line, PROOF_FILE);
    files.add("Lib.antt", "pub mod Host", NO_LOCATION);
    files.add("Lib.antt", "pub mod Inner", NO_LOCATION);
    files.add("Lib.antt", &text, NO_LOCATION);
    files.add("Lib.antt", lines, NO_LOCATION);
    files.add("Lib.antt", specs, NO_LOCATION);
    for (body, expected) in [
    for (range, bytes) in [
    for (specs, text) in [
    for (text, expected) in [
    for broken in 0..=files.len() {
    for library in ["specs", "proofs"] {
    for line in [
    for line in [
    for line_start in ["\n", "\n    "] {
    for name in ["up", "upright"] {
    for names in ["$it _", "$it «|»"] {
    for number in [0, 1, 1, 2] {
    for text in ["?", "v", "v.y", "Type 0"] {
    for text in ["g f", "f.0", "f-a", "«f».a", "g (f .a)", "λ f. a", "(g a"] {
    found.sort();
    if library == "specs" {
    if report.is_accepted() {
    let (mut lower, mut upper) = (Module::default(), Module::default());
    let (names, claims) = (path(&["Host", "names"]), path(&["Host", "claims"]));
    let (names, mut opened) = (path(&["Host", "names"]), Files::default());
    let (proofs, theorems) = (path(&[library, "proofs"]), path(&[library, "theorems"]));
    let (specs, mut files) = (path(&["Host", "specs"]), Files::default());
    let [claims, others] = ["n ≤ n + 1", "n ≤ n + 2"].map(|it| state(it).unwrap());
    let [theorem, other] = [&claims, &others].map(|it| prove("First", it, BY_OMEGA).unwrap());
    let [theorem, other] = [theorem, other].map(without_records);
    let binders = |text| strings(antt_facade::binders(text));
    let binding = |name: &str| format!("elim specs.empty [ specs.holding {name} ↦ 1 | _ ↦ 2 ]");
    let body = snippet("elim side [ flip upright ↦ Type 0 | _ ↦ Type 0 ]");
    let body = Term::let_in("v", cite("r"), Term::snippet(text, 4, CLAIM, ""));
    let cache = std::env::temp_dir().join(format!("antt-facade-fault-{}", std::process::id()));
    let cache = std::env::temp_dir().join(test).join(step);
    let called_b = |list| strings(antt_facade::whole_paths(&format!("from M use {list}"), "b"));
    let cite = |item| Term::global(library.clone(), item);
    let cite = |item| {
    let claim = Term::global(path(&["Host", "claims"]), "claim");
    let claim = Term::global(path(&["Host", "claims"]), "claim");
    let claim = Term::pi("n", domain, Term::snippet(text, 8, CLAIM, ""));
    let claims = state("n + 1 ≤ n").unwrap();
    let claims = state("n ≤ n + 1").unwrap();
    let claims = state("n ≤ n + 1").unwrap();
    let constructor = "pub from Prim.Native.Nat use zero as n\npub seven : ℕ\nseven = 7";
    let domain = Term::global(names.clone(), "ℕ");
    let error = check(project(&interface), "twice").unwrap_err();
    let error = check(project, "claims").unwrap_err();
    let error = check(project, "first").unwrap_err();
    let error = check(project, "hiding").unwrap_err();
    let error = check_beside(specs, &binding("up")).map(drop).unwrap_err();
    let error = prove("First", &state("n + 1 ≤ n").unwrap(), BY_OMEGA).unwrap_err();
    let error = prove("First", &state("n ≤ n").unwrap(), "").unwrap_err();
    let error = restate(&state("n + 1 ≤ n").unwrap(), &theorem).unwrap_err();
    let error = state("n + m ≤ n").unwrap_err();
    let expected = ["a.First", "a.Second", "a.Third.z", "a.Whole", "a.in"];
    let factor = |index| {
    let factors = Vec::from_iter((0..product.count()).map(factor));
    let files = [
    let first = check(below_a_number(text, 0), "below").unwrap_err();
    let first = |text| strings(antt_facade::arguments(text, ".f", 0));
    let floors_end = theorem.iter().position(|&byte| byte == 0).unwrap();
    let found = Vec::from_iter((0..names.count()).map(|index| names.get(index)));
    let found = Vec::from_iter((0..names.count()).map(|index| names.get(index)));
    let has = |text| !strings(antt_facade::arguments(text, "f.", 0)).is_empty();
    let interface = check(project(&[]), "once").unwrap();
    let interface = |other: &str| {
    let is_accepted = || {
    let is_misplaced = |text| antt_facade::binds_elsewhere(text, "x", 1);
    let length = theorem.len();
    let library = path(&["Example", "specs"]);
    let library = path(&["Example", "specs"]);
    let lines = "pub from Prim.Native.Nat use ℕ, ◌+◌, ◌≤◌\n";
    let lowered = Term::apply(Term::global(names.clone(), "Lowered"), open());
    let mark = |text| strings(antt_facade::arguments(text, ".f", 0)).swap_remove(1);
    let matching = |name: &str| format!("elim specs.up [ specs.flip {name} ↦ 1 | _ ↦ 2 ]");
    let matching = |names: &str| {
    let mut constructors = Fields::default();
    let mut fields = Fields::default();
    let mut files = Files::default();
    let mut files = Files::default();
    let mut files = Files::default();
    let mut files = Files::default();
    let mut files = Files::default();
    let mut files = Files::default();
    let mut files = Files::default();
    let mut found = Vec::from_iter((0..names.count()).map(|index| names.get(index)));
    let mut module = Module::default();
    let mut module = Module::default();
    let mut module = Module::default();
    let mut module = Module::default();
    let mut module = Module::default();
    let mut module = Module::default();
    let mut path = Path::default();
    let mut project = Project::default();
    let mut project = Project::default();
    let mut project = Project::default();
    let mut project = Project::default();
    let mut project = Project::default();
    let mut project = Project::default();
    let mut project = Project::default();
    let mut project = Project::default();
    let mut project = Project::default();
    let mut text = "pub data Side : Type 0 where\n  up : Side\n  flip : Side → Side\n".to_string();
    let names = antt_facade::given_fields(
    let names = antt_facade::named_paths(
    let names = antt_facade::public_functions(
    let names = path(&["Host", "names"]);
    let number = Term::global(library.clone(), "ℕ");
    let open = || Term::snippet("Unit", 0, CLAIM, "");
    let product = antt_facade::Product::new(text);
    let project = |below: &[u8]| {
    let proof = Term::global(path(&["First", "theorems"]), "theorem");
    let proof = Term::global(proofs.clone(), "proof");
    let report = antt_facade::check(project, cache.to_str().unwrap(), 2);
    let same = Term::global(path(&["Low"]), "it");
    let second = |text| strings(antt_facade::arguments(text, "m.f", 1));
    let shape = || Term::global(types.clone(), "Shape");
    let side = Term::global(specs.clone(), "Side");
    let snippet = |text| Term::snippet(text, 0, CLAIM, "");
    let specs = "
    let specs = "
    let specs = "
    let specs = "pub data Two : Type 0 where\n  both : Unit {0} → Unit {0} → Two";
    let test = format!(
    let text = "elim specs.up [ specs.flip up ↦ 1 | _ ↦ 2 ]";
    let text = "λ run. (total (a × b) run)\n    -- c × d\n    × (e × f)";
    let theorem = prove("First", &claims, BY_OMEGA).unwrap();
    let theorem = prove("First", &claims, BY_OMEGA).unwrap();
    let ty = Term::pi("side", side, snippet("Type 1"));
    let ty = Term::snippet("Type 0", 0, NO_LOCATION, "");
    let ty = Term::snippet("Type 0", 0, NO_LOCATION, "");
    let types = path(&["Host", "types"]);
    let with_more = antt_facade::Product::new("λ run. a where a = b");
    let without_records = |bytes: Vec<u8>| bytes[antt_facade::records_length(&bytes)..].to_vec();
    lower.define("it", cite("ℕ"), body, false, NO_LOCATION);
    lower.use_module(library.clone());
    matching("a b").unwrap();
    module.define(
    module.define("again", claim, proof, true, NO_LOCATION);
    module.define("claim", ty, claim, false, NO_LOCATION);
    module.define("claim", ty, Term::lambda("side", body), false, CLAIM);
    module.define("Shape", ty, Term::Data(constructors), false, NO_LOCATION);
    module.define("theorem", claim, proof, true, THEOREM);
    module.open(names.clone());
    module.open(names.clone());
    module.use_module(library.clone());
    module.use_module(specs.clone());
    names.iter().for_each(|name| path.push(name));
    opened.add("Lib.antt", "pub from Host.specs use flip", NO_LOCATION);
    path
    project
    project.add_files(&library, files);
    project.add_files(&library, files);
    project.add_files(&names, files);
    project.add_files(&names, opened);
    project.add_files(&path(&["First"]), files);
    project.add_files(&path(&["Host", "specs"]), files);
    project.add_files(&path(&["Host", library]), files);
    project.add_files(&proofs, files);
    project.add_files(&specs, files);
    project.add_interface(claims);
    project.add_interface(claims);
    project.add_interface(theorem);
    project.add_module(&claims, module);
    project.add_module(&path(&["High"]), upper);
    project.add_module(&path(&["Host", "claims"]), module);
    project.add_module(&path(&["Last"]), module);
    project.add_module(&path(&["Last"]), module);
    project.add_module(&path(&["Low"]), lower);
    project.add_module(&theorems, module);
    project.add_module(&types, module);
    project.export(&claims);
    project.export(&theorems);
    prove("First", &state("n ≤ n + 1").unwrap(), BY_OMEGA).unwrap();
    restate(&claims, &theorem).unwrap();
    restate(&claims, &theorem).unwrap();
    std::fs::write(cache.join("fault"), []).unwrap();
    text += "pattern abbrev pub upright : Side\nupright = up\n";
    text.extend((0..1000).map(|it| format!("pub item{it} : Type 1\nitem{it} = Type 0\n")));
    upper.define("other", cite("ℕ"), Term::Number(number), false, NO_LOCATION);
    upper.define("same", cite("ℕ"), same, false, NO_LOCATION);
    Vec::from_iter((0..names.count()).map(|index| names.get(index).trim().to_string()))
    }
    }
    }
    }
    }
    }
    }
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
    };
    };
    };
  -- loop-i-measure = λ _. 0;
  down : Side
  empty : Holder
  f-label = x
  flip : Side → Side
  flip : Side → Side
  holding : Slow 20000 → Holder";
  loop-i = λ _. record { inner = it };
  loop-j = it;
  pub f-label : Unit
  pub x : ℕ
  up : Side
  up : Side
  up : Side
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
#[test]
#[test]
#[test]
#[test]
#[test]
-- pub commented : Unit
-- use a.Commented
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! A build in three steps: the first states a claim, the second proves it, and the last uses it.
/// A module with a snippet, in which `v` is a record, below one that cites it and defines a number.
/// Another generated module uses the library `specs`.
/// Checks `project` in a cache that belongs to this test and step. It gives the first error.
/// Checks `text` as a snippet for a number, in a module that uses a library named `specs`.
/// Checks a file beside a generated type, which has a constructor of two fields and one of none.
/// Exports `Host.claims.claim = (n : ℕ) → text`.
/// Exports `library.theorem`, whose proof is in a file that ends with `text`.
/// Restates `First`'s theorem as the claim in `claims`.
abbrev pub first : Unit
abbrev pub Slow : ℕ → Type 0
const BY_OMEGA: &str = "pub proof : claim\nproof = omega";
const CLAIM: u32 = 0;
const PROOF_FILE: u32 = 1;
const THEOREM: u32 = 2;
f g = let it = tt in record {
first : Unit
first = package.a.Third.z
first = tt
fn a_kept_cache_repeats_a_refusal_below_an_edit() {
fn a_kept_cache_sees_each_edit_of_a_snippet() {
fn a_used_module_brings_in_nothing_but_its_name() {
fn accepts_a_true_claim() {
fn an_interface_has_just_the_items_that_are_passed_on() {
fn below_a_number(text: &str, number: u128) -> Project {
fn blames_a_snippet_for_an_open_level() {
fn check(project: Project, step: &str) -> Result<Vec<u8>, Error> {
fn check_beside(specs: &str, text: &str) -> Result<Vec<u8>, Error> {
fn check_passing_on(library: &str, line: &str) -> Result<Vec<u8>, Error> {
fn checks_every_file_of_a_whole_folder() {
fn finds_a_binder_out_of_place() {
fn finds_each_name_that_starts_with_a_part() {
fn finds_the_item_that_a_list_brings() {
fn lists_a_files_public_functions() {
fn lists_an_argument_at_each_use() {
fn lists_each_name_that_ends_in_a_part() {
fn lists_the_binders_of_one_lambda() {
fn lists_the_fields_that_a_function_gives() {
fn lists_the_paths_that_a_file_names() {
fn marks_a_use_that_ends_a_pattern() {
fn path(names: &[&str]) -> Path {
fn places_an_error_within_its_snippet() {
fn prove(library: &str, claims: &[u8], text: &str) -> Result<Vec<u8>, Error> {
fn refuses_a_cache_that_saw_a_fault() {
fn refuses_a_library_that_is_given_twice() {
fn rejects_a_claim_that_became_false() {
fn rejects_a_constructor_that_is_passed_on_under_another_name() {
fn rejects_a_damaged_interface() {
fn rejects_a_macros_variable_in_a_pattern() {
fn rejects_a_module_that_hides_a_library() {
fn rejects_a_module_that_is_written_in_place() {
fn rejects_a_pattern_that_lacks_its_module() {
fn rejects_holes_axioms_and_circular_proofs() {
fn rejects_interfaces_from_different_builds() {
fn rejects_such_a_pattern_at_a_type_that_is_slow_to_compute() {
fn rejects_such_a_pattern_in_text_that_never_names_the_module() {
fn rejects_two_files_for_one_module() {
fn reports_a_missing_item_at_the_definition_that_cites_it() {
fn restate(claims: &[u8], theorem: &[u8]) -> Result<Vec<u8>, Error> {
fn splits_a_product_at_any_indent() {
fn splits_a_product_under_a_lambda() {
fn state(text: &str) -> Result<Vec<u8>, Error> {
fn strings(names: antt_facade::Names) -> Vec<String> {
from a.«in» {𝓁} use x
from package.a use First.x, Second.y
from Prim.Native.Nat use suc, zero, ℕ
mod _ (x : Unit) where
pattern abbrev pub upright : Side
private : Unit
private = tt
pub data Holder : Type 0 where
pub data Side : Type 0 where
pub data Side : Type 0 where
pub data Side : Type 0 where
pub from Prim.Native.Nat use ℕ
pub r : R
pub record R : Type 0 where
r = record { x = 1 }
Slow (suc n) = Slow n
Slow zero = Side
upright = up";
use a.Whole as Renamed
use antt_facade::Error;
use antt_facade::Fields;
use antt_facade::Files;
use antt_facade::Module;
use antt_facade::NO_LOCATION;
use antt_facade::Path;
use antt_facade::Project;
use antt_facade::Term;
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
