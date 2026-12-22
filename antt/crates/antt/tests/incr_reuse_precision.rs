



































                    cp(&s, &d);
                    files.push(p);
                    stack.push(p);
                    std::fs::copy(&s, &d).expect("copy");
                "{}: elaborated again on an unchanged text: {again:?}",
                .collect()
                .map(|d| (d.name.clone(), format!("{:?}", d.status)))
                again.is_empty(),
                dir: self.0.clone(),
                f.display()
                if p.is_dir() {
                if s.is_dir() {
                let (s, d) = (e.path(), to.join(e.file_name()));
                let e = e.expect("entry");
                let p = e.expect("entry").path();
                threads: 0,
                }
                }
                } else if p.extension().is_some_and(|x| x == "antt") {
                } else {
             abbrev other : ℕ\nother = aid\n  where\n    aid : ℕ\n    aid = search (Base.one)\n{below}"
             abbrev pt : Type 0\npt = Path ℕ Base.two Base.two\n\n\
             abbrev viaWhere : pt\nviaWhere = go\n  where\n    go : pt\n    go = search\n\n\
            !fresh.accepted(),
            "abbrev pub suc-+ : (k n : ℕ) → Path ℕ (suc (n + k)) (n + suc k)\nsuc-+ k zero = λ i. suc k\nsuc-+ k (suc n) = ap-suc (suc (n + k)) (n + suc k) (suc-+ k n)",
            "abbrev pub suc-+ : (n k : ℕ) → Path ℕ (suc (n + k)) (n + suc k)\nsuc-+ zero k = λ i. suc k\nsuc-+ (suc n) k = ap-suc (suc (n + k)) (n + suc k) (suc-+ n k)",
            "antt-incr-precision-lib-{tag}-{}",
            "brought-renamed-to-its-end",
            "from incr.Base use {leaves}\nuse incr.Base\n\n\
            "from incr.Base use {leaves}\nuse incr.Base\n\nabbrev bad : ℕ\nbad = Base.suc\n\nabbrev fine : ℕ\nfine = Base.one\n"
            "inBlock" => assert_eq!(record, RecordUse::NotFound { given: 4 }),
            "ruleset Right = (+-suc, +-zero)",
            "ruleset Right = (+-zero, +-suc)",
            "ruleset Right = (+-zero, +-suc)",
            "ruleset Right = (+-zero, +-suc, ← suc-+)",
            "ruleset Turned = (+-zero, suc-+)",
            "ruleset Turned = (+-zero, ← suc-+)",
            "set-added-uses",
            "UsesSets",
            "wo",
            "{name}"
            "{name}: the edit was to make `ran` false"
            "{tag}"
            "ℕ, Path, Point, two as wo",
            &["Mine", "byRight", "byNested"][..],
            (c.decls.iter())
            );
            .collect()
            .map(|d| (d.name.clone(), d.record.clone()))
            // (the file has four groups)
            _ => assert_eq!(record, RecordUse::Installed { from }, "warm: {name}"),
            allow_holes: false,
            assert!(
            axioms: Default::default(),
            by_statement: true,
            cache: Some(antt_elab::session::Cache {
            Cache::new(&format!("do-fresh-{}", name.len())),
            Cache::new(&format!("do-warm-{}", name.len())),
            cache_below: Vec::new(),
            carry: None,
            check_path(&f, &text, warm_cache.opts()).accepted(),
            computed_types: false,
            folds: None,
            for e in std::fs::read_dir(&d).expect("dir") {
            for e in std::fs::read_dir(from).expect("dir") {
            for_a_report: false,
            format!("{t}\nabbrev pub extra : ℕ\nextra = one\n")
            format!("{t}\ninfixl 6 ◌⊞◌\nabbrev pub ◌⊞◌ : ℕ → ℕ → ℕ\nn ⊞ m = n\n")
            heads: None,
            implicits_shown: false,
            interfaces: Default::default(),
            item_encoder: Default::default(),
            keeps_files: |_| true,
            keeps_records: |_, _| true,
            kernel: None,
            let again = second_check(&tag, &f, &text, &text);
            let tag = f.file_stem().unwrap().to_string_lossy().replace('.', "_");
            let text = std::fs::read_to_string(&f).expect("module text");
            limits: antt_terms::store::Limits::on(antt_terms::StackBudget::UNLIMITED),
            lists_tactics: |_| false,
            natives: antt_terms::native::NativeSet::default(),
            no_advice: false,
            normal_form_of: None,
            parts_of_the_goal: Vec::new(),
            passes: Vec::new(),
            places: None,
            progress: None,
            record_info: false,
            second_check(tag, &f, &brings, &without),
            session_wanted: true,
            shows_goals: |_, _| true,
            std::env::temp_dir().join(format!("antt-incr-precision-{tag}-{}", std::process::id()));
            std::fs::create_dir_all(to).expect("mkdir");
            std::process::id()
            t.replace("abbrev pub spare : ℕ\nspare = one\n\n", "")
            t.replace("abbrev pub spare", "abbrev spare")
            types_within: None,
            vec!["viaWhere"],
            whole_types: None,
            }
            }
            }),
        !again.contains(&"other".to_string()) && !again.contains(&"pt".to_string()),
        !bad.reused && said(&unchanged) == said(&cold),
        "\n-- (a comment the precision test inserts)\nunfoldable pub ◌∙⁻¹◌ {ℓ} :",
        "\nabbrev extra : ℕ\nextra = one + two\n\nmod _ (pt : Point) where\n",
        "\nabbrev extra : ℕ\nextra = suc one\n\nmod _ (k : ℕ) where\n",
        "\ndata E : Type 0 where\n  c : E\n\nabbrev viaWhere : D\n",
        "\ndata E : Type 0 where\n  e : E\n\nabbrev viaWhere : D\n",
        "\nmod _ (p : Point) where\n  open p use px as two\n\n  abbrev last : ℕ\n  last = two\n",
        "abbrev idf : ℕ → ℕ\nidf n = n\n",
        "abbrev idg : ℕ → ℕ\nidg n = n\n",
        "from incr.Twins use L, l0, ls as s",
        "from incr.Twins use rs as s",
        "sym' {a = a} p = -- inside\n  coe 0 1 (i. p i ≡ a) refl",
        "viaWhere's note prints the constructor by its name alone, c: {:?}",
        "{again:?}"
        "{tag}: a cold check reused something"
        "{tag}: first check stopped: {:?}",
        "{tag}: first check stopped: {:?}",
        "{tag}: second check stopped: {:?}",
        "{tag}: second check stopped: {:?}",
        "{tag}: the second check loaded {edited} from its artifact instead of its edited source"
        "{}",
        "{}",
        "{}",
        "ℕ, Path, Point, two",
        (
        (
        ("brought-removed", "ℕ, Path, Point", "Base.two"),
        ("brought-renamed", "ℕ, Path, Point, two as deux", "deux"),
        ("gained", |t| {
        ("gained-an-operator", |t| {
        ("lost", |t| {
        ("no-longer-pub", |t| {
        ("set-added-above", "SetsAbove", &["byMine"][..]),
        ("◌>>=◌", "◌>>=◌ m f = f m", "◌>>=◌ m f = f (suc m)"),
        ("◌>>◌", "◌>>◌ m n = n", "◌>>◌ m n = suc n"),
        (c.decls.iter())
        (d.steps.elaboration, d.steps.kernel)
        )
        )
        )
        )
        )
        )
        ));
        ),
        ),
        );
        );
        );
        );
        ..cache.opts()
        ..cache.opts()
        .canonicalize()
        .collect()
        .decls
        .expect("antt root")
        .expect("viaWhere's report");
        .filter(|d| !d.reused)
        .find(|d| d.name == "viaWhere")
        .find(|m| m.name == format!("incr.{edited}"))
        .is_some()
        .iter()
        .iter()
        .iter()
        .join("../..")
        .map(|d| d.name.clone())
        .modules
        .origin
        .origin;
        .replace("Base.one", "B.one");
        .replace("Base.two", "B.two")
        .replace("picked = ", &format!("picked = {often}"));
        .replace('\u{1}', id_at);
        .replace(double, "\u{1}")
        .replace(id_at, double)
        .taken_from_its_file()
        .unwrap_or_else(|| panic!("{module} is not among the modules"))
        .unwrap_or_else(|| panic!("{tag}: {edited} is not among {importer}'s modules"))
        // (the longer set is a good one: its users were elaborated again with it, not skipped for want of it)
        a.decls.iter().all(|d| !d.reused),
        a.stopped
        a.stopped
        a.stopped.is_none(),
        a.stopped.is_none(),
        after_editing_an_import("bit-cands", "Cands", "Base", bit),
        after_editing_an_import("bit-defs", "Defs", "Base", bit),
        after_editing_an_import("fix-assoc-nu", "NeverUses", "Ops", assoc),
        after_editing_an_import("fix-assoc-pw", "ParsesWith", "Ops", assoc),
        after_editing_an_import("fix-level-nu", "NeverUses", "Ops", level),
        after_editing_an_import("fix-level-pw", "ParsesWith", "Ops", level),
        after_editing_an_import("private-trit-cands", "Cands", "Base", private),
        after_editing_an_import("set-dropped-above", "SetsAbove", "Sets", dropped),
        after_editing_an_import("set-dropped-uses", "UsesSets", "Sets", dropped),
        after_editing_an_import("set-proof-above", "SetsAbove", "Sets", proof),
        after_editing_an_import("set-proof-uses", "UsesSets", "Sets", proof),
        after_editing_an_import("set-retyped-above", "SetsAbove", "Sets", retyped),
        after_editing_an_import("set-retyped-uses", "UsesSets", "Sets", retyped),
        after_editing_an_import("set-swapped-uses", "UsesSets", "Sets", swapped),
        after_editing_an_import("set-turned-above", "SetsAbove", "Sets", turned),
        after_editing_an_import("set-turned-uses", "UsesSets", "Sets", turned),
        after_editing_an_import("trit-cands", "Cands", "Base", trit),
        after_editing_an_import("trit-defs", "Defs", "Base", trit),
        anchor,
        anchor,
        anchor,
        anchor,
        anchor,
        anchor,
        assert!(
        assert!(
        assert!(!files.is_empty(), "{dir} has modules");
        assert!(c.stopped.is_none() && !c.decls.is_empty());
        assert!(checked.accepted(), "{tag}");
        assert!(taken_from_its_file(&b, "NamesMidway"), "{tag}");
        assert!(text.contains(old));
        assert_eq!(
        assert_eq!(elaborated(&b), Vec::<String>::new(), "{tag}");
        assert_eq!(elaborated(&checked), again, "{tag}");
        assert_eq!(elaborated(&warm), vec![name, "ran"], "{name}");
        assert_eq!(line(&without, &format!("{tag}-fresh")), written, "{tag}");
        assert_eq!(record, RecordUse::NotAsked, "no cache: {name}");
        assert_eq!(record, RecordUse::NotFound { given: 0 }, "cold: {name}");
        assert_eq!(verdicts(&warm), verdicts(&fresh), "{name}");
        b.stopped
        b.stopped
        b.stopped.is_none(),
        b.stopped.is_none(),
        bad.errors[0].message.finding().to_string()
        Cache(dir)
        cache: None,
        cache: None,
        CheckOptions {
        cp(&root().join("fixtures/surface/libraries/incr"), &dir);
        files.sort();
        fn cp(from: &Path, to: &Path) {
        for f in files.into_iter().step_by(every) {
        format!(
        format!(
        found.split_once('`').expect("its end").0.to_string()
        let (_, found) = said.split_once("`λ i. ").expect("the term found");
        let (warm_cache, fresh_cache) = (
        let _ = std::fs::remove_dir_all(&dir);
        let _ = std::fs::remove_dir_all(&dir);
        let _ = std::fs::remove_dir_all(&self.0);
        let _ = std::fs::remove_dir_all(&self.0);
        let b = checked_after_editing_an_import(&format!("row-{tag}"), "NamesFar", "Names", edit);
        let bad = (c.decls.iter().find(|d| d.name == "bad")).expect("bad's report");
        let c = check_path(&f, text, cache.opts());
        let cache = Cache::new(tag);
        let checked = checked_after_editing_an_import(tag, importer, "Sets", added);
        let d = (c.decls.iter().find(|d| d.name == "picked")).expect("declared");
        let dir =
        let dir = std::env::temp_dir().join(format!(
        let fresh = check_path(&f, &text2, fresh_cache.opts());
        let mut files: Vec<PathBuf> = Vec::new();
        let mut stack = vec![root().join(dir)];
        let said = via.noted[0].words();
        let text2 = text.replace(old, new);
        let verdicts = |c: &Checked| -> Vec<(String, String)> {
        let via = (c.decls.iter().find(|d| d.name == "viaWhere")).expect("viaWhere's report");
        let warm = check_path(&f, &text2, warm_cache.opts());
        let without = text(leaves, "");
        Library(dir)
        match name.as_str() {
        origin.taken_from_its_file().is_none(),
        said(&cold)
        said(&cold).starts_with("`Base.suc` is given 0 argument(s)"),
        said(&unchanged)
        said(&warm)
        said(&warm).starts_with("`suc` is given 0 argument(s)"),
        second_check("aliases-swapped", &f, &text, &text2),
        second_check("brought-added", &f, &brings, &more),
        second_check("brought-later", &f, &fewer, &brings),
        second_check("insert-blocks", &f, &text, &text2),
        second_check("insert-recs", &f, &text, &text2),
        second_check("moved-up", &f, &text, &text2),
        second_check("path", &f, &text, &text2),
        second_check("prints-shared", &f, &text, &shared),
        second_check("same-spelled-items", &f, &text, &text2),
        second_check("same-spelled-lines", &f, &text, &text2),
        second_check("using-added", &f, &text, &text2),
        second_check("using-swapped", &f, &text, &text2),
        self.0.join("src").join(format!("{name}.antt"))
        std::fs::read_to_string(self.module(name)).expect("module text")
        steps_of_picked(&check_path(&f, &text, no_cache())),
        steps_of_picked(&check_path(&f, &text2, no_cache())),
        t.replace(
        t.replace(
        t.replace(
        t.replace(
        t.replace("abbrev pub kept : ℕ", "pub kept : ℕ")
        tag, importer, edited, edit,
        vec!["assocR"]
        vec!["byMine"]
        vec!["byMine"]
        vec!["byMine"]
        vec!["E", "viaWhere"]
        vec!["extra"]
        vec!["extra"]
        vec!["first", "second", "n"]
        vec!["Mine", "byRight", "byNested"]
        vec!["Mine", "byRight", "byNested"]
        vec!["Mine", "byTurned"]
        vec!["Mine", "byTurned"]
        vec!["n₀", "b₁"]
        vec!["n₀", "b₁"]
        vec!["other"]
        vec!["viaWhere"]
        Vec::<String>::new()
        Vec::<String>::new()
        Vec::<String>::new()
        Vec::<String>::new()
        Vec::<String>::new()
        Vec::<String>::new()
        Vec::<String>::new()
        Vec::<String>::new()
        Vec::<String>::new()
        Vec::<String>::new()
        Vec::<String>::new()
        Vec::<String>::new()
        Vec::<String>::new()
        Vec::<String>::new()
        via.notes
        via.notes.iter().any(|(_, n)| n.contains("`λ i. c`")),
        while let Some(d) = stack.pop() {
        }
        }
        }
        }
        }
        }),
        }),
        }),
        }),
        };
    ))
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
    // (A leaf that is ADDED re-elaborates what printed that item otherwise, so that a warm run says what a fresh one says:
    // (A qualifier that is renamed: `viaWhere`, whose own text names neither, printed the item behind the old one.)
    // (A refused declaration is elaborated anew in every run, also where nothing has changed. So a refusal's sentence is never a saved text, and
    // (An `as` name is written too. `wo` is an end of the item's own name: the read's short answer, "by its own name alone", must not
    // (an `open` below that brings the spelling hides the other in its block, so the item is whole throughout the file)
    // (many times over, so that it shows in the steps)
    // (The header brings the same two spellings, and they change places: `wo`, an end of `two`, comes to stand for it.)
    // (the text stands in for Prints.antt's: only the module's name is taken from the file)
    // `other`'s note shows `Base.one`. It re-elaborates nothing else.)
    // a member added to it
    // a member's proof: another term of the same type
    // a member's signature: an argument's name is part of it for nobody here, its type is
    // loaded from the artifact the first check wrote
    // take it for that.)
    // the list: a member dropped from `Right`, which `Nested` lists, which UsesSets.`Mine` lists
    // the order, and a mark
    // the premise: viaWhere's report has a note that prints `c`
    // the second check SAW the edit: the edited import was elaborated from its new source, not
    // this test does not show that the sentence's read of the header is needed: a note of an admitted declaration would.)
    ] {
    ] {
    ] {
    ];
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
    assert!(!taken_from_its_file(&b, "NamesMidway"));
    assert!(again.contains(&"viaWhere".to_string()), "{again:?}");
    assert!(again.contains(&"viaWhere".to_string()), "{again:?}");
    assert!(again.contains(&"viaWhere".to_string()), "{again:?}");
    assert!(base.contains(double) && base.contains(id_at));
    assert!(base.contains(id_at));
    assert!(fine.reused, "nothing of `fine` rests on that leaf");
    assert!(text.contains(&anchor));
    assert!(text.contains(&anchor));
    assert!(text.contains(anchor));
    assert!(text.contains(anchor));
    assert!(text.contains(anchor));
    assert!(text.contains(anchor));
    assert!(text.contains(anchor));
    assert!(text.contains(anchor));
    assert!(text.contains(anchor));
    assert!(text.contains(anchor));
    assert!(text.contains(anchor));
    assert!(text2.find("later :") < text2.find("idAt :"));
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
    assert_eq!(elaborated(&warm2), vec!["picked"]);
    assert_eq!(line(&brings, "brought-premise"), "two");
    assert_eq!(line(&renamed, "qualifier-renamed-fresh"), "B.two");
    assert_eq!(line(&swapped, "brought-swapped-fresh"), "wo");
    assert_eq!(second_check("blocks", &f, &text, &text2), vec!["inBlock"]);
    assert_eq!(second_check("import", &f, &text, &text2), vec!["new"]);
    assert_eq!(second_check("inside", &f, &text, &text2), vec!["sym'"]);
    assert_eq!(second_check("prints-other", &f, &text, &other), vec!["E"]);
    assert_eq!(second_check("swapped", &f, &text, &text2), [""; 0]);
    assert_eq!(steps_of_picked(&check_path(&f, &text, cache.opts())), cold);
    assert_eq!(steps_of_picked(&warm2), cold2);
    assert_ne!(before, after, "{tag}: the edit changed nothing");
    assert_ne!(cold, cold2, "the order is to show");
    assert_ne!(text, text2);
    assert_ne!(text, text2);
    assert_ne!(text, text2);
    b
    c.decls
    common::write(lib.module(edited), after).expect("write the edited import");
    drop(cache);
    edit: impl Fn(&str) -> String,
    edit: impl Fn(&str) -> String,
    edited: &str,
    edited: &str,
    elaborated(&b)
    elaborated(&checked_after_editing_an_import(
    fn copy(tag: &str) -> Library {
    fn drop(&mut self) {
    fn drop(&mut self) {
    fn module(&self, name: &str) -> PathBuf {
    fn new(tag: &str) -> Cache {
    fn opts(&self) -> CheckOptions {
    fn text(&self, name: &str) -> String {
    for (dir, every) in [("fixtures/surface/libraries/incr/src", 1), ("lib/src", 6)] {
    for (name, old, new) in [
    for (name, record) in said(&check_path(&f, &text, cache.opts())) {
    for (name, record) in said(&check_path(&f, &text, no_cache)) {
    for (name, record) in said(&check_path(&f, &text2, cache.opts())) {
    for (tag, edit) in edits {
    for (tag, importer, again) in [
    for (tag, leaves, written) in [
    found
    importer: &str,
    importer: &str,
    let (before, after) = (text("ℕ"), text("ℕ, suc"));
    let (cold, cold2) = (
    let (first, second) = (
    let (idf, idg) = (
    let a = check_path(&file, &text, cache.opts());
    let a = check_path(file, text, cache.opts());
    let added = |t: &str| {
    let after = edit(&before);
    let again = second_check("brought-opened", &f, &brings, &opened);
    let again = second_check("brought-swapped", &f, &before, &swapped);
    let again = second_check("qualifier-renamed", &f, &fewer, &renamed);
    let anchor = "\nabbrev viaWhere : D\n";
    let anchor = "\nmod _ (k : ℕ) where\n";
    let anchor = "\nmod _ (pt : Point) where\n";
    let anchor = "\nunfoldable pub ◌∙⁻¹◌ {ℓ} :";
    let anchor = "from incr.Base use ℕ, two";
    let anchor = "from incr.Base use ℕ, two";
    let anchor = "ls as s, rs as s";
    let anchor = "sym' {a = a} p = coe 0 1 (i. p i ≡ a) refl";
    let anchor = "use incr.Base as P\nuse incr.Prints as Q";
    let anchor = format!("{first}\n{second}");
    let anchor = format!("{idf}\n{idg}");
    let assoc = |t: &str| t.replace("infixr 7 ◌⊕◌", "infixl 7 ◌⊕◌");
    let b = check_path(&file, &text, cache.opts());
    let b = check_path(file, text2, cache.opts());
    let b = checked_after_editing_an_import("row-asked-for", "NamesFar", "Names", |t| {
    let bad = (unchanged.decls.iter().find(|d| d.name == "bad")).expect("bad's report");
    let base = std::fs::read_to_string(&f).expect("Defs.antt");
    let base = std::fs::read_to_string(&f).expect("Defs.antt");
    let before = lib.text(edited);
    let before = text("ℕ, Path, Point, two, one as wo", "");
    let bit = |t: &str| t.replace("  flip : Bit → Bit\n", "  flip : Bit → Bit\n  one' : Bit\n");
    let brings = text("ℕ, Path, Point, two", "");
    let cache = Cache::new("order-shows");
    let cache = Cache::new("prints-premise");
    let cache = Cache::new("record-use");
    let cache = Cache::new("stated-in-a-sentence");
    let cache = Cache::new(tag);
    let cache = Cache::new(tag);
    let cold = check_path(&f, &before, cache.opts());
    let double = "abbrev pub double : ℕ → ℕ\ndouble n = n + n\n";
    let dropped = |t: &str| t.replace("ruleset Right = (+-zero, +-suc)", "ruleset Right = (+-suc)");
    let edits: [(&str, Edit); 4] = [
    let f = root().join("fixtures/surface/libraries/incr/src/Aliased.antt");
    let f = root().join("fixtures/surface/libraries/incr/src/Blocks.antt");
    let f = root().join("fixtures/surface/libraries/incr/src/Blocks.antt");
    let f = root().join("fixtures/surface/libraries/incr/src/Blocks.antt");
    let f = root().join("fixtures/surface/libraries/incr/src/Blocks.antt");
    let f = root().join("fixtures/surface/libraries/incr/src/Defs.antt");
    let f = root().join("fixtures/surface/libraries/incr/src/Defs.antt");
    let f = root().join("fixtures/surface/libraries/incr/src/Does.antt");
    let f = root().join("fixtures/surface/libraries/incr/src/Lines.antt");
    let f = root().join("fixtures/surface/libraries/incr/src/Named.antt");
    let f = root().join("fixtures/surface/libraries/incr/src/Named.antt");
    let f = root().join("fixtures/surface/libraries/incr/src/Order.antt");
    let f = root().join("fixtures/surface/libraries/incr/src/Prints.antt");
    let f = root().join("fixtures/surface/libraries/incr/src/Prints.antt");
    let f = root().join("fixtures/surface/libraries/incr/src/Prints.antt");
    let f = root().join("fixtures/surface/libraries/incr/src/Recs.antt");
    let f = root().join("fixtures/surface/libraries/incr/src/Spelled.antt");
    let f = root().join("lib/src/Path.antt");
    let f = root().join("lib/src/Path.antt");
    let fewer = text("ℕ, Path, Point", "");
    let file = lib.module(importer);
    let fine = (warm.decls.iter().find(|d| d.name == "fine")).expect("fine's report");
    let first = check_path(&f, &text, cache.opts());
    let found = (b.modules.iter()).find(|m| m.name == format!("incr.{module}"));
    let from = RecordFrom::CacheDirectory;
    let id_at = "abbrev pub idAt : {x : ℕ} → Path ℕ x x → ℕ\nidAt {x = x} p = x\n";
    let id_at = "abbrev pub idAt : {x : ℕ} → Path ℕ x x → ℕ\nidAt {x = x} p = x\n";
    let later = "\nabbrev later : ℕ\nlater = double (suc zero)\n";
    let later = "abbrev later : ℕ\nlater = double (suc zero)\n";
    let level = |t: &str| t.replace("infixr 7 ◌⊕◌", "infixr 6 ◌⊕◌");
    let lib = Library::copy(tag);
    let line = |text: &str, tag: &str| {
    let more = text("ℕ, Path, Point, one, two", "");
    let no_cache = CheckOptions {
    let no_cache = || CheckOptions {
    let often = "let k : ℕ → ℕ = λ m. keep _ refl in ".repeat(32);
    let opened = text(
    let origin = &b
    let other = text.replace(
    let private = |t: &str| format!("{t}\ndata Trit : Type 0 where\n  zero : Trit\n");
    let proof = |t: &str| t.replace("+-zero zero = λ i. zero", "+-zero zero = λ i. zero + zero");
    let renamed = (fewer.replace("use incr.Base\n", "use incr.Base as B\n"))
    let retyped = |t: &str| {
    let said = |c: &Checked| -> Vec<(String, RecordUse)> {
    let said = |c: &Checked| {
    let shared = text.replace(
    let steps_of_picked = |c: &Checked| {
    let swapped = text("ℕ, Path, Point, two as wo, one as two", "");
    let swapped = |t: &str| {
    let text = (std::fs::read_to_string(&f).expect("Order.antt"))
    let text = format!("use incr.Defs as one_more\n{text}");
    let text = format!("{base}\n{later}");
    let text = format!("{base}{later}");
    let text = lib.text(importer);
    let text = std::fs::read_to_string(&f).expect("Aliased.antt");
    let text = std::fs::read_to_string(&f).expect("Blocks.antt");
    let text = std::fs::read_to_string(&f).expect("Blocks.antt");
    let text = std::fs::read_to_string(&f).expect("Blocks.antt");
    let text = std::fs::read_to_string(&f).expect("Blocks.antt");
    let text = std::fs::read_to_string(&f).expect("Does.antt");
    let text = std::fs::read_to_string(&f).expect("Lines.antt");
    let text = std::fs::read_to_string(&f).expect("Named.antt");
    let text = std::fs::read_to_string(&f).expect("Named.antt");
    let text = std::fs::read_to_string(&f).expect("Path.antt");
    let text = std::fs::read_to_string(&f).expect("Path.antt");
    let text = std::fs::read_to_string(&f).expect("Prints.antt");
    let text = std::fs::read_to_string(&f).expect("Recs.antt");
    let text = std::fs::read_to_string(&f).expect("Spelled.antt");
    let text = |leaves: &str, below: &str| {
    let text = |leaves: &str| {
    let text2 = base.replace(id_at, &format!("{later}\n{id_at}"));
    let text2 = format!("use incr.Does as more\n{text}\nabbrev new : Type 1\nnew = Type 0\n");
    let text2 = text
    let text2 = text.replace(
    let text2 = text.replace(
    let text2 = text.replace(
    let text2 = text.replace(
    let text2 = text.replace("  inBlock = k + one", "  inBlock = one + k");
    let text2 = text.replace("  inBlock = k + one", "  inBlock = one + k");
    let text2 = text.replace(&anchor, &format!("{idg}\n{idf}"));
    let text2 = text.replace(&anchor, &format!("{second}\n{first}"));
    let text2 = text.replace(anchor, "from incr.Base use two, ℕ");
    let text2 = text.replace(anchor, "from incr.Base use ℕ, one, two");
    let text2 = text.replace(anchor, "rs as s, ls as s");
    let text2 = text.replace(anchor, "use incr.Base as Q\nuse incr.Prints as P");
    let trit = |t: &str| format!("{t}\npub data Trit : Type 0 where\n  zero : Trit\n");
    let turned = |t: &str| {
    let unchanged = check_path(&f, &before, cache.opts());
    let via = first
    let warm = check_path(&f, &after, cache.opts());
    let warm2 = check_path(&f, &text2, cache.opts());
    Path::new(env!("CARGO_MANIFEST_DIR"))
    tag: &str,
    tag: &str,
    type Edit = fn(&str) -> String;
    use antt_elab::session::{RecordFrom, RecordUse};
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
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
 {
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
) -> Checked {
) -> Vec<String> {
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! (incremental_oracle.rs) proves reuse SOUND but cannot see a group that re-elaborates
//! again, and pins exactly which declarations the second check reports as NOT reused; the
//! cross-module cases copy the `incr` fixture library to a scratch directory, edit an IMPORTED
//! declaration groups a second check elaborates again — the cached-versus-fresh oracle
//! make: a name that moves between a `mod _` block and a clause's generated text.
//! module there and check an importer twice. fixtures/surface/libraries/incr's README is the
//! needlessly. Each case checks a file into a private cache, changes the text (or not), checks
//! PRECISION of the per-declaration reuse rule (crate::incr::reuse): which
//! table these cases pin. One case is of soundness, on an edit that the oracle's random ones do not
/// (`DeclReport::record`; more cases are in antt-elab's src/tests/entry.rs).
/// (Defs.antt with a third definition appended).
/// (Does.antt). An edit to the body of either re-elaborates the declaration that holds the block,
/// [`after_editing_an_import`]'s second check itself.
/// `Base.suc`. When a leaf comes that brings `suc`, a warm run says `suc`, as a fresh one would, and a declaration that states nothing of it is kept.
/// `importer` elaborated.
/// `pub data Trit` with a constructor spelled `zero` likewise (the spelling's candidate set grew).
/// A `do` block stands for applications of `◌>>=◌` and `◌>>◌`, which no token of it spells
/// A `ruleset`'s row covers its members' directions, names and SIGNATURES, a nested set's members too, and never a
/// A cache directory of this test's own, removed when dropped.
/// A comment added BETWEEN groups — here between two operators whose fixity lines stand
/// A comment INSIDE a declaration re-elaborates that declaration alone (its text is in its key).
/// A data type whose constructor is SPELLED like one a later declaration's report prints,
/// A declaration MOVED UP across one that cannot mention it re-elaborates nothing: `later`
/// A declaration whose REPORT prints an item of another module that it never writes, by the item's own name alone because the
/// A FIXITY change in an imported module re-elaborates only the importers' declarations whose
/// a fixity line is hashed into each operator's key but is not part of its text.
/// A module's checked file is held to what it ASKED of the tables of the modules that it imports, name by name. NamesMidway brings six of
/// A plain definition INSERTED above a `mod _` block re-elaborates nothing but itself: not
/// A refusal's SENTENCE states an item as the header lets it be written. The text writes
/// A scratch copy of the `incr` fixture library, removed when dropped: for the cases that edit
/// an IMPORTED module between two checks of an importer.
/// An item added to the list of a `from M use …` line that no declaration uses re-elaborates
/// and `originTaxi` are reused although `taxi`'s scoped form carries the `open` line's
/// And a row that it did ask for does not. With `abbrev` taken from `kept` the definition is abstract, so its row no longer gives other modules
/// and the warm check refuses it as a fresh one does.
/// at the top of the file (lib/src/Path.antt's `◌∙◌` and `◌∙⁻¹◌`) — re-elaborates nothing:
/// below `idAt` moved between `double` and `idAt` (it reads only `double`).
/// Check `file` with `text`, then with `text2`; what the second check elaborated.
/// Check module `importer` of a scratch copy of the library, then rewrite module `edited`'s file
/// compares nothing.)
/// constructor by its sort where it wrote `c`); one with a constructor spelled
/// definition ... inserted"). NamesFar is the file that is checked: it reads NamesMidway's table alone.
/// definitions (they read Bit, or a candidate constructor of it) and nothing of Defs; a new
/// Every module of the `incr` fixture library and every sixth of antt's own lib/, checked twice unchanged:
/// header brings it: the note on `viaWhere`'s `search` shows the term found, `λ i. two`. When the header
/// imports none of the lemmas; SetsAbove reaches them through two sets and two modules.
/// inserted above it, re-elaborates that declaration (its note now writes the
/// inserted").
/// Inside a `mod _` block, editing one member's BODY re-elaborates that member and the groups
/// mentions `inBlock` but does not unfold it; `below` applies `alsoInBlock`).
/// Names's rows in. A row that comes, goes or changes and that it did not ask for leaves its file valid (README, "Names: a `pub`
/// no longer brings `two` under that name, that declaration is elaborated again, and its note writes it behind the qualifier, or by its new name. No
/// nothing (Named.antt brings in `one` for nothing).
/// One import more spares every group that names nothing of it.
/// other declaration is. The same the other way: a leaf that is added re-elaborates what printed that item otherwise.
/// otherwise does not (Prints.antt).
/// parse it changes: `infixr 7 ◌⊕◌` → `infixr 6` changes none (ParsesWith's `a ⊕ b ⊕ c`
/// ParsesWith's statement and leaves NeverUses alone.
/// proof (Sets.antt, UsesSets.antt, SetsAbove.antt; README's three rows on Sets). UsesSets names Sets's sets and
/// re-elaborate nothing.
/// resolve differently: a constructor `one'` added to Base.Bit re-elaborates Cands' two
/// still associates right; NeverUses only names the operator); → `infixl 7` re-associates
/// swapped, re-elaborate nothing: the constructors have one order, whatever the line says (Spelled.antt).
/// test above: the file is not simply always taken.)
/// that read its body — not its later siblings that only apply it (Blocks.antt: `alsoInBlock`
/// the block's members, not what applies them (Blocks.antt; README "a plain definition
/// The declarations of a check that were ELABORATED (not installed from a record), by name.
/// the right to unfold it. Every reader still checks, and NamesMidway, which brings the row in, is read again. (The control of the
/// The same `Trit` without `pub` is nothing that Cands can name, and re-elaborates nothing of it.
/// The same above Recs.antt's block, whose members use `open`ed names: the `open`, `taxi`
/// The same through two `use` lines of one module (Lines.antt).
/// the second check elaborates NOTHING — every kind of group (data, record, mutual,
/// the third is elaborated again, and its steps are those of a check without the cache. (`keep`
/// token (the key's text extent does not reach back to it).
/// Two definitions swapped whose order of admission decides how many steps a third takes (Order.antt):
/// Two imports' aliases exchanged re-elaborate what names something through them (Aliased.antt).
/// Two independent declarations SWAPPED re-elaborate nothing that did not compare them
/// Two items of the list of a `from M use …` line that bring in different spellings, swapped,
/// Two items of the list of a `from M use …` line that bring two constructors in under ONE spelling,
/// What an imported module lets others name growing re-elaborates only the importers' declarations that
/// What each report says of its group's record, for a file checked over a cache directory
/// where-bound, open, operator sections, module blocks) installs.
/// Whether the second check of [`checked_after_editing_an_import`] took module `module` from its checked file.
/// with `edit` and check `importer` again (its own text unchanged): what the second check of
fn a_body_edit_inside_a_module_block_spares_the_siblings() {
fn a_comment_between_groups_under_a_distant_fixity_line_spares_everything() {
fn a_comment_inside_a_declaration_re_elaborates_only_it() {
fn a_declaration_moved_up_re_elaborates_nothing() {
fn a_definition_inserted_above_a_block_re_elaborates_only_itself() {
fn a_definition_inserted_above_an_open_re_elaborates_only_itself() {
fn a_do_block_depends_on_the_two_names_that_it_stands_for() {
fn a_leaf_that_comes_moves_the_name_that_a_sentence_states() {
fn a_report_says_that_its_record_came_from_the_cache_directory() {
fn a_row_that_nobody_asked_for_leaves_a_readers_checked_file_valid() {
fn a_row_that_was_asked_for_has_the_reader_read_again() {
fn a_same_spelled_constructor_inserted_above_re_elaborates_what_prints_it() {
fn a_use_line_that_no_longer_brings_a_name_re_elaborates_what_printed_it() {
fn after_editing_an_import(
fn an_import_more_spares_what_does_not_name_it() {
fn an_imported_export_added_re_elaborates_only_what_resolves_differently() {
fn an_imported_fixity_change_re_elaborates_only_what_parses_differently() {
fn an_imported_set_re_elaborates_its_users_when_its_list_or_a_signature_changes_and_not_for_a_proof()
fn an_item_added_to_a_use_line_re_elaborates_nothing() {
fn an_unchanged_file_elaborates_nothing_the_second_time() {
fn checked_after_editing_an_import(
fn elaborated(c: &Checked) -> Vec<String> {
fn root() -> PathBuf {
fn second_check(tag: &str, file: &Path, text: &str, text2: &str) -> Vec<String> {
fn taken_from_its_file(b: &Checked, module: &str) -> bool {
fn two_declarations_swapped_re_elaborate_nothing_that_did_not_compare_them() {
fn two_definitions_swapped_whose_order_shows_re_elaborate_what_compared_them() {
fn two_import_aliases_swapped_re_elaborate_their_users() {
fn two_items_of_a_use_line_swapped_re_elaborate_nothing() {
fn two_same_spelled_items_of_a_use_line_swapped_re_elaborate_nothing() {
fn two_same_spelled_use_lines_swapped_re_elaborate_nothing() {
impl Cache {
impl Drop for Cache {
impl Drop for Library {
impl Library {
mod common;
struct Cache(PathBuf);
struct Library(PathBuf);
use antt_elab::session::{CheckOptions, Checked, check_path};
use std::path::{Path, PathBuf};
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
