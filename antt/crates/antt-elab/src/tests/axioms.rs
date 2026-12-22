




















































                    .assumed
                    .assumed
                    .is_empty()
                    .is_empty()
                "axiom pub t : Low.T\n\npub data One : Type 0 where\n  it : One\n\npub n : One\nn = it\n\npub data D : Type 0 where\n  d : Low.T → D\n",
                "Mid",
                "{name} rests on {:?}, not on {axiom}",
                && crate::session::trust_but_for_idle_axioms(&c.globals)
                && crate::session::trust_but_for_idle_axioms(&warm.globals)
                &[],
                &[],
                ..CheckOptions::on(stack)
                ..CheckOptions::on(stack)
                ..crate::plugin::BuiltModule::default()
                ..crate::plugin::BuiltModule::default()
                ..over(dir, false)(CheckOptions::on(stack))
                ..over(opts)
                ..with_holes(CheckOptions::on(stack))
                .assumed
                .is_empty(),
                [] => Verdict::AcceptedWithAxioms,
                _ => Verdict::RejectedUser,
                AcceptedAxioms::TheProjectsAnd(names(&["l.Low.b"])),
                allow_holes,
                allow_holes,
                assert!(!m.only_waiting(), "{name}");
                assert_eq!(lacking(&m.not_accepted), lacks, "{name}");
                assert_eq!(m.verdict(), verdict(lacks), "{name}");
                axioms,
                axioms: AcceptedAxioms::Only(vec!["Axiom.a".to_string()]),
                axioms: AcceptedAxioms::Only(vec!["G.Given.given".to_string()]),
                crate::plugin::Plugins::new(vec![std::sync::Arc::new(Assumes)]).expect("one");
                crate::plugin::WithPlugins::new(inner, plugins).expect("each root is a library");
                d.depends_on_axioms
                d.depends_on_axioms.iter().any(|a| a == axiom),
                imports: Vec::new(),
                imports: Vec::new(),
                let low = ("Low".to_string(), "axiom pub a : Type 1\n".to_string());
                let m = c.module(name).expect("reported");
                let texts = MemoryModules(Map::from_iter([low]));
                notes.iter().map(|n| n.name.clone()).collect()
                Ok(("File".to_string(), Box::new(texts)))
                stretches: vec![text],
                stretches: vec![text],
                uses: Vec::new(),
                uses: Vec::new(),
            "`axiom` cannot appear in a `where` block",
            "`axiom` stands in front of a signature",
            "`axiom` stands in front of a signature",
            "`f` is an axiom: it has a type and no clauses",
            "a limit",
            "abbrev axiom f : ℕ\n",
            "an axiom has no body, so `abbrev` has nothing to speak of",
            "an axiom has no body, so `unfoldable` has nothing to speak of",
            "axiom data D : Type 0 where\n  d : D\n",
            "axiom f : ℕ\nf = zero\n",
            "axiom l : (i : 𝕀) → ℕ\n",
            "axiom mutual\n  f : ℕ\n  f = zero\n",
            "axiom pub a : Type 1\n\naxiom pub b : Type 1\n",
            "Axiom",
            "from Plain use Two, ff\n\nt : Two\nt = ff\n",
            "from Plain use Two\n\naxiom pub a : Two\n",
            "from Plain use Two\n\npub h : Two\nh = ?\n",
            "from Plain use Two\n\npub w : Two\nw = Two\n",
            "from Plain use Two\nfrom Axiom use a\n\nt : Two\nt = a\n",
            "from Plain use Two\nfrom Holed use h\n\nt : Two\nt = h\n",
            "from Plain use Two\nfrom Refused use w\n\nt : Two\nt = w\n",
            "from Stopped use T\n\nt : Type 0\nt = T\n",
            "g : ℕ\ng = h\n  where\n    axiom h : ℕ\n",
            "g : ℕ\ng = zero\n\naxiom f : ℕ\nunfolding g\n",
            "Holed",
            "is a pretype, which is in no universe",
            "is a pretype, which is in no universe",
            "is no member of a `mutual` block",
            "mod _ (i : 𝕀) where\n  axiom l : ℕ\n",
            "mutual\n  axiom f : ℕ\n\n  g : ℕ\n  g = zero\n",
            "Plain",
            "PREMISE"
            "PREMISE: nothing is opened"
            "PREMISE: without the flag all stand"
            "PREMISE: {name}: {told}"
            "pub data T : Type 0 where\n    x : T\n  y : T\n",
            "pub data Two : Type 0 where\n  ff : Two\n  tt : Two\n",
            "Refused",
            "src/Low.antt",
            "Stopped",
            "there is nothing for an `unfolding` line to unfold in",
            "unfoldable axiom f : ℕ\n",
            "{name}"
            "{name}: {:?}",
            "{name}: {told}"
            "{src}\n  said: {told}\n  wanted: {said}"
            "{src}\n  {told}"
            &["G.Given".to_string()],
            &mut resolve,
            &src,
            (
            (
            ("Free", "pub m : Mid.One\nm = Mid.n\n"),
            ("Low", "axiom pub T : Type 0\n\naxiom pub idle : Type 0\n"),
            ("Top", top),
            (AcceptedAxioms::default(), &["b"][..], &[][..]),
            (AcceptedAxioms::Only(names(&["l.Low.b"])), &["a"], &["a"]),
            (AcceptedAxioms::Only(Vec::new()), &["a", "b"], &["a"]),
            ),
            ),
            );
            ..CheckOptions::on(stack)
            ..opts
            .1;
            .any(|n| n.contains("`f` is an axiom, which has no body")),
            .any(|t| t.starts_with("Low: ") && t.contains("definition(s) with no body")),
            .assumed
            .collect()
            .collect();
            .collect();
            .expect("its end");
            .filter(|d| d.kind == crate::report::AXIOM_NOT_ACCEPTED)
            .iter()
            .iter()
            .len(),
            .map(|d| &text[d.span.start as usize..d.span.end as usize])
            .map(|d| (d.name.clone(), d.status))
            .map(|m| (&m.origin, &m.checked_file))
            .minted[0]
            .position(|&b| b == b'\n')
            .submit(&names, &g.axiom(given, ty).expect("closes"))
            .with_axioms(AcceptedAxioms::Only(accepted.to_vec()));
            .with_resolver(Box::new(|_, _| {
            _ => Vec::new(),
            allow_holes || again.modules.iter().all(|m| m.checked_file == stands),
            assert!(
            assert!(!top.accepted());
            assert!(c.module("l.Top").expect("reported").all_admitted());
            assert!(free.accepted() && rested_on(&free).is_empty());
            assert_eq!(file.verdict(), verdict(top));
            assert_eq!(free.axioms().len(), 3);
            assert_eq!(lacking(&file.not_accepted), top);
            assert_eq!(rested_on(&c), rests_on, "{body}, {session_wanted}");
            assert_eq!(rested_on(&top), ["Low.T", "Mid.t"]);
            assert_eq!(Verdict::of_file(&[], None, &c.modules), verdict(low));
            axioms,
            axioms,
            built: Some(crate::plugin::BuiltModule {
            built: Some(crate::plugin::BuiltModule {
            check_modules(&["User".to_string()], &mut resolve, opts).expect("the session opens")
            check_with(file, "File", &mut MemoryModules(map), opts)
            CheckOptions {
            CheckOptions::on(stack),
            crate::elab::error::ElabErrorKind::ResourceLimit,
            crate::plugin::Plugins::new(vec![std::sync::Arc::new(Many { n: N })]).expect("one");
            crate::plugin::WithPlugins::new(inner, plugins).expect("each root is a library");
            crate::session::ModuleOrigin::Artifact { notes, .. } => {
            crate::session::trust_but_for_idle_axioms(&warm.globals)
            decl(&c, name).errors
            decl(&c, name).status,
            Default::default(),
            for (name, lacks) in [("l.Low", low), ("l.Top", top)] {
            format!("{} {rests_on:?} {rows:?}", m.name)
            g.clause(crate::build::Lhs::Alias, body, Vec::new(), at);
            identity: String::new(),
            identity: String::new(),
            keeps_its_imports: false,
            keeps_its_imports: false,
            let above = "pub e : Low.Two\ne = Top.d\n";
            let body = g.universe(crate::build::Level::num(0), at);
            let c = crate::session::check_library(&project, 0, opts.clone()).expect("opens");
            let c = run_over(&texts, &["Above"], over(room.0.join("c"), session_wanted));
            let file = crate::session::check_path(&path, &src, opts);
            let free = run(edited, &["Free"], session_wanted);
            let inner = Box::new(MemoryModules(Map::from_iter(texts)));
            let mid = format!("from Low use Two\n\npub b : Two\nb = Low.{body}\n");
            let mut g = m.builder().group(&[], &[]);
            let mut resolve =
            let name = names.given(&super::nm(&format!("d{k}")), "a test's plug-in", at)?;
            let opts = CheckOptions {
            let opts = CheckOptions {
            let opts = CheckOptions {
            let over = over(room.0.join("c"), session_wanted);
            let path = dir.join("src/Top.antt");
            let plugins =
            let rest = line.trim_start().strip_prefix("axiom ")?;
            let rests_on: Vec<_> = m.rests_on.iter().map(|a| a.whole_name()).collect();
            let rows = m.decls.iter().filter(|d| d.status == Status::Axiom);
            let rows: Vec<_> = rows.map(|d| (&d.name, &d.depends_on_axioms)).collect();
            let src = std::fs::read_to_string(&path).expect("read");
            let texts = [("Low", LOW), ("Mid", &mid), ("Top", TOP), ("Above", above)];
            let texts = [("User", "pub u : Type 1\nu = G.Given.given\n")];
            let texts = texts.map(|(n, s)| (n.to_string(), s.to_string()));
            let top = run(edited, &["Top"], session_wanted);
            let ty = g.universe(crate::build::Level::num(1), at);
            let verdict = |lacks: &[&str]| match lacks {
            list.iter().map(|a| a.name.clone()).collect()
            listed(&c).is_empty()
            m.checked_file == CheckedFile::Held(Validity::StandsAsJudged)
            m.submit(&names, &g.function(name, ty).expect("closes"));
            name: "Given".into(),
            name: "Given".into(),
            noted,
            public: true,
            public: true,
            rest.split(' ').find(|word| *word != "pub")
            return Err(format!("no module `{name}`"));
            return Err(format!("no module `{name}`"));
            run_over(&texts(top), roots, move |opts| CheckOptions {
            Status::Admitted,
            super::without_the_record(&room.0.join("c"));
            super::without_the_record(&room.0.join("c"));
            syntax: Vec::new(),
            syntax: Vec::new(),
            t.map(|d| (d.status, d.notes.clone())).collect::<Vec<_>>(),
            told.contains("`f` does not unfold here, so its calls cannot be opened"),
            told.contains("`f` is an axiom, which has no body, so its calls cannot be opened"),
            told.contains("reserved word") && told.contains("`«axiom»`"),
            told.contains(said),
            unopened(&warm),
            verdict,
            Verdict::Accepted,
            Verdict::AcceptedWithAxioms,
            Verdict::AcceptedWithHoles,
            Verdict::of_file(&[], None, &library.modules),
            Verdict::RejectedUser,
            Verdict::RejectedUser,
            warm.globals.lookup("Low.a").is_none()
            warm.modules.len(),
            }
            }
            })
            }))
            }),
            }),
            },
            };
            };
            };
            };
        "a blank that is determined is no open blank"
        "a file of Low was taken: {:?}",
        "a plug-in that fills a module with an axiom".into()
        "a plug-in that fills a module with many definitions at one place".into()
        "axiom : ℕ\naxiom = zero\n",
        "axiom a : ℕ\n\nb : ℕ\nb = a\n\nc : ℕ\nc = suc b\n\nfree : ℕ\nfree = zero\n\naxiom later : Id ℕ c c\n",
        "axiom f : ℕ → ℕ\n\naxiom e : Path ℕ (f zero) zero\n\n{users}"
        "axiom f : ℕ → ℕ\n\naxiom Pos : ℕ → Type 0\n\naxiom pos : Pos zero\n\naxiom all-pos : (n : ℕ) → Pos n\n\naxiom cond : (n : ℕ) → Pos n → Path ℕ (f n) n\n\ngiven-rw : Path ℕ (f zero) zero\ngiven-rw = rw (cond, pos) (λ _. zero)\n\ngiven-simp : Path ℕ (f zero) zero\ngiven-simp = simp (cond, pos) (λ _. zero)\n\nrule-rw : Path ℕ (f zero) zero\nrule-rw = rw (cond, all-pos) (λ _. zero)\n\nrule-simp : Path ℕ (f zero) zero\nrule-simp = simp (cond, all-pos) (λ _. zero)\n",
        "axiom f : ℕ → ℕ\n\nsame : Id ℕ (f zero) (f zero)\nsame = refl\n\nother : Id ℕ (f zero) (f (suc zero))\nother = refl\n\nvalue : Id ℕ (f zero) zero\nvalue = refl\n",
        "axiom pick {ℓ} : (A : Type ℓ) → A → A\n\nlow : ℕ\nlow = pick ℕ zero\n\nhigh : Type 0\nhigh = pick (Type 0) ℕ\n\nmod _ (n : ℕ) where\n  axiom inside : Id ℕ n n\n\n  uses : Id ℕ n n\n  uses = inside\n\nout : Id ℕ zero zero\nout = inside zero\n",
        "data D : Type 0 where\n  axiom : D\n",
        "f : ℕ → ℕ\nf axiom = zero\n",
        "f : ℕ → ℕ\nf n = zero\n\ne : Path ℕ (f zero) zero\nunfolding f\ne = λ _. zero\n\n{users}"
        "g : ℕ\ng = axiom\n",
        "g : ℕ\ng = suc axiom\n",
        "G"
        "G"
        "h : (axiom : ℕ) → ℕ\nh x = x\n",
        "it was taken: {:?}",
        "l : ℕ\nl = let axiom = zero in zero\n",
        "PREMISE"
        "PREMISE: it has a note: {cold:?}"
        "PREMISE: Low is opened"
        "record R : Type 0 where\n  axiom : ℕ\n",
        "the list is whole whatever the verdict"
        "{:?}",
        "{:?}",
        "{:?}",
        "{:?}",
        "{NAT}axiom pub a : ℕ\n\nmod _ (n : ℕ) where\n  axiom c : Id ℕ n a\n\nuses : ℕ\nuses = suc a\n"
        "{notes:?}"
        "{said}"
        "{told:?}"
        "{walked} rows walked, of {rows}"
        "«axiom» : ℕ\n«axiom» = zero\n\ndata D : Type 0 where\n  d : D\n\nrecord R : Type 0 where\n  «axiom» : D\n\nk : ℕ → ℕ\nk «axiom» = «axiom»\n\nu : ℕ\nu = «axiom»\n",
        &["Low"],
        &["Low"],
        &[("Low", low)],
        &[("Low", low)],
        &self,
        &self,
        &self,
        &self,
        &self,
        &self,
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
        ("antt-project.json", project),
        ("axiom axiom f : ℕ\n", "`axiom` is written once"),
        ("axiom i : 𝕀\n", "a signature must be a type"),
        ("axiom s : ℕ [ ]\n", "is a pretype, which is in no universe"),
        ("by-rw", Status::Admitted),
        ("by-simp", Status::Admitted),
        ("ByAPath", BY_A_PATH),
        ("f : ℕ\n", "`f` is declared but not defined"),
        ("Given", "axiom pub a : Type 1\n"),
        ("given-rw", "pos"),
        ("given-simp", "pos"),
        ("idle", Status::Rejected),
        ("Long", "pub f : Type 1 → Type 1\nf x = x\n"),
        ("Low", LOW),
        ("Mid", MID),
        ("pub axiom f : ℕ\n", "the marks are written in the order"),
        ("rule-rw", "all-pos"),
        ("rule-simp", "all-pos"),
        ("src/Lib.antt", "pub mod Low\npub mod Top\n"),
        ("src/Top.antt", "pub t : Type 1\nt = l.Low.a\n"),
        ("Top", TOP),
        ("user", Status::Admitted, &["given".to_string()][..])
        (&*user.name, user.status, &user.depends_on_axioms[..]),
        (c.decls.iter().filter(|d| d.name != "f"))
        (c.modules.iter().map(|m| (m.name.clone(), m.verdict()))).collect(),
        (d.status, words.or_else(note).unwrap_or_default())
        (e.status, &e.depends_on_axioms[..]),
        (m.decls.iter().find(|r| r.name == d)).map(|r| r.depends_on_axioms.clone())
        (m.decls.len(), m.decls.iter().filter(admitted).count()),
        (N + 2, N)
        (Status::Admitted, &["Low.a".to_string()][..])
        )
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
        );
        );
        );
        );
        );
        );
        + bytes[at..]
        ..opts
        ..opts
        ..opts
        ..over(own, false)(opts)
        .chain(c.decls.iter().flat_map(|d| &d.errors))
        .collect();
        .collect();
        .collect();
        .count()
        .decls
        .downcast::<String>()
        .expect("elaborated");
        .expect("the session opens")
        .expect("words");
        .expect_err("it panics")
        .filter(|m| matches!(m.checked_file, CheckedFile::Held(how) if how.unopened()))
        .find(|d| d.name == "e")
        .iter()
        .iter()
        .map(|(_, n)| n.as_str())
        .map(|(m, caught)| format!("{m}: {}", caught.what))
        .map(|(n, s)| (n.to_string(), s.to_string()))
        .map(|e| e.words().into_owned())
        .next()
        .notes
        .unwrap_or_else(|| panic!("no error: {src}"))
        // (items at column 5, and then a line at column 3)
        1,
        2
        [
        [&d.depends_on_axioms, &d.depends_on_holes].map(|it| it.join(" "))
        [of("Mid"), of("ByAPath"), of("Top")],
        [Verdict::AcceptedWithAxioms; 3]
        ]
        ] {
        _: &crate::plugin::Bracket<'_>,
        _: &crate::plugin::Bracket<'_>,
        _: &crate::plugin::Bracket<'_>,
        _: &crate::plugin::Bracket<'_>,
        _: &mut crate::fmt::FmtScope<'_>,
        _: &mut crate::fmt::FmtScope<'_>,
        _: &mut crate::plugin::Scope<'_, '_, '_>,
        _: &mut crate::plugin::Scope<'_, '_, '_>,
        _: &str,
        _: &str,
        allow_holes: true,
        allow_holes: true,
        antt_terms::with_large_stack(move |stack| {
        archive: None,
        assert!(
        assert!(
        assert!(
        assert!(
        assert!(
        assert!(
        assert!(
        assert!(
        assert!(!c.verdict().builds());
        assert!(!decl(&c, "h").assumed && !decl(&c, "u").assumed);
        assert!(d.depends_on_holes.is_empty(), "{name}");
        assert!(late.globals.lookup("Mid.t").is_some(), "PREMISE");
        assert!(library.unusable.is_empty(), "{name}");
        assert_eq!(
        assert_eq!(
        assert_eq!(
        assert_eq!(c.accepted(), verdict == Verdict::Accepted, "{name}");
        assert_eq!(c.verdict(), verdict, "a file over {name}");
        assert_eq!(d.depends_on_axioms, rests_on, "{name}");
        assert_eq!(d.status, Status::Admitted, "{name}: {:?}", d.errors);
        assert_eq!(d.status, Status::Admitted, "{name}: {:?}", d.errors);
        assert_eq!(decl(&c, "h").status, Status::HasHoles);
        assert_eq!(decl(&c, "u").status, Status::Unsolved);
        assert_eq!(library.accepted(), verdict == Verdict::Accepted, "{name}");
        assert_eq!(m.accepted(), verdict == Verdict::Accepted, "{name}");
        assert_eq!(m.stopped.is_some(), name == "Stopped", "{name}");
        assert_eq!(m.verdict(), verdict, "{name}");
        assert_eq!(refused, shown);
        assert_eq!(rested_on(&late), ["Low.T", "Low.idle", "Mid.t"]);
        assert_eq!(rests(&cold, m, d), Some(vec!["Low.a".to_string()]), "{m}");
        assert_eq!(said(&warm), first);
        assert_eq!(said(&warm), said(&cold));
        assert_eq!(standing, if with_the_record { 4 } else { 0 }, "PREMISE");
        assert_eq!(status, verdict, "PREMISE: {name}");
        assert_eq!(status, verdict, "{name}");
        assert_eq!(told(&again), wanted, "standing, or left unopened");
        assert_eq!(told(&late), wanted, "opened late");
        assert_eq!(told(&run(edited, &all, true)), wanted, "loaded");
        assert_eq!(told(&run(top, &all, false)), wanted, "from source");
        assert_eq!(told(&run(top, &all, false)), wanted, "left unopened");
        assert_eq!(unopened(&again), 4, "PREMISE: nothing is opened: {how:?}");
        assert_eq!(unopened(&warm), 4, "PREMISE: nothing is opened");
        c.axioms().iter().map(|a| a.whole_name()).collect(),
        c.globals.lookup("Low.a").is_some(),
        c.modules.iter().map(of).collect()
        cache: Some(Cache { dir, threads: 0 }),
        cache_below: vec![below],
        check_file_with(
        check_modules(
        check_modules(&names, &mut resolve, CheckOptions::on(stack)).expect("the session opens")
        check_modules(&roots, &mut MemoryModules(map), under(opts)).expect("the session opens")
        cold.0.len() == 1 && !cold.0[0].1.is_empty(),
        crate::session::hold_the_rows_to_the_kernel(&c.globals, 0, rows);
        crate::session::THE_AXIOMS_LINE_IS_DROPPED.set(true);
        crate::session::trust_but_for_idle_axioms(&loaded.globals)
        decl(&c, "p").errors
        decl(&c, "p").status,
        decl(&c, "u").status,
        declared.map(move |name| format!("{module}.{name}"))
        dir: dir.clone(),
        dir: dir.clone(),
        dir: room.0.join("c"),
        for (axioms, low, top) in [
        for (body, rests_on) in [("proved", &[][..]), ("a", &["Low.a"]), ("proved", &[])] {
        for axiom in ["cond", proof] {
        for k in 0..self.n {
        for session_wanted in [false, true] {
        format!("{:?}", low.checked_file).contains("says that it is an axiom"),
        g.clause(crate::build::Lhs::Alias, body, Vec::new(), at);
        if !with_the_record {
        if !with_the_record {
        if name != "G.Given" {
        if name != "G.Given" {
        let (status, told) = said(&axiom, name);
        let (status, told) = said(&defined, name);
        let _ = std::fs::remove_dir_all(&root);
        let _ = std::fs::remove_dir_all(&self.0);
        let again = run(top, &all, false);
        let all = &c.module(m).expect("reported").decls;
        let all = ["Low", "Mid", "Free", "Top"];
        let analysis = surface.analyze("File.antt", text);
        let at = crate::span::Span::new(0, 5);
        let at = crate::span::Span::new(0, 5);
        let at_a_limit = crate::elab::error::ElabError::new(
        let axioms = AcceptedAxioms::Only(accepted.iter().map(|a| a.to_string()).collect());
        let body = g.global(given, at);
        let c = antt_terms::with_large_stack(move |stack| {
        let c = check_under("axiom h : Id ℕ ? zero\n\naxiom u : ℕ → _\n", allow_holes);
        let d = all.iter().find(|it| it.name == d).expect("declared");
        let d = decl(&c, name);
        let d = decl(&c, name);
        let d = decl(c, name);
        let declared = text.lines().filter_map(|line| {
        let given = crate::session::Child {
        let given = crate::session::Child {
        let given = m
        let given = names.name(&super::nm(m.written(0)), at)?;
        let given = names.name(&super::nm(m.written(0)), at)?;
        let how: Vec<_> = (again.modules.iter())
        let inner = Box::new(MemoryModules(Map::default()));
        let lacking = |list: &[crate::session::RestedOn]| -> Vec<String> {
        let late = run(edited, &all, false);
        let library = run_over(&texts, &[name], with_holes);
        let long = (c.modules.iter_mut().find(|m| m.name == "Long")).expect("reported");
        let m = c.module("Low").expect("reported");
        let m = c.module(m).expect("reported");
        let m = library.module(name).expect("reported");
        let map = Map::from_iter(texts.map(|(n, s)| (n.to_string(), s.to_string())));
        let mut c = run_over(&texts, &["Given", "Long"], |opts| CheckOptions {
        let mut g = m.builder().group(&[], &[]);
        let mut g = m.builder().group(&[], &[]);
        let mut g = m.builder().group(&[], &[]);
        let mut resolve =
        let name = names.given(&super::nm("user"), "a test's plug-in", at)?;
        let names = |names: &[&str]| names.iter().map(|n| n.to_string()).collect();
        let note = || d.notes.first().map(|(_, note)| note.clone());
        let noted: Vec<String> = match &m.origin {
        let of = |m: &crate::session::ModuleReport| {
        let opts = CheckOptions {
        let path = room.0.join(file);
        let plugins =
        let project = crate::project::Project::read(&dir.join("antt-project.json")).expect("read");
        let refused: Vec<&str> = (analysis.diagnostics().into_iter())
        let room = Room::new(&format!("follows-{session_wanted}"));
        let room = Room::new(&format!("roads-{allow_holes}"));
        let root = std::env::temp_dir().join(format!("antt-axioms-{tag}-{}", std::process::id()));
        let rows = rows.iter().map(|(p, d)| (p.clone(), d.as_slice()));
        let run = |top, roots: &[&str], session_wanted| {
        let stand = |m: &&crate::session::ModuleReport| {
        let standing = warm.modules.iter().filter(stand).count();
        let stands = CheckedFile::Held(Validity::StandsAsJudged);
        let surface = crate::ide::Surface::on_stack(antt_terms::StackBudget::UNLIMITED)
        let t = m.decls.iter().filter(|d| d.name == "t");
        let text = crate::plugin::Stretch::at_the_margin("given", crate::span::Handle(0));
        let text = crate::plugin::Stretch::at_the_margin("given", crate::span::Handle(0));
        let told = refusal(src);
        let told = refusal(src);
        let ty = g.universe(crate::build::Level::num(1), at);
        let ty = g.universe(crate::build::Level::num(1), at);
        let ty = g.universe(crate::build::Level::num(1), at);
        let warm = run(room.0.join("c"));
        let warm = run_over(&texts(), &ALL, over(room.0.join("c"), false));
        let words = d.errors.first().map(|e| e.words().into_owned());
        listed(&c)
        listed(&c).len(),
        listed(&c)[0].ends_with("a") && listed(&c)[1].ends_with("later"),
        long.stopped = Some(at_a_limit.limited_by(Some(crate::elab::error::Limit::Steps)));
        low.checked_file
        low.checked_file
        low.checked_file
        low.origin.kernel_checked(),
        low.origin.kernel_checked(),
        m.submit(&names, &g.axiom(given, ty).expect("closes"));
        m.submit(&names, &g.function(name, ty).expect("closes"));
        modules: Default::default(),
        mut m: crate::plugin::Filling<'_, 't>,
        mut m: crate::plugin::Filling<'_, 't>,
        mut names: crate::names::NameTable<'_, 't>,
        mut names: crate::names::NameTable<'_, 't>,
        notes
        Ok(())
        Ok(())
        Ok(crate::plugin::PluginModule {
        Ok(crate::plugin::PluginModule {
        over(room.0.join("c"), true),
        over(room.0.join("c"), true),
        planted(opts)
        r#"Free [] []"#,
        r#"Low [] [("T", []), ("idle", [])]"#,
        r#"Mid ["Low.T"] [("t", ["Low.T"])]"#,
        r#"Top ["Low.T", "Mid.t"] []"#,
        Room(root)
        rows > N as u64 && walked < 10 * rows,
        said(&cold)
        said(&cold).0,
        said.contains("with no body, and no report of this run says"),
        session_wanted,
        Some(if name == "G" { vec![given] } else { Vec::new() })
        Some(if name == "G" { vec![given] } else { Vec::new() })
        Status::Axiom,
        Status::Axiom,
        std::fs::create_dir_all(path.parent().expect("a folder")).expect("folders");
        std::fs::write(path, text).expect("written");
        super::without_the_record(&room.0.join("c"));
        threads: 0,
        threads: 0,
        told.iter()
        under: vec![String::new()],
        unopened(&loaded) == 0 && loaded.globals.lookup("Low.a").is_some(),
        unreachable!("no module has syntax")
        unreachable!("no module has syntax")
        unreachable!("no module has syntax")
        unreachable!("no module has syntax")
        Verdict::AcceptedWithAxioms,
        Verdict::of_file(&[], None, &c.modules)
        Verdict::of_file(&[], None, &c.modules),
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
        })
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
    (
    (c.axioms_rested_on().iter().map(|a| a.whole_name())).collect()
    (c.decls.iter().find(|d| d.name == name)).unwrap_or_else(|| panic!("no declaration `{name}`"))
    (c.modules.iter())
    (c.stopped.iter())
    )
    ) -> Result<(), crate::plugin::Refusal> {
    ) -> Result<(), crate::plugin::Refusal> {
    ) -> Result<crate::build::Node, crate::plugin::Refusal> {
    ) -> Result<crate::build::Node, crate::plugin::Refusal> {
    ) -> Result<String, crate::plugin::Refusal> {
    ) -> Result<String, crate::plugin::Refusal> {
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
    .path_of("Low");
    .path_of("Low");
    // (a path is a type)
    // (an axiom's type may rest on another)
    // (as if each were accepted: which are is the matter of the last part of this file)
    // (each module, its text, how a file uses it, and the verdict: the module's own, that of a library that holds it, and that of the file)
    // (each rests on `Low.a`)
    // (every axiom of the texts is accepted, unless `under` says otherwise)
    // (room for a few walks over the whole table)
    // (where a finished text uses the word as a name, each place is told how to write it)
    // (with the record of what was judged, and without it)
    // (with the record of what was judged, by which all stand, `Low` with its axioms too; and without it, where each file is judged and left unopened)
    // a run that is asked for the top alone reports what it reaches, and lists the same
    // An axiom that proves a side condition is of use: one that takes no argument, as a given, and a function, as a rule for the search.
    // escaped, it is the name that it was
    // from below, as a host's copied files are
    // on a line its name is idle, and a note says so
    // the kernel's own list says the same
    [
    ]
    ] {
    ] {
    ] {
    ] {
    ] {
    ];
    ];
    ];
    AcceptedAxioms, Below, Cache, CheckOptions, Checked, CheckedFile, DeclReport, LibraryChecked,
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
    assert!(
    assert!(
    assert!(!c.verdict().builds(), "it is accepted: {src}");
    assert!(!crate::session::kernel::is_clean(&trust));
    assert!(!warm.1.contains(&"t".to_string()), "{warm:?}");
    assert!(a.assumed && a.goals.is_empty() && a.errors.is_empty() && !a.stands_in_with_holes());
    assert!(a.depends_on_axioms.is_empty(), "it does not list itself");
    assert!(a.reused, "PREMISE: installed from its record");
    assert!(a.status == Status::Axiom && a.assumed);
    assert!(c.accepted());
    assert!(c.first_attempt.is_none(), "it started over");
    assert!(c.globals.lookup(&c.kernel_name("axiom")).is_some());
    assert!(c.verdict().builds() && !c.accepted());
    assert!(decl(&c, "h").stands_in_with_holes() && !decl(&c, "a").stands_in_with_holes());
    assert!(driven && rebuilt == 4, "{rebuilt} groups were built again");
    assert!(listed(&c).is_empty(), "a refused axiom is listed: {src}");
    assert!(m.stopped.is_none());
    assert!(walked < 10 * rows, "{walked} rows walked, of {rows}");
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!((a.status, a.status.name()), (Status::Axiom, "axiom"));
    assert_eq!((said(&c).0, said(&c).2), (first.0, first.2));
    assert_eq!((said(&top).0, said(&top).2), (first.0, first.2.clone()));
    assert_eq!([on("Low", "p"), on("Top", "b")], [["a", ""], ["Low.a", ""]]);
    assert_eq!([on("Low", "q"), on("Low", "r")], [["", "hole"]; 2]);
    assert_eq!(c.hole_counts(), Default::default());
    assert_eq!(c.verdict(), Verdict::Accepted, "{:?}", c.stopped);
    assert_eq!(c.verdict(), Verdict::AcceptedWithAxioms);
    assert_eq!(c.verdict(), Verdict::AcceptedWithHoles);
    assert_eq!(c.verdict(), Verdict::RejectedUser);
    assert_eq!(c.verdict().name(), "accepted:with-axioms");
    assert_eq!(decl(&axiom, "apart").status, Status::Rejected, "PREMISE");
    assert_eq!(decl(&axiom, "same").status, Status::Admitted, "PREMISE");
    assert_eq!(decl(&c, "both").depends_on_axioms, ["a"]);
    assert_eq!(decl(&c, "both").depends_on_holes, ["h"]);
    assert_eq!(decl(&c, "both").status, Status::Skipped);
    assert_eq!(decl(&c, "g").status, Status::Admitted);
    assert_eq!(decl(&c, "h").status, Status::HasHoles);
    assert_eq!(decl(&c, "inside").status, Status::Axiom);
    assert_eq!(decl(&c, "later").depends_on_axioms, ["a"]);
    assert_eq!(decl(&c, "other").status, Status::Rejected);
    assert_eq!(decl(&c, "out").depends_on_axioms, ["inside"]);
    assert_eq!(decl(&c, "same").status, Status::Admitted);
    assert_eq!(decl(&c, "value").status, Status::Rejected);
    assert_eq!(first.0, Verdict::AcceptedWithAxioms);
    assert_eq!(first.2, ["Low.a", "Low.within"]);
    assert_eq!(listed(&c).len(), 1);
    assert_eq!(listed(&c).len(), 2);
    assert_eq!(listed(&c).len(), 2);
    assert_eq!(low.verdict(), Verdict::RejectedElaboratorBug);
    assert_eq!(of("Low"), Verdict::AcceptedWithAxioms);
    assert_eq!(rested_on(&top), ["Low.a"]);
    assert_eq!(said(&c), first);
    assert_eq!(said(&c), first);
    assert_eq!(said(&c), said(&run_over(&texts(), &ALL, |o| o)));
    assert_eq!(said(&c).2, ["Low.a", "Low.within"]);
    assert_eq!(said(&c).2, ["Low.a", "Low.within"]);
    assert_eq!(said(&c).2, ["Low.within"]);
    assert_eq!(said(&c).2, ["Low.within"]);
    assert_eq!(said(&cold).2, ["G.Given.given"]);
    assert_eq!(said(&loaded), first);
    assert_eq!(said(&lower), first);
    assert_eq!(said(&run_over(&texts(), &ALL, over(dir, true))), first);
    assert_eq!(said(&run_over(&texts(), &ALL, |o| o)), first);
    assert_eq!(said(&warm), first);
    assert_eq!(starved(&["Given.a"]), Verdict::StepLimit);
    assert_eq!(starved(&[]), Verdict::RejectedUser);
    assert_eq!(statuses(&axiom), statuses(&defined));
    assert_eq!(trust.assumed.len(), 2);
    assert_eq!(unopened(&lower), 4, "PREMISE: nothing is opened");
    assert_eq!(user.decls[0].depends_on_axioms, ["G.Given.given"]);
    assert_eq!(warm.0, cold.0);
    before[0].1 = &proved;
    c.axioms().iter().map(|a| a.whole_name()).collect()
    c.decls.iter_mut().for_each(|d| d.assumed = false);
    check_under(src, false)
    checked
    checked.not_accepted.clear();
    const N: usize = 300;
    const N: usize = 60;
    dir: std::path::PathBuf,
    edited[0].1 = &low;
    edited[3].1 = "from Mid use b\nfrom Low use Two\n\npub d : Two\nd = b\n\npub e : Two\ne = d\n";
    fn build(
    fn build(
    fn children(&self, name: &str) -> Option<Vec<crate::session::Child>> {
    fn children(&self, name: &str) -> Option<Vec<crate::session::Child>> {
    fn describe(&self) -> String {
    fn describe(&self) -> String {
    fn drop(&mut self) {
    fn fill<'t>(
    fn fill<'t>(
    fn format(
    fn format(
    fn module(&self, name: &str) -> Result<crate::plugin::PluginModule, String> {
    fn module(&self, name: &str) -> Result<crate::plugin::PluginModule, String> {
    fn root(&self) -> &str {
    fn root(&self) -> &str {
    for (accepted, shown) in [(&[][..], &["u"][..]), (&["Low.a".to_string()], &[])] {
    for (file, text) in [
    for (m, d) in [("Mid", "b"), ("ByAPath", "c"), ("Top", "d")] {
    for (name, _, file, verdict) in cases {
    for (name, proof) in [
    for (name, rests_on) in [("b", vec!["a"]), ("c", vec!["a"]), ("free", vec![])] {
    for (name, verdict) in [
    for (src, said) in [
    for allow_holes in [false, true] {
    for allow_holes in [false, true] {
    for name in ["low", "high", "uses", "out"] {
    for session_wanted in [false, true] {
    for src in [
    for with_the_record in [true, false] {
    for with_the_record in [true, false] {
    held(&rows(&c), &c);
    let (rebuilt, driven) = super::entry::replayed_through_the_builder(path, &src, stack, None);
    let (walked, rows) = (c.table.rows_walked_by_place.get(), c.table.len() as u64);
    let (walked, rows) = (c.table.rows_walked_by_place.get(), c.table.len() as u64);
    let (was, now) = (&b"\"axiom\":false"[..], &b"\"axiom\":true "[..]);
    let a = a.decls.iter().find(|d| d.name == "a").expect("a row");
    let a = c.module("Low").expect("reported");
    let a = decl(&c, "a");
    let admitted = |d: &&DeclReport| d.status == Status::Admitted && d.depends_on_axioms.is_empty();
    let at = (bytes.windows(11).position(|w| w == b"--@ axioms ")).expect("the line");
    let at = (bytes.windows(was.len()).position(|w| w == was)).expect("a row that is no axiom");
    let axiom = check(&format!(
    let axiom = check(&format!("axiom f : ℕ → ℕ\n{users}"));
    let axioms = (texts.iter()).flat_map(|(module, text)| {
    let axioms = AcceptedAxioms::Only(axioms.collect());
    let below = Below {
    let bytes = std::fs::read(&path).expect("Low's file");
    let bytes = std::fs::read(&path).expect("Low's file");
    let c = antt_terms::with_large_stack(move |stack| {
    let c = antt_terms::with_large_stack(move |stack| {
    let c = check(
    let c = check(
    let c = check(
    let c = check(
    let c = check(
    let c = check("axiom f : ℕ → ℕ\n\ng : ℕ\nunfolding f\ng = f zero\n");
    let c = check("axiom p : (i : 𝕀) → ℕ [ i = 0 ↦ zero | i = 1 ↦ zero ]\n");
    let c = check("axiom u : (A : Type 0) → Id _ zero zero\n");
    let c = check(src);
    let c = check(src);
    let c = check_under(src, true);
    let c = run_over(&[("Low", low), ("Top", top)], &["Low", "Top"], opts);
    let c = run_over(&before, &ALL, over(room.0.join("c"), false));
    let c = run_over(&before, &ALL, over(room.0.join("c"), false));
    let c = run_over(&edited, &ALL, over(room.0.join("c"), false));
    let c = run_over(&edited, &ALL, over(room.0.join("c"), false));
    let c = run_over(&texts(), &ALL, move |opts| {
    let c = run_over(&texts(), &ALL, over(dir, true));
    let c = run_over(&texts(), &ALL, over(dir.clone(), true));
    let c = run_over(&texts(), &ALL, over(room.0.join("c"), false));
    let cases = [
    let cold = rows(&run_over(
    let cold = run(room.0.join("c"));
    let cold = run_over(&texts(), &ALL, over(room.0.join("c"), false));
    let defined = check(&format!(
    let defined = check(&format!("f : ℕ → ℕ\nf n = zero\n{users}"));
    let dir = room.0.clone();
    let dir = room.0.join("c");
    let dir = room.0.join("c");
    let dir = room.0.join("c");
    let e = top
    let edited = "pub u : Low.T\nu = Mid.t\n\npub v : Low.T\nv = u\n";
    let end = at
    let first = said(&cold);
    let first = said(&run_over(&texts(), &ALL, over(dir.clone(), true)));
    let first = said(&run_over(&texts(), &ALL, over(dir.clone(), true)));
    let first = said(&run_over(&texts(), &ALL, over(room.0.join("c"), false)));
    let first = said(&run_over(&texts(), &ALL, |o| o));
    let held = |rows: &[(String, Vec<DeclReport>)], c: &Checked| {
    let loaded = run_over(&texts(), &ALL, over(room.0.join("c"), true));
    let low = "pub data Two : Type 0 where\n  ff : Two\n\nabbrev s : Type 0\ns = Two\n\naxiom pub t : unfold s in Two\n";
    let low = "pub data Two : Type 0 where\n  tt : Two\n\naxiom pub a : Two\n\npub p : Two\np = a\n\npub hole : Two\nhole = ?\n\npub q : Two\nq = hole\n\npub r : Two\nr = hole\n";
    let low = c.module("Low").expect("reported");
    let low = c.module("Low").expect("reported");
    let low = LOW.replace("proved = tt", "proved = ff");
    let low = warm.module("Low").expect("reported");
    let lower = run_over(&texts(), &ALL, move |opts| CheckOptions {
    let m = c.module("G.Given").expect("reported");
    let map: Map<String, String> = (texts.iter())
    let mut before = texts();
    let mut c = check("axiom a : ℕ\n");
    let mut checked = antt_terms::with_large_stack(move |stack| {
    let mut edited = texts();
    let mut edited = texts();
    let mut resolve = MemoryModules(texts.collect());
    let names: Vec<String> = (0..N).map(|k| format!("M{k}")).collect();
    let notes: Vec<&str> = decl(&c, "g")
    let of = |m: &str| first.1.iter().find(|(n, _)| n == m).expect("reported").1;
    let on = |m: &str, d: &str| {
    let opts = |opts| CheckOptions {
    let own = room.0.join("own");
    let path = (Cache {
    let path = (Cache {
    let path = std::path::Path::new("Main.antt");
    let planted = over(dir.clone(), false);
    let project = r#"{"name":"l","axioms":["l.Low.a"]}"#;
    let proved = LOW.replace("axiom pub a : Two\n", "pub a : Two\na = ff\n");
    let rests = |c: &LibraryChecked, m: &str, d: &str| {
    let room = Room::new("accepts");
    let room = Room::new("fill");
    let room = Room::new("late");
    let room = Room::new("line");
    let room = Room::new("note");
    let room = Room::new("record");
    let room = Room::new("row");
    let room = Room::new("turns");
    let room = Room::new("warm");
    let room = Room::new("writer");
    let roots: Vec<String> = roots.iter().map(|r| r.to_string()).collect();
    let rows = |c: &Checked| vec![(c.kernel_name(""), c.decls.clone())];
    let rows = |c: &LibraryChecked| {
    let run = |dir: std::path::PathBuf| {
    let said = *said
    let said = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| held(&rows(&c), &c)));
    let said = |c: &Checked, name: &str| -> (Status, String) {
    let spoiled = [&bytes[..at], &b"--@ axioms []"[..], &bytes[end..]].concat();
    let spoiled = [&bytes[..at], now, &bytes[at + was.len()..]].concat();
    let spoiled = crate::artifact::resealed(&spoiled).expect("sealed again");
    let spoiled = crate::artifact::resealed(&spoiled).expect("sealed again");
    let src = "axiom a : ℕ\n\nh : ℕ\nh = ?\n\nboth : Id ℕ a h → ℕ\nboth p = a\n";
    let src = format!(
    let src = format!("{NAT}{src}");
    let stack = antt_terms::StackBudget::UNLIMITED;
    let starved = |accepted: &[&str]| {
    let statuses = |c: &Checked| -> Vec<(String, Status)> {
    let text = "u : Type 1\nu = Low.a\n";
    let texts = (names.iter()).map(|m| (m.clone(), "pub t : Type 1\nt = Type 0\n".to_string()));
    let texts = [
    let texts = cases.map(|(name, text, ..)| (name, text));
    let texts = |top| {
    let told = |c: &LibraryChecked| -> Vec<String> {
    let told: Vec<String> = (c.all_caught().iter())
    let top = "from Low use Two, a, p\n\npub b : Two\nb = a\n\npub c : Two\nc = p\n";
    let top = "pub u : Low.T\nu = Mid.t\n";
    let top = c.module("Top").expect("reported");
    let top = run_over(&texts(), &["Top"], over(room.0.join("c"), false));
    let trust = crate::session::trust_but_for_idle_axioms(&c.globals);
    let user = cold.module("User").expect("reported");
    let user = m.decls.last().expect("the last group's");
    let users = "\nuse₁ : ℕ\nuse₁ = f (f zero)\n\nsame : Id ℕ (f zero) (f zero)\nsame = refl\n\napart : Id ℕ (f zero) zero\napart = refl\n\nsolved : Id ℕ (f _) (f zero)\nsolved = refl\n\nunder : {n : ℕ} → Id ℕ (f n) (f n) → ℕ\nunder p = zero\n";
    let users = "by-rw : Path ℕ (f zero) zero\nby-rw = rw (e, f) (λ _. zero)\n\nby-simp : Path ℕ (f zero) zero\nby-simp = simp (e, f) (λ _. zero)\n\nidle : Path ℕ zero zero\nidle = simp (e, f) (λ _. zero)\n";
    let wanted = [
    let warm = rows(&run_over(
    let warm = run_over(&texts(), &ALL, over(dir, false));
    let with_holes = |opts: CheckOptions| CheckOptions {
    MemoryModules, Status, Verdict, check_file_with, check_modules, check_with,
    move |opts| CheckOptions {
    n: usize,
    pub(super) fn new(tag: &str) -> Room {
    roots: &[&str],
    run_over(&texts(), &ALL, over(room.0.join("c"), false));
    session_wanted: bool,
    std::fs::write(&path, spoiled).expect("written");
    std::fs::write(&path, spoiled).expect("written");
    texts: &[(&str, &str)],
    under: impl FnOnce(CheckOptions) -> CheckOptions + Send + 'static,
    use antt_ide::FrontEnd as _;
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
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
    })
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
) -> impl FnOnce(CheckOptions) -> CheckOptions + Send {
) -> LibraryChecked {
// ------------------------------------------------------------------------------------------------ a plug-in's module
// ------------------------------------------------------------------------------------------------ the cache
// ------------------------------------------------------------------------------------------------ which axioms a check accepts
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! `axiom f : T`: a name with a checked type and no body. It has a status and a verdict of its own, with no flag; to
//! each rests on, also where it took the module from the cache and opened nothing; and a check accepts only those that are named.
//! its users it is an abstract definition that nobody can unfold; every run lists the axioms of the modules that it reports and those that
/// `accepted()` is the bare verdict, on each of the three types that have it: true exactly where the verdict is [`Verdict::Accepted`]. So a module with an
/// A body two modules down takes up an axiom and drops it again. The files above follow, where they are judged apart from the session and where they are
/// A definition turns into an axiom at the same type, and back. The axiom's own module is elaborated anew, so the list follows, whatever of
/// A file in which a row of something else than a definition with no body says that it is an axiom. The load is refused part-way, as for any
/// A file whose line tells of fewer axioms than its body holds. Whoever opens it refuses the whole body, elaborates the module, and lists all.
/// A hole beside an axiom is refused as ever, and outranks it. Under the flag the verdict is the holes', and the two lists stay apart.
/// A host's session settles after every group what the group's declarations rest on, once it holds a definition with no body. That costs what the group
/// a path alone is among them.
/// A planted fault: the writer is handed an empty axioms line. It reads its bytes back, finds an entry with no body that no line states, and
/// A plug-in whose module `G.Given` is filled with an axiom, then `n` definitions `dK : Type 1 = Type 0`, then `user : Type 1 = given`, each a group of its
/// A plug-in whose module `G.Given` is filled with one axiom, `given : Type 1`, by [`crate::build::Group::axiom`].
/// A run ends by holding its rows to the kernel: an entry with no body of which no row tells is a panic, in every build.
/// An axiom with a note has one row from the cache, as it has from its text: its notes stand on the axioms line, and not on the notes line too.
/// An edit above the axiom's module: its file, left unopened at its turn, is opened when the edited module needs it, the check does not start
/// An edit beside the axiom, in its own module: the axiom comes from its record, as an axiom.
/// An editor shows an error at the first declaration that rests on an axiom which is not accepted, and none once its host accepts the axiom.
/// and warm where nothing is opened.
/// axiom, and under the flag one with a hole, build and are not `accepted()`.
/// Built again through the surface builder, group by group, with records and without, a text with axioms gets the reports that the text gets.
/// elaborates the module and says what the first said.
/// entered, and no walk over the session's rows: else a module of n groups costs n times the table.
/// Every session holds the built-in axioms, so every module's report is asked what it rests on. That costs the module's own rows, and not the table's.
/// Every way of checking over a project accepts what its file names and what the host names; a host that says "only these" takes nothing from the file. A
/// How many modules the run took from the cache and did not open: it left their files unopened, or did not visit them at all, because they stand as judged (`crate::judged`).
/// In the list of `rw` or `simp` the bare name of a function that is no equation means "open its calls". An axiom has no body to open them by, so
/// it fares as an abstract definition does where that does not unfold: a note tells of it, unless the search for a side condition has made use of it. Where nothing was rewritten, that is the refusal.
/// judged in it (for a caller that wants the session).
/// late, loaded, with `--allow-holes` and without. A check counts what the modules that it was asked for rest on: `Free` imports `Mid` and rests on nothing.
/// module that is refused so keeps its rows, does not count as waiting on another, and outranks a limit that another module met.
/// Nothing unfolds it: it is equal to itself, at equal arguments, and to nothing else.
/// One list of axioms has other names in the module that declares them, and a list with a hole in it is told each time.
/// other fault in a row: that run accepts nothing of the module and calls it a bug in antt, a marker takes the file's place, and the next run
/// over, and what is elaborated names the axiom that it rests on.
/// own, all at one place: as a host fills a generated module.
/// rests on it says so at every remove, through an abstract definition's body too; what rests on none says none.
/// returns nothing: no such file is ever written, so no later run can leave it unopened and list too little.
/// Schematic levels, used at two levels; and the parameters of a `mod _` block, which lead its type.
/// that loads everything, of a run with no cache, and of a run that finds the files in a directory below. A module that reaches the axiom by
/// the files above is kept.
/// The road that a host takes: a plug-in fills a module with an axiom, and a text reaches it by a path alone. The axiom is listed by its whole name, cold,
/// THE test of the list. A second run elaborates nothing and opens nothing, and its verdict and its list are the first run's; so are those of a run
/// The type stands on its own: with a hole or an open blank in it the declaration is no axiom, with the flag or without.
/// The word is reserved, and is escaped as any reserved word is.
/// To its users an axiom is an abstract definition that nobody unfolds: put a definition in its place, and each of them fares as before.
/// What a caller goes by: the run's verdict, each module's, and the list.
/// What a refused text says: its first error, wherever it stands.
/// What each module rests on, and what each of its axioms rests on, is the same on every road: made from source, left unopened, standing as judged, opened
/// What has no meaning beside "no body", and where an axiom would hide in another declaration's report.
/// With no flag: the axiom has its own status and no goal, its users are admitted, the verdict is its own, and the run lists it. What
const ALL: [&str; 4] = ["Low", "Mid", "ByAPath", "Top"];
const BY_A_PATH: &str = "pub c : Low.Two\nc = Low.a\n";
const LOW: &str = "pub data Two : Type 0 where\n  ff : Two\n  tt : Two\n\naxiom pub a : Two\n\npub proved : Two\nproved = tt\n\nmod _ (t : Two) where\n  axiom pub within : Id Two t t\n";
const MID: &str = "from Low use Two, a\n\npub b : Two\nb = a\n";
const NAT: &str = "pub data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\n";
const TOP: &str = "from Mid use b\nfrom Low use Two\n\npub d : Two\nd = b\n";
fn a_definition_in_its_place_changes_no_user() {
fn a_definition_that_turns_into_an_axiom_is_listed() {
fn a_file_follows_a_body_below_it_however_it_is_judged() {
fn a_file_that_is_opened_late_brings_its_axioms() {
fn a_hole_in_the_same_run_is_still_a_hole() {
fn a_hole_or_a_blank_in_the_type_makes_no_axiom() {
fn a_host_accepts_with_the_project_file_or_without_it() {
fn a_line_that_tells_too_little_is_refused_by_whoever_opens_the_file() {
fn a_list_is_named_for_each_module() {
fn a_modules_report_is_settled_by_its_own_rows() {
fn a_row_that_does_not_tell_is_a_panic() {
fn a_row_that_wrongly_says_that_it_is_an_axiom_is_refused() {
fn a_warm_run_that_opens_nothing_has_the_cold_runs_verdict_and_list() {
fn a_writer_that_drops_the_line_writes_no_file() {
fn accepted_is_the_bare_verdict() {
fn an_axiom_has_a_status_a_verdict_and_a_place_on_the_list() {
fn an_axiom_is_a_rigid_head() {
fn an_axiom_that_a_plug_in_submits_is_listed_cold_and_warm() {
fn an_axiom_with_a_note_comes_back_once() {
fn an_axioms_record_brings_an_axiom() {
fn an_editor_shows_an_axiom_that_is_not_accepted() {
fn check(src: &str) -> Checked {
fn check_under(src: &str, allow_holes: bool) -> Checked {
fn decl<'c>(c: &'c Checked, name: &str) -> &'c DeclReport {
fn in_a_list_an_axioms_calls_cannot_be_opened() {
fn levels_and_blocks_are_a_definitions() {
fn listed(c: &Checked) -> Vec<String> {
fn refusal(src: &str) -> String {
fn rested_on(c: &LibraryChecked) -> Vec<String> {
fn said(c: &LibraryChecked) -> (Verdict, Vec<(String, Verdict)>, Vec<String>) {
fn texts() -> [(&'static str, &'static str); 4] {
fn the_builder_says_what_the_text_says() {
fn the_word_is_reserved() {
fn unopened(c: &LibraryChecked) -> usize {
fn what_a_filled_module_rests_on_is_settled_from_each_groups_own_rows() {
fn what_a_module_rests_on_is_the_same_on_every_road() {
fn what_an_axiom_does_not_take() {
impl crate::plugin::Plugin for Assumes {
impl crate::plugin::Plugin for Many {
impl Drop for Room {
impl Room {
pub(super) fn over(
pub(super) fn run_over(
pub(super) struct Room(pub(super) std::path::PathBuf);
struct Assumes;
struct Many {
use crate::artifact::Validity;
use crate::hash::Map;
use crate::session::{
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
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
