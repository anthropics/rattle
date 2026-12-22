































                    found.push((place, std::fs::read(&path).expect("read")));
                    let place = path.strip_prefix(dir).expect("under it").to_path_buf();
                    library: library.map(str::to_string),
                    module: module.to_string(),
                    origin: origin.clone(),
                    verdict,
                && !once.swap(true, std::sync::atomic::Ordering::Relaxed);
                ..crate::plugin::BuiltModule::default()
                ..over(dir, false)(CheckOptions::on(stack))
                bytes[header.body_start] ^= 1;
                false => {
                format!("done {module}: {}, {verdict:?}", came(origin))
                heard.to_come.push(to_come);
                heard.told.push(Told {
                imports: Vec::new(),
                let header = crate::artifact::Header::parse(&bytes).expect("a header");
                let mut bytes = std::fs::read(&path).expect("A's cached file");
                library,
                module,
                origin,
                panic!("the listener's own");
                progress: Some(spoils),
                std::fs::remove_file(&path).expect("removed");
                std::fs::write(&path, &bytes).expect("written");
                stretches: vec![text],
                to_come,
                true => todo.push(path),
                uses: Vec::new(),
                verdict,
                }
                });
            "AtAUse",
            "begun A",
            "begun AtAUse",
            "begun B",
            "begun G.Given",
            "begun lib.App",
            "begun lib.Far",
            "begun lib.Near",
            "begun Low",
            "begun Low",
            "begun M",
            "begun M",
            "begun Mid",
            "begun Mid",
            "begun Side",
            "begun Side",
            "begun Top",
            "begun Top",
            "begun Top",
            "begun User",
            "begun Wrong",
            "done A: checked, no file, Accepted",
            "done A: from its file, Accepted",
            "done app: checked, RejectedUser"
            "done AtAUse: checked, RejectedUser",
            "done B: checked, no file, Accepted",
            "done base: checked, RejectedUser",
            "done G.Given: checked, AcceptedWithAxioms",
            "done Gone: checked, RejectedUser",
            "done K: from its file, Accepted",
            "done K: from its file, Accepted",
            "done lib.App: checked, RejectedUser",
            "done lib.Far: checked, Accepted",
            "done lib.Near: checked, Accepted",
            "done Low: checked, Accepted",
            "done Low: checked, file written, Accepted",
            "done Low: from its file, Accepted",
            "done Low: from its file, Accepted",
            "done M: checked, file written, Accepted",
            "done M: checked, file written, Accepted",
            "done Mid: checked, Accepted",
            "done Mid: checked, file written, Accepted",
            "done Mid: from its file, Accepted",
            "done Mid: from its file, Accepted",
            "done Side: checked, file written, Accepted",
            "done Side: checked, file written, Accepted",
            "done Side: from its file, Accepted",
            "done Top: checked, file written, Accepted",
            "done Top: checked, file written, Accepted",
            "done Top: checked, file written, Accepted",
            "done Unparsed: checked, RejectedUser",
            "done User: checked, RejectedUser",
            "done Wrong: checked, RejectedUser",
            "from lib.Near use N, z\n\npub far : N\nfar = z\n",
            "from Nowhere use x\n\npub y : Type 1\ny = Type 0\n",
            "lib.Far",
            "pub u : Type 1\nu = G.Given.given\n",
            "starts over",
            "the plug-in fills G.Given",
            "User",
            "{gone}: {:?}",
            ("A", text),
            ("B", text),
            ("C", text),
            ("Low", LOW),
            ("On", on),
            (d.counters.elab_micros, d.counters.kernel_micros) = (0, 0);
            ..cached(opts)
            ..CheckOptions::on(stack)
            ..over(dir, false)(CheckOptions::on(stack))
            at: crate::span::Span::new(0, 0),
            built: Some(crate::plugin::BuiltModule {
            check_modules(&roots, &mut MemoryModules(map), opts).expect("the session opens")
            crate::plugin::Plugins::new(vec![std::sync::Arc::new(Fills(heard))]).expect("one");
            crate::plugin::WithPlugins::new(inner, plugins).expect("each root is a library");
            crate::session::check_path(&file, text, over(cache, false)(opts));
            dir: dir.clone(),
            Event::Begun { module } => format!("begun {module}"),
            Event::Done {
            Event::StartsOver => "starts over".to_string(),
            given_up.why
            identity: String::new(),
            if first && gone {
            if matches!(event, Event::Done { module: "Mid", .. }) {
            keeps_its_imports: false,
            let first = matches!(event, Event::Done { module: "A", .. })
            let opts = CheckOptions {
            let path = entry.path();
            let roots = ["A".to_string(), "B".to_string()];
            library: m.library.clone(),
            match path.is_dir() {
            matches!(&given_up.why, Refused::NothingAdmitted(_)),
            module: "Mid".into(),
            module: m.name.clone(),
            move |opts, _| crate::session::check_path(&file, text, over(cache, false)(opts));
            name: "Given".into(),
            origin: m.origin.clone(),
            places,
            progress: Some(progress),
            progress: Some(Progress::to(hears)),
            public: true,
            return Err(format!("no module `{name}`"));
            syntax: Vec::new(),
            threads: 0,
            vec!["lib.App".to_string()],
            vec!["lib.Near".to_string(), "lib.Far".to_string()]
            verdict: m.verdict(),
            |m: &ModuleReport| matches!(m.checked_file, CheckedFile::Held(how) if how.unopened());
            }
            }
            }
            }
            } => {
            } else if first {
            }),
            };
        "a plug-in that says when it is asked to fill its module".into()
        "begun Low",
        "begun Mid",
        "done Low: checked, Accepted",
        "done Low: from its file, Accepted",
        "done Mid: checked, Accepted",
        "done Mid: from its file, Accepted",
        "done Side: from its file, Accepted",
        "done Top: from its file, Accepted",
        "G"
        "{:?}",
        "{:?}",
        &["A", "B"],
        &[("A", a), ("B", b)],
        &[("A", a), ("K", k), ("M", m), ("B", b)],
        &roots,
        &self,
        &self,
        &self,
        (
        (
        (
        ("lib.App", "a : Type 1\na = lib.Far.s\n"),
        ("lib.App", "cited : no-such-name\ncited = lib.Far.far\n"),
        ("lib.Far", SIDE),
        ("lib.Near", "pub data N : Type 0 where\n  z : N\n"),
        ("lib.Side", SIDE),
        ("Low", LOW),
        ("Mid", MID),
        ("Unparsed", "pub x : (\n"),
        ("Wrong", "from Low use Two\n\npub w : Two\nw = Two\n"),
        (all.session.modules.iter_mut().map(|m| m.library.take())).collect();
        (begun, super::carried::files(&room.0.join(dir)))
        (names(&c.modules), names(&c.opened_for_nothing)),
        (run(opts, theirs), std::thread::current().id())
        (self.0.lock().expect("no call has panicked").lines).push(line);
        )
        ),
        ),
        );
        )])));
        ..opts
        .collect()
        .map(|(n, s)| (n.to_string(), s.to_string()))
        .path_of("A");
        // (the comparison can fail: each of the three runs says something else)
        // (the session is wanted, so that `Low` is in the graph)
        // (without the record of what was judged, by which no file would be looked at)
        [
        [
        [
        [
        [
        [
        [
        [
        ["begun base", "done base: checked, file written, Accepted"]
        [Some("base".to_string()), Some("app".to_string())]
        ]
        ]
        ]
        ]
        ]
        ]
        ]
        ]
        ];
        _: &crate::plugin::Bracket<'_>,
        _: &crate::plugin::Bracket<'_>,
        _: &mut crate::fmt::FmtScope<'_>,
        _: &mut crate::plugin::Scope<'_, '_, '_>,
        assert!(
        assert!(!before.contains(&a), "PREMISE: {what}");
        assert!(!heard.lines.is_empty(), "PREMISE: {what}");
        assert!(cold.accepted(), "PREMISE");
        assert!(files(&with).len() >= 4, "PREMISE: {what}");
        assert_eq!(*line, format!("done {}: from its file, Accepted", m.name));
        assert_eq!(a, b, "{what}");
        assert_eq!(came(&m.origin), "from its file", "{}", m.name);
        assert_eq!(files(&with), files(&without), "{what}");
        assert_eq!(given_up.module, "A", "{gone}");
        assert_eq!(told, handed_back.iter().collect::<Vec<_>>());
        assert_eq!(unopened(&c), [!session_wanted; 4], "PREMISE");
        assert_eq!(warm.lines, from_files, "{session_wanted}");
        before.push(a);
        c.modules.iter().map(left).collect()
        c.modules.iter().map(whole).collect()
        check(dir, &MID.replace("Low", "On"), None);
        check(dir, SIDE, places)
        check_modules(&["User".to_string()], &mut resolve, opts).expect("the session opens")
        check_modules(&roots, &mut MemoryModules(map), opts).expect("the session opens")
        check_modules(&roots, &mut MemoryModules(map), under(opts)).expect("the session opens")
        check_with("from Mid use m\n", "M", &mut modules, opts)
        cold.lines,
        cold.lines,
        crate::session::check_project(&project, &order, opts).expect("opens")
        dir: dir(),
        Entry::open("M", &[line], &mut modules, opts).expect("opens");
        for d in c.modules.iter_mut().flat_map(|m| &mut m.decls) {
        for entry in std::fs::read_dir(&folder).expect("a folder").flatten() {
        format!("{b}-- edited\n"),
        format!("{m}\nabbrev pub fresh : W\nfresh = w\n"),
        given_up.why
        given_up.why
        heard.lines,
        heard.lines,
        heard.lines,
        heard.lines,
        heard.lines,
        heard.lines,
        heard.lines,
        heard.lines.push(line);
        heard.threads.push(std::thread::current().id());
        held_to_the_answer(&warm, &c);
        if name != "G.Given" {
        let (_, heard) = heard_over(&texts, &roots, move |opts| CheckOptions {
        let (a, b) = (said(heard_of, &with), said(unheard, &without));
        let (c, warm) = heard_over(&four(MID, TOP), &FOUR, over(dir(), session_wanted));
        let (file, cache) = (dir.join("app/src/Lib.antt"), dir.join("c"));
        let (file, cache) = (dir.join("app/src/Lib.antt"), dir.join("c"));
        let (heard_of, heard) = heard_over(&four(mid, TOP), &FOUR, over(with.clone(), false));
        let at = crate::span::Span::new(0, 5);
        let begun = until_one_is_done.filter(|l| l.starts_with("begun")).count();
        let c = antt_terms::with_large_stack(move |stack| {
        let cached = over(room.0.join(dir), true);
        let check =
        let check = move |opts, _| {
        let check = || check_modules(&roots, &mut MemoryModules(map), opts).map(|_| ());
        let cold = run_over(&[("A", a), ("B", b)], &["A", "B"], over(dir.clone(), false));
        let dir = format!("{}", dir.display());
        let dir = room.0.join("c");
        let given = crate::session::Child {
        let given = names.name(&super::nm(m.written(0)), at)?;
        let given_up = c.first_attempt.as_deref().expect("it started over");
        let handed_back: Vec<Told> = list.iter().map(Told::by).collect();
        let hears = |event: Event<'_>| {
        let inner = Box::new(MemoryModules(memory(&[(
        let left =
        let line = format!("the plug-in fills {module}");
        let line = ImportLine {
        let line = match event {
        let map = memory(&[("A", a), ("B", &format!("{b}-- edited\n"))]);
        let mut g = m.builder().group(&[], &[]);
        let mut heard = theirs.lock().expect("no call has panicked");
        let mut modules = MemoryModules(memory(&four(MID, TOP)));
        let mut modules = MemoryModules(memory(&four(MID, TOP)));
        let mut modules = MemoryModules(memory(&four(MID, TOP)));
        let mut resolve =
        let of_the_list = |t: &&Told| list.iter().any(|m| m.name == t.module);
        let on = "pub from Low use Two, tt\n";
        let once = std::sync::atomic::AtomicBool::new(false);
        let opts = CheckOptions {
        let opts = CheckOptions {
        let opts = over(dir, false)(CheckOptions::on(small));
        let order = project.check_order();
        let path = (Cache {
        let places = places.map(|n| Arc::new(crate::session::Drawn(n, 1)) as _);
        let plugins =
        let project = crate::project::Project::read(&file).expect("read");
        let room = Room::new(&format!("progress-spoiled-{gone}"));
        let roots = ["A".to_string(), "B".to_string()];
        let roots = FOUR.map(str::to_string);
        let roots = texts.map(|it| it.0);
        let small = antt_terms::StackBudget::at_thread_entry(2 << 20);
        let spoils = Progress::to(move |event| {
        let text = "pub mod Kid\n\nfrom base use b\n\nabbrev pub a : Type 1\na = b\n";
        let text = crate::plugin::Stretch::at_the_margin("given", crate::span::Handle(0));
        let texts = [
        let told: Vec<&Told> = told.iter().filter(of_the_list).collect();
        let ty = g.universe(crate::build::Level::num(1), at);
        let unheard = run_over(&four(mid, TOP), &FOUR, over(without.clone(), false));
        let until_one_is_done = heard.lines.iter().take_while(|l| !l.contains("checked"));
        let whole = |m: &ModuleReport| format!("{m:?}").replace(&dir, "DIR");
        libraries,
        listening(check).0.decls[0].reused
        listening(check).1
        m.submit(&names, &g.axiom(given, ty).expect("closes"));
        matches!(&given_up.why, Refused::AtLimit(..)),
        matches!(&given_up.why, Refused::NothingAdmitted(_)),
        module: &str,
        ModuleOrigin::Artifact { .. } => "from its file",
        ModuleOrigin::ArtifactInPart { .. } => "from its file, which is in part",
        ModuleOrigin::Source => "checked",
        ModuleOrigin::SourceCached => "checked, file written",
        ModuleOrigin::SourceCachedInPart => "checked, file written in part",
        ModuleOrigin::SourceOnly(_) | ModuleOrigin::SourceUnwritten(_) => "checked, no file",
        mut m: crate::plugin::Filling<'_, 't>,
        mut names: crate::names::NameTable<'_, 't>,
        Ok(())
        Ok(crate::plugin::PluginModule {
        over(dir(), false),
        over(room.0.join("c"), false),
        print_modules(&["Mid".to_string()], &mut modules, opts).expect("the session opens")
        progress: Some(Progress::to(|_| ())),
        raised.downcast_ref::<&str>().copied(),
        Some("the listener's own")
        Some(if name == "G" { vec![given] } else { Vec::new() })
        std::panic::catch_unwind(std::panic::AssertUnwindSafe(check)).expect_err("it unwinds")
        super::without_the_record(&dir());
        threads: 0,
        Told {
        unreachable!("no module has syntax")
        unreachable!("no module has syntax")
        |m: &ModuleReport| matches!(m.checked_file, CheckedFile::Held(Validity::Loaded { .. }));
        }
        }
        }
        }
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
    (progress, heard)
    (ran, heard)
    (texts.iter())
    ) -> Result<(), crate::plugin::Refusal> {
    ) -> Result<crate::build::Node, crate::plugin::Refusal> {
    ) -> Result<String, crate::plugin::Refusal> {
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    .path_of("A");
    // (`B` names `deep`: of a cached module only what is asked for is loaded)
    // (and that is another thread than this one, so the comparison can fail)
    // (Low and Mid were left unopened when they were told, and opened at Top's turn)
    // (records to which it has not added stay)
    // (the check accepts no axiom, and `User`, which it was asked for, rests on one)
    // (the second check takes no file that the first one wrote)
    // (Without the record of what was judged: by it `Side` would not be visited, and would be told last. `tests/standing.rs` holds what is told of a root that stands.)
    // (Without the record of what was judged: by it the first attempt would be asked for the two edited roots alone, and would come to the four modules in another order.)
    // each takes the other's files
    /// each event, in a line
    /// the thread of each call
    /// what each `Done` said was to come
    /// What is to have been told of the module whose report this is.
    [("Low", LOW), ("Mid", mid), ("Side", SIDE), ("Top", top)]
    ];
    ];
    ];
    ];
    ];
    assert!(
    assert!(
    assert!(alone.1 == drawn.1);
    assert!(c.accepted());
    assert!(c.opened_for_nothing.is_empty() && c.first_attempt.is_none());
    assert!(cold.accepted(), "PREMISE");
    assert!(cold.accepted(), "PREMISE");
    assert!(format!("{opts:?}").contains("progress: Some(Progress)"));
    assert!(heard.threads.iter().all(|thread| *thread == caller));
    assert!(loaded(&c.modules[0]) && loaded(&c.modules[1]), "PREMISE");
    assert!(opts.progress.is_none());
    assert!(reused());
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
    assert_eq!((alone.0, drawn.0 > 1), (1, true));
    assert_eq!((heard.lines.len(), unheard.modules.len()), (4, 4));
    assert_eq!((met(done), met("starts over")), (2, 1), "{:?}", twice.lines);
    assert_eq!([reused(), reused()], [false, true]);
    assert_eq!(c.stood, ["Side", "Mid", "Top"], "PREMISE");
    assert_eq!(cold.to_come, [0]);
    assert_eq!(cold.to_come, [3, 2, 1, 0]);
    assert_eq!(given_up.module, "A");
    assert_eq!(given_up.module, "A");
    assert_eq!(heard.lines, expected);
    assert_eq!(heard.lines, expected);
    assert_eq!(heard.lines, expected);
    assert_eq!(heard.to_come, [1, 1, 0]);
    assert_eq!(heard.to_come.last(), Some(&0));
    assert_eq!(made.count(), 2, "{:?}", twice.lines);
    assert_eq!(once.lines, [done]);
    assert_eq!(told.len(), lists[0].len() + lists[1].len());
    assert_eq!(unopened(&c), [false, false, true, false], "PREMISE");
    assert_eq!(warm.to_come, [2, 2, 1, 0]);
    assert_ne!(caller, std::thread::current().id());
    bytes[items] ^= 1;
    Cache, CheckOptions, CheckedFile, Event, LibraryChecked, MemoryModules, ModuleOrigin,
    fn build(
    fn by(m: &ModuleReport) -> Told {
    fn children(&self, name: &str) -> Option<Vec<crate::session::Child>> {
    fn describe(&self) -> String {
    fn fill<'t>(
    fn format(
    fn held<T: Clone + std::fmt::Debug + Send + Sync>() {}
    fn module(&self, name: &str) -> Result<crate::plugin::PluginModule, String> {
    fn root(&self) -> &str {
    for (line, m) in heard.lines.iter().zip(&unheard.modules) {
    for (what, mid) in [("cold", MID), ("warm", MID), ("edited", &*edited)] {
    for gone in [true, false] {
    for list in lists {
    for session_wanted in [false, true] {
    found
    found.sort();
    heard("pub mod Kid\n\nuse app.Kid\nfrom base use b\n");
    held::<CheckOptions>();
    held_to(&heard.told, [&c.modules, &c.opened_for_nothing]);
    held_to(&heard.told, [&c.modules, &c.opened_for_nothing]);
    held_to(first, [&given_up.modules, &[]]);
    held_to(second, [&c.modules, &c.opened_for_nothing]);
    held_to_the_answer(&cold, &c);
    held_to_the_answer(&heard, &all.session);
    held_to_the_answer(&heard, &c);
    held_to_the_answer(&heard, &c);
    held_to_the_answer(&heard, &c);
    held_to_the_answer(&heard, &c);
    held_to_the_answer(&heard, &prints.checked);
    let ((), heard) = listening(|opts, _| {
    let (_, cold) = heard_over(&four(MID, TOP), &FOUR, over(dir(), false));
    let (_, heard) = heard_over(&four(&edited, TOP), &FOUR, over(without, false));
    let (_, heard) = heard_over(&texts, &["lib.Side", "lib.App"], |opts| opts);
    let (c, cold) = heard_over(&four(MID, TOP), &FOUR, over(dir(), false));
    let (c, heard) = heard_over(&four(MID, &edited), &FOUR, over(dir(), false));
    let (c, heard) = heard_over(&four(MID, TOP), &FOUR, over(room.0.join("c"), true));
    let (c, heard) = heard_over(&texts, &["lib.App"], |opts| opts);
    let (c, heard) = heard_over(&texts, &roots, over(dir(), false));
    let (c, heard) = heard_over(&texts, &roots, |opts| opts);
    let (c, heard) = listening(|opts, _| {
    let (c, heard) = listening(|opts, heard| {
    let (c, warm) = heard_over(&texts, &FOUR, over(dir(), false));
    let (dir, edited) = (room.0.join("c"), format!("{b}-- edited\n"));
    let (dir, map) = (room.0.join("c"), memory(&four(MID, TOP)));
    let (edited, mut texts) = (format!("{LOW}-- edited\n"), four(MID, TOP));
    let (first, second) = heard.told.split_at(3);
    let (grown, edited) = (
    let (mut all, heard) = listening(move |opts, _| {
    let (prints, heard) = listening(|opts, _| {
    let (progress, heard) = listener();
    let (ran, caller) = antt_terms::with_large_stack(move |stack| {
    let (with, without) = (room.0.join("with"), room.0.join("without"));
    let [alone, drawn] = [("alone", None), ("drawn", Some(4))].map(|(dir, places)| {
    let _ = std::fs::remove_dir_all(&dir);
    let _ = std::fs::remove_dir_all(&dir);
    let a = "pub data N : Type 0 where\n  z : N\n  s : N → N\n\nabbrev pub P : N → Type 0\nP n = N\n\nabbrev pub x : N\nx = z\n\nabbrev pub deep : P 60000\ndeep = z\n";
    let a = "pub data N : Type 0 where\n  z : N\n  s : N → N\n\nabbrev pub x : N\nx = z\n";
    let a = "pub data N : Type 0 where\n  z : N\n  s : N → N\n\nabbrev pub x : N\nx = z\n";
    let b = "from A use N, deep\n\nabbrev pub y : N\ny = deep\n";
    let b = "from A use N, x\n\nabbrev pub y : N\ny = x\n";
    let b = "from A use N, x\n\nabbrev pub y : N\ny = x\n";
    let bytes = crate::artifact::resealed(&bytes).expect("a body line");
    let c = antt_terms::with_large_stack(move |_| {
    let check = |dir: &str, text: &str, places: Option<usize>| {
    let cold = heard("from base use b\n");
    let cold = run_over(
    let cold = run_over(
    let dir = super::native_key::on_disk("progress", super::native_key::KEY, "");
    let dir = super::native_key::on_disk("progress-file", "", "");
    let dir = || room.0.join("c");
    let dir = || room.0.join("c");
    let dir = || room.0.join("c");
    let done = "done base: from its file, Accepted";
    let edited = format!("{MID}\npub more : Two\nmore = m\n");
    let edited = format!("{TOP}-- edited\n");
    let expected = [
    let file = dir.join("app/antt-project.json");
    let from_files = [
    let given_up = c.first_attempt.as_deref().expect("it started over");
    let given_up = c.first_attempt.as_deref().expect("it started over");
    let heard = Arc::new(Mutex::new(Heard::default()));
    let heard = std::mem::take(&mut *heard.lock().expect("no call has panicked"));
    let heard = |text: &'static str| {
    let items = (crate::artifact::Header::parse(&bytes).expect("a header")).body_start;
    let k = "pub data W : Type 0 where\n  w : W\n";
    let libraries: Vec<Option<String>> =
    let loaded =
    let m = "from K use W, w\n\nabbrev pub v : W\nv = w\n";
    let made = twice.lines.iter().filter(|it| **it == cold.lines[1]);
    let map = memory(&[("A", a), ("B", &edited)]);
    let map = memory(texts);
    let met = |line| twice.lines.iter().filter(|it| *it == line).count();
    let mut before = Vec::new();
    let mut bytes = std::fs::read(&path).expect("A's cached file");
    let mut found = Vec::new();
    let mut todo = vec![dir.to_path_buf()];
    let names = |of: &[ModuleReport]| of.iter().map(|m| m.name.clone()).collect::<Vec<_>>();
    let once = heard("cited : no-such-name\ncited = base.b\n");
    let opts = CheckOptions {
    let opts = CheckOptions::on(antt_terms::StackBudget::UNLIMITED);
    let path = (Cache {
    let progress = Progress::to(move |event| {
    let raised = antt_terms::with_large_stack(move |stack| {
    let reused = || {
    let room = Room::new("progress-another-text");
    let room = Room::new("progress-files");
    let room = Room::new("progress-limit");
    let room = Room::new("progress-panic");
    let room = Room::new("progress-same");
    let room = Room::new("progress-starts-over");
    let room = Room::new("progress-to-come");
    let roots = ["A", "K", "M", "B"];
    let roots = ["Gone", "Low", "Mid", "Unparsed", "Wrong", "AtAUse"];
    let roots: Vec<String> = roots.iter().map(|r| r.to_string()).collect();
    let said = |mut c: LibraryChecked, dir: &std::path::Path| -> Vec<String> {
    let texts = [
    let texts = [
    let texts = [
    let texts = [("A", a), ("K", k), ("M", &*grown), ("B", &*edited)];
    let theirs = Arc::clone(&heard);
    let theirs = Arc::clone(&heard);
    let twice = heard("pub mod Kid\n\nuse app.Kid\nfrom base use b\n");
    let twice = heard("pub mod Kid\n\nuse app.Kid\nfrom base use b\n");
    let unheard = run_over(&four(&edited, TOP), &FOUR, over(with, false));
    let unopened = |c: &LibraryChecked| -> Vec<bool> {
    library: Option<String>,
    listening(move |opts, _| {
    match origin {
    module: String,
    ModuleReport, Progress, Verdict, check_modules, check_with, print_modules,
    origin: ModuleOrigin,
    pub(super) lines: Vec<String>,
    pub(super) told: Vec<Told>,
    roots: &[&str],
    run: impl FnOnce(CheckOptions, Arc<Mutex<Heard>>) -> R + Send + 'static,
    std::fs::remove_dir_all(dir.join("c")).expect("the cache");
    std::fs::write(&path, &bytes).expect("written");
    std::fs::write(dir.join("app/src/Kid.antt"), "from app use a\n").expect("written");
    super::without_the_record(&dir());
    super::without_the_record(&dir());
    texts: &[(&str, &str)],
    texts[0].1 = &edited;
    threads: Vec<std::thread::ThreadId>,
    to_come: Vec<usize>,
    under: impl FnOnce(CheckOptions) -> CheckOptions + Send + 'static,
    verdict: Verdict,
    while let Some(folder) = todo.pop() {
    }
    }
    }
    }
    }
    }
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
    });
    });
    });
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
#[derive(Debug, PartialEq)]
#[derive(Default)]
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
) -> (LibraryChecked, Heard) {
) -> (R, Heard) {
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! crates/antt/tests/walks_oracle.rs.)
//! of a module is what the check's answer says of it; and that a check says and writes the same with a listener and without. Then what a check
//! that started over says of the file that made it ([`crate::session::FirstAttempt`]). (On threads, and over every fixture:
//! What a check tells while it runs ([`Progress`], [`Event`]): which events, in which order, on which thread; that what is told
/// [`run_over`] with a listener.
/// `run` on a large stack, with a listener in the options that it is handed, and with what the listener writes to. Every call came on
/// A check says and writes the same with a listener and without: the reports, with their steps, but for the times and the cache's own place;
/// A check that comes to no module. The project's file names a native extension that the host has not: no session can be had, and every root is told, as
/// A check that starts over says so, once, and then tells every module again. What was told before is the first attempt's reports, and what was
/// A file that looked at a module which its own module reaches no longer is judged at its turn. One of another text is not judged, so the module need not wait.
/// A listener that writes down all that it hears.
/// A module that a plug-in fills has begun before the plug-in is asked to fill it: so the plug-in's own time lies between the two events.
/// A module to which a path leads counts once the path is read.
/// A module whose turn begins again has begun once. `lib.App` names `lib.Far` by a path, which is known once its text is read: its turn begins, the two
/// A panic in the listener is not caught: it comes out of the check with what it was raised with. The files that the check had written by then are
/// A plug-in whose module `G.Given` is filled with one axiom, and which writes down when it is asked to, where the listener writes.
/// An origin in a word or two.
/// and every file of the cache, byte for byte. What a check with a listener wrote, a check without takes, and the other way round: the
/// At a module's turn its file is judged by its head and what it shows, and the rest is read when the module is wanted. Here the listener, told that `A` is done, takes the
/// checked by itself, of which itself nothing is told.
/// declaration is refused, and one that stops at a `use` line, have. A root that cannot be loaded is told after all the others.
/// Every file under `dir`, by its place there, with its bytes.
/// file away, or spoils a byte of it: so it fails before anything of it is decoded. The check starts over, and says on account of which module, and that nothing came in.
/// Holds what was told to the two lists that were handed back. The modules that were told are those of the two lists together, each
/// left unopened at its turn and opened later, for a module above it that is checked from source.
/// listener is in no key. So cold, over a cache, and after an edit.
/// modules enter and have their turns, and its turn begins again. And a module that the run loaded and then did not need is told like any
/// once; each list has its modules in the order in which they were told; and what was told of a module is what its report says.
/// other, and is handed back apart. (The texts: `tests::modules`, `a_module_that_was_opened_for_nothing_is_listed_apart`.)
/// Over a cache a file is checked as the last module of a session, also with a listener. It is neither told nor counted. Where it has to be checked a
/// Over a cache. A module that is taken from its checked file has not begun, whether it is loaded or left unopened, and also where it is
/// rejected. (A library's root module, `src/Lib.antt`, goes by the library's name.) Here is the one thing that is told otherwise than the answer has it: a root that was not loaded has no library when it is
/// second time, the check says that it starts over.
/// texts: `tests::modules`, `a_file_that_cannot_be_opened_later_starts_the_check_over`.)
/// the file that cannot be loaded: `tests::modules`, `a_check_that_started_over_hands_out_its_first_attempts_reports`.)
/// The options are what they were before they could hold a function: this test is that it compiles. And nobody listens unless the caller says so.
/// The other roads that come to modules tell too: the imports of a front end's entry, a call for prints, and the imports of a file that is
/// the thread that ran it.
/// told after is the reports. And the answer says on account of which module's file the first attempt gave up, and why. (The texts, and
/// told, and `check_project` fills that in.
/// What a listener heard.
/// What is to come counts down. A root that waits for an edited module counts from the start, and one that stands as judged only after the last turn.
/// What was told of a module at its `Done`.
/// Where the file is sound, and it is this run's stack that cannot follow it, the answer says that: a limit, and no fault of the file. (The
/// whole, that of the module which was being told among them: the next check takes them.
/// With no cache. A module that is checked from source has begun and is then done. One whose text does not parse has not begun. One in which a
const FOUR: [&str; 4] = ["Low", "Mid", "Side", "Top"];
const LOW: &str = "pub data Two : Type 0 where\n  ff : Two\n  tt : Two\n";
const MID: &str = "from Low use Two, tt\n\npub m : Two\nm = tt\n";
const SIDE: &str = "pub s : Type 1\ns = Type 0\n";
const TOP: &str = "from Mid use m\nfrom Low use Two\n\npub t : Two\nt = m\n";
fn a_check_says_and_writes_the_same_with_a_listener_and_without() {
fn a_check_that_started_over_at_a_limit_says_so() {
fn a_check_that_starts_over_says_so_and_tells_every_module_again() {
fn a_file_over_a_cache_is_neither_told_nor_counted() {
fn a_file_that_is_spoiled_before_it_is_opened_is_named() {
fn a_listeners_panic_comes_out_of_the_check_and_leaves_the_cache_whole() {
fn a_module_that_a_plug_in_fills_has_begun_before_the_plug_in_is_asked() {
fn a_module_that_is_taken_from_its_file_has_not_begun() {
fn a_module_whose_turn_begins_again_has_begun_once() {
fn an_entrys_imports_a_call_for_prints_and_a_files_imports_are_told() {
fn came(origin: &ModuleOrigin) -> &'static str {
fn each_done_says_how_many_modules_are_expected() {
fn each_module_is_told_once_in_the_order_of_the_reports() {
fn files(dir: &std::path::Path) -> Vec<(std::path::PathBuf, Vec<u8>)> {
fn four<'t>(mid: &'t str, top: &'t str) -> [(&'static str, &'t str); 4] {
fn heard_over(
fn held_to_the_answer(heard: &Heard, c: &LibraryChecked) {
fn listening<R: Send + 'static>(
fn memory(texts: &[(&str, &str)]) -> Map<String, String> {
fn modules_whose_files_are_of_another_text_do_not_wait_for_their_turns() {
fn the_options_keep_their_traits_and_nobody_listens_by_default() {
fn where_no_session_can_be_had_every_root_is_told() {
impl crate::plugin::Plugin for Fills {
impl Told {
pub(super) fn held_to(told: &[Told], lists: [&[ModuleReport]; 2]) {
pub(super) fn listener() -> (Progress, Arc<Mutex<Heard>>) {
pub(super) struct Heard {
pub(super) struct Told {
struct Fills(Arc<Mutex<Heard>>);
use crate::artifact::{Refused, Validity};
use crate::hash::Map;
use crate::session::entry::{Entry, ImportLine};
use crate::session::{
use std::sync::{Arc, Mutex};
use super::axioms::{Room, over, run_over};
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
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
