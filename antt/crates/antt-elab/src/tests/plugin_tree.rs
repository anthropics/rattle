
























































                            said: NotYet::of(Outstanding::HintInPlaceOfAReason, part.into()),
                        a_cube_and_lines: None,
                        actual: unwritten(),
                        applied: Default::default(),
                        applied: Default::default(),
                        at: crate::span::Handle(1).into(),
                        at: crate::span::Handle(1).into(),
                        at: crate::span::Handle(1).into(),
                        cached,
                        expected: unwritten(),
                        form: None,
                        form: Some(crate::session::entry::LeafForm::Module),
                        m.library.clone(),
                        m.name.clone(),
                        module: module.to_string(),
                        path: path.to_string(),
                        path: path.to_string(),
                        public: false,
                        public: true,
                        quoted_so_far: false,
                        reason: Reason(vec![Clause::InWords {
                        rename: None,
                        rename: Some(super::nm(name)),
                        unfoldable: false,
                        unfoldable: false,
                        wrong(&c, &m.name),
                        }]),
                    "is private to `L` and the modules below it: to be named from elsewhere it wants `pub mod Hidden` in `L`"
                    "module `M{}`: rests on module `M{last}`, which has errors ({slip_said})",
                    "no `mod` line names it, so it is no module: it wants `pub mod Loose` in `L`"
                    (
                    )
                    .collect(),
                    .collect(),
                    .collect(),
                    .map(|(path, name)| crate::plugin::BuiltUse {
                    .map(|module| crate::plugin::BuiltImport {
                    .map(|path| crate::plugin::BuiltUse {
                    actual: None,
                    alike_as_quoted: false,
                    as_solved: false,
                    at,
                    bottom: bottom(7, "M2", 0),
                    bottom: bottom(8, "M2", 0),
                    bottom: bottom(9, "C2", 10),
                    by: StoppedBy::Errors,
                    by: StoppedBy::Errors,
                    by: StoppedBy::Errors,
                    child: s("Hid"),
                    child: s("Hid"),
                    child: s("Hid"),
                    child: s("Loose"),
                    child: s("Nope"),
                    child: s("Nope"),
                    children_given: false,
                    children_given: true,
                    crate::matter::type_mismatch::Finding::OfATerm {
                    deps: deps.iter().map(|dep| at(dep)).collect(),
                    expected: Some(part),
                    k + 1
                    let cached = matches!(m.origin, ModuleOrigin::Artifact { .. });
                    may_lack_a_mod_line: false,
                    module: refused.written,
                    module: s("C1"),
                    module: s("C2"),
                    module: s("M2"),
                    module: s("M9"),
                    module: s("P.A"),
                    module: s("P.Hid"),
                    mounts: Default::default(),
                    name: root.to_string(),
                    name: s("nothing"),
                    named_from: Some(s("M10")),
                    named_from: Some(s("M2")),
                    of_the_child: None,
                    of_the_child: Some(s("the plug-in makes no `P.Nope`")),
                    of_the_parent: s("the plug-in makes no `P`"),
                    of_the_parent: s("the plug-in makes no `P`"),
                    on: vec![s("C1"), s("C2")],
                    parent: s("L"),
                    parent: s("P"),
                    parent: s("P"),
                    parent: s("P"),
                    parent: s("P"),
                    parent: s("P.A"),
                    said: crate::message::SaidOfAModule::CannotBeHad,
                    source: Source::Plugin,
                    unfolded_first: None,
                    why: refused.why,
                    words: s("import cycle: C1 → C2 → C1"),
                    })
                    })
                    })
                    },
                "C1",
                "C1",
                "C2",
                "C2",
                "L.Hid",
                "M10",
                "M12",
                "M2",
                "M2",
                "M4",
                "M5",
                "M6",
                "M7",
                "M9",
                "M9",
                "module `L.Hid`: is private to `L` and the modules below it: to be named from `M10` it wants `pub mod Hid` in `L`",
                "module `P.A.Nope`: module `P.A` has no child `Nope`, and only a module has syntax to give",
                "module `P.Hid` is private to `P` and the modules below it, so `pub use` cannot pass it on: it wants `pub mod Hid` in `P`, or `use` here without `pub`",
                "module `P.Loose`: `P` has no such child; nor is `Loose` a name of module `P`, which has no text: the plug-in makes no `P`",
                "module `P.Nope`: the plug-in makes no `P.Nope`; nor is `Nope` a name of module `P`, which has no text: the plug-in makes no `P`",
                "P.A",
                "P.A.Nope",
                "P.Hid",
                "P.Hid",
                "P.Loose",
                "P.Nope",
                "P.Passes",
                "use H.A.In.HD as Q\n\npub q : Type 1\nq = Q.t\n\npub r : Type 1\nr = H.A.Hid.Deep.t\n",
                "{name}: {held:?}"
                ("", cached),
                ("Covered", true),
                ("Gone", true),
                ("m", true),
                ("Nowhere", true),
                ("p", true),
                ("R1", true),
                ("R2", true),
                ("R3", true),
                ("R4", true),
                ("Reaches", true),
                ("Short", true),
                ("ShortBehindPackage", true),
                ("StatesHid", true),
                ("StatesLoose", true),
                ("StatesLow", true),
                ("StatesShort", true),
                (of_all, opened.refused(module).cloned())
                (wrong.as_str(), from_cache),
                )
                )),
                )),
                );
                ..
                ..BuiltModule::default()
                ..BuiltModule::default()
                ..BuiltModule::default()
                ..CheckOptions::on(stack)
                .clone()
                .collect(),
                .collect();
                .map(|(root, deps, _)| Library {
                .map(|m| {
                .unwrap_or_else(|| panic!("{name} stopped"))
                assert!(cached.is_none_or(|c| c == from_cache), "{name}: {held:?}");
                assert!(e.message.matter().is_some());
                assert_eq!((wrong.as_str(), name), ("", name));
                assert_eq!(one.as_ref().map(|_| ()).map_err(String::clone), of_all);
                behind_package: false,
                behind_package: true,
                bottom,
                bottom: std::sync::Arc::new(bottom),
                by,
                by: StoppedBy::Errors,
                cache: Some(Cache { dir, threads: 0 }),
                child,
                child: child.clone(),
                child: child.clone(),
                child: child.clone(),
                children_given: false,
                children_given: false,
                children_given: false,
                deps,
                deps,
                e = ElabError::of(
                e.message.advise(crate::message::NotHad {
                e.sides = Some(Box::new(Sides {
                e.words(),
                Err(s(
                Err(s(
                Err(s("not found (no module `L.Nope` in this library)")),
                first: s("L"),
                format!(
                imports: (imports.iter())
                imports: Vec::new(),
                let (_, wrong, from_cache, _) = of(&held, name);
                let one = opened.import(module).expect("a line");
                let unwritten = || ShownTerm::NotWritten(NotWritten::TooManySteps);
                library: s("app"),
                limit: crate::elab::error::Limit::Stack,
                may_lack_a_mod_line: false,
                may_lack_a_mod_line: false,
                may_lack_a_mod_line: true,
                module: "L.M".to_string(),
                module: format!("M{k}"),
                module: s("K1"),
                module: s("L.M"),
                module: s("L.M"),
                module: s("L.M"),
                module: s("L.M"),
                module: s("R.X"),
                name: name.into(),
                name: name.into(),
                name: s("x"),
                named_from: None,
                on: vec![s("K1"), s("K2"), s("K3")],
                on: vec![s("L.M")],
                on: vec![s("R.X"), s("R.Y")],
                panic!("a stopped import: {refused:?}")
                panic!("one part: {:?}", e.message)
                parent,
                parent: parent.clone(),
                parent: parent.clone(),
                parent: parent.clone(),
                places: 1,
                places: Some(Arc::new(crate::session::Drawn(2, 1))),
                sides: Box::new([("a".to_string(), part.clone()), ("b".to_string(), part)]),
                Some(hidden)
                Some(loose)
                Some(nope)
                source: Source::Plugin,
                source: Source::Plugin,
                stretches: Vec::new(),
                stretches: Vec::new(),
                use crate::matter::reason::{Clause, Reason};
                use crate::matter::{NotWritten, NotYet, Outstanding, ShownTerm};
                uses: (lines.iter())
                uses: (paths.iter())
                uses: Vec::new(),
                vec![Stated::new("Sample", says), Stated::new("Second", SECOND)];
                WhyNot::Cycle {
                WhyNot::NeitherChildNorName {
                WhyNot::NeitherChildNorName {
                WhyNot::NoChildToGiveSyntax {
                WhyNot::NoSuchName {
                WhyNot::NotPassedOn {
                WhyNot::Private {
                WhyNot::Private {
                WhyNot::Stopped {
                WhyNot::Stopped {
                WhyNot::Stopped {
                words: s("import cycle: K1 → K2 → K3 → K1"),
                words: s("import cycle: L.M → L.M"),
                words: s("import cycle: R.X → R.Y → R.X"),
                words: s("the chain is too long"),
                })
                })
                }));
                });
                },
                },
                },
                },
                },
                },
                },
                },
                },
                },
                },
            "`Q2.Hid.t`: module `H.p.Hid` is private to `H.p` and the modules below it: to be named from `H.R4` {}",
            "antt-project.json",
            "app/antt-project.json",
            "base/Nat.antt",
            "from base.Nat use ℕ, suc, zero\nfrom Sample.Own use t\n\nabbrev pub one : ℕ\none = suc zero\n",
            "from W.Gone use x\n",
            "from W.Gone.Kid use t\n",
            "from W.Node.Kid use t\n",
            "H",
            "H",
            "H",
            "H",
            "H.R1",
            "H.R2",
            "H.R2",
            "H.R3",
            "H.R3",
            "H.R4",
            "M1", "P.A", "P.A.Open", "M2", "M3", "M4", "M5", "P.Loose", "P.Passes", "P.Clash", "M6",
            "M2", "M5", "M4", "M6", "M7", "M8", "M11", "M9", "M12", "C1", "C2", "M10", "P.Passes",
            "Mid",
            "module `L.M` has errors (a slip)",
            "module `L.M` has no `x` that can be named from here",
            "module `L.M` is not a usable module — a reason",
            "module `L.M` is private to `L` and the modules below it, so `pub use` cannot pass it on: it wants `pub mod M` in `L`, or `use` here without `pub`",
            "module `L.M` is private to `L` and the modules below it: to be named from elsewhere it wants `pub mod M` in `L`",
            "module `L.M` not found (nowhere)",
            "module `L.M` not found (nowhere); nor is `M` a name of module `L`, which has no text: it has no file",
            "module `L.M` not found: `L` is no child of the module that writes it and no module that a `use` line of it brings, and it is neither this library's name nor that of a library that it declares as a dependency",
            "module `L.M`: `L` has no such child; nor is `M` a name of module `L`, which has no text: it has no file",
            "module `L.M`: could not be checked, because a limit was met (a slip)",
            "module `L.M`: could not be checked, because of a bug in antt (a slip)",
            "module `L.M`: import cycle: L.M → L.M: the path leads back to the module that writes it. If it names a child, add that child's `mod` line to that module's header; the module's own items need no `use` line",
            "module `L.M`: module `L` has no child `M`, and only a module has syntax to give",
            "module `L.M`: no `mod` line names it, so it is no module: it wants `pub mod M` in `L`",
            "module `L.M`: rests on module `L.Low`, which could not be checked, because a limit was met (a slip)",
            "module `L.M`: rests on module `L.Low`, which could not be checked, because of a bug in antt (a slip)",
            "module `L.M`: rests on module `L.Low`, which has errors (a slip)",
            "module `L.M`: the chain is too long",
            "module `Mid.Hid`: is private to `Mid` and the modules below it: to be named from elsewhere {}",
            "module `Mid.Loose`: module `Mid` has no child `Loose`, so it is no module: {}",
            "module `P.A.Inner`: is private to `P.A` and the modules below it: to be named from `M3` {}",
            "module `P.Hid`: is private to `P` and the modules below it: to be named from `M2` {}",
            "module `P.Hid`: is private to `P` and the modules below it: to be named from elsewhere {}",
            "module `P.Loose`: `P` has no such child; {}",
            "module `P.Loose`: module `P` has no child `Loose`, so it is no module: {}",
            "module `P.Nope`: the plug-in makes no `P.Nope`; {}",
            "module `P` has no child `Loose`, so `P.Loose` is no module: {}",
            "module `Sample.Own`: is private to `Sample` and the modules below it: to be named from elsewhere {}",
            "other/antt-project.json",
            "package",
            "pub data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n",
            "R.Kid",
            "Sample.Holds",
            "Top",
            "Top.Covered",
            "Top.Covered",
            "Top.Gone",
            "Top.Nowhere",
            "Top.Reaches",
            "Top.Short",
            "Top.ShortBehindPackage",
            "Top.ShortBehindPackage",
            "Top.StatesHid",
            "Top.StatesLoose",
            "Top.StatesLow",
            "Top.StatesShort",
            "{k}"
            "{}; check or format this file with the program that embeds antt together with that plug-in (antt's docs/surface-syntax.md, on imported syntax)",
            &"at-the-top".into(),
            &"Gone".into()
            &"Gone".into(),
            &"plain".into(),
            &"Top".into(),
            && back.contains("`app` is no child of the module that writes it and no module that a `use` line of it brings, and it is neither this library's name nor that of a library that it declares as a dependency"),
            &said[6].2["came"],
            &said[6].2["first"],
            &said[6].2["library"],
            &said[6].2["why"],
            &said[6].2["written"]
            (
            (
            (
            ("A", true),
            ("C1", "from C2 use t\n"),
            ("C2", "from C1 use t\n"),
            ("Clash", true),
            ("Hid", false),
            ("K1", "from K2 use t\n"),
            ("K2", "from K3 use t\n"),
            ("K3", "from K1 use t\n"),
            ("L", "mod Hid\n"),
            ("L", "pub mod Open\nmod Hidden\n"),
            ("L.Hid", T),
            ("L.Hidden", ""),
            ("L.Loose", ""),
            ("L.Open", ""),
            ("Low", &[], LOW),
            ("M1", "from P.A use a\nfrom P.A.Open use o\n"),
            ("M1", "from S.Kid use t\n"),
            ("M10", "from L.Hid use t\n"),
            ("M11", "from Q.M use syntax ⟦◌⟧\n\nt : Type 1\nt = ⟦ x ⟧\n"),
            ("M12", "from M9 use t\n"),
            ("M2", "from P.Hid use t\n"),
            ("M2", "from P.Hid use t\n"),
            ("M2", "from R.Kid use k\n"),
            ("M3", "from P.A.Inner use t\n"),
            ("M3", "from R.Own use t\n"),
            ("M4", "from P.Loose use t\n"),
            ("M4", "from P.Loose use t\n"),
            ("M5", "from P.Nope use t\n"),
            ("M5", "from P.Nope use t\n"),
            ("M6", "from P.A.Nope use syntax ⟦◌⟧\n"),
            ("M6", "from P.A.Nope use syntax ⟦◌⟧\n"),
            ("M7", "pub from P.A use nothing\n"),
            ("M8", "from Q.M use syntax ⟦◌⟧\n"),
            ("M9", "from M2 use t\n"),
            ("Mid", &["Low"], MID),
            ("Passes", true),
            ("States", true),
            ("Top", &["Mid"], TOP),
            (&held.kind, held.span, held.limit, held.words()),
            (&stopped.kind, stopped.span, stopped.limit, stopped.words()),
            (c.stopped.as_ref()).map_or(String::new(), |e| e.message.finding())
            (held, c.plugins())
            (Ok(()), None),
            (self.says.iter().find(|(module, ..)| *module == name)).ok_or_else(none)?;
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
            .0
            .any(|verb| words.starts_with(verb));
            .collect()
            .collect();
            .collect();
            .collect();
            .collect();
            .contains("is private to `P` and the modules below it, so `pub use` cannot pass it on"),
            .into(),
            .iter()
            .map(|(_, found)| found.as_ref().map(|_| ()).map_err(String::clone))
            .map(|(line, found)| format!("{} {}", line.module, found.is_ok()))
            .map(|(module, of_all)| {
            .map(|(name, deps)| Library {
            .map(|(root, _, says)| Stated::new(root, says) as Arc<dyn Plugin>)
            .map(|(root, says)| Stated::new(root, says) as Arc<dyn Plugin>)
            // (as a module that bars a path)
            // (in a drawn order, so that the checked files are fetched ahead)
            // (IN THE MESSAGE's MATTER, in a clause that is not converted yet, which holds parts. `Debug` shows nothing of a matter, on purpose, so the count above is blind to what one
            // (the module as the line names it, as in every refusal of an import)
            // (the resolver behind the plug-in has it: [`holding`])
            // (with the `mod` lines that make each file a module of its library)
            // holds: of this place the held message is asked outright, below.)
            0 => e = new(Message::from(refused)),
            1 => e.message.advise(refused),
            2 => e = new(crate::m!["one ", part.clone(), " and another ", part].into()),
            3 => {
            4 => e.related.push(Related::Unlike {
            5 => e = e.and_also([new(Message::from(refused))]),
            6 => {
            [crate::message::Part::ImportRefused(Box::new(its_own))]
            ]),
            ]),
            _ => {
            assert!(resolve.read("P").is_err() && resolve.no_module("P").is_some());
            assert!(resolve.read("P.Hid").is_ok() && resolve.no_module("P.Hid").is_none());
            assert!(resolve.read("P.Hid").is_ok());
            assert!(std::sync::Arc::ptr_eq(&began(&e), &bottom), "M{k}");
            assert_eq!(
            assert_eq!(
            assert_eq!(plugin.asked.take(), ["P.Hid"]);
            at: crate::span::Span::default(),
            axioms: Vec::new(),
            behind_package: false,
            behind_package: false,
            behind_package: false,
            bottom.error().kind,
            bottom.error().message.found(),
            Built(imports) => Some(BuiltModule {
            built,
            child,
            child: child.clone(),
            child: s("Hid"),
            child: s("Loose"),
            children[k] = CHILDREN[k];
            children_given: false,
            children_given: true,
            children_given: true,
            children_given: true,
            children_given: true,
            crate::elab::error::ElabErrorKind::Parse,
            crate::elab::error::ElabErrorKind::Scope
            crate::plugin::not_registered("Q.M").words(),
            crate::plugin::not_registered("Q.M").words(),
            crate::span::Span::default(),
            ElabErrorKind::Internal,
            Err("is odd".to_string())
            false => (format!("M{k}"), format!("from M{} use t\n", k + 1)),
            File(text, path) => held.hold(*name, text, Some(path.into())),
            file: "/nowhere/antt-project.json".into(),
            first: s("Elsewhere"),
            first: s("L"),
            first: s("Low"),
            for name in names {
            format!("module `M2`: has errors ({private})"),
            format!("module `M9`: rests on module `M2`, which has errors ({private})"),
            format!("module `M{last}`: has errors ({slip_said})")
            found.expect("a library")
            from: None,
            from: None,
            from: Some(s("App")),
            from: Some(s(from)),
            given("H.p")
            given("Mid")
            given("Mid")
            given("P")
            given("P")
            given("P")
            given("P")
            given("P.A")
            given("Sample")
            goes_on: false,
            goes_on: false,
            held.hold(kid, T, None);
            identity: String::new(),
            in_words("not found (nowhere)"),
            json!({"written": "C1", "from": "C2", "why": "cycle", "module": "C1", "words": "import cycle: C1 → C2 → C1", "on": ["C1", "C2"]}),
            json!({"written": "C2", "from": "C1", "why": "stopped", "module": "C2", "by": "errors", "bottom": {"module": "C2", "kind": "Scope"}}),
            json!({"written": "L.Hid", "from": "M10", "why": "private", "module": "L.Hid", "parent": "L", "child": "Hid", "children_given": false}),
            json!({"written": "M2", "from": "M9", "why": "stopped", "module": "M2", "by": "errors", "bottom": {"module": "M2", "kind": "Scope"}}),
            json!({"written": "M9", "from": "M12", "why": "stopped", "module": "M9", "by": "errors", "bottom": {"module": "M2", "kind": "Scope"}}),
            json!({"written": "P.A", "from": "M7", "why": "no-such-name", "module": "P.A", "name": "nothing"}),
            json!({"written": "P.A.Nope", "from": "M6", "why": "no-child-to-give-syntax", "module": "P.A.Nope", "parent": "P.A", "child": "Nope"}),
            json!({"written": "P.Hid", "from": "M2", "why": "private", "module": "P.Hid", "parent": "P", "child": "Hid", "children_given": true}),
            json!({"written": "P.Hid", "from": "P.Passes", "why": "not-passed-on", "module": "P.Hid", "parent": "P", "child": "Hid"}),
            json!({"written": "P.Loose", "from": "M4", "why": "neither-child-nor-name", "module": "P.Loose", "parent": "P", "child": "Loose", "of_the_parent": "the plug-in makes no `P`"}),
            json!({"written": "P.Nope", "from": "M5", "why": "neither-child-nor-name", "module": "P.Nope", "parent": "P", "child": "Nope", "of_the_child": "the plug-in makes no `P.Nope`", "of_the_parent": "the plug-in makes no `P`"}),
            json!({"written": "Q.M", "from": "M8", "why": "no-plugin", "root": "Q"}),
            json!({"written": "Q.M", "why": "no-plugin", "root": "Q"}),
            k += 1;
            keeps_its_imports: false,
            kept.forget();
            let (_, wrong, from_cache, _) = of(&held, name);
            let [Part::ImportRefused(refused)] = e.message.found() else {
            let c = check_modules(&roots, &mut resolve, opts).expect("it opens");
            let c = crate::session::check_with(text, "M", &mut resolve, CheckOptions::on(stack));
            let e = stopped(k);
            let found = libraries.iter().position(|(root, ..)| *root == name);
            let held = (c.modules.iter())
            let held = run(SAMPLE, both);
            let inner = holding(Box::new(ProjectModules::new(project, own)), &[says, SECOND]);
            let library = at(&project, name);
            let m = c.modules.iter().find(|m| m.name == name);
            let m = m.unwrap_or_else(|| panic!("{name} is reported"));
            let module = refused.why.module().unwrap_or_default();
            let mut resolve = WithPlugins::new(inner, plugins).expect("each root is a library");
            let name = format!("M{k}");
            let opts = CheckOptions {
            let own = project.library(library).expect("a library");
            let p = dir.join(rel);
            let plugins = Plugins::new(plugins).expect("one for each root");
            let plugins: Vec<Arc<dyn Plugin>> =
            let roots: Vec<String> = roots.iter().map(|r| r.to_string()).collect();
            let WhyNot::Stopped { bottom, .. } = &refused.why else {
            libraries: (libraries.iter())
            library: s("app"),
            library: s("Top"),
            library: s("Top"),
            limit: crate::elab::error::Limit::Stack,
            m.stopped
            module: module.to_string(),
            module: None,
            module: s("L.M"),
            module: s("L.M"),
            module: s("L.M"),
            module: Some(s("Mid.Gone")),
            mounts: Default::default(),
            mounts: Default::default(),
            mounts: Default::default(),
            mounts: Default::default(),
            mounts: Vec::new(),
            name: name.to_string(),
            name: s("x"),
            named_from: None,
            native_extensions: Vec::new(),
            neither(None),
            neither(Some("not found (nowhere)")),
            next.words(),
            no_text("Loose")
            no_text("Nope")
            None,
            none.finding()
            Nothing => return Err(none()),
            Nothing | Built(_) | Uses(_) | Passes(_) => {}
            Nothing,
            Nothing,
            Nothing,
            Nothing,
            o["import_refused"],
            of(
            of(
            of(
            of(
            of(
            of(
            of(
            of(
            of(
            of(
            of(
            of("Q.M", "M8", WhyNot::NoPlugin { root: s("Q") }),
            panic!("no stopped import: {:?}", said[k])
            parent,
            parent: parent.clone(),
            parent: s("Mid"),
            parent: s("Mid"),
            Passes(lines) => Some(BuiltModule {
            private.clone(),
            project.libraries.push(Library {
            project.libraries[library].deps.push(sample);
            Project::read(&self.0.join("antt-project.json")).expect("the project file");
            public: *public,
            r#"{"name": "all", "mounts": {"app": "app", "other": "other", "base": "base", "far": "far"}}"#,
            r#"{"name": "app", "src": ".", "mounts": {"base": "../base"}}"#,
            r#"{"name": "other", "src": ".", "mounts": {"base": "../base"}}"#,
            rests(StoppedBy::ABug),
            rests(StoppedBy::ALimit),
            rests(StoppedBy::Errors),
            return Ok(());
            s(
            s(
            s(
            s(
            s(
            s("<cycle C1>"),
            s("<neither-child-nor-name P.Loose>"),
            s("<neither-child-nor-name P.Nope>"),
            s("<no-child-to-give-syntax P.A.Nope>"),
            s("<no-plugin >"),
            s("<no-plugin >"),
            s("<no-such-name P.A>"),
            s("<not-passed-on P.Hid>"),
            s("<private L.Hid>"),
            s("<private P.Hid>"),
            s("<stopped C2>"),
            s("<stopped M2>"),
            s("<stopped M9>"),
            s("module `C1`: import cycle: C1 → C2 → C1"),
            s("module `C2`: has errors (module `C1`: import cycle: C1 → C2 → C1)"),
            s("module `K1`: import cycle: K1 → K2 → K3 → K1"),
            s("module `P.A` has no `nothing` that can be named from here"),
            s("module `R.X`: import cycle: R.X → R.Y → R.X"),
            self.0.read(name)
            serde_json::json!(["K1", "K2", "K3"]),
            serde_json::json!(["R.X", "R.Y"]),
            serde_json::json!({"written": "L.M", "why": "stopped", "module": "L.M", "by": named, "bottom": {"module": "L.M", "kind": "Parse"}})
            Some(&[
            Some(&[
            Some(&[("A", true), ("R1", true), ("R2", true), ("R3", true)]),
            Some(&[("B", true), ("Hid", false), ("Gone", true)]),
            Some(&[("Kid", true)]),
            Some(&[("Top", true)]),
            Some(&[("«a_b»", true)]),
            Some(&[("«a_b»", true)]),
            Some(&[("«a_b»", true)]),
            Some(&[]),
            Some(&[]),
            Some(&[]),
            Some(&[]),
            Some(&[]),
            Some(&[]),
            Some(&[]),
            Some(&mut self.1)
            Some(crate::plugin::not_registered("Q.M")),
            Some(format!("<{} {module}>", refused.why.name()))
            Some(Limit::Stack),
            Some(s("K3")),
            Some(s("R.Y")),
            std::env::temp_dir().join(format!("antt-plugin-tree-{tag}-{}", std::process::id()));
            std::fs::create_dir_all(p.parent().unwrap()).unwrap();
            std::sync::Arc::clone(bottom)
            stopped(StoppedBy::ABug),
            stopped(StoppedBy::ALimit),
            stopped(StoppedBy::Errors),
            StoppedBy::ALimit,
            super::tree::write(&p, text).unwrap();
            syntax: Vec::new(),
            Text(
            Text("abbrev pub a_b : Type 1\na_b = Type 0\n"),
            Text("abbrev pub x : Type 1\nx = a_b.t\n"),
            Text("abbrev pub x : Type 1\nx = a_b.t\n"),
            Text("from Gone use t\n"),
            Text("from package.Gone use t\n"),
            Text("from R.Own use t\n\npub k : Type 1\nk = t\n"),
            Text("pub q : Type 1\nq = H.A.In.HD.t\n\npub r : Type 1\nr = H.A.Hid.Deep.t\n"),
            Text("pub r : Type 1\nr = H.A.Hid.Deep.t\n"),
            Text("pub use Sample.Holds.Kid\n"),
            Text("use H.m.PP as Q2\n\npub r : Type 1\nr = Q2.B.t\n"),
            Text("use H.m.PP as Q2\n\npub r : Type 1\nr = Q2.B.t\n\npub s : Type 1\ns = H.p.B.t\n"),
            Text("use H.m.PP as Q2\n\npub r : Type 1\nr = Q2.Hid.t\n"),
            Text(_) | File(..) => None,
            Text(text) => held.hold(*name, text, None),
            true => (format!("M{k}"), "t : Type 1\nt = ( (\n".to_string()),
            unreachable!("nothing is named")
            unread: Vec::new(),
            Uses(paths) => Some(BuiltModule {
            why,
            why,
            why: private,
            why: stopped(by),
            why: WhyNot::Stopped {
            WhyNot::AtALimit {
            WhyNot::AtTheTop {
            WhyNot::Cycle {
            WhyNot::Cycle {
            WhyNot::Cycle {
            WhyNot::NoChildToGiveSyntax {
            WhyNot::NoSuchBeginning {
            WhyNot::NoSuchChild {
            WhyNot::NoSuchName {
            WhyNot::NotPassedOn {
            WhyNot::NotUsable { why: s("a reason") },
            WhyNot::Private {
            WhyNot::Stopped {
            WhyNot::stopped("L.M", std::sync::Arc::clone(&bottom)),
            WithPlugins::new(Box::new(held), plugins).expect("each root is a library");
            words,
            words: s("the chain is too long"),
            words: s("the plug-in makes no `Mid.Gone`"),
            written: format!("M{k}"),
            written: s("L.M"),
            written: s("L.M"),
            written: s(written),
            }
            }
            }
            }
            }
            }
            })
            })
            }),
            }),
            }),
            }),
            });
            },
            },
            },
            },
            },
            },
            },
            },
            },
            },
            },
            };
            };
            };
        "`a_b.t`: the module `H.a_b` cannot be had here"
        "`a_b.t`: the module `«package».a_b` cannot be had here"
        "`a_b` is already a name of this module (it has a child module of that name); bring this name in `as` another"
        "`a_b` is already a name of this module (the library has a child module of that name), and a module has one thing under one name; rename this declaration or the child module"
        "`a_b` is already a name of this module (the library has a child module of that name); bring the module in under another name (`use L as …`)"
        "a plug-in that states a tree".into()
        "abbrev pub a_b : Type 1\na_b = Type 0\n\npub t : Type 1\nt = Type 0\n",
        "it must be given as a `pub` child of `{parent}`, whose children are not declared by `mod` lines: the program that embeds antt gives them (`Plugin::children`)"
        "its plug-in (a plug-in that states a tree) does not build it, and the host's resolver has no text for it: the host is to hold the text in the resolver inside `WithPlugins` (`session::HeldTexts`), or the plug-in is to build the module"
        "L",
        "module `Elsewhere`: not found: `Elsewhere` is no child of the module that writes it and no module that a `use` line of it brings, and it is neither this library's name nor that of a library that it declares as a dependency"
        "module `Gone`: `Gone` is a module at the top of the library `Top`, and is not in scope here: a path's first name is read among this module's own `mod` children and what its `use` lines bring, and then among the libraries. From here it is `Top.Gone`"
        "module `P.A.Nope`: module `P.A` has no child `Nope`, and only a module has syntax to give"
        "module `P.Hid`: is private to `P` and the modules below it: to be named from `M2` {}",
        "module `Q.M`: this import brings syntax, which only a plug-in's module exports, and no plug-in is registered for `Q` here"
        "module `R.Own`: is private to `R` and the modules below it: to be named from `M3` it wants `pub mod Own` in `R`"
        "module `Reaches`: a path that is handed over as data begins at the libraries, and `Reaches` is none that `Top` may name: its own name, or a library that it declares as a dependency. The module `Reaches` of `Top` itself is `Top.Reaches`"
        "P",
        "P.A",
        "P.A.Open",
        "Sample",
        "Sample.Base",
        "Sample.Passes",
        "Top",
        "Top",
        "{back}"
        "{base}"
        "{behind:?}"
        "{far}"
        "{far}"
        "{files}"
        "{private}"
        "{unlisted}"
        "{why:?}"
        "{why}"
        "{why}"
        "{why}"
        "{why}"
        "{why}"
        "{}",
        "{}",
        "{}",
        "{}",
        "{}",
        "{}",
        &[
        &[
        &[
        &[
        &[
        &[
        &[
        &[
        &["app", "other"],
        &["Base", "Far", "Back"],
        &["K1", "R.X", "K3", "R.Y"],
        &["P.States", "Q.D", "Q.B", "Q.C"],
        &["S", "S.Kid", "M1", "R.Kid", "M2", "M3", "R"],
        &["Top.U"],
        &[("Mid", &[], MID), ("Top", &["Mid"], TOP)],
        &[("P", P), ("Q", Q)],
        &[("P", P)],
        &[("P", P)],
        &[("R", R), ("S", S)],
        &[("R", R)],
        &[],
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
        (
        (
        ("F", Some(&[("In", true), ("Out", true)]), Nothing),
        ("F.In", Some(&[]), File(T, "/no/such/folder/In.antt")),
        ("F.Out", Some(&[]), Text(T)),
        ("H", Some(&[("«a_b»", true)]), Text("from L use a_b\n")),
        ("H", Some(&[("«a_b»", true)]), Text("use L as a_b\n")),
        ("H.A", Some(&[("Hid", false), ("In", true)]), Text("")),
        ("H.A.Hid", Some(&[("Deep", true)]), Text("")),
        ("H.A.Hid.Deep", Some(&[]), Text(T)),
        ("H.A.In", Some(&[]), Passes(&[("H.A.Hid.Deep", "HD")])),
        ("H.m", Some(&[]), Passes(&[("H.p", "PP")])),
        ("H.p", Some(&[("B", true), ("Hid", false)]), Text("")),
        ("H.p.B", Some(&[]), Text(T)),
        ("H.p.Hid", Some(&[]), Text(T)),
        ("H.R1", Some(&[]), Text("pub r : Type 1\nr = H.m.PP.B.t\n")),
        ("H.«a_b»", Some(&[]), Text(T)),
        ("H.«a_b»", Some(&[]), Text(T)),
        ("H.«a_b»", Some(&[]), Text(T)),
        ("H.«a_b»", Some(&[]), Text(T)),
        ("Low", Some(&[("A", true)]), Nothing),
        ("Low.A", Some(&[]), Text(T)),
        ("Mid", Some(&[("B", true)]), Nothing),
        ("Mid.B", Some(&[]), Text("from Low.A use t\n")),
        ("Mid.B", Some(&[]), Text(T)),
        ("Mid.Hid", Some("Top.StatesHid"))
        ("Mid.Hid", Some(&[]), Text(T)),
        ("Mid.Loose", Some(&[]), Text(T)),
        ("N", None, File("pub mod Kid\n", "/no/such/folder/N.antt")),
        ("N", Some(&[("M", true)]), Nothing),
        ("N", Some(&[("M", true)]), Nothing),
        ("N.Kid", None, File(T, "/no/such/folder/N/Kid.antt")),
        ("N.M", Some(&[]), Built(&[])),
        ("N.M", Some(&[]), Text("")),
        ("package.«a_b»", Some(&[]), Text(T)),
        ("Q", Some(&[("B", true), ("C", true), ("D", true)]), Nothing),
        ("Q.B", Some(&[]), Built(&["P.Hid"])),
        ("Q.C", Some(&[]), Built(&["P.Loose"])),
        ("Q.D", None, Built(&["P.A"])),
        ("R", None, Text("pub mod Kid\nmod Own\npub mod Gone\n")),
        ("R", Some(&[("X", true), ("Y", true)]), Nothing),
        ("R.Own", None, Text(T)),
        ("R.X", Some(&[]), Built(&["R.Y"])),
        ("R.Y", Some(&[]), Built(&["R.X"])),
        ("Sample", Some(&[("Holds", true)]), Nothing),
        ("Sample", Some(children), Nothing),
        ("Sample.Base".into(), String::new(), true, None)
        ("Sample.Holds.Kid", Some(&[]), Text(T)),
        ("Top", Some(&[("U", true)]), Nothing),
        ("Top.Gone", Some(&[]), Text("from Mid.Gone use t\n")),
        ("Top.Nowhere", Some(&[]), Text("from Elsewhere.A use t\n")),
        ("Top.Reaches", Some(&[]), Text("from Low.A use t\n")),
        ("Top.Short", Some(&[]), Text("from Gone use t\n")),
        ("Top.StatesHid", Some(&[]), Built(&["Mid.Hid"])),
        ("Top.StatesLoose", Some(&[]), Built(&["Mid.Loose"])),
        ("Top.StatesLow", Some(&[]), Built(&["Low.A"])),
        ("Top.StatesShort", Some(&[]), Built(&["Reaches"])),
        ("Top.U", Some(&[]), Uses(&["Mid.B.t"])),
        ("W", Some(&[("Gone", true), ("Node", true)]), Nothing),
        ("W.Gone", Some(&[("Kid", true)]), Text("")),
        ("W.Gone.Kid", Some(&[]), Text(T)),
        ("W.Node", Some(&[("Kid", true)]), Nothing),
        ("W.Node.Kid", Some(&[]), Text(T)),
        (&*written, from.as_deref()),
        (children[0].1, children[5].1) = (base, open);
        (data.written, data.from, data.why)
        (ElabErrorKind::Internal, None, StoppedBy::ABug),
        (ElabErrorKind::Scope, None, StoppedBy::Errors),
        (ElabErrorKind::Scope, Some(Limit::Stack), StoppedBy::ALimit),
        (in_words("has gone"), "module `L.M` has gone"),
        (in_words("is odd"), "module `L.M` is odd"),
        (in_words("island"), "module `L.M`: island"),
        (in_words("it has no file"), "module `L.M`: it has no file"),
        (named.iter().zip(all))
        (StoppedBy::ABug, "bug"),
        (StoppedBy::ALimit, "limit"),
        (StoppedBy::Errors, "errors"),
        (words.clone(), data.from, data.why, json["on"].clone())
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
        )
        )),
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
        .expect("`app` declares it");
        .expect_err("it always refuses");
        .map(|(n, s)| (n.to_string(), s.to_string()));
        .map(|text| {
        .resolve(None, "Sample.Base")
        .resolve_or_why(None, "L.Kid")
        // (a child that is given, and spelled like the library)
        // (a matter can hold parts, and `Debug` does not show them: the held message has none)
        // (a module that the plug-in makes and that no parent states)
        // (a resolver that keeps nothing is handed no memo for its own modules, and has nothing to empty)
        // (its text is wanting: the resolver below holds none for it)
        // (the control: a node, of which the plug-in says that it has no such module)
        // (what the resolver inside keeps is reached through the texts that are held over it)
        // (where the text uses the syntax, the lexer refuses first, in the same words. It is not told which module it reads)
        // a `mod` line that is not marked `pub`
        // a child that the host gives and does not mark `pub`
        // an import that was itself stopped: its own report has the error
        // and each one above says the same of the module below it, at the top of the chain as near the bottom
        // and one that stopped at such an import: it names where it began, and that error once
        // the importer next to the error reads as it always did
        // the plug-in's own words, apart from the sentence around them
        [
        [
        ]
        ]
        ]
        ]),
        ],
        ],
        ],
        ],
        ],
        ],
        ],
        ],
        _ => None,
        _ => None,
        _: crate::names::NameTable<'_, 't>,
        a,
        antt_terms::with_large_stack(move |stack| {
        Arc::new(Stated { root, says, asked })
        assert!(bottoms_in(&stopped) > 0, "{k}");
        assert!(c.accepted(), "{:?}", c.stopped);
        assert!(held.message.matter().is_none(), "{k}");
        assert!(resolve.read("W.Gone").is_err() && resolve.wants_its_text("W.Gone"));
        assert!(resolve.read("W.Node").is_err() && !resolve.wants_its_text("W.Node"));
        assert!(words.ends_with(&remedy), "{words}");
        assert!(words.starts_with(&why.finding()), "{words}");
        assert_eq!(
        assert_eq!(
        assert_eq!(
        assert_eq!(
        assert_eq!(
        assert_eq!(
        assert_eq!(*bottom.error(), slip);
        assert_eq!(*words, data.words());
        assert_eq!(bottom.module(), began);
        assert_eq!(bottom.module(), format!("M{last}"));
        assert_eq!(bottoms_in(held), 0, "{k}");
        assert_eq!(of(&app, name).1, "", "{name}");
        assert_eq!(plugin.asked.take(), ["P.Hid", "P"]);
        assert_eq!(remedy.is_empty(), words == why.finding(), "{words}");
        assert_eq!(resolve.kept().is_some(), keeps);
        assert_eq!(said, row);
        assert_eq!(slip.kind, crate::elab::error::ElabErrorKind::Parse);
        assert_eq!(StoppedBy::of(&stopped), by, "{stopped:?}");
        assert_eq!(why.goes_on(), by_the_first_word, "{words}");
        assert_eq!(why.said_of("L.M"), said);
        assert_eq!(words.clone().err(), why.as_ref().map(WhyNot::words));
        axioms: Vec::new(),
        b,
        back.starts_with("module `app.Two`: ")
        base.contains("`Sample` is a library of this project that itself depends on `base`"),
        behind.modules.contains(&"Sample.Base".to_string()),
        bottom = Bottom::new(&format!("M{}", k + 1), &stopped);
        bottom: began_in("L.Low"),
        bottom: began_in("L.M"),
        Box::new(Keeping(none(), Default::default())),
        Box::new(none()),
        by,
        by,
        c,
        c.headers
        checked(&[("package", A_PATH_IN_PACKAGE)], L, &["package"]).join(""),
        child: child.clone(),
        child: s("Hidden"),
        child: s("Loose"),
        child: s("M"),
        children
        children_given: false,
        children_given: false,
        children_given: true,
        crate::report::terms_json(&mut o, &refused.into());
        cycle(2),
        cycle(3),
        d,
        data(4).2,
        data,
        declaring: &[&str],
        disk.check_under("app", roots, says, declaring).0
        e,
        e.limited_by(Some(Limit::Stack))
        e.lines_spelling(0, &theirs).join("\n"),
        e.message.finding(),
        Err(Refusal::new(at, format!("lent: {}", lent.join(", "))))
        Err(WhyNot::InWords {
        errors.map(|e| e.message.to_string()).collect()
        f,
        far.contains("`far` is no child of the module that writes it and no module that a `use` line of it brings, and it is neither this library's name nor that of a library that it declares as a dependency"),
        far.contains("`Sample` is a library of this project that library `far` does not declare as a dependency"),
        file: "/nowhere/antt-project.json".into(),
        files.contains("the project lists library `base` with the folder"),
        fn kept(&mut self) -> Option<&mut crate::session::Kept> {
        fn read(&mut self, _: &str) -> Result<crate::session::ModuleText, String> {
        fn read(&mut self, name: &str) -> Result<crate::session::ModuleText, String> {
        fn resolve(&mut self, _: Option<&str>, _: &str) -> Result<String, String> {
        for (name, deps) in [("Sample", vec![base]), ("Second", vec![sample, base])] {
        for _ in 0..3 {
        for cached in [None, Some(true)] {
        for k in 0..last - 1 {
        for kid in ["W.Gone.Kid", "W.Node.Kid"] {
        for name in ["Sample.Holds", "Sample.Holds.Kid"] {
        for name in declaring {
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
        format!("nor is `{name}` a name of module `P`, which has no text: the plug-in makes no `P`")
        from: Some(s("L.App")),
        g,
        given("P")
        goes_on: true,
        h,
        i,
        if !self.says.iter().any(tells) {
        if let Some(kept) = resolve.kept() {
        ImportRefused {
        ImportRefused::new("L.M", Some("App"), private.clone()),
        let (.., made) =
        let (_, children, _) = self.says.iter().find(|(module, ..)| *module == name)?;
        let (base, sample) = (at(&project, "base"), project.libraries.len());
        let (kind, at) = (
        let (last, slip) = (N - 1, stopped(N - 1));
        let (project, dir) = (self.project(declaring), self.0.join("cache"));
        let (words, data, ..) = &said[k];
        let (words, data, json, _) = &said[k];
        let _ = std::fs::remove_dir_all(&dir);
        let _ = std::fs::remove_dir_all(&self.0);
        let all: Vec<Result<(), String>> = (opened.imports().iter())
        let asked = Default::default();
        let at = crate::span::Span::default();
        let at = |name: &str| {
        let at = |p: &Project, name: &str| p.library(name).expect("a library");
        let began = |e: &crate::elab::error::ElabError| {
        let bottom = began(&next);
        let bottom = std::sync::Arc::new(Bottom::new("L.Low", &stopped));
        let built = match *made {
        let by_the_first_word = ["is ", "has ", "not found"]
        let c = check_modules(&names, &mut resolve, CheckOptions::on(stack)).expect("it opens");
        let c = check_modules(&names, &mut resolve, CheckOptions::on(stack)).expect("it opens");
        let c = check_modules(&roots, &mut resolve, CheckOptions::on(stack)).expect("it opens");
        let c = check_modules(&roots, &mut resolve, CheckOptions::on(stack)).expect("it opens");
        let c = crate::session::check_with("from N.Kid use t\n", "M", &mut resolve, opts);
        let child = |(name, public): &(&str, bool)| Child {
        let data = data.clone().unwrap_or_else(|| panic!("no data: {words}"));
        let data = data.clone().unwrap_or_else(|| panic!("no data: {words}"));
        let dir =
        let errors = m.decls.iter().flat_map(|d| &d.errors);
        let files = (0..N).map(|k| match k + 1 == N {
        let files = [
        let files = files.iter().map(|(n, s)| (n.to_string(), s.to_string()));
        let held = (disk.check_under("app", &["Sample.Holds"], HOLDS, &["app", "other"])).0;
        let held = bottom.error();
        let inner = holding(Box::new(MemoryModules(Map::default())), &[F]);
        let inner = holding(Box::new(MemoryModules(Map::default())), &[N]);
        let inner = holding(Box::new(MemoryModules(Map::from_iter(files))), &said);
        let inner = holding(Box::new(ProjectModules::new(project, at(own))), &said);
        let inner = holding(inner, &[P]);
        let its_own = said[its].1.clone().expect("it has the data");
        let lent: Vec<String> = (m.imports().iter())
        let lines = named.map(|module| ImportLine {
        let m = c.module(name).expect("it is reported");
        let mut children = [("", false); 7];
        let mut e = new(Message::from("a cause"));
        let mut held = crate::session::HeldTexts::new(Box::new(MemoryModules(Map::default())));
        let mut k = 0;
        let mut o = serde_json::json!({});
        let mut project =
        let mut resolve =
        let mut resolve = MemoryModules(Map::from_iter(files));
        let mut resolve = MemoryModules(Map::from_iter(files));
        let mut resolve = WithPlugins::new(inner, plugins).expect("each root is a library");
        let mut resolve = WithPlugins::new(inner, plugins).expect("each root is a library");
        let mut resolve = WithPlugins::new(inner, plugins).expect("each root is a library");
        let mut resolve = WithPlugins::new(inner, plugins).expect("each root is a library");
        let mut resolve = WithPlugins::new(inner, plugins).expect("each root is a library");
        let mut says = sample(CHILDREN);
        let named = ["L.Open", "L.Hidden", "L.Loose", "L.Nope"];
        let names = ["app.Two", "Sample.Passes", "Sample.Base", "Sample.Own"];
        let names: Vec<String> = roots.iter().map(|r| r.to_string()).collect();
        let names: Vec<String> = roots.iter().map(|r| r.to_string()).collect();
        let next = stopped(last - 1);
        let none = || format!("the plug-in makes no `{name}`");
        let opened = Entry::open("Host", &lines, &mut resolve, CheckOptions::on(stack));
        let opened = opened.unwrap_or_else(|_| panic!("the session opens"));
        let opts = CheckOptions::on(stack);
        let part = Part::from(refused.clone());
        let plugin = Stated::new("P", P);
        let plugins = (libraries.iter())
        let plugins = (trees.iter())
        let plugins = Plugins::new(plugins).expect("one for each root");
        let plugins = Plugins::new(plugins).expect("one for each root");
        let plugins = Plugins::new(vec![Arc::clone(&plugin) as Arc<dyn Plugin>]).expect("one");
        let plugins = Plugins::new(vec![Stated::new("F", F)]).expect("one");
        let plugins = Plugins::new(vec![Stated::new("N", N)]).expect("one");
        let plugins = Plugins::new(vec![Stated::new("W", W)]).expect("one");
        let plugins = Plugins::new(vec![Stated::new(root, SAMPLE)]).expect("one");
        let project = Project {
        let refused = crate::message::ImportRefused {
        let refused = ImportRefused {
        let remedy = why.remedy().unwrap_or_default();
        let roots = &["Two", "Sample.Passes", "Sample.Base", "Sample.Own"];
        let roots = ["F.In".to_string(), "F.Out".to_string()];
        let roots = ["M0".to_string()];
        let said: Vec<&[Says]> = libraries.iter().map(|(.., says)| *says).collect();
        let said: Vec<&[Says]> = trees.iter().map(|(_, says)| *says).collect();
        let slip = crate::elab::error::ElabError::new(kind, at, "a slip");
        let slip_said = slip.words();
        let Some(WhyNot::Stopped { bottom, .. }) = said[k].1.as_ref().map(|r| &r.why) else {
        let stopped = ElabError::new(kind, at, "it stopped").limited_by(limit);
        let stopped = planted(k % 8, refused);
        let stopped = |k: usize| {
        let tells = |(module, _, made): &Says| *module == name && matches!(made, Uses(_));
        let two = "from base.Nat use ℕ, suc\nfrom Sample.Base use one\n\nabbrev pub two : ℕ\ntwo = suc one\n";
        let words = why.words();
        let write = |rel: &str, text: &str| {
        libraries: [("Low", vec![]), ("Mid", vec![0]), ("Top", vec![1])]
        library: &'static str,
        library: app,
        lines,
        match *made {
        match place {
        matches!(
        module: s("L.M"),
        module: s("L.M"),
        module: Some(s("L.Nope")),
        mounts: Default::default(),
        mounts: Vec::new(),
        mut m: Filling<'_, 't>,
        name: "Sample.Base".into(),
        name: &str,
        named_from: None,
        named_from: Some(s("App")),
        native_extensions: Vec::new(),
        none.finding(),
        none.words(),
        Nothing,
        o["import_refused"],
        o["import_refused"].take(),
        of(&own, "Sample.Base"),
        of(&second, "Second.Hid").1,
        of_the_child: of_the_child.map(s),
        of_the_parent: s("it has no file"),
        Ok(PluginModule {
        OnDisk(dir)
        panic!("one plug-in: {behind:?}")
        parent: parent.clone(),
        parent: s("L"),
        parent: s("L"),
        parent: s("L"),
        Part::ImportRefused(refused) => Some((**refused).clone()),
        Part::ImportRefused(refused) => {
        plain.resolve_or_why(None, "a..b"),
        private.contains("is private to `Sample` and the modules below it"),
        project
        refused,
        refused,
        refused,
        resolve.read("Sample.Open").expect_err("nobody holds it"),
        roots.iter().map(|root| told(&c, root)).collect()
        roots.iter().map(|root| told(&c, root)).collect()
        roots.map(|root| c.module(&root).expect("reported").path.clone())
        roots: &'static [&'static str],
        said[0]
        said[0].contains("the module `H.A.Hid` cannot be had: is private to `H.A`"),
        said[10],
        said[1].0,
        said[2],
        said[3],
        said[3],
        said[3],
        said[3].0,
        said[4],
        said[4].0,
        said[5],
        said[5],
        said[6]
        said[6],
        said[6].0,
        said[6].contains("the plug-in makes no `R.Gone`"),
        said[7]
        said[7].ends_with(&format!(
        said[8]
        said[8]
        said[8].0,
        said[9]
        said[9].0
        said[9].0.ends_with("From here it is `package.Top.Gone`"),
        said[9].contains("a child module of that name"),
        SAMPLE,
        says
        says: &'static [Says],
        says[2].1 = Some(&[("t", true)]);
        self.asked.borrow_mut().push(name.to_string());
        self.check_under(library, roots, SAMPLE, &["app", "other"])
        self.root
        serde_json::json!({"written": "M", "from": "L.App", "why": "limit", "module": "L.M", "limit": "stack", "words": "the chain is too long"})
        Some(&[
        Some(&[("Inner", false), ("Open", true)]),
        Some(&[]),
        Some(&[]),
        Some(&[]),
        Some((*children)?.iter().map(child).collect())
        Some(ImportRefused {
        std::sync::Arc::clone(bottom)
        std::sync::Arc::new(crate::message::Bottom::new(module, &slip))
        Text(
        Text("from P.A.Inner use t\nuse P.Hid as H\n\npub o : Type 1\no = t\n"),
        Text("from P.Hid use t\n\npub a : Type 1\na = t\n"),
        Text("pub use Sample.Open as O\n"),
        told(&[("H", A_PATH)]),
        told(&[("H", BESIDE_A_MODULE)]),
        told(&[("H", BESIDE_AN_ATOM)]),
        told(&[("H", BESIDE_AN_ITEM)]),
        unlisted.contains("the project lists no library of that name"),
        unreachable!("it exports no syntax")
        unreachable!("it exports no syntax")
        unread: Vec::new(),
        vec![Stated::new("Sample", SAMPLE), Stated::new("Second", SECOND)];
        while k < 7 {
        why,
        why,
        why,
        why,
        why,
        why.contains("(that resolver answered with a module of a plug-in of its own)"),
        why.contains("library `app` does not declare as a dependency"),
        why.contains("module `Sample.Base`: `Sample` has no such child"),
        why.contains("module `Sample.Base`: is private to `Sample`"),
        why.contains("the modules of library `Sample` are made by a plug-in, and none is registered for `Sample` here"),
        why: WhyNot::AtALimit {
        WhyNot::at_the_top("Gone", "Top", PathCame::BehindPackage)
        WhyNot::InWords {
        WhyNot::no_child_to_give_syntax("L", "M"),
        WhyNot::no_such_beginning("L", "app", false),
        WhyNot::no_such_name("L.M", "x"),
        WhyNot::NoChildToGiveSyntax {
        WhyNot::NoSuchBeginning {
        WhyNot::NoSuchBeginning {
        WhyNot::NoSuchBeginning {
        WhyNot::NoSuchChild {
        WhyNot::NoSuchName {
        WhyNot::not_passed_on("L.M", "L", "M"),
        WhyNot::not_usable("a reason"),
        WhyNot::NotPassedOn {
        WhyNot::NotUsable { why: s("a reason") }
        WhyNot::Private {
        WithPlugins::new(Box::new(inner), one(OUTER)).expect("each root is a library");
        WithPlugins::new(Box::new(ProjectModules::new(project(), 0)), plugins).err()
        words: s("not found (no module `L.Nope` in this library)"),
        write(
        write(
        write(
        write(
        write("app/Kid.antt", "from Sample.Node.Kid use t\n");
        write("app/Private.antt", "from Sample.Own use t\n");
        write("app/Two.antt", two);
        write("base/antt-project.json", r#"{"name": "base", "src": "."}"#);
        write("base/Uses.antt", "from Sample.Base use one\n");
        write("far/antt-project.json", r#"{"name": "far", "src": "."}"#);
        write("far/Away.antt", "");
        write("far/Uses.antt", "from Sample.Base use one\n");
        write("other/Two.antt", two);
        write("src/Lib.antt", "");
        written: s("M"),
        |c, name| refused(c, name).0,
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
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
        })
        })
        });
        });
        },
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
    (
    (
    (
    (
    (
    (
    ("Back", true),
    ("Base", true),
    ("Far", true),
    ("Node", true),
    ("Open", true),
    ("Own", false),
    ("P.A.Inner", Some(&[]), Text(T)),
    ("P.Clash", Some(&[("t", true)]), Text(T)),
    ("P.Clash.t", Some(&[]), Text("")),
    ("P.Hid", Some(&[]), Text(T)),
    ("P.Loose", Some(&[]), Text(T)),
    ("P.Passes", Some(&[]), Text("pub use P.Hid as H\n")),
    ("P.States", Some(&[]), Built(&["P.Hid", "P.A"])),
    ("Passes", true),
    ("Sample.Back", Some(&[]), Built(&["app.Two"])),
    ("Sample.Far", Some(&[]), Text("use far.Away\n")),
    ("Sample.Node", None, Text("pub mod Kid\n")),
    ("Sample.Node.Kid", None, Text(T)),
    ("Sample.Open", Some(&[]), Text(T)),
    ("Sample.Own", Some(&[]), Text(T)),
    ("Sample.Own.t", Some(&[]), Text("")),
    ("Second", Some(&[("Ok", true), ("Hid", true)]), Nothing),
    ("Second.Hid", None, Built(&["Sample.Own"])),
    ("Second.Ok", None, Built(&["Sample.Base", "base.Nat"])),
    (m.stopped.as_ref().or_else(of_a_declaration)).map_or(String::new(), |e| e.message.finding())
    )
    )
    ) -> (Vec<Held>, Vec<crate::plugin::Behind>) {
    ) -> Result<(), Refusal> {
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
    );
    );
    );
    );
    );
    )];
    // (`Debug` shows every field of all that an error holds, a field that is added later too)
    // (a) the tree holds across libraries, as for files; (d) and so do the `mod` lines of a plug-in's text
    // (asked for by name, as a host asks)
    // (made in `app`'s session, loaded in `other`'s)
    // (Only a root of the session is read as a module at the top of the session's own library.)
    // (stated whole, so the whole path is what was written; and told as the written line of `Top.Reaches` is)
    // (the files' resolver by itself)
    // (the first state, checked until every module comes from the cache: so each change below meets checked files that are good)
    // (the module's name stands there as a text writes it: of a library called `package`)
    // (what stands round a leaf marked `syntax` is a module, all of it)
    // (where a path leaves the tree at a node with no text: the plug-in's own words, for the name and for the node)
    // (with the advice, which has the loader's reason)
    // a child that is stated and that the plug-in does not make: the plug-in's words, whole and alone, with the module's whole name
    // a library that does not declare the root: one that the root depends on, and one apart
    // a library that is reached and not declared is told as one that is not reached: as data, which a host puts in its own words
    // a module at the top of the importer's own library, by a line that is written and by an import that is stated
    // a module of `app` may be spelled like the plug-in's root, as like any other library that `app` declares
    // a resolver: one that tells its reasons apart, through two that wrap it; and one that has `resolve` alone
    // and a limit that the loader met
    // Holds row `k`'s bottom to the module `began` and to the error of row `its`.
    // imports that a plug-in states: the words leave the importer out, and the data has it
    // no file is a module of such a library
    // the module that a plug-in's `use` line leads to joins the imports that are lent in words
    // the one remedy that stands after a semicolon
    // the session's own library may be the plug-in's: its modules are then the session's own, and the run still rests on it
    // what it says to write is spelled for the text: a given child covers the library's name there
    // what stopped the module, in the report
    // what the root does not declare, its modules cannot name: in a text, and in a stated import
    // words from outside join a module's name by their first word, through either of the two ways in
    /// (`Sample.Own`, which declares `t`, has a child `t`)
    /// a text, and the file that it lies in
    /// cache, with `Sample` saying `says` and the libraries `declaring` declaring it: each module that the session held, and the
    /// library of `declaring` declares `Sample` too.
    /// no groups, and for each of these a line stated that passes a module on: `pub use PATH as NAME`
    /// no groups, and these `use` lines stated. Its filling is refused, in words that list what [`Filling::imports`] lends: so a test hears of it
    /// no groups, and these imports stated
    /// nothing: a node that has children and no text
    /// plug-ins behind the run, each with its modules.
    /// Texts in memory, and what has been seen through this resolver.
    /// The modules `roots`, as a module of the library `library` writes them, checked in a session of that library over the one
    /// The project as the host lists it: with `Sample`, which declares `base`, and `Second`, which declares `Sample` and `base`. Each
    [
    ]
    ] {
    ] {
    ];
    ];
    ];
    ];
    ];
    ];
    ];
    ];
    ];
    ];
    ];
    ];
    ];
    ];
    ];
    ];
    ];
    ];
    ];
    ];
    ];
    ];
    ];
    ];
    antt_terms::with_large_stack(move |stack| {
    antt_terms::with_large_stack(move |stack| {
    antt_terms::with_large_stack(move |stack| {
    asked: crate::tests::cells::RefCell<Vec<String>>,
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
    assert!(
    assert!(
    assert!(
    assert!(
    assert!(
    assert!(
    assert!(
    assert!(!none.why.goes_on());
    assert!(!of(&app, "Sample.Base").2 && of(&other, "Sample.Base").2);
    assert!(resolve.wants_its_text("Sample.Open"));
    assert!(why.contains("a child module of that name"), "{why}");
    assert!(why.contains("so `pub use` cannot pass it on"), "{why}");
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
    assert_eq!((&*written, from.as_deref()), ("Gone", Some("Top.Short")));
    assert_eq!((&*written, from.as_deref()), ("Low", Some("Top.Reaches")));
    assert_eq!(behind.root, "Sample");
    assert_eq!(e.lines_spelling(0, &|_| None), e.lines(0), "{name}");
    assert_eq!(lent, ["lent: Mid.B true"]);
    assert_eq!(of(&app, "app.Kid").1, "");
    assert_eq!(of(&app, "Sample.Base").3.as_deref(), Some("Sample"));
    assert_eq!(of(&other, "other.Two").1, "");
    assert_eq!(of(&second, "Second.Ok").1, "");
    assert_eq!(paths, [Some("/no/such/folder/In.antt".into()), None]);
    assert_eq!(project().module_of(std::path::Path::new("/X.antt")), None);
    assert_eq!(project().usable_module(&alike), Ok(()));
    assert_eq!(read, [("N", None), ("N.Kid", None)]);
    assert_eq!(register("Sample"), None);
    assert_eq!(said.len(), rows.len());
    assert_eq!(said[..2], ["", ""]);
    assert_eq!(said[..3], ["", "", ""]);
    assert_eq!(said[..3], ["", "", ""]);
    assert_eq!(said[..5], ["", "", "", "", ""]);
    assert_eq!(said[0], wanting);
    assert_eq!(said[0].2["why"], "no-such-beginning");
    assert_eq!(said[1..], ["", ""]);
    assert_eq!(said[1..], [from("H.R2"), from("H.R3")]);
    assert_eq!(said[6].2["behind_package"], false);
    assert_eq!(said[7].2["came"], "behind-package");
    assert_eq!(said[8].2["came"], "as-data");
    assert_eq!(said[9].2["behind_package"], true);
    assert_eq!(short, Err(WhyNot::no_such_beginning("M", "Top", false)));
    assert_eq!(why, WhyNot::at_the_top("Gone", "Top", PathCame::Plain));
    assert_eq!(why, WhyNot::at_the_top("Reaches", "Top", PathCame::AsData));
    assert_eq!(why, WhyNot::no_such_beginning("Low", "Top", false));
    assert_eq!(why, WhyNot::no_such_beginning("Low", "Top", true));
    assert_eq!(why.module().as_deref(), Some("Top.Gone"));
    assert_eq!(why.said_of("L.Kid"), "module `L.Kid` is odd");
    assert_eq!(why.said_of("L.Kid"), "module `L.Kid` is odd");
    assert_eq!(WhyNot::no_plugin("Q"), WhyNot::NoPlugin { root: s("Q") });
    assert_eq!(WhyNot::private("L", "M", Some("App"), true), private);
    assert_eq!(wrapped.resolve(Some("Top.M"), "Low.A"), Err(why.words()));
    assert_eq!(wrapped.resolve_or_why(None, "M"), Ok(s("Top.M")));
    assert_eq!(wrapped.resolve_or_why(None, "Top.M"), Ok(s("Top.M")));
    assert_eq!(written, "Elsewhere");
    assert_eq!(written, "Gone");
    assert_eq!(written, "Low.A");
    assert_eq!(written, "Mid.Gone");
    assert_eq!(written, "Reaches");
    Box::new(held)
    Bracket, BuiltModule, Filling, Plugin, PluginModule, Plugins, Refusal, Scope, WithPlugins,
    Built(&'static [&'static str]),
    Cache, CheckOptions, Child, LibraryChecked, MemoryModules, ModuleOrigin, Modules,
    checked_and_told(trees, files, roots, wrong)
    const A_CHILD_COMES: &[Says] = &{
    const A_PATH: &[Says] = &[
    const A_PATH_IN_PACKAGE: &[Says] = &[
    const BASE_PRIVATE: &[Says] = &sample(&with(false, true));
    const BASE_UNSTATED: &[Says] = &sample(&[("Own", false), ("Open", true), ("Passes", true)]);
    const BESIDE_A_MODULE: &[Says] = &[
    const BESIDE_AN_ATOM: &[Says] = &[
    const BESIDE_AN_ITEM: &[Says] = &[
    const F: &[Says] = &[
    const fn with(base: bool, open: bool) -> [(&'static str, bool); 7] {
    const H: &[Says] = &[
    const H: &[Says] = &[
    const HOLDS: &[Says] = &[
    const INNER: &[Says] = &[
    const L: &[(&str, &str)] = &[(
    const LOW: &[Says] = &[
    const MID: &[Says] = &[
    const MID: &[Says] = &[
    const N: &[Says] = &[
    const N: usize = 300;
    const OPEN_PRIVATE: &[Says] = &sample(&with(true, false));
    const OUTER: &[Says] = &[
    const Q: &[Says] = &[
    const R: &[Says] = &[
    const R: &[Says] = &[
    const S: &[Says] = &[("S", None, Text("pub mod Kid\n")), ("S.Kid", None, Text(T))];
    const TOP: &[Says] = &[
    const TOP: &[Says] = &[
    const W: &[Says] = &[
    crate::report::terms_json(&mut o, &e.message);
    crate::report::terms_json(&mut o, &refused.into());
    File(&'static str, &'static str),
    files: &'static [(&'static str, &'static str)],
    files: &'static [(&'static str, &'static str)],
    fn build(&self, _: &Bracket<'_>, _: &mut Scope<'_, '_, '_>) -> Result<Node, Refusal> {
    fn check(&self, library: &'static str, roots: &'static [&'static str]) -> Vec<Held> {
    fn check_under(
    fn children(&self, name: &str) -> Option<Vec<Child>> {
    fn describe(&self) -> String {
    fn drop(&mut self) {
    fn fill<'t>(
    fn format(&self, _: &Bracket<'_>, _: &mut FmtScope<'_>) -> Result<String, Refusal> {
    fn in_full(c: &LibraryChecked, name: &str) -> String {
    fn module(&self, name: &str) -> Result<PluginModule, String> {
    fn new(root: &'static str, says: &'static [Says]) -> Arc<Stated> {
    fn new(tag: &str) -> OnDisk {
    fn project(&self, declaring: &[&str]) -> Project {
    fn root(&self) -> &str {
    for (by, named) in [
    for (keeps, inner) in [true, false].into_iter().zip(inners) {
    for (kind, limit, by) in [
    for (name, _, made) in trees.iter().copied().flatten() {
    for (said, row) in said.into_iter().zip(rows) {
    for (why, said) in rows {
    for (words, why) in &lines {
    for cached in [false, true] {
    for k in 0..16 {
    for name in ["base.Nat", "Sample.Own", "Sample.Base", "app.Two"] {
    format!(
    found.unwrap_or_else(|| panic!("{name}: {all:?}")).clone()
    impl Modules for Keeping {
    impl Modules for Odd {
    let (_, _, why) = data(9);
    let (own, behind) = disk.check_under(
    let (parent, child) = (s("L"), s("M"));
    let (parent, child) = (s("L"), s("M"));
    let (written, _, why) = data(1);
    let (written, _, why) = data(2);
    let (written, _, why) = data(5);
    let (written, _, why) = data(7);
    let (written, _, why) = data(8);
    let (written, from, why) = data(0);
    let (written, from, why) = data(3);
    let (written, from, why) = data(6);
    let [a, b, c, d, e, f, g, h, i] = BELOW;
    let [behind] = &behind[..] else {
    let alike = crate::project::ModuleRef {
    let app = disk.check("app", &["Two", "Private", "Kid"]);
    let app = project().library("app").expect("a library");
    let at = crate::span::Span { start: 0, end: 1 };
    let at = crate::span::Span { start: 3, end: 7 };
    let available = crate::scope::Available::from_iter([(s("L.Kid"), Err(s("is odd")))]);
    let back = of(&own, "Sample.Back").1;
    let base = of(&disk.check("base", &["Uses"]), "base.Uses").1;
    let began_in = |module: &str| {
    let both: &[&str] = &["app", "other"];
    let bottom = |k: usize, began: &str, its: usize| {
    let bottoms_in = |e: &ElabError| format!("{e:?}").matches("Bottom {").count();
    let cycle = |k: usize| {
    let data = e.message.found().iter().find_map(|part| match part {
    let data = |k: usize| {
    let disk = OnDisk::new("deps");
    let disk = OnDisk::new("listed");
    let disk = OnDisk::new("not-held");
    let disk = OnDisk::new("outlives");
    let disk = OnDisk::new("passes-on-a-child");
    let disk = OnDisk::new("stated");
    let e = (m.stopped.as_ref()).unwrap_or_else(|| panic!("{name} stopped"));
    let far = of(&disk.check("far", &["Uses"]), "far.Uses").1;
    let far = of(&own, "Sample.Far").1;
    let files = register("base").expect("refused");
    let found = all.iter().find(|m| m.0 == name);
    let from = |reader: &str| said[0].replace("H.R1", reader);
    let headers = antt_terms::with_large_stack(move |stack| {
    let hidden = WhyNot::Private {
    let in_words = |words: &str| WhyNot::in_the_words_of_a_resolver(Some("L.M"), s(words));
    let inner = Box::new(ProjectModules::new(project, own));
    let inner = holding(Box::new(ProjectModules::new(project, 2)), &[]);
    let inner = WithPlugins::new(none, one(INNER)).expect("each root is a library");
    let inners: [Box<dyn Modules>; 2] = [
    let lent = checked_over_libraries(
    let lines: Vec<Line> = antt_terms::with_large_stack(move |stack| {
    let loaded = crate::scope::with_reasons_in_words(&available);
    let loose = WhyNot::NoSuchChild {
    let m = (c.module(name)).unwrap_or_else(|| panic!("{name} is reported"));
    let m = (c.module(name)).unwrap_or_else(|| panic!("{name} is reported"));
    let mut alone = ProjectModules::new(project(), app);
    let mut bottom = Bottom::new("M0", &ElabError::new(ElabErrorKind::Parse, at, "a slip"));
    let mut held = crate::session::HeldTexts::new(inner);
    let mut o = serde_json::json!({});
    let mut o = serde_json::json!({});
    let mut plain = MemoryModules(Map::default());
    let mut resolve =
    let mut resolve = WithPlugins::new(inner, plugins).expect("each root is a library");
    let mut wrapped = WithPlugins::new(inner, plugins).expect("each root is a library");
    let name = alone
    let neither = |of_the_child: Option<&str>| WhyNot::NeitherChildNorName {
    let new = |message: Message| ElabError::new(ElabErrorKind::Scope, at, message);
    let no_text = |name: &str| {
    let none = Box::new(MemoryModules(Map::default()));
    let none = crate::plugin::not_registered("Q.M");
    let none = || MemoryModules(Map::default());
    let nope = WhyNot::InWords {
    let of = |written: &str, from: &str, why: WhyNot| {
    let of_a_declaration = || m.decls.iter().flat_map(|d| &d.errors).next();
    let one = |says| Plugins::new(vec![Stated::new("N", says) as Arc<dyn Plugin>]).expect("one");
    let other = disk.check("other", &["Two"]);
    let own = project.library("app").expect("a library");
    let paths = antt_terms::with_large_stack(move |stack| {
    let planted = |place: usize, refused: ImportRefused| {
    let plugins = ["Low", "Mid", "Top"].map(|root| Stated::new(root, says) as Arc<dyn Plugin>);
    let plugins = Plugins::new(plugins).expect("one for each root");
    let plugins = Plugins::new(plugins.into()).expect("one for each root");
    let plugins: Vec<Arc<dyn Plugin>> =
    let private = format!(
    let private = of(&app, "app.Private").1;
    let private = WhyNot::Private {
    let project = disk.project(&["app", "other"]);
    let project = Project {
    let project = || disk.project(&["app"]);
    let read: Vec<_> = (headers.iter().map(|h| (h.name.as_str(), h.path.clone()))).collect();
    let refused = crate::message::ImportRefused {
    let register = |root: &'static str| {
    let rests = |by| WhyNot::Stopped {
    let rows = [
    let rows = [
    let run = |says, declaring: &[&str]| {
    let s = str::to_string;
    let s = str::to_string;
    let s = str::to_string;
    let s = str::to_string;
    let s = str::to_string;
    let s = str::to_string;
    let said = antt_terms::with_large_stack(move |stack| {
    let said = checked(
    let said = checked(
    let said = checked(
    let said = checked(&[("H", H)], &[], &["H.R1", "H.R2", "H.R3", "H.R4"]);
    let said = checked_and_told(
    let said = checked_and_told(
    let said = checked_and_told(&[("H", H)], &[], &["H.R1", "H.R2", "H.R3"], in_full);
    let said = checked_over_libraries(
    let says: &'static [Says] = &[];
    let second = disk.check("Second", &["Ok", "Hid"]);
    let short = wrapped.resolve_or_why(Some("Top.M"), "M");
    let stopped = |by| WhyNot::Stopped {
    let theirs = |part: &Part| match part {
    let told = |says: &'static [(&'static str, &'static [Says])]| checked(says, L, &["H"]).join("");
    let unlisted = register("Elsewhere").expect("refused");
    let wanting = "module `W.Gone`: its plug-in (a plug-in that states a tree) does not build it, and the host's resolver has no text for it (not found (no module `W.Gone` in this library)): the host is to hold the text in the resolver inside `WithPlugins` (`session::HeldTexts`), or the plug-in is to build the module";
    let warm = || {
    let why = (wrapped.resolve_or_why(Some("Top.M"), "Low.A")).expect_err("reached, not declared");
    let why = alone.read(&name).expect_err("no plug-in");
    let why = loaded["L.Kid"].as_ref().expect_err("it has a reason");
    let why = Odd
    let why = of(&run(A_CHILD_COMES, both), "Sample.Own").1;
    let why = of(&run(BASE_PRIVATE, both), "app.Two").1;
    let why = of(&run(BASE_UNSTATED, both), "app.Two").1;
    let why = of(&run(OPEN_PRIVATE, both), "Sample.Passes").1;
    let why = of(&run(SAMPLE, &["other"]), "app.Two").1;
    let why = resolve.read("N.M").expect_err("no text");
    let words = plain.resolve(None, "a..b").expect_err("an empty segment");
    libraries: &'static [(&'static str, &'static [&'static str], &'static [Says])],
    Nothing,
    Option<crate::message::ImportRefused>,
    own: &'static str,
    Passes(&'static [(&'static str, &'static str)]),
    ProjectModules, check_modules,
    root: &'static str,
    roots: &'static [&'static str],
    roots: &'static [&'static str],
    roots: &'static [&'static str],
    says: &'static [Says],
    serde_json::Value,
    String,
    String,
    struct Keeping(MemoryModules, crate::session::Kept);
    struct Odd;
    Text(&'static str),
    told: fn(&LibraryChecked, &str) -> T,
    told: fn(&LibraryChecked, &str) -> T,
    trees: &'static [(&'static str, &'static [Says])],
    trees: &'static [(&'static str, &'static [Says])],
    type Line = (Result<(), String>, Option<WhyNot>);
    use crate::elab::error::{ElabError, ElabErrorKind, Limit, Related, Sides};
    use crate::elab::error::{ElabError, ElabErrorKind, Limit};
    use crate::message::Part;
    use crate::message::PathCame;
    use crate::message::WhyNot;
    use crate::message::WhyNot;
    use crate::message::WhyNot;
    use crate::message::{Bottom, ImportRefused, Message, Part, StoppedBy, WhyNot};
    use crate::message::{Bottom, StoppedBy, WhyNot};
    use crate::message::{ImportRefused, StoppedBy, WhyNot};
    use crate::message::{ImportRefused, WhyNot};
    use crate::message::{Part, WhyNot};
    use crate::message::{StoppedBy, WhyNot};
    use crate::session::entry::{Entry, ImportLine};
    use serde_json::json;
    Uses(&'static [&'static str]),
    warm();
    warm();
    warm();
    warm();
    warm();
    warm();
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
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
#[derive(Clone, Copy)]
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
) -> Vec<String> {
) -> Vec<T> {
) -> Vec<T> {
);
// ----------------------------------------------------------------------------- beside a project
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! A plug-in's root is a library whose modules come from code and not from a folder ([`crate::plugin`]). The host lists
//! file's module holds for a plug-in's, by the same code: who may name it, what it may name, what its `mod` lines do, and
//! the root in the project like any library, and for each module the plug-in states what a file would. So what holds for a
//! where its messages point.
/// (a) A module of a plug-in's can be private, by the rule that files have: a child that is not `pub` is open to its parent and
/// (b) The same holds for the imports that a plug-in states for a module that it fills.
/// (b) under a project: an import that is stated for a module of one root is held to the other root's tree, and to what its own
/// (c) A plug-in's root is a library of the project. A library that declares it names its modules, and one that does not
/// (d) `mod` lines work in a text that a plug-in serves: where it states no children for a module, they are read off the
/// (g) The text of a module that its plug-in does not build comes with the file that it lies in, if the host's resolver says that, and
/// [`checked`], with what `told` tells of each of `roots`.
/// [`crate::message::WhyNot::Stopped`] reads it off the error where the stops began.
/// [`the_refusal_of_an_import_is_data`] for what only a project's libraries draw, and for imports that a plug-in states. `Top` declares `Mid`, which declares `Low`: so `Top` reaches
/// `inner`, with the texts that the plug-ins of `trees` have and do not build held over it.
/// `Low` and does not declare it.
/// `P` is a node with no text. `P.Hid` is private to it, and `P.A.Inner` to `P.A`. The plug-in makes `P.Loose`, and no parent
/// `Sample`, a node with no text that has the children `children`, and the modules below it.
/// `Scoper::with_modules` over an `Available` of words. The data comes by new methods beside them, and says the same.
/// A caller tries to nest one [`crate::message::Bottom`] in another, each in the error of the next, by every kind of place in which an error can hold a part. Each comes out flat, and keeps its
/// A child that a host gives in the marks of an escape is held by its characters: the text beside it may not have that name. The tree keeps the string as it came, and
/// A module that its plug-in has and does not build, and for which the host's resolver has no text, is refused in words that name both,
/// A module whose children are given is loaded from the cache like any other, though it brings a child of its own in under the child's
/// A path that goes through a child which is given as private is refused for that, whatever other road has the lower module at hand: here a row that a host's line makes, `pub use H.A.Hid.Deep
/// A plug-in is asked for a module at most once through one resolver, however often the module's text is wanted or it is
/// A plug-in that says what it is given to say, and notes the modules that it is asked for.
/// A project on disk, removed on drop: the libraries `app`, `other`, `base` and `far` of files.
/// A row that a host's line makes is a row like any other, and a child that a host gives is a child like any other. `H.m` is built, with `pub use H.p as PP` stated as data. `H.p` has the
/// A second root, which declares `Sample` and `base`.
/// as HD` in `H.A.In`, named behind a qualifier and by a whole path.
/// asked whether the module can be had; and again once what the resolver kept is emptied.
/// by a front end that writes only the kind and the whole path.
/// cannot. Its own modules name those of the libraries that it declares, and their own library's, whoever's
/// child `B` by the plug-in's word, with no `mod` line. From `PP` a path goes down to `B`, which is fetched for it, whatever else the text names. A child that is
/// declares as dependencies, and what it says. With what `told` tells of each.
/// Each maker gives what the literal gives ([`crate::message::WhyNot::private`] and those beside it).
/// For each of `roots`, what is wrong with it when it is checked with the plug-ins `trees`, each given by its root and what it
/// given as private stops it.
/// held to what was read: an editor would take the file for changed at every look.
/// How a reason joins a module's name ([`crate::message::WhyNot::goes_on`]) is what its first word says: "is …", "has …" and "not found …" finish a sentence that the name begins, and all else
/// However long a chain of imports is, each importer's refusal names the module at the bottom and its error once, and all of them share that one error. Before, each quoted the refusal of
/// is refused: the text of a built one is for places, and is no source.
/// is worked out anew in every run.
/// its report states.
/// kind, place, limit and words (`tools/recursion-audit/allowed.txt` rests on this).
/// library and no plug-in is registered for it.
/// lists the data, and a front end spells the sentence its own way. Here: over modules in memory, beside the plug-in `P`.
/// module's header, as a file's are. A line whose child the plug-in does not make is refused in the plug-in's words.
/// module. A name of a module is not spelled like a child of it.
/// No checked file outlives what the plug-in states or what the project declares, though no text has moved: who may name what
/// nothing can load such a child: "H.«a_b»" is no module's name. So a host hands a child's name plain.
/// One module of a plug-in: its name; its children, each with whether it is `pub`, or `None` to have its `mod` lines read; and
/// One module that a session held: its name, what is wrong with it, whether it came from the cache, and the library that
/// Over a project's files, a text that the host forgot to hold is told as that. The files' resolver would say that no plug-in is
/// own name: that row is no clash with the child ([`crate::artifact::Stated::row_spellings`]).
/// path in a term closes: `tests::modules::the_modules_on_a_cycle_that_a_path_closes`.)
/// plug-in states goes by that statement, and reads no text on the way.)
/// registered for the library, which is untrue here, and is left out.
/// remedy.
/// root declares.
/// says, beside the library modules `files`, which are held in memory.
/// session it is. One checked file of a module of it serves the sessions of two libraries.
/// stands after a colon. So the scope checker told it before the reasons were data, and so each sentence still reads. And the words are the finding and then the
/// states it.
/// The modules `roots`, by their whole names, checked in a session of the library `own` of a project whose libraries are all plug-ins': each is given by its root, the roots that it
/// The modules below `Sample`.
/// the modules below that, and to nobody else. A module that no parent states is none. `pub use` passes on no private
/// The modules on a cycle of imports are data, each before the one that it imports: the first is the module that the refused line names, the last the module that the line stands in.
/// the one below it whole, so that what was printed and held grew as the square of the chain's length.
/// The refusal of an import is a part of the message, as data: which kind of reason it has, with the paths whole. antt's words are what they were, the report
/// The text of a plug-in's module is hashed with what the plug-in states of it. So where its header is read for a walk, no file is
/// The words name them as before. Here: three texts by their `use` lines, and two modules that a plug-in builds, by the imports that it states. (A cycle that a
/// then a report names the file.
/// What a child of `parent` is told that it wants, where the children of `parent` are stated and there is no `mod` line to mend.
/// What a host could call before the reasons were data it calls as before, and is lent antt's words: [`Modules::resolve`], `Entry::import` and `Entry::imports`, and
/// What a host gets wrong when it registers a plug-in over a project, and what is said where the project lists a plug-in's
/// What a module is made of.
/// What is told of the refusal of an import that stopped a module: antt's words for what was found; the refusal as data; the report's key for it; and the lines as spelled
/// What is wrong with the module `name` of `c`: what stopped it, or else the first error of a declaration of it. Empty: nothing.
/// what it is made of.
/// What stopped a module is read off the marks of the error that stopped it: a limit before a bug, and a bug before errors ([`crate::message::StoppedBy::of`]). The maker of
/// What the children of `Sample` are, as a rule.
/// What the host's resolver answers for a module that the plug-in does not build is a text. An answer that is itself a plug-in's module
/// wherever its text is wanted. It is not taken for a node without text, which has no names but its children. (A path to a child that the
];
];
];
];
const BELOW: [Says; 9] = [
const CHILDREN: &[(&str, bool)] = &[
const fn sample(children: &'static [(&'static str, bool)]) -> [Says; 10] {
const P: &[Says] = &[
const SAMPLE: &[Says] = &sample(CHILDREN);
const SECOND: &[Says] = &[
const T: &str = "pub t : Type 1\nt = Type 0\n";
enum Made {
fn a_checked_file_does_not_outlive_the_tree_or_the_dependencies() {
fn a_child_given_in_marks_takes_the_name_of_its_characters() {
fn a_maker_gives_what_the_literal_gives() {
fn a_module_that_is_not_built_and_has_no_text_is_refused_for_good() {
fn a_module_that_passes_on_a_given_child_is_loaded_from_the_cache() {
fn a_path_goes_down_from_a_module_that_a_hosts_line_passes_on() {
fn a_path_through_a_child_that_is_given_as_private_is_refused_beside_a_hosts_row_for_the_lower_module()
fn a_plug_in_is_asked_for_a_module_once() {
fn a_plug_ins_module_is_named_by_the_rule_that_files_have() {
fn a_plug_ins_root_is_a_library_with_dependencies() {
fn a_plug_ins_text_states_its_file() {
fn a_reason_joins_a_modules_name_as_its_first_word_says() {
fn a_root_that_the_project_does_not_list_is_refused() {
fn a_stated_import_is_held_to_the_tree_of_another_root() {
fn a_stated_import_of_a_plug_ins_module_is_held_to_the_tree() {
fn a_text_that_is_not_held_over_a_project_is_told_as_that() {
fn checked(
fn checked_and_told<T: Send + 'static>(
fn checked_over_libraries<T: Send + 'static>(
fn each_importer_on_a_chain_tells_the_error_at_the_bottom_once() {
fn given(parent: &str) -> String {
fn holding<'r>(inner: Box<dyn Modules + 'r>, trees: &[&[Says]]) -> Box<dyn Modules + 'r> {
fn of(all: &[Held], name: &str) -> Held {
fn refused(c: &LibraryChecked, name: &str) -> Refused {
fn the_header_of_a_plug_ins_text_is_held_to_no_file() {
fn the_mod_lines_of_a_plug_ins_text_declare_its_children() {
fn the_modules_on_a_cycle_are_data() {
fn the_old_methods_lend_words_and_the_new_ones_the_data() {
fn the_refusal_of_an_import_across_libraries_is_data() {
fn the_refusal_of_an_import_is_data() {
fn the_text_of_a_module_that_is_not_built_is_no_other_plug_ins() {
fn what_stopped_a_module_is_read_off_its_errors_marks() {
fn where_a_stop_began_holds_no_other_such_place() {
fn wrong(c: &LibraryChecked, name: &str) -> String {
impl Drop for OnDisk {
impl OnDisk {
impl Plugin for Stated {
impl Stated {
struct OnDisk(std::path::PathBuf);
struct Stated {
type Held = (String, String, bool, Option<String>);
type Refused = (
type Says = (&'static str, Option<&'static [(&'static str, bool)]>, Made);
use crate::build::Node;
use crate::fmt::FmtScope;
use crate::hash::Map;
use crate::plugin::{
use crate::project::{Library, Project, Source};
use crate::session::{
use Made::{Built, File, Nothing, Passes, Text, Uses};
use std::sync::Arc;
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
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
