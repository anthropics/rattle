

































































































                        != NAT.len() + "pub record ".len()
                        ..Default::default()
                        .2
                        .and_then(|f| m.global(f))
                        .contains("cites `p`, which is private to `Ask.Home`"),
                        .flat_map(|lane| (0..1 << 12).map(move |n| (1 << 31) + (lane << 23) + n)),
                        .map(|e| e.kind),
                        at: crate::span::Handle(1).into(),
                        Err(r) => format!("{:?}", r.message).contains("private"),
                        let z = brings(&["M.{z}"]);
                        m.term(&mut names, &mut g, place(FOO_OR_Z, "z"), &z)?
                        module: module.to_string(),
                        Ok(_) => false,
                        panic!("a constructor")
                        uses: super::leaves(&["M.{foo}"]),
                        || !table.named("foo").is_empty()
                        || m.global(none).is_some()
                    != NAT.len() + "pub record ".len();
                    "--@ asked",
                    "--@ imports-written",
                    "--@ not-had",
                    "--@ reaches",
                    "--@ saw",
                    "--@ walked",
                    "from T use y as t\nfrom M use N\n\nabbrev pub y : N\ny = t\n".to_string(),
                    "User",
                    && before
                    (0..16u32)
                    ..Default::default()
                    .collect(),
                    .contains("module `Ask.Field` cites `a`, which is private to `K`"),
                    .contains("module `Ask.Unasked` cites `k`, which is private to `K`"),
                    .is_some_and(|row| !row.table.named("foo").is_empty());
                    .map(|module| crate::plugin::BuiltImport {
                    .map_or(String::new(), |e| e.message.finding().to_string()),
                    at: crate::span::Handle(1).into(),
                    crate::span::Handle(0),
                    crate::span::Handle(0),
                    Err(_) => cx.term(second),
                    Err(_) => {
                    g.constructor_ref(vec![by_number(&m, cited)], at),
                    g.constructor_ref(vec![id(&mut m, "M", "z")], at),
                    g.global(by_number(&m, "U"), at),
                    g.global(by_number(&m, cited), at),
                    g.universe(Level::num(0), at),
                    id(&mut m, "M", "N"),
                    let none = crate::ast::GlobalId(u32::MAX - 7);
                    let scope = GuestScope {
                    let Some(GlobalKind::Con { sort }) = m.global(id("c")).map(|e| e.kind) else {
                    m.field(id("R"), &nm("a"))
                    m.field(none, &nm("a")).is_some()
                    m.global(id("R")).expect("a row").site.span.start as usize
                    m.global(sort).expect("a row").name == "B"
                    match m.term(&mut names, &mut g, place("x", "x"), &scope) {
                    module: "M".into(),
                    Ok(n) => n,
                    Ok(n) => Ok(n),
                    panic!("a constructor")
                    Some(GlobalKind::Field { public: true, .. })
                    text,
                    text,
                    unfolding: vec![listed],
                    }
                    }
                    })
                    };
                    };
                !before.0
                "antt-looks-made-public-{tag}-{session_wanted}-{}",
                "Ask.All",
                "Ask.Base",
                "Ask.Beside",
                "Ask.BesideBlock",
                "Ask.BesideUnfolds",
                "Ask.Block",
                "Ask.BothWays",
                "Ask.Bottom",
                "Ask.ByLemma",
                "Ask.ByPath",
                "Ask.Calls",
                "Ask.CallsE",
                "Ask.Cites" | "Ask.CitesKept" | "Ask.Unasked" | "Ask.Shut" | "Ask.Holds.Below",
                "Ask.Cites",
                "Ask.CitesKept",
                "Ask.Con",
                "Ask.Far",
                "Ask.FarOwn",
                "Ask.Field",
                "Ask.Handed",
                "Ask.Hidden",
                "Ask.Hint",
                "Ask.Holds",
                "Ask.Holds.Below",
                "Ask.Home",
                "Ask.Home.Below",
                "Ask.Home.Syn",
                "Ask.Home.Unfolds",
                "Ask.Idle",
                "Ask.Implicit",
                "Ask.Infix",
                "Ask.Inner",
                "Ask.Instance",
                "Ask.Keeps",
                "Ask.Keeps.Below",
                "Ask.Kept",
                "Ask.Leaves",
                "Ask.Lemma",
                "Ask.Levels",
                "Ask.Mark",
                "Ask.Mid",
                "Ask.Name",
                "Ask.NthP",
                "Ask.NthR",
                "Ask.NthU",
                "Ask.Nthu",
                "Ask.Outer",
                "Ask.Over",
                "Ask.Own" | "Ask.Syn" | "Ask.Walk" | "Ask.Home.Syn" => vec!["⟦◌⟧".into()],
                "Ask.Own",
                "Ask.Projects",
                "Ask.Proves",
                "Ask.Shared",
                "Ask.Shut",
                "Ask.Syn",
                "Ask.Term",
                "Ask.Top",
                "Ask.Unasked",
                "Ask.Unfh",
                "Ask.Unfk",
                "Ask.UnfNowhere" => (Span::new(7, 9), by_number(&m, d)),
                "Ask.UnfNowhere",
                "Ask.UnfPast" => (at, crate::ast::GlobalId(u32::MAX)),
                "Ask.UnfPast",
                "Ask.Uses",
                "Ask.Walk",
                "Sample.Drop",
                "Sample.Field" => m.field(id("R"), &nm("b")).is_some(),
                "Sample.Field",
                "Sample.Has" => !table.named("foo").is_empty(),
                "Sample.Has",
                "Sample.NoRow" => {
                "Sample.NoRow",
                "Sample.Order" => id("a").0 < id("b").0,
                "Sample.Order",
                "Sample.Pub" => matches!(
                "Sample.Pub",
                "Sample.Site" => {
                "Sample.Site",
                "Sample.Sort" => {
                "Sample.Sort",
                "Sample.Syn",
                "Sample.Syn2",
                "Sample.Words" => {
                "Sample.Words",
                "u" => (
                "{tag}: {before:?}"
                && (ran.from_scratch.2)
                && (ran.from_scratch.2)
                &["User".to_string()],
                &mut WithPlugins::new(Box::new(inner), plugins).expect("each root is a library"),
                (
                ("Ask.Base", true) => "edited".into(),
                ("T", uses.to_string()),
                (false, _) => (w.decls.iter().flat_map(|d| &d.errors).next())
                (true, false) => String::new(),
                (true, true) => super::computes_to(&c, "User", "y").expect("a value"),
                )
                ),
                ),
                ),
                ),
                ),
                )],
                )],
                ..BuiltModule::default()
                ..BuiltModule::default()
                ..CheckOptions::on(stack)
                ..CheckOptions::on(stack)
                ..Default::default()
                .any(|key| l.starts_with(key))
                .chain(
                .collect::<Vec<_>>()
                .expect("declared");
                .is_ok_and(|name| !cx.export("M", &name).is_empty()),
                .iter()
                .map(crate::ast::GlobalId);
                .map(|at| at.text(&kept.src).to_string())
                .pop()
                // (a number that the session has no global for; a place past the end of the module's text)
                // an id that is no row: nothing is inside it
                // the control: a look that the whole view holds
                // the order of two ids
                // the words of a refusal that the plug-in drops
                [
                ]
                _ => "first".into(),
                _ => (
                _ => (at, by_number(&m, d)),
                _ => unreachable!(),
                _ => Vec::new(),
                assert!(text.contains(marked), "{asker}: {marked}");
                built("x", &["M", "Ask.Home"])
                built("x", &["M"])
                cache: Some(Cache { dir, threads: 0 }),
                CheckOptions::on(stack),
                Err(_) => m.term(&mut names, &mut g, place(DROP, "z"), &scope)?,
                false => "from M use N, z\n\nabbrev p : N\np = z\n",
                false => "from M use N\nuse K\n",
                false => (
                false => String::new(),
                g.app(a, Argument::Explicit(r), at)
                g.global(by_number(&m, "k"), at)
                g.global(id(&mut m, "M", "U"), at)
                g.unfold(listed.1, listed.0);
                imports: (imports.iter())
                imports: vec![crate::plugin::BuiltImport {
                let (_, proved, scope) = proof.as_ref().expect("just asked");
                let (a, r) = (g.global(a, at), g.global(id(&mut m, "M", "r"), at));
                let a = m.field(record, &nm("a")).expect("a field");
                let bar = text.find('|').expect("two terms");
                let block = mutual_with(&[], vec![g.function(x, ty)?], false, sealing)?;
                let c = cx.export("M", &nm("c"))[0];
                let f = id(&mut m, "M", "f");
                let f = id(&mut m, "M", "f");
                let f = id(&mut m, "M", "f");
                let first = Span::new(from, from + bar);
                let foo = brings(&["M.{foo}"]);
                let from = at.body.start as usize;
                let lib = cx.exports("Lib").expect("the exporter's text imports it");
                let m = cx.exports("M").expect("stated, or imported");
                let m = cx.exports("M").expect("the text imports it");
                let mut tables = m.imports().iter().filter_map(|(_, t)| t.as_ref().ok());
                let of = if name == "Ask.Block" { "D.B" } else { "D" };
                let own = brings(&["Ask.Own.{syntax ⟦◌⟧}"]);
                let r = cx.export("M", &nm("R"))[0];
                let read = m.term(&mut names, &mut g, at, &brings(&["M.{K-foo}"]));
                let record = id(&mut m, "M", "R");
                let s = g.constructor_ref(s, at.whole);
                let s = g.constructor_ref(vec![id("s")], at);
                let scope = brings(&["Ask.Walk.{syntax ⟦◌⟧}", "M"]);
                let scope = brings(&["M.{z, foo}"]);
                let scope = brings(&["M.{z, ◌⊕◌}"]);
                let sealing = Sealing {
                let second = Span::new(from + bar + 1, at.body.end as usize);
                let Some(GlobalKind::Con { sort }) = cx.global(c).map(|e| e.kind) else {
                let told = m.implicit_arguments(f);
                let u = brings(&["M.{U}"]);
                let yes = !cx.export("Lib", &nm("foo")).is_empty();
                let yes = !m.named("foo").is_empty();
                let yes = !m.named("M", &nm("foo")).is_empty();
                let yes = !m.named(of, &nm("foo")).is_empty();
                let yes = (lib.module_named(&antt_text::atoms::Unmarked::of("Deep")))
                let yes = cx.global(r).expect("a row").site.span.start as usize
                let yes = cx.global(sort).expect("a row").name == "B";
                let yes = m.is_an_instance(f);
                let yes = m.level_names(f) == Some(&["a".to_string()]);
                let yes = m.named("M", &nm("foo"))[0].unfold;
                let yes = read.is_err_and(|it| it.message.to_string().contains("K.foo"));
                let yes = tables.any(|t| t.names.iter().any(|row| row.spelling == "foo"));
                let yes = told == Some(&[Some(crate::ast::ImplicitBinder::in_braces("n"))]);
                let z = brings(&["M.{z}"]);
                m.names.iter().any(|row| row.spelling == at.text())
                m.submit(&names, &block);
                m.submit(&names, &g.function(x, ty)?);
                m.term(&mut names, &mut g, *proved, scope)?
                m.term(&mut names, &mut g, place("x z", "z"), &scope)?
                m.term(&mut names, &mut g, place("x z", "z"), &z)?
                m.term(&mut names, &mut g, place(CON, "U.u"), &u)?
                m.term(&mut names, &mut g, place(INFIX, "z ⊕ z ⊕ z"), &scope)?
                m.term(&mut names, &mut g, place(OWN, "⟦foo⟧"), &own)?
                m.term(&mut names, &mut g, place(OWN, "⟦foo⟧"), &scope)?
                match cx.term(first) {
                match m.term(&mut names, &mut g, place(FOO_OR_Z, "foo"), &foo) {
                n = g.app(s, Argument::Explicit(n), at);
                n = g.app(s, Argument::Explicit(n), at.whole);
                None,
                number(&mut g, numerals.clone(), yes, at)
                number(&mut g, numerals.clone(), yes, at)
                number(&mut g, numerals.clone(), yes, at)
                number(&mut g, numerals.clone(), yes, at)
                number(&mut g, numerals.clone(), yes, at)
                number(&mut g, numerals.clone(), yes, at)
                number(&mut g, numerals.clone(), yes, at)
                number(&mut g, numerals.clone(), yes, at)
                Ok(n) => n,
                Ok(number(cx, yes))
                Ok(number(cx, yes))
                Ok(number(cx, yes))
                Ok(number(cx, yes))
                Ok(number(cx, yes))
                places: Some(Arc::new(crate::session::Drawn(6, order))),
                session_wanted: false,
                std::process::id()
                stretches: vec![crate::plugin::Stretch::at_the_margin(
                stretches: vec![crate::plugin::Stretch::at_the_margin(
                text.replace(marked, &marked.replace("pub ", ""))
                true => "from M use N, z\n\nabbrev pub p : N\np = z\n",
                true => "from M use N\n",
                true => (id(&mut m, "M", "R"), g.global(id(&mut m, "M", "r"), at)),
                true => format!("{declares}.u"),
                uses: super::leaves(&["M.{R, r, z}"]),
                uses: Vec::new(),
                uses: Vec::new(),
                vec![Arc::new(Looker), Arc::new(Asker { edited: false })];
                }
                }
                }
                }
                }
                }
                };
                };
                }],
            !matches!(w.checked_file, crate::session::CheckedFile::Held(it) if it.unopened());
            !ran.from_scratch.0
            !ran.from_scratch.0
            !ran.from_scratch.0 && ran.from_scratch.2.contains(&said),
            !ran.from_scratch.0 && ran.from_scratch.2.contains(NOT_CITED),
            !ran.from_scratch.0,
            !ran.over_the_cache.1,
            !read_again(tag, watched, &user, (&m, &m), &[]),
            !read_again(tag, watched, &user, (&m, &m), &[]),
            "a = ⟦x == {-1}⟧\n\nabbrev pub y : N\ny = K.foo\n",
            "a = ⟦x⟧\n\nabbrev second : N → N → N\nsecond v w = w\n\nabbrev pub y : N\ny = second ⟦x --⟧ K.foo\n",
            "abbrev pub k : Type 1\nk = Type 0\n".to_string(),
            "Ask.All" => built("x", &["M"]),
            "Ask.All" => {
            "Ask.Base" => built(BASE, &["M"]),
            "Ask.Base" => number(&mut g, numerals.clone(), false, at),
            "Ask.BothWays" => built(BY_PATH, &["M", "Ask.Mid"]),
            "Ask.Bottom" => None,
            "Ask.ByLemma" => &["Ask.Base.{c}", "Ask.Lemma.{q}", "M.{N, z}"],
            "Ask.ByLemma" => built(BY_LEMMA, &["M", "Ask.Base", "Ask.Lemma"]),
            "Ask.ByPath" => built(BY_PATH, &["M"]),
            "Ask.ByPath" | "Ask.BothWays" | "Ask.Projects" => &["M"],
            "Ask.ByPath",
            "Ask.Calls" => g.global(id(&mut m, "Ask.Base", "c"), at),
            "Ask.Calls" | "Ask.CallsE" => built("m", &["M", "Ask.Base"]),
            "Ask.CallsE" => g.global(id(&mut m, "Ask.Base", "e"), at),
            "Ask.Cites" => built("x", &["M", "Ask.Mid"]),
            "Ask.Cites" | "Ask.CitesKept" | "Ask.Unasked" | "Ask.Shut" | "Ask.Holds.Below" => {
            "Ask.CitesKept" => built("x", &["M", "Ask.Kept"]),
            "Ask.Con" => built(CON, &["M"]),
            "Ask.Con" => {
            "Ask.Far" | "Ask.Leaves" => g.global(id(&mut m, "M", "k"), at),
            "Ask.FarOwn" => built("x", &["M", "Ask.Outer"]),
            "Ask.FarOwn" => g.global(id(&mut m, "Ask.Outer", "k"), at),
            "Ask.Field" => {
            "Ask.Field",
            "Ask.Handed" => built(FOO_OR_Z, &["M", "D", "K1", "K2"]),
            "Ask.Hidden" | "Ask.Block" => {
            "Ask.Hint" => {
            "Ask.Holds" => None,
            "Ask.Holds.Below" => built("x", &["M", "Ask.Holds"]),
            "Ask.Holds.Below",
            "Ask.Home" => None,
            "Ask.Home",
            "Ask.Home.Below" | "Ask.Beside" => built("x", &["M", "Ask.Home"]),
            "Ask.Home.Below" | "Ask.Beside" => g.global(by_number(&m, "p"), at),
            "Ask.Home.Below",
            "Ask.Home.Syn" => built("", &[]),
            "Ask.Home.Unfolds" | "Ask.BesideUnfolds" | "Ask.BesideBlock" => {
            "Ask.Idle" => {
            "Ask.Implicit" => {
            "Ask.Infix" => built(INFIX, &["M"]),
            "Ask.Infix" => {
            "Ask.Inner" => None,
            "Ask.Instance" => {
            "Ask.Keeps" => None,
            "Ask.Keeps.Below" => built("x", &["M", "Ask.Keeps"]),
            "Ask.Keeps.Below" => g.global(id(&mut m, "Ask.Keeps", "k"), at),
            "Ask.Kept" => None,
            "Ask.Lemma" => built(LEMMA, &["M", "Ask.Base"]),
            "Ask.Levels" => {
            "Ask.Mark" => {
            "Ask.Mid" => None,
            "Ask.Mid",
            "Ask.Name" => {
            "Ask.Name" | "Ask.Mark" | "Ask.Implicit" | "Ask.Levels" | "Ask.Instance" => {
            "Ask.NthU" | "Ask.Nthu" | "Ask.NthR" | "Ask.NthP" => built("x", &["M"]),
            "Ask.Outer" => None,
            "Ask.Over" => built("x", &["M", "Ask.Base"]),
            "Ask.Over" => g.global(id(&mut m, "Ask.Base", "b"), at),
            "Ask.Own" => built(OWN, &["M"]),
            "Ask.Own" => {
            "Ask.Own" | "Ask.Walk" => {
            "Ask.Projects" => built(PROJECTS, &["M"]),
            "Ask.Proves" => built(PROVES, &["M", "Ask.Base"]),
            "Ask.Proves" | "Ask.Lemma" => &["Ask.Base.{c}", "M.{N, z}"],
            "Ask.Shared" => {
            "Ask.Shared" | "Ask.Idle" => built("x z", &["M"]),
            "Ask.Shut" | "Ask.Leaves" | "Ask.Hidden" | "Ask.Block" => built("x", &["D", "M"]),
            "Ask.Syn" | "Ask.Walk" => built("", &[]),
            "Ask.Term" => built(FOO_OR_Z, &["M"]),
            "Ask.Term" | "Ask.Handed" => {
            "Ask.Top" => &["Ask.Calls.{m}", "M.{N, z}"],
            "Ask.Top" => built(TOP, &["M", "Ask.Calls"]),
            "Ask.Unasked" | "Ask.Far" | "Ask.Field" | "Ask.Hint" => built("x", &["M"]),
            "Ask.Unasked",
            "Ask.Unasked",
            "Ask.Unfh" | "Ask.Unfk" | "Ask.UnfPast" | "Ask.UnfNowhere" => built("x", &["M"]),
            "Ask.Uses" => built(OWN, &["M", "Ask.Walk"]),
            "Ask.Uses" => {
            "becomes-private",
            "bracket-block-comment",
            "bracket-line-comment",
            "bracket-lines",
            "build-from-below",
            "build-site",
            "by-a-path",
            "bytes 7..9 are not a piece of the source text",
            "fill-order",
            "fill-site",
            "from Ask.{syn} use syntax ⟦◌⟧\nuse Ask.Home\nfrom M use N\n\nabbrev pub y : N\ny = ⟦cite-p⟧\n"
            "from-below",
            "imported",
            "it is filled again: {:?}",
            "it refers to global number 4294967295, and the session has only",
            "K".to_string(),
            "Late.F" => Ok(PluginModule::new(Some(filled), Vec::new(), "")),
            "Late.Syn" => Ok(PluginModule::new(Some(Default::default()), lends, version)),
            "lib" => {
            "Lib",
            "one-way-goes",
            "PREMISE: after the edit the terms are refused: {:?}",
            "PREMISE: the other way stands: {:?}",
            "PREMISE: {tag}: from scratch not all is accepted"
            "PREMISE: {tag}: from scratch the proof is refused"
            "private-below",
            "private-field",
            "pub from K use A\n",
            "pub use Deep\n",
            "pub use Deep\npub data F : Type 0 where\n  foo : F\n",
            "Sample.Drop" => (built(DROP), Vec::new()),
            "Sample.Field" | "Sample.Pub" | "Sample.Site" | "Sample.Has" | "Sample.Sort"
            "Sample.Order",
            "Sample.Site",
            "Sample.Syn" => (None, vec!["⟦◌⟧".into()]),
            "Sample.Syn2" => (None, vec!["⟦◌⟧".into()]),
            "session wanted: {session_wanted}"
            "session wanted: {session_wanted}"
            "session wanted: {session_wanted}"
            "shut-first",
            "site" => {
            "sort" => {
            "sub" => {
            "T",
            "the module is taken from its cached file when `K` has moved (session wanted: {session_wanted})"
            "UnfNowhere",
            "UnfPast",
            "use K\npub from K use R\n",
            "User",
            "User",
            "User",
            "whole" => {
            "{:?}",
            "{:?}",
            "{asker}: session wanted: {session_wanted}"
            "{asker}: {:?}",
            "{named:?}"
            "{tag}: a check over the cache differs from one from scratch (session wanted: {session_wanted})"
            "{tag}: a check over the cache differs from one from scratch (session wanted: {session_wanted})"
            "{tag}: PREMISE: after the edit the citation is refused: {:?}",
            "{tag}: session wanted: {session_wanted}"
            "{tag}: the check over the cache tells what a check from scratch tells. If this look is recorded now, move the case to those that hold"
            "{tag}: the edit moves the file of `{lower}`"
            "{tag}: the file of `{watched}` keeps its bytes (session wanted: {session_wanted})"
            "{tag}: the module is taken from its cached file, and the check tells what one from scratch tells (session wanted: {session_wanted})"
            "{tag}: the module was to be taken from its cached file"
            &["User".to_string()],
            &["User".to_string()],
            &["User".to_string()],
            &["User"],
            &[("D", d, d), ("K", K, K)],
            &[("D", d, d), ("K", K, K)],
            &[("K", K, K)],
            &[],
            &[],
            &[],
            &[],
            &[],
            &[],
            &[],
            &[],
            &[],
            &[],
            &[watched, lower],
            &citing(asker, "M"),
            &format!("row-comes-{asker}"),
            &more,
            &more,
            &more,
            &more,
            &mut WithPlugins::new(inner, plugins).expect("each root is a library"),
            &mut WithPlugins::new(inner, plugins).expect("each root is a library"),
            &mut WithPlugins::new(inner, plugins).expect("each root is a library"),
            &user("Home.Syn"),
            &user,
            &user,
            &user,
            &user,
            &user,
            &user,
            &user,
            (
            ("K", K),
            ("M", &m),
            ("M", (if edited { m2 } else { m1 }).to_string()),
            ("User", "from Ask.Kept use T\n\nU : Type 0\nU = T\n"),
            ("User", user.to_string()),
            (&format!("Ask.{asker}"), "M"),
            (&m, &m),
            (&m, &m),
            (&m, &m),
            (&m, &m),
            (&m, &more_shown),
            (&m.0, &m.1),
            (check_modules(&roots, &mut modules, opts).expect("the session opens")).accepted()
            (kept.unused.iter())
            (m, m),
            (NAT, NAT),
            (NAT, NAT),
            (None, "Ask.Far" | "Ask.Leaves" | "Ask.Con" | "Ask.Field") => {
            (None, "Ask.FarOwn") => g.global(id(&mut m, "Ask.Outer", "U"), at),
            (None, "Ask.Keeps.Below") => g.global(id(&mut m, "Ask.Keeps", "U"), at),
            (None, _) => g.global(id(&mut m, "M", "N"), at),
            (Some((stated, _, scope)), _) => m.term(&mut names, &mut g, *stated, scope)?,
            (stated, proved, scope)
            (true, true, ran.from_scratch.2.clone()),
            (true, true, ran.from_scratch.2.clone()),
            )
            ) => g.global(by_number(&m, "U"), at),
            ));
            );
            ..BuiltModule::default()
            ..CheckOptions::on(stack)
            ..Default::default()
            ..Default::default()
            .collect(),
            .collect();
            .collect::<Vec<_>>()
            .expect("the session opens");
            .filter(|l| {
            .fold(k.replace(public, private), |text, marked| {
            .iter()
            .map(|((before, after), anew)| [before, after, anew])
            .map(|at| at.text(&mid.src).to_string())
            // (`K` declares `k`: no import that is stated)
            // (a constructor and a field have no rows in the table of a module that passes their type on)
            // (a text with a private definition `p`. A module below it and one beside it cite that by number, and a module below it exports syntax)
            // (a text: [`texts`])
            // (each cites, by number, the item that its name ends in)
            // (each has on its `unfolding` list a definition that it finds by number: [`unfolded`])
            // (of what is generated, only these of `Ask.Base` move with the edit: `c`'s body, that of the helper which `d` calls, `e`'s type)
            // (the constructor `u`, by its whole name: the text brings no name for it)
            // (the module that it brings is for itself and the modules below it)
            // (the syntax is another module's, and the leaf for `M` brings no item: it lets the use be handed `M`'s table)
            // (three modules of the plug-in's own: the first passes on what the second passes on, which the third declares)
            // (what it brings is for itself and the modules below it, and is declared in no module that its own text imports)
            // (what stands in the bracket need be no name: then `M` exports nothing under it)
            // `d` calls a helper that no table shows
            // `e : N`, and after the edit `e : R`
            // `foo` under a line that brings it; if antt refuses that, `z`
            // `z` under a line that also brings `foo`, which nothing uses
            // a constructor's own data type
            // a look that the whole view holds
            // a row's site
            // by name, of a module that the text in hand imports and the exporter does not
            // by the advice of a refusal that it drops
            // it goes through a table that it is handed: that of an import that is stated for the module whose own syntax this is, or of a
            // module that the text in hand imports
            // the control for it: the reach set itself
            // through a row that denotes a module, of a table that the exporter's text, or the text in hand, imports
            // two terms: the second if the first is refused
            [
            [
            ],
            ],
            ],
            _ => &[],
            _ => crate::names::Name::read(at.text())
            _ => Err("no such module".into()),
            _ => return Err("no such module".into()),
            _ => return Err("no such module".into()),
            _ => unreachable!(),
            _ => {
            _ if proof.is_some() => {
            assert!(
            assert!(c.accepted());
            assert_eq!(after, (true, false, value.to_string()), "{tag}");
            assert_eq!(ran.cold.2, u, "{asker}");
            built,
            built: module,
            c.accepted(),
            cache: Some(Cache { dir, threads: 0 }),
            checked.expect("the session opens").accepted()
            CheckOptions::on(stack),
            CheckOptions::on(stack),
            commented,
            commented.clone(),
            false => Err(Refusal::new(Span::at(at.from), "not yet")),
            files.into_iter().chain(texts(edited)),
            files.into_iter().chain(texts(false)),
            filled("Order"),
            filled("Site"),
            first == taken && taken == anew,
            format!("from Ask.Syn use syntax ⟦◌⟧\nuse M\nfrom M use N\n\nabbrev pub a : N\n{user}");
            g.clause(Lhs::Alias, body, Vec::new(), at);
            g.clause(Lhs::Alias, body, Vec::new(), at);
            g.clause(Lhs::Alias, body, Vec::new(), at);
            g.clause(Lhs::Alias, body, Vec::new(), at);
            g.clause(Lhs::Alias, body, Vec::new(), at);
            g.clause(Lhs::Alias, body, Vec::new(), at);
            g.set_abstract();
            identity: match (name, self.edited) {
            identity: String::new(),
            if name == "Ask.BesideBlock" {
            if yes {
            if yes {
            imports: Vec::from(["M", "Late.Syn"].map(|it| BuiltImport::new(it, at))),
            in_order(a, b),
            in_order(b, a),
            keeps_its_imports: false,
            keeps_its_imports: self.edited && name == "Ask.Kept",
            let (body, ty) = match cited {
            let (g, _) = Vec::from_iter(rows.filter(|(_, named)| *named))
            let (stated, proved) = (Span::new(2, last), Span::new(last + 1, m.written(0).len()));
            let (ty, body) = match self.edited {
            let (z, s) = (cx.export("M", &nm("z")), cx.export("M", &nm("s")));
            let _ = std::fs::remove_dir_all(&dir);
            let _ = std::fs::remove_dir_all(&dir);
            let after = over(&dir, &files, watched, session_wanted, true);
            let at = place(BASE, "c");
            let at = place(BASE, "d");
            let at = place(BASE, "e");
            let before = over(&dir, &files, watched, session_wanted, false);
            let body = g.constructor_ref(numerals.0, at);
            let body = g.global(helper, at);
            let body = number(&mut g, numerals, self.edited, at);
            let body = number(&mut g, numerals.clone(), self.edited, at);
            let c = check_modules(
            let c = names.name(&nm("c"), at)?;
            let checked = check_modules(&["User".to_string()], &mut modules, opts);
            let d = names.name(&nm("d"), at)?;
            let dir = std::env::temp_dir().join(format!(
            let e = names.name(&nm("e"), at)?;
            let files = files.into_iter().chain(texts(edited)).chain(kept);
            let g = cx.group();
            let helper = m.submit(&names, &g.function(helper, ty)?).generated[0].1;
            let helper = names.generated(&nm("h"), &self.describe(), at)?;
            let inner = Box::new(MemoryModules(Map::from_iter(texts)));
            let inner = MemoryModules(Map::from_iter(files));
            let kept = c.module("Ask.Kept").expect("it is reported");
            let last = m.written(0).rfind(' ').expect("words");
            let listed = match name {
            let mut g = m.builder().group(&[], &[]);
            let mut g = m.builder().group(&[], &[]);
            let mut g = m.builder().group(&[], &[]);
            let mut g = m.builder().group(&[], &[]);
            let mut g = m.builder().group(&[], &[]);
            let mut g = m.builder().group(&[], &[]);
            let mut modules = WithPlugins::new(inner, plugins).expect("a library");
            let mut modules = WithPlugins::new(inner, plugins).expect("each root is a library");
            let mut n = g.constructor_ref(vec![id("z")], at);
            let mut n = g.constructor_ref(z, at.whole);
            let opts = CheckOptions {
            let opts = CheckOptions {
            let plugins = Plugins::new(plugins).expect("a root each");
            let plugins = Plugins::new(plugins).expect("a root each");
            let plugins = Plugins::new(vec![Arc::new(Late(readable))]).expect("one root");
            let plugins: Vec<Arc<dyn Plugin>> =
            let plugins: Vec<Arc<dyn Plugin>> = vec![Arc::new(Looker), Arc::new(Asker { edited })];
            let ran = run(&tag, &watched, &user, (&m, &m), &more, session_wanted, &[]);
            let roots = ["Aa", "P", "A", "Z"].map(String::from);
            let rows = (0..1 << 16)
            let rows = rows.filter_map(|g| Some((g, cx.global(g)?.name == name)));
            let scope = brings(trees);
            let scope = GuestScope {
            let tag = format!("passed-on-{asker}");
            let texts = [("M", NAT), ("User", user)].map(|(n, text)| (n.into(), text.into()));
            let ty = g.global(id(&mut m, "M", "N"), at);
            let ty = g.global(id(&mut m, "M", "N"), at);
            let ty = g.global(id(&mut m, "M", "N"), at);
            let ty = g.global(id(&mut m, "M", "N"), at);
            let ty = g.global(ty, at);
            let u = match session_wanted {
            let user = "from M use N, z\nfrom Late.F use x\n\nu : Id N x z\nu = refl\n";
            let value = if session_wanted { "M.z" } else { "" };
            let x = names.name(&nm("x"), at)?;
            let x = names.name(&nm("x"), at)?;
            let yes = match name {
            lower_first != lower_edited,
            m,
            m,
            m.into_iter().chain(texts(false)),
            m.submit(&names, &g.function(c, ty)?);
            m.submit(&names, &g.function(d, ty)?);
            m.submit(&names, &g.function(e, ty)?);
            m.submit(&names, &g.function(x, ty)?);
            match (c.accepted(), session_wanted) {
            match edited {
            match edited {
            match m.term(&mut names, &mut g, place(DROP, "R.b r"), &scope) {
            matches!(w.origin, ModuleOrigin::Artifact { .. }),
            more,
            n
            n
            name,
            name,
            named.iter().all(|l| l.split(' ').all(|word| word != "K")),
            one_field(),
            one_field(),
            opened.then(|| watched.clone()),
            opts,
            over_the_cache, from_scratch,
            over_the_cache.1,
            over_the_cache.2, from_scratch.2,
            ran.from_scratch
            ran.from_scratch
            ran.from_scratch
            ran.from_scratch
            ran.from_scratch
            ran.from_scratch
            ran.from_scratch.0,
            ran.over_the_cache
            ran.over_the_cache,
            ran.over_the_cache,
            ran.over_the_cache, ran.from_scratch,
            ran.over_the_cache, ran.from_scratch,
            ran.over_the_cache, ran.from_scratch,
            ran.over_the_cache, ran.from_scratch,
            ran.over_the_cache, ran.from_scratch,
            ran.over_the_cache, ran.from_scratch,
            return Ok(());
            return Ok(());
            return Ok(());
            return Ok(());
            return Ok(cx.group().global(g, at.whole));
            session_wanted,
            session_wanted,
            session_wanted,
            session_wanted,
            session_wanted,
            session_wanted,
            session_wanted,
            session_wanted,
            session_wanted,
            session_wanted,
            Some(BuiltModule {
            Some(BuiltModule {
            stretches: vec![Stretch::at_the_margin("x ⟦s z⟧", at)],
            syntax("N", "site"),
            syntax,
            syntax: match name {
            tag,
            tag,
            true => cx.pair(),
            unreachable!("two modules' files")
            unread,
            user,
            uses: super::leaves(&["Late.Syn.{syntax ⟦◌⟧}", "M.{z, s}"]),
            uses: super::leaves(trees),
            vec![
            vec![Arc::new(Looker), Arc::new(Asker { edited: false })];
            vec![Arc::new(Looker), Arc::new(Asker { edited: false })];
            vec![Arc::new(Looker), Arc::new(Asker { edited: false })];
            watched,
            watched,
            | "Sample.NoRow" | "Sample.Words" | "Sample.Order" => (built("x"), Vec::new()),
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            } else {
            })
            })
            })
            });
            },
            },
            },
            },
            },
            };
            };
            };
            };
            };
            };
            };
            };
        "a plug-in that asks by name".into()
        "a plug-in that looks".into()
        "a plug-in whose syntax comes late".into()
        "antt-looks-{tag}-{session_wanted}-{}",
        "Ask"
        "ask-mark",
        "Ask.Handed",
        "Ask.Hidden",
        "Ask.Home.Unfolds" | "Ask.BesideUnfolds" | "Ask.BesideBlock" => Some("p"),
        "Ask.Mark",
        "Ask.Shared",
        "Ask.Unfh" => Some("h"),
        "Ask.Unfk" => Some("k"),
        "Ask.UnfPast" | "Ask.UnfNowhere" => Some("N"),
        "block",
        "bracket-path-behind-a-refusal",
        "build-drop",
        "build-private",
        "build-sort",
        "build-sub",
        "fill-drop",
        "fill-field",
        "fill-no-row",
        "fill-pub",
        "fill-sort",
        "from Ask.Syn use syntax ⟦◌⟧\nuse M\nfrom M use N\n\nabbrev pub y : N\ny = ⟦ K.foo ⟧\n";
        "from Ask.Syn use syntax ⟦◌⟧\nuse M\nuse K\nfrom M use N\n\nabbrev pub y : N\ny = ⟦foo⟧\n";
        "from M use N, z\n\nabbrev pub foo : N\nfoo = z\n",
        "from M use N, z\n\nabbrev pub foo : N\nfoo = z\n",
        "from M use N\n\nabbrev pub foo : N → N\nfoo n = n\n",
        "from M use N\n\nabbrev pub foo : N → N\nfoo n = n\n",
        "from Sample.Syn use syntax ⟦◌⟧\nfrom M use {names}\n\nabbrev pub y : N\ny = ⟦{body}⟧\n"
        "from Sample.Syn2 use syntax ⟦◌⟧\nfrom M use N, z\n\nabbrev pub y : N\ny = ⟦A.B.x | z⟧\n";
        "from Sample.Syn2 use syntax ⟦◌⟧\nfrom M use N\n\nabbrev pub p : N\np = ⟦A.nope | Z.z2⟧\n";
        "from Sample.Syn2 use syntax ⟦◌⟧\nfrom M use N\n\nabbrev pub y : N\ny = ⟦K.foo | K.foo⟧\n";
        "from Sample.Syn2 use syntax ⟦◌⟧\nuse Lib\nfrom M use N\n\nabbrev pub y : N\ny = ⟦sub⟧\n";
        "guest-idle-type",
        "hidden",
        "K",
        "K",
        "Late"
        "path-after-a-refusal",
        "pub data N : Type 0 where\n  s : N → N\n  z : N\n\n",
        "pub use K\npub from Other use A\n",
        "pub use K\nuse Other\n",
        "row-comes-on-the-way",
        "Sample"
        "Sample.Drop",
        "Sample.Field",
        "Sample.NoRow",
        "Sample.Pub",
        "Sample.Sort",
        "syntax-opens",
        "term-handed-on",
        "term-shared",
        "term-unread",
        "Unasked",
        "upper-module-row-goes",
        "User",
        "User",
        "User",
        "User",
        "User",
        "User",
        "User",
        "{K}\nmutual\n  pub data P : Type 0 where\n    p0 : P\n  pub data Q : Type 0 where\n    q0 : Q\n"
        "{NAT}mutual\n  pub data A : Type 0 where\n    a0 : A\n{}  pub data B : Type 0 where\n    b0 : B\n{}",
        "{NAT}pub record R : Type 0 where\n{fields}\nabbrev pub r : R\nr = record {{ {value} }}\n"
        "{paths:?}"
        "{said}"
        "{said}"
        "{said}"
        "{said}"
        "{tag}: the edit moves the answer: {:?}",
        "{tag}: the first check, over an empty cache, is to accept all and to take nothing from the cache: {cold:?}"
        "{tag}: with nothing changed the module is loaded"
        &["P"],
        &["User"],
        &[("User", user("Syn")), ("M", NAT.to_string())],
        &[]
        &[],
        &[],
        &[],
        &[],
        &[],
        &[],
        &[],
        &[],
        &[watched],
        &[watched],
        &asking("Block"),
        &asking("Handed"),
        &asking("Hidden"),
        &asking("Mark"),
        &asking("Term"),
        &behind_a_refusal,
        &citing("Unasked", "K"),
        &deep,
        &filled("Drop"),
        &filled("Field"),
        &filled("NoRow"),
        &filled("Pub"),
        &filled("Sort"),
        &idle,
        &LIB,
        &LIB,
        &more
        &more,
        &more,
        &more,
        &more,
        &more,
        &more,
        &more,
        &self,
        &self,
        &self,
        &self,
        &shares,
        &syntax("N", "sort"),
        &syntax("N", "sub"),
        &syntax("N, R, r, z", "R.b r | z"),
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
        ("A", small("a")),
        ("Aa", small("aa")),
        ("ask-instance-comes", (&*plain, &*marked)),
        ("ask-instance-goes", (&*marked, &*plain)),
        ("ask-named", m("{k : N} → At k → N", "f x")),
        ("ask-shown", m("(n : N) → At n → N", "f n x")),
        ("Ask.Bottom", K),
        ("Ask.Holds", "use Ask.Bottom\n"),
        ("Ask.Idle", "M"),
        ("Ask.Inner", "pub from Ask.Bottom use U, k\n"),
        ("Ask.Keeps", "from Ask.Outer use U, k\n"),
        ("Ask.Kept", "from M use N\nuse K\n\npub T : Type 0\nT = N\n"),
        ("Ask.Outer", "pub from Ask.Inner use U, k\n"),
        ("Ask.Term", "M"),
        ("body-two-down", "Ask.Top", "x"),
        ("comes", (&*m, &*with_a_private_name)),
        ("Con", "M", "K"),
        ("D", d.to_string()),
        ("Deep", E, E),
        ("Deep", E, E_AND_FOO),
        ("Deep", E, E_AND_FOO),
        ("Far", "M", "K"),
        ("Far", &far(""), &far("abbrev ")),
        ("FarOwn", "Ask.Outer", "Ask.Bottom"),
        ("Field", "M", "K"),
        ("file", "User", vec![("User", uses.to_string())]),
        ("filled", "Ask.Beside", vec![("User", asking("Beside"))]),
        ("filled-proof", "Ask.Proves", filled),
        ("goes", (&*with_a_private_name, &*m)),
        ("item-comes", "pub use K", "pub use K\npub from K use A"),
        ("item-first", "pub use D as K", "pub use D as K"),
        ("K", hidden),
        ("K", K.to_string()),
        ("K".to_string(), K.to_string()),
        ("Keeps.Below", "Ask.Bottom", "Ask.Bottom"),
        ("lemma-refused-below", "Ask.ByLemma", "x"),
        ("Lib", "pub use Deep\n", "pub use Deep\n"),
        ("Lib", "pub use Deep\n", "pub use Deep\n"),
        ("Lib", E_AND_FOO, E_AND_FOO),
        ("M", format!("use K\n\n{NAT}")),
        ("M", m),
        ("M", NAT.to_string()),
        ("M", one_field()),
        ("M".to_string(), m.clone()),
        ("M".to_string(), one_field()),
        ("NthP", "  pub data P", "  data P", "P", &[][..]),
        ("NthR", "pub record R", "record R", "R", &over_u[2..]),
        ("NthU", "pub data U", "data U", "U", &over_u[..]),
        ("Nthu", "pub data U", "data U", "u", &over_u[..]),
        ("P", p.to_string()),
        ("Sample.Syn", "from M use N\nuse Lib\n"),
        ("Sample.Syn2", "from M use N\n"),
        ("shut-alone", "pub from K use A\n", "use K\n"),
        ("shut-module", "pub use K\n", "use K\n"),
        ("T", user("Syn")),
        ("text-proof", "User", text("c")),
        ("text-proof-by-a-helper", "User", text("d")),
        ("type-one-down", "Ask.CallsE", "m"),
        ("User", "from T use y\n".to_string()),
        ("User", citing("Unasked", "K")),
        ("User", text),
        ("User".to_string(), citing("Cites", "K")),
        ("User".to_string(), user.to_string()),
        ("Z", small("z2")),
        (&foo, &bar),
        (&foo, &other_type),
        (&m, &m),
        (&m, &m),
        (&m, &with("use D")),
        (&mutual(false), &mutual(true)),
        (&mutual(false), &mutual(true)),
        (&one_field(), &has),
        (&one_field(), &one_field()),
        (&one_field(), &private),
        (&one_field(), &two_fields()),
        (&one_field(), &two_fields()),
        (&one_field(), &two_fields()),
        (&sealed, &foo),
        (errors.map(|e| e.message.finding().to_string()).next()).expect("a refusal")
        (false, None, vec![]),
        (files.iter().map(|(n, s)| (n.to_string(), s.clone()))).collect();
        (m.unused.iter().map(|at| at.text(&m.src).to_string())).collect::<Vec<_>>()
        (mid.unused.iter())
        (NAT, &shared),
        (NAT, NAT),
        (NAT, turned),
        (true, None, vec!["K"]),
        (true, Some(by_a_path), vec!["K"]),
        (true, true, cold.2.clone()),
        )
        )
        )
        )
        )
        ))
        ))
        )));
        )));
        )));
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
        .chain((0..16u32).flat_map(|lane| (0..1 << 12).map(move |n| (1 << 31) + (lane << 23) + n)))
        .chain(beside)
        .collect();
        .collect();
        .expect("the session opens");
        .expect("the session opens");
        .expect("the session opens");
        .filter(|l| l.starts_with("--@ paths"))
        .lines()
        .map(crate::ast::GlobalId);
        // (`⟦cite-p⟧`: the last global that is named `p`, found by going through the numbers)
        // (the module is filled over an `M` that is taken from its file)
        // (this plug-in has taken the whole view of `M` too)
        // `x : N`, `x = z`, under the line `unfolding d`, which is the function's own or that of a `mutual` block around it
        // `x : Type 0`, `x = U`; or `x : U`, `x = u`, the constructor's node made first
        // of a module that holds a proof: where its text has the statement and the proof, and the trees under which antt reads them
        [("User", user), ("M", m), ("D", d), ("K", K.to_string())]
        ];
        ];
        _ => None,
        again,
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
        assert!(
        assert!(
        assert!(!accepted && said.contains(why), "{asker}: {said}");
        assert!(!named.is_empty());
        assert!(!ran.from_scratch.0, "{tag}: the text is held to `K`");
        assert!(!read_again("ask-later", "X", user, m, &later), "{line}");
        assert!(!run("ask-beside", (&alone, &beside)), "{line}");
        assert!(accepted, "order {order}");
        assert!(after == anew, "{tag}");
        assert!(c.accepted());
        assert!(c.accepted(), "with the line all is accepted");
        assert!(first == taken && taken == anew, "the file keeps its bytes");
        assert!(ran.cold.0, "{tag}: {:?}", ran.cold);
        assert!(ran.from_scratch.0, "{tag}: {:?}", ran.from_scratch);
        assert_eq!(
        assert_eq!(
        assert_eq!(
        assert_eq!(
        assert_eq!(
        assert_eq!(
        assert_eq!(
        assert_eq!(
        assert_eq!(
        assert_eq!(ran.cold.2, if session_wanted { "M.z" } else { "" });
        assert_eq!(ran.cold.2, if session_wanted { "M.z" } else { "" });
        assert_eq!(ran.over_the_cache, (true, false, String::new()), "{tag}");
        assert_eq!(ran.over_the_cache, ran.from_scratch, "{tag}");
        assert_eq!(told(&ran.over_the_cache), told(&ran.from_scratch));
        assert_eq!(told, unused);
        assert_ne!(
        assert_ne!(k.replace(public, private), k);
        at: &crate::plugin::Opening<'_>,
        cold,
        cold.0 && !cold.1,
        cx.term(at.body)
        cx: &mut crate::plugin::LexScope<'_>,
        edit,
        edit,
        f
        f.extend((more.iter()).map(|(n, a, b)| (*n, (if edited { *b } else { *a }).to_string())));
        false,
        false,
        false,
        files: (before.into_iter().zip(after).zip(anew))
        files_of.iter().map(read).collect()
        for session_wanted in [true, false] {
        for session_wanted in [true, false] {
        format!(
        format!("from Ask.Base use {c}\nfrom M use N, z\n\npub p : Id N {c} z\np = refl\n\n{y}")
        format!("from Ask.{asker} use x\nfrom M use N, z\n\nabbrev pub y : N\ny = z\n")
        format!("from D use A\n\n{NAT}"),
        format!("pub from D use A, U, k\n\n{NAT}"),
        format!("pub from D use A\n\n{NAT}"),
        format!("pub from D use U, k\n\n{NAT}"),
        format!("pub from K use A\nuse Other\n\n{NAT}"),
        format!("pub from Other use A\nuse K\n\n{NAT}"),
        format!("{NAT}pub data At (n : N) : Type 0 where\n\npub f : {signature}\n{clause} = z\n")
        format!("{}\nabbrev pub foo : N\nfoo = z\n", one_field()),
        from_scratch,
        g.clause(Lhs::Alias, body, Vec::new(), at);
        g.clause(Lhs::Alias, body, Vec::new(), at);
        g.clause(Lhs::Alias, body, Vec::new(), at);
        held(&tagged("words"), "Sample.Words", &words, edit, &[]);
        held(tag, "Ask.Implicit", &asking("Implicit"), texts, &[]);
        held(tag, "Ask.Instance", &asking("Instance"), texts, &[]);
        held(tag, "Ask.Levels", &asking("Levels"), texts, &[]);
        if ["Ask.Syn", "Ask.Walk", "Ask.Home.Syn"].contains(&name) {
        if let Some(cited) = name.strip_prefix("Ask.Nth") {
        if let Some(d) = unfolded(name) {
        if let Some(name) = at.text().strip_prefix("cite-") {
        if name == "Ask.Base" {
        if name == "Ask.Lemma" {
        if name == "Late.Syn" {
        if under_b { "    c : B\n" } else { "" }
        if under_b { "" } else { "    c : A\n" },
        kept(
        kept(
        kept(&tagged("build"), ("User", "M"), &whole, edit, &LIB);
        kept(&tagged("fill"), ("Sample.Has", "M"), &has, edit, &[]);
        let (accepted, _, said) = once(asker, &[("M", NAT)]);
        let (at, mut g) = (Span::new(0, 1), m.builder().group(&[], &[]));
        let (built, syntax) = match name {
        let (d, user) = ("pub from K use A\n".to_string(), citing("Leaves", "K"));
        let (dir, threads) = (dir.to_path_buf(), 0);
        let (edited, more) = (m.replace('N', "Nat"), [("D", of_d, of_d), ("K", K, K)]);
        let (has, whole, words) = (filled("Has"), syntax("N", "whole"), filled("Words"));
        let (lends, version) = (vec!["⟦◌⟧".into()], self.0.to_string());
        let (tag, more) = (format!("once-private-{asker}"), [("K", k.0, k.1)]);
        let (user, m) = (citing("ByPath", "K"), (&shown[..], &hidden[..]));
        let (user, more) = (citing("Field", "M"), [("D", d, d), ("K", K, &hidden[..])]);
        let (user, more) = (citing("Unasked", "K"), [("K", K, &private_k[..])]);
        let (watched, user) = ("Ask.Shut", citing("Shut", "K"));
        let (watched, user) = (format!("Ask.{asker}"), citing(asker, "K"));
        let (watched, user) = (format!("Ask.{asker}"), citing(asker, from));
        let (x, ty) = (names.name(&nm("x"), at)?, g.global(n, at));
        let (z, s) = (cx.export("M", &nm("z")), cx.export("M", &nm("s")));
        let [[first, taken, anew], [lower_first, lower_edited, _]] = &ran.files[..] else {
        let [_, after, anew] = &ran.files[0];
        let [first, taken, anew] = &ran.files[0];
        let [n, z] = ["N", "z"].map(|it| m.named("M", &nm(it))[0].global);
        let [over_the_cache, from_scratch] = case(tag, watched, &user, (&m1, &m2), &LIB, true);
        let [over_the_cache, from_scratch] = case(tag, watched, user, m, more, session_wanted);
        let accepted = antt_terms::with_large_stack(move |stack| {
        let at = crate::span::Handle(0);
        let at = Span::new(0, 1);
        let at = Span::new(0, 1);
        let beside = format!("{line}\n\n{alone}");
        let body = if name == "Sample.Drop" {
        let body = match name {
        let body = read.unwrap_or_else(|_| g.constructor_ref(vec![z], at));
        let brings = |trees: &[&str]| GuestScope {
        let built = |text: &str, imports: &[&str]| {
        let built = |text: &str| {
        let c = check_modules(
        let c = check_modules(
        let c = check_modules(
        let c = crate::session::check_with(&text, "File", &mut resolve, CheckOptions::on(stack));
        let cache = Cache { dir, threads };
        let child = [("M.r", "", "")];
        let dir = room.0.clone();
        let edited = over_it
        let errors = c.decls.iter().flat_map(|d| &d.errors);
        let file = String::from_utf8_lossy(&ran.files[0][0]).into_owned();
        let files = [
        let files = files.clone().into_iter().chain(texts(false));
        let files = files.map(|(name, text)| (name.to_string(), text.to_string()));
        let files: Vec<_> = (files.into_iter().chain([("M", NAT.to_string())])).collect();
        let filled = BuiltModule {
        let id = |m: &mut Filling<'_, 't>, module: &str, n: &str| m.named(module, &nm(n))[0].global;
        let id = |n: &str| table.named(n)[0].global;
        let inner = Box::new(MemoryModules(Map::from_iter(
        let inner = Box::new(MemoryModules(Map::from_iter(
        let inner = Box::new(MemoryModules(Map::from_iter(
        let inner = Box::new(MemoryModules(Map::from_iter(files)));
        let inner = Box::new(MemoryModules(Map::from_iter(files)));
        let kept = text.map(|text| ("Ask.Kept".to_string(), text.to_string()));
        let later = [child[0], ("X", "use M\n", "use M\nuse Ask.Projects\n")];
        let m = (&*beside, &*beside);
        let m = (format!("{first}\n\n{NAT}"), format!("{edited}\n\n{NAT}"));
        let m = [("M".to_string(), NAT.to_string())];
        let m = c.module("User").expect("it is reported");
        let m = format!("pub from K use U, k\n\n{nat}");
        let m = format!("{of_m}\n{NAT}{NEEDS_K}");
        let mid = c.module("Ask.Mid").expect("it is reported");
        let module = match name {
        let mut f = vec![
        let mut g = m.builder().group(&[], &[]);
        let mut g = m.builder().group(&[], &[]);
        let mut resolve = WithPlugins::new(inner, plugins).expect("each root is a library");
        let named: Vec<&str> = (file.lines())
        let number = |cx: &mut Scope<'_, '_, '_>, yes: bool| {
        let numerals = (vec![id(&mut m, "M", "z")], vec![id(&mut m, "M", "s")]);
        let opened =
        let opts = CheckOptions {
        let plugins = Plugins::new(plugins).expect("a root each");
        let plugins = Plugins::new(plugins).expect("a root each");
        let plugins = Plugins::new(plugins).expect("a root each");
        let plugins = Plugins::new(plugins).expect("a root each");
        let plugins: Vec<Arc<dyn Plugin>> =
        let plugins: Vec<Arc<dyn Plugin>> =
        let plugins: Vec<Arc<dyn Plugin>> =
        let plugins: Vec<Arc<dyn Plugin>> = vec![Arc::new(Looker), Arc::new(Asker { edited })];
        let proof = (!trees.is_empty()).then(|| {
        let ran = run(
        let ran = run(
        let ran = run(
        let ran = run(
        let ran = run(
        let ran = run(
        let ran = run(
        let ran = run(
        let ran = run(&tag, &watched, user, (m, m), &more, session_wanted, &[]);
        let ran = run(tag, "User", &user, (&m, &m), &more, true, &[]);
        let ran = run(tag, &watched, &user, m, more, session_wanted, &[]);
        let ran = run(tag, watched, &user, (&m, &edited), &more, false, &[watched]);
        let ran = run(tag, watched, user, m, more, session_wanted, &[]);
        let read = m.term(&mut names, &mut g, written, &scope);
        let read = |module: &&str| std::fs::read(cache.path_of(module)).expect("its cached file");
        let run = |tag, m| read_again(tag, "Ask.Projects", &user, m, &child);
        let s = g.constructor_ref(s, at);
        let said = format!("module `{watched}` cites `{cited}`, which is private to `K`");
        let scope = GuestScope {
        let table = std::sync::Arc::clone(m.import("M").expect("stated").as_ref().expect("loaded"));
        let tagged = |what: &str| format!("{what}-{tag}");
        let text = at.text();
        let texts = (&*first, &*edited);
        let texts = (&*m("{a} "), &*edited);
        let told = antt_terms::with_large_stack(move |stack| {
        let told = |seen: &Seen| (seen.0, seen.2.clone());
        let trees: &[&str] = match name {
        let ty = g.global(id("N"), at);
        let ty = match (&proof, name) {
        let user =
        let user = "use X\nfrom M use N, z\n\nabbrev pub y : N\ny = z\n";
        let user = asking("Home.Below");
        let user = citing("Unasked", "K");
        let user = format!("from {watched} use {x}\nfrom M use N, z\n\nabbrev pub y : N\ny = z\n");
        let w = c.module(&watched).expect("the watched module");
        let written = place(m.written(0), "⟦s z⟧");
        let x = names.name(&nm("x"), at)?;
        let x = names.name(&nm(&m.written(0)[..1]), at)?;
        let yes = match at.module {
        m.submit(&names, &g.function(x, ty)?);
        m.submit(&names, &g.function(x, ty)?);
        m.submit(&names, &g.function(x, ty)?);
        match name {
        match self.0 {
        match text.trim() {
        matches!(paths[..], [line] if line.contains(" A.a ") && !line.contains("Z.z")),
        mut m: Filling<'_, 't>,
        mut m: Filling<'_, 't>,
        mut m: Filling<'_, 't>,
        mut names: NameTable<'_, 't>,
        mut names: NameTable<'_, 't>,
        mut names: NameTable<'_, 't>,
        n = g.app(s, Argument::Explicit(n), at);
        name: &str,
        name: &str,
        name: &str,
        Ok(())
        Ok(())
        Ok(())
        Ok(at.text().into())
        Ok(at.text().into())
        Ok(at.text().into())
        Ok(number(cx.group(), (z, s), yes, at.whole))
        Ok(PluginModule {
        Ok(PluginModule {
        one_field(),
        over(&dir, &texts(true), watched, session_wanted, true)
        over_the_cache,
        ran.from_scratch
        ran.from_scratch.0
        ran.from_scratch.0 && (ran.from_scratch.2 != ran.cold.2 || !session_wanted),
        refused_once_private(asker, &user(asker), &m, (&k, &edited), cited);
        run(
        said.contains("module `Ask.Beside` cites `p`, which is private to `Ask.Home` and the modules below it: to be cited from here it wants `pub` where it is declared"),
        said.contains("module `File` cites `p`, which is private to `Ask.Home`"),
        said.contains("module `T` cites `p`, which is private to `Ask.Home`"),
        said.contains("the plug-in that builds `⟦◌⟧` built a malformed term (module `User` cites `p`, which is private to `Ask.Home` and the modules below it"),
        Some(crate::session::Child::among(
        Some(crate::session::Child::among(
        Some(crate::session::Child::among(["Late.Syn", "Late.F"], name))
        std::process::id()
        texts,
        true,
        use crate::plugin::{BuiltImport, Stretch};
        user,
        user,
        watched,
        watched,
        watched,
        with(&m, "foo", "z"),
        with(&with(&m, "foo", "z"), "bar", "z"),
        |fixity: &str| format!("{NAT}{fixity} 6 ◌⊕◌\nabbrev pub ◌⊕◌ : N → N → N\na ⊕ b = s a\n");
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        } else {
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
        };
        };
        };
        };
        };
        };
        };
    "from Ask.Syn use syntax ⟦◌⟧\nuse M\nfrom M use N\n\nabbrev pub y : N\ny = ⟦foo⟧\n";
    "it cites `U`, which is declared in no module that this module's plug-in stated as an import";
    "pub data E : Type 0 where\n  e : E\n\npub data F : Type 0 where\n  foo : F\n";
    (a, b, c)
    (m1, m2): (&str, &str),
    (watched, lower): (&str, &str),
    (z, s): (Vec<crate::ast::GlobalId>, Vec<crate::ast::GlobalId>),
    )
    )
    )
    ) -> Result<(), Refusal> {
    ) -> Result<(), Refusal> {
    ) -> Result<(), Refusal> {
    ) -> Result<usize, Refusal> {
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
    );
    );
    )];
    )];
    .into_iter()
    .map(|(name, text)| (name.to_string(), text));
    .map(|(name, text)| (name.to_string(), text.to_string()))
    // (`Filling::imports`)
    // (`run` holds that the check from nothing accepts all, and that the next takes `User` from its file)
    // (`run`, beneath `held`, holds that the second check takes `User` from its file)
    // (a private row that denotes a module, under another name)
    // (a row that denotes a module, of a table that the text in hand imports itself)
    // (A row that shows nothing of the cited module: one that did could make another way, which a check from scratch might take. And no
    // (beside the definition's module; and below it, where a text may name it on its line)
    // (nothing is edited, so the third check takes `User` from its file, and the fourth, over an empty cache, does not)
    // (so too for the line of a `mutual` block)
    // (so too in a text that is imported)
    // (so too where the text is the FILE that is checked, as by `antt check FILE`, and no module of the run's graph)
    // (The control: with nothing changed the file holds. Without the record of what was judged, by which the root's file would not be looked at. The check after the edit goes by the
    // (the edit moves the type of `foo`, under which `y = K.foo` is ill typed)
    // (the edited text of `Ask.Mid` is this one with the line off: [`texts`])
    // (The first half is refused, so the path stands in what the plug-in has read only for that reason. The reading that elaborates nothing goes on
    // (the plug-in asks a table for the body's text as one spelling, and finds none)
    // (the plug-in hands the body's two halves to antt's reader, the second if the first is refused)
    // (the same as a text)
    // (Twice, and the two held to each other: over `warm` with the record of what was judged, if the run `again` has left one there, and over a copy of `warm` without it, where each
    // (with the `foo` that the term names: a line that is refused a name asks the table what syntax it has, for the refusal's words)
    // `M` passes `D` on, which passes `K` on: the first row goes, or the second
    // `M` passes `D` on, which passes on one name of `K`
    // `M` passes `K` on
    // new declaration: this plug-in finds its ids by going through all the session's globals, which is a look at each.)
    // past a refusal, and still tells the plug-in of this one: else it would never come to the path, and `K` would count as no dependency.)
    // record that this one leaves.)
    // root's file is judged whether or not the edit reaches it. With `session_wanted` no record is kept, and the two are one road.)
    // The list is held to the rest of what an id in a term is held to: the id is a row, and its place a place of the text.
    /// another
    /// for each module that was asked about, its cached file after the second check, after the third, and after the fourth, whose cache is
    /// the modules that [`over`] watched and that were not left unopened
    [
    [ran.over_the_cache, ran.from_scratch]
    ]
    ]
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
    ] {
    ] {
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
    accepted[0] && accepted[1]
    assert!(
    assert!(
    assert!(
    assert!(
    assert!(
    assert!(
    assert!(
    assert!(!accepted && said.contains(&why), "{asker}: {said}");
    assert!(!accepted && said.contains(NOT_CITED), "{said}");
    assert!(!accepted && said.contains(why), "{said}");
    assert!(!accepted && said.contains(why), "{said}");
    assert!(!accepted, "{tag}: it is accepted");
    assert!(!OPENED.take().contains(&"D".to_string()));
    assert!(!read_again(
    assert!(!read_again("bracket-path", "User", read, (&m, &m), &more));
    assert!(after == anew);
    assert!(after == anew);
    assert!(head.saw.is_empty(), "{:?}", head.saw);
    assert!(once("Home.Unfolds", &[("M", NAT)]).0);
    assert!(over(&dir, &files(&NAT.replace('N', "Nat")), "D", false, false).0);
    assert!(over(&dir, &files(NAT), "D", false, false).0);
    assert!(read_again(
    assert!(read_again("guest-idle-kind", "Ask.Idle", &idle, edit, &[]));
    assert!(said.contains("is private to the record's module"), "{said}");
    assert!(told.is_empty(), "`Ask.Mid` is told of {told:?}");
    assert_eq!(
    assert_eq!([accepted(false), accepted(true)], [true, false]);
    assert_eq!(public, (true, false, "M.z".to_string()), "{asker}");
    assert_eq!(ran.from_scratch, ran.cold);
    assert_eq!(ran.over_the_cache, (true, false, String::new()));
    assert_eq!(ran.over_the_cache, (true, false, String::new()));
    assert_eq!(ran.over_the_cache, (true, true, ran.cold.2.clone()));
    assert_eq!(unused, ["K"]);
    assert_ne!(k.0, k.1);
    assert_ne!(k.0, k.1);
    at: Span,
    Bracket, BuiltModule, Filling, Plugin, PluginModule, Plugins, Refusal, Scope, WithPlugins,
    cold: Seen,
    dir: &std::path::Path,
    edited: bool,
    edited: bool,
    files: &[(&str, String)],
    files: Vec<[Vec<u8>; 3]>,
    files_of: &[&str],
    fn build(&self, at: &Bracket<'_>, cx: &mut Scope<'_, '_, '_>) -> Result<Node, Refusal> {
    fn build(&self, at: &Bracket<'_>, cx: &mut Scope<'_, '_, '_>) -> Result<Node, Refusal> {
    fn build(&self, at: &Bracket<'_>, cx: &mut Scope<'_, '_, '_>) -> Result<Node, Refusal> {
    fn children(&self, name: &str) -> Option<Vec<crate::session::Child>> {
    fn children(&self, name: &str) -> Option<Vec<crate::session::Child>> {
    fn children(&self, name: &str) -> Option<Vec<crate::session::Child>> {
    fn describe(&self) -> String {
    fn describe(&self) -> String {
    fn describe(&self) -> String {
    fn extent(
    fn fill<'t>(
    fn fill<'t>(
    fn fill<'t>(
    fn format(&self, at: &Bracket<'_>, _: &mut FmtScope<'_>) -> Result<String, Refusal> {
    fn format(&self, at: &Bracket<'_>, _: &mut FmtScope<'_>) -> Result<String, Refusal> {
    fn format(&self, at: &Bracket<'_>, _: &mut FmtScope<'_>) -> Result<String, Refusal> {
    fn module(&self, name: &str) -> Result<PluginModule, String> {
    fn module(&self, name: &str) -> Result<PluginModule, String> {
    fn module(&self, name: &str) -> Result<PluginModule, String> {
    fn root(&self) -> &str {
    fn root(&self) -> &str {
    fn root(&self) -> &str {
    for (asker, from, declares) in [
    for (asker, public, private, cited, over_it) in [
    for (asker, why) in [
    for (edited, text, unused) in [
    for (tag, edit) in [
    for (tag, edited) in [
    for (tag, edited) in [("ask-no-level", m("")), ("ask-level-named", m("{b} "))] {
    for (tag, first, edited) in [
    for (tag, of_d, of_m) in [
    for (tag, texts) in [
    for (tag, user) in [
    for (tag, watched, files) in [
    for (tag, watched, user) in [
    for (tag, watched, user, m1, m2) in [
    for (tag, watched, x) in [
    for asker in ["Far", "Con"] {
    for line in ["mod r", "pub mod r"] {
    for order in 1488..1496 {
    for session_wanted in [true, false] {
    for session_wanted in [true, false] {
    for session_wanted in [true, false] {
    for session_wanted in [true, false] {
    for session_wanted in [true, false] {
    for session_wanted in [true, false] {
    for session_wanted in [true, false] {
    for session_wanted in [true, false] {
    for session_wanted in [true, false] {
    for session_wanted in [true, false] {
    for session_wanted in [true, false] {
    for session_wanted in [true, false] {
    format!(
    format!(
    format!(
    format!("from Ask.{asker} use x\nfrom {from} use U\n\nabbrev pub y : U\ny = x\n")
    format!("from Ask.{m} use x\nfrom M use N\n\nabbrev pub y : N\ny = x\n")
    format!("from Sample.{m} use x\nfrom M use N\n\nabbrev pub y : N\ny = x\n")
    format!("{m}\nabbrev pub {name} : N\n{name} = {value}\n")
    from_scratch: Seen,
    g: &mut Group<'_>,
    held(
    held(
    held(
    held(
    held(
    held(
    held(
    held(
    held(
    held(
    held("ask-appears", "Ask.Name", &name, (&m, &foo), &[]);
    held("ask-goes", "Ask.Name", &name, (&foo, &m), &[]);
    held("build-appears", "User", ASKS_IN_A_USE, edit, &[]);
    held("build-lib", "User", &syntax("N", "lib"), (&m, &m), &own);
    held("build-row", "User", user, (&m, &m), &deep);
    held("caught-path", "User", user, (&m, &m), &more);
    held("fill-all", "Ask.All", &asking("All"), (&m, &has), &[]);
    held("fill-has", "Sample.Has", &filled("Has"), (&m, &has), &[]);
    held("hint", "Ask.Hint", &asking("Hint"), (&m, &m), &more);
    held("lent-syntax", "Ask.Uses", &asking("Uses"), (&m, &foo), &[]);
    held("own-syntax", "Ask.Own", &asking("Own"), (&m, &foo), &[]);
    held("term-appears", "Ask.Term", &asking("Term"), edit, &[]);
    held("term-fixity", "Ask.Infix", &asking("Infix"), edit, &[]);
    held("term-goes", "Ask.Term", &asking("Term"), (&foo, &m), &[]);
    if yes {
    kept(
    kept(
    kept(
    kept("ask-unread", ("Ask.Name", "M"), &asking("Name"), edit, &[]);
    kept("both-ways", watched, &user, (&m, &m), &[("K", K, K)]);
    kept("build-unread", ("User", "M"), ASKS_IN_A_USE, edit, &[]);
    kept("middle-kept", middle, calls, (&m, &m), &[]);
    kept("module", ("Sample.Has", "M"), &filled("Has"), edit, &deep);
    kept("over-identity", over, &asking("Over"), (&m, &m), &[]);
    kept("text-identity", ("User", "Ask.Base"), user, (&m, &m), &[]);
    let (a, b) = ("\nabbrev pub a : N\na = z\n", "\nabbrev pub b : N\nb = z\n");
    let (accepted, _, said) = once("BesideBlock", &[("M", NAT)]);
    let (accepted, _, said) = once("BesideUnfolds", &[("M", NAT)]);
    let (accepted, _, said) = once(asker, &[("M", m), ("K", k.1)]);
    let (accepted, _, said) = over(&dir, &files, "Ask.Unasked", true, false);
    let (accepted, _, said) = over(&dir, files, watched, true, false);
    let (alone, user) = (two_fields(), asking("Projects"));
    let (edit, deep) = ((&*before, &*after), [("Deep", E, E)]);
    let (foo, bar) = (
    let (k1, k2) = (foo("z"), foo("s z"));
    let (m, bar) = (one_field(), with(&one_field(), "bar", "z"));
    let (m, d) = (with("pub use D"), "pub use K\n");
    let (m, foo) = (one_field(), with(&one_field(), "foo", "s z"));
    let (m, foo) = (one_field(), with(&one_field(), "foo", "z"));
    let (m, foo) = (one_field(), with(&one_field(), "foo", "z"));
    let (m, has) = (
    let (m, more_shown) = (
    let (of_k, of_other) = (
    let (opened, a, b, c) = antt_terms::with_large_stack(move |stack| {
    let (plain, marked) = (m(""), m("instance "));
    let (shown, hidden) = (
    let (shown, hidden) = (format!("pub use K\n\n{NAT}"), format!("use K\n\n{NAT}"));
    let (user, m) = (citing("Holds.Below", "Ask.Bottom"), NAT);
    let (warm, fresh) = (base.join("warm"), base.join("fresh"));
    let (watched, more) = ("Ask.Block", [("D", d, d)]);
    let (watched, turned) = (
    let (watched, user) = (("Ask.BothWays", "Ask.Mid"), citing("BothWays", "K"));
    let (watched, user) = (("Ask.BothWays", "Ask.Mid"), citing("BothWays", "K"));
    let [_, after, anew] = &ran.files[0];
    let [_, after, anew] = &ran.files[0];
    let [before, after] = ["B", "D"].map(|name| format!("use Deep as {name}\n\n{m}"));
    let _ = std::fs::remove_dir_all(&base);
    let _ = std::fs::remove_dir_all(&base);
    let _ = std::fs::remove_dir_all(&cache.dir);
    let _ = std::fs::remove_dir_all(&dir);
    let _ = std::fs::remove_dir_all(&dir);
    let _ = std::fs::remove_dir_all(&dir);
    let _ = std::fs::remove_dir_all(&dir);
    let _ = std::fs::remove_dir_all(&dir);
    let _ = std::fs::remove_dir_all(&dir);
    let _ = std::fs::remove_dir_all(&dir);
    let _ = std::fs::remove_dir_all(&dir);
    let _ = std::fs::remove_dir_all(&dir);
    let a = "from M use N, z\n\nabbrev pub a : N\na = z\n";
    let accepted = [true, false].map(|session_wanted| {
    let accepted = |readable: bool| {
    let after = files_in(&warm);
    let again = over(&warm, &texts(false), watched, session_wanted, false);
    let anew = files_in(&fresh);
    let at = src.find(what).expect("in the text");
    let b = "from M use N, z, s\n\nabbrev pub x : N\nx = s z\n";
    let base = std::env::temp_dir().join(format!(
    let before = files_in(&warm);
    let behind_a_refusal = read.replace("⟦K.foo |", "⟦nope |");
    let beside = beside.iter().map(|(name, text)| (*name, text.to_string()));
    let by_a_path = "use M\nfrom M use N, z\nuse K\n\npub T : Type 0\nT = M.N\n";
    let cache = Cache { dir, threads: 0 };
    let calls = "from Ask.Calls use m\nfrom M use N\n\nabbrev pub y : N\ny = m\n";
    let cold = over(&warm, &texts(false), watched, session_wanted, false);
    let commented = one_field().replacen("pub record", "-- a comment\npub record", 1);
    let d = "mod C\n\nfoo : Type 1\nfoo = Type 0\n";
    let d = "pub from K use A, U, k\n";
    let d = "pub from K use A, U, k\n";
    let d = "pub from K use A\n";
    let d = "pub from K use U, k, R, r\n";
    let d = "pub from K use U, k, R, r\n";
    let d = "pub mod B where\n  pub foo : Type 1\n  foo = Type 0\n";
    let d = (
    let deep = [
    let deep = [
    let dir = dir.to_path_buf();
    let dir = std::env::temp_dir().join(format!("antt-looks-leaves-{}", std::process::id()));
    let dir = std::env::temp_dir().join(format!("antt-looks-missing-{}", std::process::id()));
    let dir = std::env::temp_dir().join(format!("antt-looks-once-{asker}-{}", std::process::id()));
    let dir = std::env::temp_dir().join(format!("antt-looks-unshown-{}", std::process::id()));
    let dir = std::env::temp_dir().join(format!("antt-looks-{tag}-{}", std::process::id()));
    let edit = (&*foo, &*other_kind);
    let edit = (&*hands_on("K1"), &*hands_on("K2"));
    let edit = (&*m, &*bar);
    let edit = (&*m, &*foo);
    let edit = (&*m, &*m);
    let edit = (&*op("infixl"), &*op("infixr"));
    let far = |mark: &str| format!("from M use N\n\n{mark}pub f : N → N\nf n = n\n");
    let file = std::fs::read(cache.path_of("User")).expect("a file in part");
    let file = String::from_utf8_lossy(&ran.files[0][0]).into_owned();
    let files = [
    let files = [
    let files = [
    let files = [
    let files = [
    let files = [("User", user), ("M", m), ("K", K.into())];
    let files = |asker: &str| [("User", asking(asker)), ("M", NAT.to_string())];
    let files = |nat: &str| {
    let files: Vec<(String, String)> =
    let files: Vec<(String, String)> = vec![
    let files: Vec<_> = std::iter::once(("User", asking(asker)))
    let files_in = |dir: &std::path::Path| -> Vec<Vec<u8>> {
    let filled = format!("from Ask.Proves use x\nfrom M use N, z\n\n{y}");
    let first = m("{n : N} → At n → N", "f x");
    let foo = format!("{K}\nabbrev pub foo : U\nfoo = u\n");
    let foo = with(&m, "foo", "z");
    let foo = |value: &str| format!("from D use N, z, s\n\nabbrev pub foo : N\nfoo = {value}\n");
    let from_scratch = over(&fresh, &texts(true), watched, session_wanted, true);
    let hands_on = |k: &str| format!("pub from D use N, z, s\npub from {k} use foo\n");
    let has = format!("{}\nabbrev pub foo : N\nfoo = z\n", one_field());
    let head = crate::artifact::Header::parse(&file).expect("a head");
    let hidden = K.replace("  pub a : U", "  a : U");
    let idle = asking("Idle");
    let in_order = |x: &str, y: &str| format!("{}{x}{y}", one_field());
    let k = format!(
    let k = format!("{K}\nunfoldable pub h : U\nh = u\n");
    let m = (with("pub use K"), with("use K"));
    let m = (with("pub use K"), with("use K"));
    let m = format!("pub from D use U, k, R, r\n\n{NAT}");
    let m = format!("pub from D use U, k, R, r\n\n{NAT}");
    let m = format!("pub from K use A\n\n{NAT}");
    let m = format!("pub from K use A\n\n{NAT}");
    let m = format!("pub from K use A\n\n{NAT}");
    let m = format!("pub use D\n\n{NAT}");
    let m = format!("pub use D\npub use E\n\n{NAT}");
    let m = format!("pub use K\n\n{NAT}");
    let m = format!("pub use K\n\n{NAT}");
    let m = format!("pub use K\n\n{NAT}");
    let m = format!("use K\n\n{NAT}");
    let m = format!("use K\n\n{NAT}{NEEDS_K}");
    let m = format!("use K\n\n{NAT}{NEEDS_K}");
    let m = one_field();
    let m = one_field();
    let m = one_field();
    let m = one_field();
    let m = one_field();
    let m = one_field();
    let m = one_field();
    let m = one_field();
    let m = one_field();
    let m = |levels: &str| format!("{NAT}pub f {levels}: N\nf = z\n");
    let m = |mark: &str| format!("{NAT}{mark}pub f : N\nf = z\n");
    let m = |signature: &str, clause: &str| {
    let middle = ("Ask.Calls", "Ask.Base");
    let more = [
    let more = [(
    let more = [(
    let more = [("A", "mod B\n", "pub mod B\n"), ("A.B", b, b)];
    let more = [("D", "pub from K use A\n", "from K use A\n"), ("K", K, K)];
    let more = [("D", d, "use K\n"), ("K", K, K)];
    let more = [("D", d, d), ("D.C", "", "")];
    let more = [("D", d, d), ("K", K, K)];
    let more = [("D", d, d), ("K", K, K)];
    let more = [("D", d, d), ("K", K, K)];
    let more = [("D", d.0, d.1), ("K", K, K), ("Other", other, other)];
    let more = [("D", NAT, NAT), ("K1", &*k1, &*k1), ("K2", &*k2, &*k2)];
    let more = [("D", passes, "use K\n"), ("E", passes, passes), ("K", K, K)];
    let more = [("K", K, &*foo)];
    let more = [("K", K, K), ("Other", other, other)];
    let more = [("P", p, p), ("A", a, a), ("Z", z, z)];
    let mut n = g.constructor_ref(z, at);
    let name = asking("Name");
    let named = Vec::from_iter(rows.filter(|(_, row)| row.name == name)).pop();
    let op =
    let other = "pub data A : Type 0 where\n  a0 : A\n";
    let other = "pub data A : Type 0 where\n  a0 : A\n";
    let other_kind = format!("{m}\npub data foo : Type 0 where\n  only : foo\n");
    let other_type = format!("{m}\nabbrev pub foo : N → N\nfoo n = n\n");
    let over = ("Ask.Over", "Ask.Base");
    let over_the_cache = super::on_both_roads(&warm, |dir| {
    let over_u = ["abbrev pub k", "pub record R", "abbrev pub r"];
    let own = [
    let p =
    let p = "from Sample.Syn2 use syntax ⟦◌⟧\nfrom M use N\n\nabbrev pub p : N\np = ⟦A.a | Z.z⟧\n";
    let passes = "pub use K\n";
    let paths: Vec<&str> = file
    let private = record("  a : N\n", "a = z");
    let private_h = k.replace("unfoldable pub h", "unfoldable h");
    let private_k = K.replace("abbrev pub k : U", "abbrev k : U");
    let private_k = k.replace("abbrev pub k", "abbrev k");
    let public = once(asker, &[("M", m), ("K", k.0)]);
    let ran = run(
    let ran = run(
    let ran = run(
    let ran = run(
    let ran = run(tag, watched, user, m, more, session_wanted, &[]);
    let read =
    let room = super::axioms::Room::new("late-syntax");
    let rows = (0..1 << 16)
    let rows = rows.filter_map(|g| Some((g, m.global(g)?)));
    let said = antt_terms::with_large_stack(move |stack| {
    let said = refused(
    let said = refused("build-private-imported", "T", &files);
    let said = refused("private-beside", "Ask.Beside", &files("Beside"));
    let said = refused("private-field-text", "User", &files);
    let sealed = foo.replace("abbrev pub foo", "pub foo");
    let seen = over(&dir, &files, &format!("Ask.{asker}"), true, false);
    let shared = format!("{NAT}pub data W : Type 0 where\n  z : W\n");
    let shares = asking("Shared");
    let small = |n: &str| format!("from M use N, z\n\nabbrev pub {n} : N\n{n} = z\n");
    let text = "from M use U, R, r\n\nabbrev pub y : U\ny = r.a\n".to_string();
    let text = user("Syn");
    let text = |c: &str| {
    let texts = (NAT, turned);
    let texts = |edited: bool| {
    let told = antt_terms::with_large_stack(move |stack| {
    let turned = "pub data N : Type 0 where\n  s : N → N\n  z : N\n\n";
    let unread =
    let unused = antt_terms::with_large_stack(move |stack| {
    let user =
    let user =
    let user =
    let user = "from Ask.Base use b\nfrom M use N\n\nabbrev pub y : N\ny = b\n";
    let user = "from M use N, z, nowhere\n\npub y : N\ny = z\n".to_string();
    let user = "from P use p\nfrom Z use zz\nfrom M use N\n\nabbrev pub y : N\ny = zz\n";
    let user = "from Sample.Syn use syntax ⟦◌⟧\nfrom M use N\nfrom Far use f\n\nabbrev pub y : N\ny = f ⟦lib⟧\n";
    let user = |asker: &str| {
    let user = |syn: &str| {
    let uses = "from Ask.Syn use syntax ⟦◌⟧\nuse Ask.Home\nfrom M use N\n\nabbrev pub y : N\ny = ⟦cite-p⟧\n";
    let watched = ("Ask.Unasked", "D");
    let watched = format!("Ask.{asker}");
    let watched = watched.to_string();
    let why = "module `Ask.BesideBlock` cites `p`, which is private to `Ask.Home`";
    let why = "module `Ask.BesideUnfolds` cites `p`, which is private to `Ask.Home`";
    let why = format!("module `Ask.{asker}` cites `{cited}`, which is private to `K`");
    let with = |header: &str| format!("{header}\n\n{NAT}");
    let with = |header: &str| format!("{header}\n\n{NAT}{NEEDS_K}");
    let with_a_private_name = format!("{m}\nabbrev foo : N\nfoo = z\n");
    let y = "abbrev pub y : N\ny = z\n";
    let z = "use M\nfrom M use N\n\nabbrev pub z : N\nz = M.z\n\nabbrev pub zz : N\nzz = P.p\n";
    m: (&str, &str),
    m: (&str, &str),
    m: (&str, &str),
    match module {
    more: &[(&str, &str, &str)],
    more: &[(&str, &str, &str)],
    more: &[(&str, &str, &str)],
    more: &[(&str, &str, &str)],
    n
    named.expect("a module below declares it").0
    no_longer_cited(
    no_longer_cited("both-go", "Cites", (&m.0, &m.1), &[("K", K, K)]);
    no_longer_cited("cites", "Cites", (&m, &m), &[("K", K, K)]);
    no_longer_cited("kept", "CitesKept", (&m, &m), &[("K", K, K)]);
    no_longer_cited("line-off", "Cites", (&m, &m), &[("K", K, K)]);
    no_longer_cited("lower-module-row-goes", "Unasked", (&m, &m), &more);
    no_longer_cited("module-row-goes", "Unasked", (&m.0, &m.1), &[("K", K, K)]);
    no_longer_cited("row-goes", "Unasked", (&shown, &hidden), &more);
    no_longer_cited("row-moves", "Unasked", (&of_k, &of_other), &more);
    no_longer_cited("row-of-a-module-goes", "Unasked", (&m, &m), &more);
    OPENED.take();
    OPENED.with_borrow_mut(|all| all.extend(opened));
    over(&dir, &files, "User", false, false);
    over_the_cache: Seen,
    Ran {
    record("  pub a : N\n  pub b : N\n", "a = z; b = s z")
    record("  pub a : N\n", "a = z")
    refused_once_private("Unfh", &asking("Unfh"), &m, (&k, &private_h), "h");
    refused_where_private("Unfk", &m, (&k, &private_k), "k");
    said
    seen
    session_wanted: bool,
    session_wanted: bool,
    session_wanted: bool,
    Span::new(at, at + what.len())
    static OPENED: std::cell::RefCell<Vec<String>> = const { std::cell::RefCell::new(Vec::new()) };
    super::without_the_record(&warm);
    tag: &str,
    tag: &str,
    tag: &str,
    tag: &str,
    user: &str,
    user: &str,
    user: &str,
    user: &str,
    watched: &str,
    watched: &str,
    watched: &str,
    watched: &str,
    yes: bool,
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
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
#[track_caller]
#[track_caller]
#[track_caller]
#[track_caller]
#[track_caller]
#[track_caller]
) -> [Seen; 2] {
) -> bool {
) -> Node {
) -> Ran {
) -> Seen {
) {
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//!
//!
//! again (the control: the watched module is loaded from its file); the edited texts over that cache; the edited texts over an empty cache.
//! And no more than it looks at is recorded. A second made-up plug-in asks the tables by name. After an edit to what it did
//! Each case runs four checks, with a made-up plug-in that builds `z` or `s z` by what it sees: the first texts over an empty cache; the same
//! not ask for, the watched module's file is taken, and a check from scratch writes that file again byte for byte ([`kept`]).
//! plug-in then drops, and the tables that it reaches through rows that denote modules.
//! table of globals that it asks for, what it asks about the inside of an item, what antt looked at on the way to a refusal that the
//! The last two must tell the same. (That the edit moves the answer at all is asserted too: else the case would see nothing.)
//! What a plug-in looks at in other modules is recorded, so that no stale cached file is taken: the rows of the session's
///   `Ask.Lemma` is read again and refused, so it has no file, and a file is taken only if each of its module's imports has one.
/// ([`run`] sees to it that before the edit all is accepted, and that the module's file is written and taken.)
/// (`ModuleExports::module_named`, `ModuleRow::table`). The file that uses the syntax is held to that table too (`artifact::led_into`).
/// (`Scope::exports`), so the module is held to all that they say. Where the syntax is another module's, the filled module is held to all of a table
/// (a leaf is called unused only if to take it off refuses nothing).
/// - `Ask.ByLemma` cites `q` of `Ask.Lemma`, an abstract definition whose proof opens `c`. Nothing that `Ask.ByLemma` read moves. But
/// - `Ask.Calls` has `m = c` and never opened `c`: when `c`'s body moves, its file keeps its bytes.
/// - `Ask.CallsE` has `m = e`, and `e`'s type moves.
/// - `Ask.Top` imports `Ask.Calls` and not `Ask.Base`. Its `refl` opens `m` and then `c`, so it has a read of `c`'s body, two imports down.
/// [`held`], of an edit that need not move `y`, or after which not all is accepted: on both roads the watched module is read again, and the check
/// [`refused_once_private`] with no cache: one check from scratch over each text of `K`.
/// [`run`], of an edit that moves the answer. It answers with the third check and the fourth.
/// `Ask.Mid` may cite what `Ask.Mid`'s lines reach ([`a_filled_module_is_held_to_the_reach_by_which_it_cites`]): with the line off, `Ask.Cites` is refused. So the leaf is not to be called unused
/// `edited`: [`Asker::edited`].
/// `files_of`: the modules whose cached files are read ([`Ran::files`]).
/// `Filling::field`: whether an item has something inside it, found or not. And `Filling::global`: a row's kind, of a row that the
/// `Filling::implicit_arguments` holds the filled module by itself: the plug-in found the row by name.
/// `Filling::is_an_instance` holds the filled module too, either way round.
/// `Filling::named`: the filled module is held to what the table says of the spelling that was asked for, found or not. It is read again when
/// `K` is a dependency, and the text is read again when what it read of `K` moves. Where no reader reads the body, `K` is none, and is not
/// `Lib` hands `Deep` on, and neither moves.
/// `M` with a `mutual` block of two data types, the constructor `c` under the first or the second.
/// `M` with a record `R` of these fields and a value `r` of it.
/// `M` with one more definition at its end.
/// `pub use` lines away and is not stated: through a library's modules, and through a plug-in's. So too a constructor and a field of a type
/// `s z` if `yes`, else `z`.
/// `Scope::global`: a row's kind, of a row that the plug-in does not go on to cite.
/// `session_wanted`: as [`CheckOptions::session_wanted`]. Without it, which is how `antt check` runs, a cached file is judged by the files of
/// A dotted name inside a use of a plug-in's syntax is a path only if the plug-in has antt read it ([`Scope::term`]): then
/// A file's header that asks for a missing name is held to the table that it asked, and to none behind that.
/// A filled module may cite an item of a MODULE that a stated import passes on, as a text with that import may write it (`M.K.U`), though
/// A filled module may cite what a stated import passes on, as a text with that import may name it, though the module that declares it is two
/// A filled module may cite what a stated import reaches. That yes is a look at the import: when the import reaches the cited module no more, a
/// A filled module may not cite another module's PRIVATE item, though it has the id and the item's file is a stated import's.
/// A line of a plain text under a plug-in's root can be needed though nothing in that text uses it. `Ask.Mid` gives no syntax and no tactic, and nothing in it uses `K`. A filled module that states
/// A module that an import brings for itself alone is followed where the filled module stands below that import, and so sees all its rows.
/// A module whose items others pass on.
/// A name that a front end's import line brings and nothing uses holds the filled module to what the table says of it, and not to its type:
/// A path into `M` spares each leaf of `M` there.
/// A path that a plug-in has antt read only because its first term was refused, and that refusal was only for want of a module which had not been
/// A path that cannot be had, whose refusal a plug-in catches: `B` is private to `A`, so the plug-in falls back on its second term, and the text is
/// A plug-in asks for the table of a module that the text brings under a name ([`Scope::export`]). The text never writes that name, and the line is
/// A plug-in that is handed a view of a table cannot read which spellings the view leaves out ([`crate::scope::LeftOut`]). So a private name comes and goes, and the file of a module that
/// A plug-in that learns of other modules' tables only what it asks for by name ([`Filling::named`], [`Scope::export`]) and what the terms tell that
/// A private FIELD. `Filling::field` hands out its id, and a citation of `R.a` by id is no projection by a label, which is where the elaborator asks whether a field is
/// A question about an id that is no row is answered "nothing", as it was before the looks were recorded, and leaves nothing behind.
/// a read of each row that it cites, and the row's hash covers the mark.
/// A reading that is put off and taken up again counts once. `P` needs two rounds, `A` and then `Z`; side by side each round can be put off until its module is made, and five
/// A refusal is the plug-in's to drop (`Scope::term`, `Filling::term`). What antt looked at on the way to it stands in no tree, and is held all the same:
/// A row that nobody asked for does not stand in for the reach: both go, and the citation is refused.
/// A term of a filled module's own text may use the syntax that the module exports. Such a use hands the plug-in the tables of the stated imports
/// A term of the filled module reads `M.r.b` as a field. When `M` gains a child `r` the term is refused, over the cache too.
/// A text whose `y` is the `x` of the filled module named `Ask.` and then `asker`. Its type is the `U` that the module `from` shows.
/// A text with a child is opened with all its rows. The plug-in that asks for it gets the `pub` ones.
/// accepted. Its checked file leaves the module off the `imports-written` line, so the next check takes the file: the edge fails now as it
/// After the edit a check from scratch refuses what the watched module cites. So does one over the cache, on both roads: the yes that was given
/// An import is opened for a name in one of its named blocks too.
/// An import that shows nothing of a module does not open it, though its own text imports it: the citation is refused in the words that say so.
/// And to no row that nobody asked for, where the plug-in has its ids by asking. The import comes to pass on one more name of the cited module, one that
/// And to nothing else of the table: a name that nobody asked for comes, and the filled module's file keeps its bytes. So does that of a text
/// anew: `c`'s, or that of the helper which `d` calls and no table shows. A check from scratch refuses the proof, and so does one over the cache: no
/// antt reads for it, but for `Ask.Own`. `edited`: its own sources are the edited ones, as in the third check of a case and the fourth.
/// asks about.
/// before the edit was written down.
/// cache says what a check from nothing says (`DepGraph::lost_mention`).
/// cache tells what a check from scratch tells.
/// candidates and means the same. Then the name goes; then it comes, and the plug-in has dropped the refusal. And what a use of syntax asks by name is a
/// check from scratch refuses the citation, and so does one over the cache. (A type of `M` needs `K`, so that `K` is opened with it, and `M` shows nothing of it.)
/// cited module by a row of its own. Here the plug-in has asked no table for anything. Each such yes is a chain of looks, and the filled module
/// Each of these: the name that is declared, its type, and in the last word its body.
/// failed then. Once `mod B` is `pub` the path can be had, which no recorded read sees. The file is refused for it, and the check over the
/// fetched yet. Such a path is taken last: `A` is fetched first, and the next reading never comes to `Z.z`. Else `P` would for a
/// first refusal in `watched` stand in the value's place.
/// for citing that, and so does one over the cache, on both roads.
/// From a table that the exporting module's text imports, a plug-in can step on through a row that denotes a module
/// generated for it. A module is held to what its check read however far down that lies, and to nothing that it did not read.
/// here, that `R` has no field `b`.
/// hidden.
/// holds the whole view stays. But antt may tell the plug-in of one such spelling, in a refusal ("it is private to …") that the plug-in drops: then the file is held to that spelling.
/// id of an item that no table has shown it.
/// in which a use of syntax asks by name (`Scope::export`), of a module that the text imports.
/// is held to every one: when a row of the chain goes, a check from scratch refuses the citation, and so does one over the cache.
/// It is held to those rows and to no others: a table on the way gains a row that nobody asked for, and the filled module's file keeps its bytes.
/// item's row or a module's, or before a row of `M`. The file is then what a check from scratch writes.
/// kept of a group that was refused at submission, and a module with such a group has no cached file. So for a filled module, for a person's file, and for a
/// Lends `⟦◌⟧` from `Late.Syn`, whose identity says whether a use of it can be read yet. `Late.F` has `x = ⟦s z⟧`, or `z` if that is refused.
/// loader's scan that took `{-` in the body for a comment that nothing closes, or ` --` for one to the line's end, so that the module below was never fetched.
/// longer imports `K`, of which it hands nothing on, and the `p` of `Ask.Home` is `pub`.
/// module's item it hands on; its fixity, by which the text is read; that a second constructor shares the spelling, so that the term has other
/// moves and what was read does not, a reader's file keeps its bytes: that of another filled module, and that of a text.
/// name the path goes on through the row `K`. (The line's list could not bring the module: its names are items.) What the scope checker resolves, the check on the plug-in lets through. The scope checker's own looks hold the file: when
/// nobody goes through a text's characters for dotted names. The two texts guard against a
/// Once the plug-in says that `Ask.Kept` keeps its imports, its idle line is called unused, and what cited through the line is refused, over the cache too.
/// One check from scratch of `User`, a text that asks for the `x` of the filled module named `Ask.` and then `asker`, with these texts beside it: [`over`]'s answer.
/// One check of `User` over the cache `dir`: whether all was accepted, whether `watched` was taken from its cached file, and the value of `User`'s `y`.
/// or comes to denote an item of another module, no stated import shows anything of the cited module, and the citation is refused.
/// over the cache tells what a check from scratch tells. It answers whether that accepts all.
/// own may cite it, as a text there may name it.
/// plug-in does not go on to cite.
/// question of the text that it stands in.
/// question. In the first three cases the term is taken before the edit and after it. What moves is what `M`'s table says of a name on a line: which
/// reader keeps a yes that rests on the old body.
/// readings in a row were told that they do not settle. (One order in 4,000 drew it, which goes by the number of turns.)
/// So does `Filling::level_names`.
/// so much as loaded: the text's file says nothing of it, and keeps its bytes when `K` moves.
/// So too when the item BECOMES private: a check from scratch refuses the citation, and so does one over the cache, on both roads. The filled module has
/// stand idle on the list.
/// stands before the others in the table, and the filled module's file keeps its bytes: that of a module that cites what it asked for, and that of one
/// such a line is read by the code that reads a file's `use` line.
/// taken from its cached file, and a check from scratch tells the same and writes that file again byte for byte.
/// text cannot name another module's private definition on its line. The elaborator asks only whether the definition is marked `unfoldable`, and lets an `abbrev`
/// text that is imported.
/// that a use in its term is handed, as a text is.
/// that cites a constructor, which has no row, of a type that was asked for.
/// that exports the syntax counts as a citing module too: the plug-in is handed that module's view of what it imports.
/// that is passed on. So too what an import brings for itself alone, where the filled module stands below that import and so sees all its rows.
/// That yes is a look at the row that passes a name of the cited module on. Here the plug-in has asked no table for that row. When the row goes,
/// The advice on a missing name looks into a module that the table passes on, and a plug-in may go by it.
/// the cache.
/// The case holds, on both roads by which a cached file is judged: after the edit the watched module is read again, and the check over the
/// The controls: looks that the hash of a whole view holds, with no need of marks.
/// The edit moves the file of the module `lower`, and nothing that the watched module's check looked at. So, on both roads, the watched module is
/// The file keeps its bytes also where a way that nobody asked for stands first, or comes.
/// The filled module named `Ask.` and then `asker` is accepted over the first text of `K`. The second makes `cited` private. Then a check from scratch refuses the module
/// The four checks of a case. `watched`: the module whose cached file is at stake. `more`: further modules, each with its first and its edited text.
/// The id of the last row of the session's table of globals that is named `name`, found by going through the numbers: how a plug-in comes by the
/// The identity of a filled module stands for all that is generated there. What a reader read of that has hashes of its own. So when the identity
/// The ids on a group's `unfolding` list ([`Group::unfold`]) are held to privacy as the ids in its terms are: a
/// The mark stands on every name that a private declaration declares: a data type, its constructor, a record, one member of a `mutual` block. Each is cited by number
/// the module is not stated: directly; through a second module that is passed on; and where the module that is passed on shows the
/// The module's file is written, and is taken by the next check ([`run`] sees to both).
/// the modules that it looked at, with those modules unopened, and there is no value to be had. Where not all was accepted, the words of the
/// the name appears, goes, or is said something else of (here, whether it can be unfolded from outside).
/// The other half: the identity moves, and so does something that was read. Each reader holds a proof by `refl` that opens a body which is generated
/// The other way round: the item is private, and the citation is refused. Then its author marks it `pub`. A check over the same cache admits the citation: nothing is
/// The plug-in never asks the table of `D`, the first of its stated imports, so a check over the cache leaves it shut. It is opened where the yes to a citation could go by it: alone, by an
/// The refusal names the item, the module that cites it, and the module to which it is private. A module that stands below the item's
/// the row goes, the terms are refused, from scratch and over the cache alike.
/// The same where antt itself reads an author's terms for the plug-in, `M.K.U` and `M.K.k`, under an import line for the stated import `M`, behind whose
/// The texts of the modules that the two plug-ins have and do not build, which the resolver behind them has. `edited`: `Ask.Mid` no
/// Three filled modules, one above another: `Ask.Base`, one that imports it, one that imports that. Only `Ask.Base`'s identity moves, with what is
/// Two ways lead to the cited module, and the one that the file is held to goes. The module is filled again, and is accepted by the other.
/// used all the same: without it the plug-in is served nothing. The control: a second such line, for a module that nobody
/// What a plug-in builds for a use of its syntax IN A PERSON'S FILE is held to the same. The module
/// What antt asks of a table while it reads a term for the plug-in (`Filling::term`), under lines that list what they bring, is the filled module's
/// What reads like the opener of one of antt's comments inside a use of a plug-in's syntax hides no path below it: a raw body is its plug-in's, and
/// What stands on the `unfolding` list of the filled module `module`, if it is one of those that have such a list.
/// What the cache does not hold, a plug-in may not go by ([`Plugin`]'s list). One that does is served what it made before: a row's `site`, which moves
/// What the exporter of a syntax imports is opened for a use of it, though it has not moved and the text names nothing of it.
/// What the first refusal in `watched` says, in a check from scratch of these texts.
/// What the four checks of a case told and left behind.
/// Where a term's path has led to the cited module, the reach adds nothing: it goes, and the filled module's file keeps its bytes.
/// Where a use of syntax ends is its plug-in's to say, under the exporter's identity. A term that is refused for that has had none of its leaves read.
/// Where the plug-in cites only what it has asked `M` for, `D` stays shut.
/// while have an edge to `Z`, over which `Z`'s own path to `P` closes a cycle that is not there: refused from nothing, and accepted over
/// while it is public. When it becomes private the citation is refused, over the cache as from scratch. What `K` itself declares `pub` over the item becomes private
/// with a comment line; the order of two ids, which is the order of two declarations.
/// with it, since a `pub` declaration may not name what is private: so the citation is all that is refused.
const ASKS_IN_A_USE: &str =
const BASE: &str = "b c d e";
const BY_LEMMA: &str = "x Id N c z q";
const BY_PATH: &str = "x M.K.U M.K.k";
const CON: &str = "x U.u";
const DROP: &str = "x = R.b r | z";
const E: &str = "pub data E : Type 0 where\n  e : E\n";
const E_AND_FOO: &str =
const FOO_OR_Z: &str = "x foo z";
const INFIX: &str = "x z ⊕ z ⊕ z";
const K: &str = "pub data A : Type 0 where\n  a0 : A\n\npub data U : Type 0 where\n  u : U\n\nabbrev pub k : U\nk = u\n\npub record R : Type 0 where\n  pub a : U\n\nabbrev pub r : R\nr = record { a = u }\n";
const LEMMA: &str = "q Id N c z refl";
const LIB: [(&str, &str, &str); 2] = [("Lib", "pub use Deep\n", "pub use Deep\n"), ("Deep", E, E)];
const NAT: &str = "pub data N : Type 0 where\n  z : N\n  s : N → N\n\n";
const NEEDS_K: &str = "\ndata W : Type 0 where\n  w : K.U → W\n";
const NOT_CITED: &str =
const OWN: &str = "x ⟦foo⟧";
const PROJECTS: &str = "x M.N M.r.b";
const PROVES: &str = "x Id N c z refl";
const TOP: &str = "x Id N m z refl";
fn a_citation_that_was_refused_is_admitted_once_the_item_is_public() {
fn a_dotted_name_in_a_bracket_is_a_path_only_if_antt_reads_it() {
fn a_filled_module_cites_no_private_field_of_another_module() {
fn a_filled_module_cites_no_private_item_of_another_module() {
fn a_filled_module_cites_what_a_stated_import_passes_on() {
fn a_filled_module_is_held_to_the_implicit_arguments_that_it_asked_for() {
fn a_filled_module_is_held_to_the_level_names_that_it_asked_for() {
fn a_filled_module_is_held_to_the_module_rows_by_which_it_cites() {
fn a_filled_module_is_held_to_the_names_that_its_plugin_asked_for() {
fn a_filled_module_is_held_to_the_privacy_of_what_it_cites() {
fn a_filled_module_is_held_to_the_reach_by_which_it_cites() {
fn a_filled_module_is_held_to_the_row_by_which_it_cites() {
fn a_filled_module_is_held_to_the_tables_that_a_use_of_syntax_in_its_terms_is_handed() {
fn a_filled_module_is_held_to_what_it_read_two_imports_down() {
fn a_filled_module_is_held_to_what_its_plugin_asked_of_an_item() {
fn a_filled_module_is_held_to_whether_a_definition_stands_beside_a_child() {
fn a_filled_module_is_held_to_whether_a_row_is_an_instance() {
fn a_filled_module_unfolds_no_private_definition_of_another_module() {
fn a_line_by_which_a_filled_module_cites_is_not_called_unused() {
fn a_line_whose_module_a_plugin_asks_about_is_not_called_unused() {
fn a_missing_name_in_a_header_holds_no_table_behind_the_one_asked() {
fn a_module_that_keeps_its_imports_is_told_of_its_unused_lines() {
fn a_name_that_a_guests_line_brings_and_nothing_uses_holds_the_module_to_its_row_alone() {
fn a_name_that_nobody_asked_for_moves_no_file_above() {
fn a_path_read_only_after_a_refusal_for_want_of_a_module_closes_no_cycle() {
fn a_path_that_a_plugin_saw_refused_refuses_the_file_once_it_can_be_had() {
fn a_plugin_is_held_to_the_advice_on_a_missing_name() {
fn a_plugin_is_held_to_the_tables_that_it_is_handed() {
fn a_plugin_that_goes_by_what_the_cache_does_not_hold_is_served_what_it_made_before() {
fn a_private_name_moves_only_the_files_that_asked_for_it() {
fn a_private_row_that_denotes_a_module_is_followed_from_below() {
fn a_proof_that_opened_what_is_generated_anew_is_checked_again() {
fn a_question_that_can_have_no_answer_costs_the_filled_module_nothing() {
fn a_reach_is_held_where_the_row_that_leads_there_was_not_asked_for() {
fn a_reach_is_not_held_where_rows_that_were_asked_for_lead_there() {
fn a_reading_that_is_put_off_counts_once() {
fn a_term_that_is_refused_as_it_is_lexed_is_held_to_the_syntax() {
fn a_use_of_syntax_is_held_to_the_rows_that_its_plugin_asked_for() {
fn a_use_of_syntax_is_held_to_the_tables_behind_the_rows_of_what_its_plugin_reaches() {
fn a_way_that_was_not_asked_for_adds_nothing_to_one_that_was() {
fn an_identity_that_moves_alone_moves_no_file_above() {
fn an_import_is_opened_for_its_block() {
fn an_import_that_is_not_asked_stays_shut() {
fn an_import_that_is_opened_when_asked_shows_no_private_row() {
fn an_import_that_was_left_shut_is_opened_for_a_citation() {
fn another_name_that_is_passed_on_moves_no_file_above() {
fn another_row_in_a_table_on_the_way_moves_no_file_above() {
fn asking(m: &str) -> String {
fn by_number(m: &Filling<'_, '_>, name: &str) -> crate::ast::GlobalId {
fn case(
fn citing(asker: &str, from: &str) -> String {
fn each_kind_of_private_item_is_refused() {
fn filled(m: &str) -> String {
fn held(tag: &str, watched: &str, user: &str, m: (&str, &str), more: &[(&str, &str, &str)]) {
fn kept(
fn mutual(under_b: bool) -> String {
fn no_longer_cited(tag: &str, asker: &str, m: (&str, &str), more: &[(&str, &str, &str)]) {
fn number(
fn once(asker: &str, beside: &[(&str, &str)]) -> Seen {
fn one_field() -> String {
fn over(
fn place(src: &str, what: &str) -> Span {
fn read_again(
fn record(fields: &str, value: &str) -> String {
fn refused(tag: &str, watched: &str, files: &[(&str, String)]) -> String {
fn refused_once_private(asker: &str, user: &str, m: &str, k: (&str, &str), cited: &str) {
fn refused_where_private(asker: &str, m: &str, k: (&str, &str), cited: &str) {
fn run(
fn syntax(names: &str, body: &str) -> String {
fn texts(edited: bool) -> impl Iterator<Item = (String, String)> {
fn two_fields() -> String {
fn unfolded(module: &str) -> Option<&'static str> {
fn what_a_plugin_builds_in_a_file_cites_no_private_item_of_another_module() {
fn what_an_exporter_of_syntax_imports_is_opened_for_a_use() {
fn what_antt_resolves_through_a_module_that_is_passed_on_may_be_cited() {
fn what_is_asked_of_a_table_on_the_plugins_behalf_is_held() {
fn what_no_stated_import_shows_anything_of_is_not_cited() {
fn what_reads_like_a_comment_in_a_bracket_hides_no_path_below_it() {
fn what_was_looked_at_on_the_way_to_a_refusal_that_a_plugin_drops_is_held() {
fn where_one_way_goes_and_another_stands_the_citation_stands() {
fn with(m: &str, name: &str, value: &str) -> String {
impl Plugin for Asker {
impl Plugin for Late {
impl Plugin for Looker {
struct Asker {
struct Late(bool);
struct Looker;
struct Ran {
thread_local! {
type Seen = (bool, bool, String);
use crate::build::{Argument, Group, Level, Lhs, Node, mutual_with};
use crate::fmt::FmtScope;
use crate::hash::Map;
use crate::names::NameTable;
use crate::plugin::{
use crate::scope::{GlobalKind, Sealing};
use crate::session::entry::GuestScope;
use crate::session::{Cache, CheckOptions, MemoryModules, ModuleOrigin, check_modules};
use crate::span::Span;
use std::sync::Arc;
use super::nm;
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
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
