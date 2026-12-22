




















                            at: crate::span::Handle(1).into(),
                            module: module.to_string(),
                          name: &str,
                          names: &mut NameTable<'_, 't>,
                          parts: Parts<'_, 't>|
                        .map(|module| BuiltImport {
                        .to_vec(),
                        pub record Box : Type 0 where\n  pub open-it : Start\n  pub shut : Start\n";
                        })
                    ..BuiltModule::default()
                    cod = g.app(cod, Argument::Explicit(arg), AT);
                    dir: dir.clone(),
                    g.constructor_ref(vec![start], AT),
                    g.global(state, AT),
                    g.lam(vec![LamBind::Name(y)], hole, AT),
                    g.local(x, AT),
                    g.pi(vec![dom], cod, AT),
                    imports: ["S.Nat", "S.Lts"]
                    kind: BinderKind::Explicit,
                    name: x,
                    stretches: Vec::new(),
                    threads: 0,
                    ty: g.global(state, AT),
                    uses: vec![line("S.Nat.ℕ", None), line("S.Lts", Some("lts"))],
                "S.Built" => Some(BuiltModule {
                "S.Nat" | "S.Lts" => None,
                ))
                ..CheckOptions::on(stack)
                ..Shows::default()
                .collect()
                .flat_map(|d| d.notes.iter().map(|(_, note)| note.clone()))
                ] {
                _ => return Err(format!("no module `{name}`")),
                applied: Default::default(),
                at: AT,
                cache: cached.then(|| Cache {
                dir: dir.clone(),
                field: names.given(&nm("open-it"), BY, AT)?,
                for arg in [
                form: None,
                g.global(state, AT),
                g.tactic(search, 0, AT, vec![listed], AT),
                let dom = Bind::Named {
                let hole = g.hole(None, None, AT);
                let listed = g.global(starts, AT);
                let mut cod = g.global(id, AT);
                let x = Var::given(names, &nm(spelled), BY, AT)?;
                let y = Var::given(names, &nm(spelled), BY, AT)?;
                name: names.given(&nm("lts"), BY, AT)?,
                Ok((
                Ok((g.global(nat, AT), g.constructor_ref(vec![start], AT)))
                Ok((g.global(nat, AT), g.tactic(search, 0, AT, vec![listed], AT)))
                opens: false,
                path: path.to_string(),
                public: false,
                rename: rename.map(nm),
                sound: true,
                threads: 0,
                unfoldable: false,
                }
                }),
                }),
                };
             f : (x : S.Lts.Start) → Prim.Id S.Lts.Start x lts\nf x = ?\n",
             f : (x : Start) → Prim.Id Start (S.Lts.pick x) (pick x)\nf x = ?\n",
             f : (x : Start) → Prim.Id Start (S.Lts.pick x) pick\n  f x = ?\n\ng : (x : Start) → Prim.Id Start (pick x) x\ng x = ?\n",
             f : B → Start → Prim.Id Start oo oo\n  f t oo = ?\n  f u x = ?\n",
             g : (x : lts.Start) → Prim.Id lts.Start (lts.pick x) (f x)\n  g x = ?\n",
            "    lts : S.Lts.Start\n  ⊢ Id S.Lts.Start S.Lts.start lts\n",
            "    lts : Start\n  ⊢ Id Start start lts\n    (to paste this, add: from S.Lts use Start, start)\n",
            "from S.Lts use Start, Box\n\ndata B : Type 0 where\n  t : B\n  u : B\n\nmod _ (r : Box) where\n  open r use open-it as oo\n\n  \
            "from S.Lts use Start, pick, Box\n\nmod _ (r : Box) where\n  open r use open-it as pick\n\n  \
            "from S.Lts use Start, pick\nfrom S.Fn use Fn\n\nabbrev r : Fn\nr = record { go = λ y. S.Lts.start }\n\nopen r use go as pick\n\n\
            "S" => Some(Child::among(["S.Nat", "S.Lts", "S.Built"], name)),
            "S.Built" => Some(Vec::new()),
            "use S.Lts as lts\n\nabbrev r : S.Lts.Box\nr = record { open-it = S.Lts.start ; shut = S.Lts.start }\n\nopen r use open-it as lts\n\n\
            "use S.Lts as lts\n\ndata B : Type 0 where\n  t : B\n  u : B\n\nf : B → lts.Start → lts.Start\nf t lts = lts\nf u x = ?\n",
            "use S.Lts as lts\n\nmod _ (f : (lts : S.Lts.Start) → S.Lts.Start) where\n  \
            "x : S.Lts.Start",
            "{cold:?}"
            "{first:?}"
            "{hidden}"
            "{LTS_WIDE}\nabbrev pub bx : Box\nbx = record {{ open-it = start ; shut = start }}\n"
            "{plain}"
            "{}",
            "{}",
            "{}",
            "⊢ Id lts.Start (lts.pick x) (f x)",
            "⊢ Id S.Lts.Start x lts",
            "⊢ Id Start (S.Lts.pick x) (pick x)",
            "⊢ Id Start (S.Lts.pick x) pick",
            "⊢ Id Start",
            &'p dyn Fn(&mut NameTable<'_, 't>, &mut Group<'t>) -> Result<(Node, Node), Refusal>;
            &["f", "g"],
            &["f"],
            &["f"],
            &["f"],
            &["f"],
            &["g"],
            ("lts.X", "abbrev pub x : Type 1\nx = Type 0\n"),
            ("S.Lts", lts),
            ("S.Nat", NAT),
            (m.decls.iter())
            ))
            ..CheckOptions::on(stack)
            ..Shows::default()
            ..Shows::default()
            ..Shows::default()
            .cloned())
            .collect(),
            .collect(),
            .collect();
            .collect();
            .expect("it opens");
            .filter(|d| names.contains(&d.name.as_str()))
            .flat_map(|d| d.notes.iter().map(|(_, note)| note.clone()))
            .flat_map(|d| d.notes.iter().map(|(_, note)| note.clone()))
            .iter()
            .map(|(name, print)| (name, print.text))
            .map(|d| d.replace(whole, supposed))
            _ => None,
            allow_holes: true,
            assert!(built[0].contains(holds), "{}", built[0]);
            assert!(m.submit(&names, &line).refused.is_none());
            assert!(out.refused.is_none(), "{:?}", out.refused);
            assert_eq!(built, text, "{src}");
            assert_eq!(warm, cold);
            assert_ne!(warm, before);
            BUILT.map(str::to_string),
            built: match name {
            cache: cached.then(|| Cache {
            check_modules(&roots, &mut host.resolver(lts), opts(cached)).expect("it opens")
            check_modules(&roots, &mut resolve, CheckOptions::on(stack)).expect("it opens");
            check_modules(&roots, &mut resolve, CheckOptions::on(stack)).expect("it opens");
            cold.iter().any(|note| note.contains("`S.Lts.start`")),
            define(&mut m, &mut names, "bad", &|_, g| {
            define(&mut m, &mut names, "below", &under("s"))?;
            define(&mut m, &mut names, "open-need", &|_, g| {
            first.iter().any(|note| note.contains("`lts.start`")),
            format!("{} {:?}\n{}", d.name, d.status, said.join("\n"))
            found.unwrap_or_else(|| panic!("{name} is reported: {shown:?}"))
            g.clause(Lhs::Alias, body, Vec::new(), AT);
            generated[0]
            generated[0].contains(": lts.Start") && !generated[0].contains("S.Lts"),
            hidden.contains("    lts : S.Lts.Start\n  ⊢ Id S.Lts.Start S.Lts.start lts\n"),
            identity: format!("{} {} {}", self.sound, self.opens, self.lists_a_set),
            keeps_its_imports: false,
            let (record, value) = (one(&mut m, "S.Lts", "Box"), one(&mut m, "S.Lts", "bx"));
            let (ty, body) = parts(names, &mut g)?;
            let (warm, cold) = (run(then, true), run(then, false));
            let [text, built] = as_a_text_and_as_built(src, names, false, stack);
            let _ = std::fs::remove_dir_all(&dir);
            let before = run(first, true);
            let checked = check_modules(&roots, &mut MemoryModules(Map::from_iter(texts)), opts);
            let checked = checked.expect("it opens");
            let errors: Vec<_> = d.errors.iter().map(|e| e.message.finding()).collect();
            let found = shown.iter().find(|d| d.starts_with(&format!("{name} ")));
            let goals: Vec<_> = d.goals.iter().map(crate::report::goal_text).collect();
            let levels = Argument::Levels(vec![crate::build::Level::num(0)]);
            let line = g.open_record(record, openee, &[opened]).expect("closes");
            let listed = g.constructor_ref(vec![start], AT);
            let m = checked.module("M").expect("reported");
            let m = checked.module("S.Built").expect("reported");
            let mut g = b.group(&[], &[]);
            let mut g = m.builder().group(&[], &[]);
            let name = names.given(&nm(name), BY, AT)?;
            let notes: Vec<_> = d.notes.iter().map(|(_, note)| note.as_str()).collect();
            let opened = crate::build::Opened {
            let openee = g.global(value, AT);
            let opts = CheckOptions {
            let out = m.submit(names, &g.function(name, ty).expect("closes"));
            let roots = ["M".to_string()];
            let said = [goals.join("\n"), errors.join("\n"), notes.join("\n")];
            let starts = one(&mut m, "S.Lts", "starts");
            let texts = [("S.Lts", lts), ("M", main)];
            let texts = texts.map(|(name, text)| (name.to_string(), text.to_string()));
            let unit = g.global(unit, AT);
            lists_a_set: true,
            m.named(module, &nm(name))[0].global
            m.prelude().named("Id")[0].global,
            m.prelude().named("Unit")[0].global,
            matches!(m.origin, ModuleOrigin::Artifact { .. })
            move |names: &mut NameTable<'_, 't>, g: &mut Group<'t>| {
            of("below")
            of("below").contains("    s : S.Lts.Start\n  ⊢ Id S.Lts.Start S.Lts.start s\n"),
            of("plain")
            of("plain").contains("    s : lts.Start\n  ⊢ Id lts.Start lts.start s\n"),
            Ok((
            Ok(())
            Ok((g.app(unit, levels, AT), g.hole(None, None, AT)))
            opens: false,
            opens: true,
            panic!("five declarations: {:?}", shown(&checked));
            plain.contains("    s : lts.Start\n  ⊢ Id lts.Start lts.start s\n"),
            Shows {
            sound: true,
            sound: true,
            sound: true,
            super::stated_use(UseLine {
            syntax: Vec::new(),
            texts.map(|(n, t)| (n.to_string(), t.to_string())),
            }
            })
            }),
            })?;
            })?;
            },
            },
            };
            };
         -> Result<(), Refusal> {
        "S"
        &self,
        (
        (
        (
        (
        (
        (
        ))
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
        ..CheckOptions::on(stack)
        .collect()
        .collect();
        .map(|d| {
        // (`lts.X` is a module of no plug-in's, whose name begins as the qualifier is spelled)
        // (a given variable `lts` hides the qualifier)
        // (admitted, with a note that shows the proof that was found)
        // (of two constructors of that name `Start`'s, which is declared first)
        // `under x : (x : Start) → Id Start start x`, `under x = λ x. ?`
        // a binder INSIDE the type of a block's parameter is no parameter, and hides nothing in the block
        // a module in reach whose name begins as the qualifier is spelled
        // a name more, which nothing that was shown has to do with
        // a second constructor of that name
        // a variable of ONE clause: while the group is admitted the header counts as not bringing the name, in the other clause's goal too
        // an `open` line above brings a name that a stated line brings too: else one spelling would stand for two items in one goal, which `refl` would then seem to prove
        // and back
        // such a line in a block, for the group in the block and for the one after it
        // such a line takes a qualifier's name
        // the same of a name that an `open` line in force brings
        ];
        _ => (m.decls.iter())
        _: &str,
        allow_holes: true,
        assert!(
        assert!(
        assert!(
        assert!(
        assert!(
        assert!(
        assert!(
        assert!(!loaded(&warm), "the module is made again");
        assert!(!loaded(&warm), "the module is made again");
        assert!(!open.contains("is a set"), "{open}");
        assert!(bad.contains("it is a constructor of `lts.Start`"), "{bad}");
        assert!(found.contains("what others read: `lts.start`"), "{found}");
        assert!(given[0].contains("lts : S.Lts.Start"), "{}", given[0]);
        assert!(loaded(&again));
        assert!(loaded(&warm), "the file is kept");
        assert!(open.contains("no proof of `ℕ` was found"), "{open}");
        assert!(prelude.contains("  ⊢ Unit {0}\n"), "{prelude}");
        assert_eq!(as_texts.served().collect::<Vec<_>>(), BUILT);
        assert_eq!(given, text);
        assert_eq!(named.len(), names.len());
        assert_eq!(notes(&again), first);
        assert_eq!(notes(&run(LTS, true)), first);
        assert_eq!(notes(&warm), cold);
        assert_eq!(notes(&warm), cold);
        assert_eq!(notes(&warm), first);
        assert_eq!(notes(&warm), notes(&run(&more, false)));
        assert_eq!(shown(&read), built, "{prints:#?}");
        assert_ne!(cold, first, "the edit moves the note");
        BY.into()
        define(&mut m, &mut names, "found", &|_, g| {
        define(&mut m, &mut names, "hidden", &under("lts"))?;
        define(&mut m, &mut names, "of-the-prelude", &|_, g| {
        define(&mut m, &mut names, "plain", &under("s"))?;
        Err(Refusal::new(at.whole, "it has no syntax"))
        Err(Refusal::new(at.whole, "it has no syntax"))
        for (first, then) in [(two.as_str(), one), (one, two.as_str())] {
        for (src, names, holds) in cases {
        if !self.sound {
        if self.lists_a_set {
        if self.opens {
        let (nat, state) = (one(&mut m, "S.Nat", "ℕ"), one(&mut m, "S.Lts", "Start"));
        let (roots, host) = (
        let (unit, id) = (
        let (whole, supposed) = (
        let [_, generated] = as_a_text_and_as_built(src, &["f"], true, stack);
        let [plain, hidden, prelude, found, bad] = &shown(&checked)[..] else {
        let [text, given] = as_a_text_and_as_built(src, &["f"], false, stack);
        let _ = std::fs::remove_dir_all(&dir);
        let _ = std::fs::remove_dir_all(&dir);
        let _ = std::fs::remove_dir_all(&dir);
        let again = run(LTS, true);
        let built: Vec<String> = (shown(&printed.checked).iter())
        let checked =
        let checked =
        let checked = check_modules(&roots, &mut host.resolver(&lts), CheckOptions::on(stack));
        let cold = notes(&run(&reaches, false));
        let cold = notes(&run(&shared, false));
        let dir = std::env::temp_dir().join(format!("antt-own-way-{}", std::process::id()));
        let dir = std::env::temp_dir().join(format!("antt-shown-by-lines-{}", std::process::id()));
        let first = notes(&run(LTS, true));
        let host = Shows {
        let host = Shows {
        let inner = Box::new(MemoryModules(Map::from_iter(texts)));
        let line = |path: &str, rename: Option<&str>| {
        let loaded = |checked: &LibraryChecked| {
        let lts = format!(
        let main = "use S.Lts as lts\nfrom S.Lts use ◌⊕◌\n\nabbrev op : lts.Start\nop = search (lts.Start.start ⊕ lts.Start.start)\n";
        let more = format!("{LTS}\nabbrev pub other : Start\nother = start\n");
        let mut as_texts = BuiltAsTexts::new(Box::new(host.resolver(LTS)), prints.clone());
        let mut b = m.builder();
        let mut define = |m: &mut Filling<'_, 't>,
        let mut resolve = shows.resolver(&format!("{LTS}\npub ruleset starts = (start)\n"));
        let mut resolve = Shows::default().resolver(LTS);
        let named: Vec<_> = (decls
        let of = |name: &str| {
        let one = "pub data Start : Type 0 where\n  start : Start\n\ninfixl 6 ◌⊕◌\nabbrev pub ◌⊕◌ : Start → Start → Start\na ⊕ b = a\n";
        let one = |m: &mut Filling<'_, 't>, module: &str, name: &str| {
        let open = (shown.iter().find(|d| d.starts_with("open-need "))).expect("it is reported");
        let opts = |cached: bool| CheckOptions {
        let plugins = Plugins::new(vec![Arc::new(self)]).expect("one");
        let printed = print_modules(&roots, &mut host.resolver(LTS), CheckOptions::on(stack))
        let prints: Vec<(String, String)> = (printed.prints.into_iter())
        let reaches = format!("from lts.X use x\n\n{LTS}");
        let read = check_modules(&roots, &mut as_texts, CheckOptions::on(stack)).expect("it opens");
        let roots = BUILT.map(str::to_string);
        let roots = BUILT.map(str::to_string);
        let roots = BUILT.map(str::to_string);
        let roots = BUILT.map(str::to_string);
        let run = |lts: &str, cached: bool| -> Vec<String> {
        let run = |lts: &str, cached: bool| {
        let search = m.prelude().named("search")[0].global;
        let shared = format!("{LTS}\npub data Other : Type 0 where\n  start : Other\n");
        let shown = shown(&checked);
        let shown = shown(&checked.expect("it opens"));
        let shows = Shows {
        let src = "use S.Lts as lts\n\nf : lts.Start → lts.Start\nf lts = ?\n";
        let start = one(&mut m, "S.Lts", "start");
        let texts = [
        let texts = [("S.Lts", LTS_WIDE), ("S.Fn", FN)];
        let texts = texts.map(|(name, text)| (name.to_string(), text.to_string()));
        let two = format!("{one}\npub data Other : Type 0 where\n  start : Other\n");
        let under = |spelled: &'static str| {
        let warm = run(&more, true);
        let warm = run(&reaches, true);
        let warm = run(&shared, true);
        match name {
        MemoryModules(Map::from_iter(
        ModuleOrigin::Artifact { notes, .. } => (notes.iter())
        mut m: Filling<'_, 't>,
        mut names: NameTable<'_, 't>,
        Ok(())
        Ok(PluginModule {
        shown_of(&named)
        type Parts<'p, 't> =
        WithPlugins::new(inner, plugins).expect("each root is a library")
        }
        }
        }
        }
        }
        }
        })
        })
        })?;
        })?;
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
    (decls.iter())
    ) -> Result<(), Refusal> {
    /// `lts`: the text of `S.Lts`.
    /// it leaves out the declaration that antt refuses, so that the module can have a checked file
    /// it submits `open lts.bx use open-it as lts`, and `below`, which is `plain` again
    /// it submits `open-need : ℕ`, `open-need = search starts`, which finds nothing; `starts` is a set of `S.Lts`
    [of(&text.decls), of(&built.expect("it can be driven"))]
    ];
    antt_terms::with_large_stack(move |stack| {
    antt_terms::with_large_stack(|stack| {
    antt_terms::with_large_stack(|stack| {
    antt_terms::with_large_stack(|stack| {
    antt_terms::with_large_stack(|stack| {
    antt_terms::with_large_stack(|stack| {
    antt_terms::with_large_stack(|stack| {
    antt_terms::with_large_stack(|stack| {
    assert!(m.stopped.is_none(), "{:?}", m.stopped);
    Bracket, BuiltImport, BuiltModule, Filling, Plugin, PluginModule, Plugins, Refusal, Scope,
    BuiltAsTexts, Cache, CheckOptions, Child, LibraryChecked, MemoryModules, ModuleOrigin,
    check_modules, print_modules,
    fn build(&self, at: &Bracket<'_>, _: &mut Scope<'_, '_, '_>) -> Result<Node, Refusal> {
    fn children(&self, name: &str) -> Option<Vec<Child>> {
    fn describe(&self) -> String {
    fn fill<'t>(
    fn format(&self, at: &Bracket<'_>, _: &mut FmtScope<'_>) -> Result<String, Refusal> {
    fn module(&self, name: &str) -> Result<PluginModule, String> {
    fn resolver(self, lts: &str) -> WithPlugins<'static> {
    fn root(&self) -> &str {
    let built = super::entry::reports_of_the_driven("M", src, &mut resolver(), opts(), twin);
    let cases: [(&str, &[&str], &str); 6] = [
    let m = checked.module("S.Built").expect("reported");
    let m = checked.module("S.Built").expect("reported");
    let of = |decls: &[crate::session::DeclReport]| -> Vec<String> {
    let opts = || CheckOptions {
    let resolver = || {
    let src = &format!("{src}{}", super::supposed_lines::spelling("Start start"));
    let text = crate::session::check_with(src, "M", &mut resolver(), opts());
    lists_a_set: bool,
    match &m.origin {
    names: &[&str],
    opens: bool,
    shown_of(&m.decls)
    sound: bool,
    src: &str,
    stack: antt_terms::StackBudget,
    twin: bool,
    WithPlugins,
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
    });
    });
    };
    };
    };
#[derive(Clone, Copy, Default)]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
) -> [Vec<String>; 2] {
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! What antt shows of a module that a host builds, a goal, its context, a refusal's terms, is written as a text with the module's stated `use` lines would have it written.
/// `S.Lts`, `lts.start` no longer means one thing. And once the module reaches a module `lts.X`, `lts.start` could be a whole name, so the qualifier is passed over: nothing but
/// A declaration's record is not kept where an item's OWN way comes while a way behind a qualifier stays. With a second constructor `start` in `S.Lts`, `lts.start` is
/// A generated binder has no spelling for a reader, so it hides no stated way, whatever its hint is.
/// A host's own `open` line. A group that a host hands over as data does not carry the names that `open` lines in force bring, so it is the line itself that takes the name: above it
/// A refusal at a set's name in a call's list is about a member, and ends with a remark on what the set stands for. A host places what it builds as it likes: here the call, its list and
/// A way that the header gives is none where a reader would find something else under its first name. Each text is checked, and driven through an entry as a host would build it:
/// An item that a stated line brings is written by that line's name, and one behind a stated qualifier behind the qualifier: in a goal, its context, a refusal and a note. Under a
/// and called the set by whatever text stood at that place. A text has no remark there, and now a built call has none.
/// given variable that is spelled like the qualifier the whole path is written. What the prelude brings is written bare, as it is in what antt shows of a text.
/// has the notes that a check from scratch has. An edit that moves nothing of them keeps the file. One that does has the module made again: with a second constructor `start` in
/// no way of the item's own, and `search`'s note keeps the listed term's words; without it, the note writes the term as it reads back. The read of how the header lets the item be
/// round the record was made again before, too: that direction is held here, and proves nothing of the mend.)
/// the display asks about that.
/// The notes on `S.Built`'s declarations, whether the module was elaborated or loaded from its checked file, which keeps them as they were printed.
/// The plug-in of the root `S`. `S.Nat` and `S.Lts` are texts. `S.Built` is filled, and states `use S.Nat.ℕ` and `use S.Lts as lts`.
/// The promise is "as a text with that header": so the module and the text of its print, checked in its place, show the same to the letter. (But where a message quotes what is
/// the set's name have one place, as in the proofs that Rattle makes. So the place of `search`'s "no proof was found", which is the call's, is the name's too; the remark was added,
/// the stated way is written, below it the whole path.
/// the two show the same of the declarations that are named.
/// to spell `Start` and `start`, so that it supposes no `use` line for them: what a host builds supposes none.
/// What a check shows of `S.Built`: for each declaration its name and status, each goal as the text report writes it, each error's words and each note.
/// What a checked file keeps of what was shown is never stale. It keeps the notes, as they were printed. After each edit of the module behind the qualifier, a check over the cache
/// What the text `src` shows of its declarations `names`, checked as the module `M`; and what it shows of them driven through an entry, as a host would build it. The text is made
/// which can take a `use` line, supposes one.)
/// WRITTEN at a place: a built node is written nowhere, and antt says the item's own name there. So `bad` is left out here. And where the module shows a whole path, the text,
/// written tells the two states apart (`incr`, `brought_hash`). This text guards against a stale note when the second constructor is taken out. (The other way
const AT: Span = Span { start: 0, end: 0 };
const BUILT: [&str; 1] = ["S.Built"];
const BY: &str = "this test";
const FN: &str = "from S.Lts use Start\n\npub record Fn : Type 0 where\n  pub go : Start → Start\n";
const LTS: &str = "pub data Start : Type 0 where\n  start : Start\n";
const LTS_WIDE: &str = "pub data Start : Type 0 where\n  start : Start\n  other : Start\n\nabbrev pub pick : Start → Start\npick x = x\n\n\
const NAT: &str = "pub data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n";
fn a_generated_binder_hides_no_stated_way() {
fn a_hosts_open_line_takes_a_stated_way() {
fn a_record_goes_with_the_items_own_way() {
fn a_refusal_at_a_built_call_is_not_taken_for_one_at_the_set_that_it_lists() {
fn a_saved_note_is_never_stale() {
fn a_stated_way_that_is_hidden_is_not_written() {
fn as_a_text_and_as_built(
fn notes(checked: &LibraryChecked) -> Vec<String> {
fn shown(checked: &LibraryChecked) -> Vec<String> {
fn shown_of(decls: &[crate::session::DeclReport]) -> Vec<String> {
fn the_module_and_the_text_of_its_print_show_the_same() {
fn what_is_shown_is_written_by_the_stated_lines() {
impl Plugin for Shows {
impl Shows {
struct Shows {
use crate::ast::BinderKind;
use crate::build::{Argument, Bind, Group, LamBind, Lhs, Node, Var};
use crate::fmt::FmtScope;
use crate::hash::Map;
use crate::names::NameTable;
use crate::plugin::{
use crate::session::entry::UseLine;
use crate::session::{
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
};
};
