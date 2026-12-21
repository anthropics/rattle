


















































                        at: crate::span::Handle(1).into(),
                        module: self.0.to_string(),
                        vec![crate::cst::UseIx(k - 1)]
                        Vec::new()
                    "the crates of this check have no function `{name}`"
                    ..BuiltModule::default()
                    .expect("each root is a library");
                    .to_string(),
                    after_a_refusal: false,
                    at: crate::span::Span::new(at, at + names.len()),
                    built: None,
                    close: crate::token::TokIx(0),
                    dot: crate::token::TokIx(0),
                    identity: String::new(),
                    imports: vec![crate::plugin::BuiltImport {
                    items: if k == 0 {
                    keeps_its_imports: false,
                    names: names.to_string(),
                    open: crate::token::TokIx(0),
                    path: crate::token::TokIx(0),
                    rooted: false,
                    stretches: Vec::new(),
                    syntax: Vec::new(),
                    uses: Vec::new(),
                    } else {
                    },
                    }],
                "from host.More use x\n",
                "from L use List, ◌∷◌\n\n{block}\n{by}{line} 5 ◌∷◌\n{by}data T : Type 0 where\n{by}  ◌∷◌ : T → T → T\n"
                "Host.k.f" => Ok(PluginModule {
                "Host.k.f".to_string(),
                "host.Uses",
                "module `Host.k.last`: the crates of this check have no function `Host.k.last`; nor is `last` a name of module `Host.k`, which has no text: the crates of this check have no function `Host.k`"
                "pub data T : Type 0 where\n  t : T\n".to_string(),
                &["Sample.Uses".to_string()],
                &mut resolve,
                &mut WithPlugins::new(inner, plugins).expect("each root is a library"),
                ("L", "pub mod Open\nmod Hidden\n"),
                ("L", root),
                ("L.Hidden", ""),
                ("L.Hidden", ""),
                ("L.Loose", ""),
                ("L.Loose", ""),
                ("L.Open", ""),
                ("L.Open", "mod Inner\n"),
                ("L.Open.Inner", ""),
                (m.stopped.as_ref()).map_or(String::new(), |e| e.message.finding()),
                )),
                ..CheckOptions::on(stack)
                .collect(),
                .expect("the session opens");
                .expect("the session opens");
                .filter(|found| found.written != module),
                .into_iter()
                .map(|k| crate::cst::UseTree::Group {
                .to_string()
                .to_string()
                .to_string(),
                _ => Err(format!(
                at: crate::span::Span::default(),
                built: Some(BuiltModule {
                cache: Some(crate::session::Cache { dir, threads: 0 }),
                close: crate::token::TokIx(0),
                crate::scope::PathRead {
                dot: crate::token::TokIx(0),
                identity: String::new(),
                items: vec![crate::cst::UseIx(199_999)],
                keeps_its_imports: false,
                let at = src.find(names).expect("it stands in the text");
                matches!(m.origin, crate::session::ModuleOrigin::Artifact { .. }),
                module: import.to_string(),
                open: crate::token::TokIx(0),
                opts,
                opts,
                out.push(found);
                path: crate::token::TokIx(0),
                public: true,
                return Err(format!("no module `{name}`"));
                spelling: antt_text::atoms::Unmarked::of("S"),
                src: dir.join("host"),
                src: dir.join("src"),
                syntax: Vec::new(),
                table: std::sync::Arc::new(top),
                vec!["Host.k".to_string(), "Host.k.last".to_string()]
                WithPlugins::new(Box::new(MemoryModules(Map::from_iter([text]))), plugins)
                }
                })
                }),
                }),
               data K : Type 0 where\n  k : K\n\nw : K\nw = K.k\n";
             abbrev pub keep : {A B : Type 0} → A → B → A\nkeep a b = a\n",
             data Hid : Type 0 where\n  h : Hid\n\n\
             infixr 5 ◌∷◌\n\n\
             pub data Li : Type 0 where\n  nil : Li\n  ◌∷◌ : N → Li → Li\n\n\
             pub data M : Type 0 where\n  z : M\n\n\
             pub data W : Type 0 where\n  below : W\n\n\
            !why.is_empty() && !why.contains("names the module"),
            "`ab` is an `abbrev` with no `unfolding` line of its own, so it unfolds everywhere already: on this `unfolding` line the name does nothing and can go"
            "`Li.◌∷◌` in module `L.Mid` {}: `Li` has a constructor `◌∷◌`, but this module does not pass it on under that name. Bring `Li` in and write `Li.◌∷◌` where it is used",
            "`M.s` in module `L.A` {}: data type `M` has no constructor `s`",
            "`N.nope` in module `L.A` {}: data type `N` has no constructor `nope`",
            "`shut-two`: remove `unfoldable` from this line, or mark it `unfoldable` in module `L` (`L` does not mark it, so only `L` and the modules below it may unfold it; this module may do so without the word, and cannot pass that right on)",
            "`W.Below` in module `L.A` {}: it is a name for a definition that antt derives wherever it is written",
            "a fixed point: {src:?}"
            "a group follows its path with no space round the dot",
            "a plug-in that knows its modules".into()
            "a plug-in that notes what it is asked".into()
            "a plug-in that states an import".into()
            "F h.a\nf record { a = x; .. } w = w",
            "from A use w, x\nfrom A.B use y, z\n",
            "from A use x, -- one\n  y\n",
            "from A use x, B.a_name_of_thirty_characters_00, B.a_name_of_thirty_characters_01, B.a_name_of_thirty_characters_02 as y, B.z\n",
            "from A use x, B.y,B.z, w\n",
            "from A use x\nfrom A.B use y, z\n",
            "from A use x\nfrom A.B use\n    a_name_of_thirty_characters_00, a_name_of_thirty_characters_01,\n    a_name_of_thirty_characters_02 as y, z\n",
            "from A use\n    x,  -- one\n    y\n",
            "from A use\n  x,\n  B.y, B.z,\n",
            "from L use shut-two\nfrom L.Face use kept",
            "from L use ℕ, zero, suc, Eq, shut-two, through\np : Eq through (suc (suc zero))\n{line}p = λ _. suc (suc zero)\n"
            "from L use ℕ, zero, suc, Eq\n{brings}\np : Eq {name} (suc (suc zero))\n{line}p = λ _. suc (suc zero)\n"
            "from L use ℕ, zero, suc, H, peek, F, e\nf : (h : H) → F (peek h) → {clause}\n"
            "from L use ℕ, zero, suc, {name}\ndata P : ℕ → Type 0 where\n  mk : (n : ℕ) → P n\n\nq : P (suc (suc zero))\nq = mk (suc (suc zero))\n\np : P {name}\np = q\n"
            "from L.A use Hid.h",
            "from L.A use M.s",
            "from L.A use N.nope",
            "from L.A use W.Below",
            "from L.Mid use Li.◌∷◌",
            "from L.Sub use shut-two",
            "from L.Sub use shut-two",
            "fst = a; snd = _",
            "fst = a; snd = _; ..",
            "function, syntax ⟦◌⟧",
            "Host"
            "Host"
            "is not a constructor of `List`",
            "is not a definition: only a definition has a body to unfold",
            "it is a field that `..` leaves out of the pattern at 3:3",
            "L",
            "L",
            "L",
            "L.A",
            "L.B.Nat",
            "L.Face",
            "L.Face",
            "L.Face",
            "L.Face",
            "M",
            "M",
            "M",
            "M",
            "M",
            "M",
            "mod  E  (x : T)  where\nuse F\n",
            "mod E (x : T) where\nuse F\n",
            "module `G.B` could not be loaded: not found (no module `G.B` in this library)"
            "module `Host.k.g`: the crates of this check have no function `Host.k.g`; nor is `g` a name of module `Host.k`, which has no text: the crates of this check have no function `Host.k`".to_string(),
            "module `Host.k.last`: the crates of this check have no function `Host.k.last`; nor is `last` a name of module `Host.k`, which has no text: the crates of this check have no function `Host.k`"
            "module `L.A.Loose` could not be loaded: no `mod` line names this file, so it is no module: add `mod Loose` (or `pub mod Loose`) to the header of module `L.A`".to_string()
            "module `l.A` could not be loaded: no `mod` line names this file ({}), so it is no module: add `mod A` (or `pub mod A`) to the header of module `l` ({})",
            "module `L.A` has no `Hid` that can be named from here",
            "module `L.C` could not be loaded: no `mod` line names this file, so it is no module: add `mod C` (or `pub mod C`) to the header of module `L`".to_string()
            "module `L.X.Y` could not be loaded: no chain of `mod` lines leads to this file, so it is no module: none names module `L.X`, which lies above it: add `mod X` (or `pub mod X`) to the header of module `L`".to_string()
            "module `L.Z` could not be loaded: not found (no module `L.Z` in this library)"
            "names every field, and the field(s) `snd` of record `P` are private",
            "names every field, and the field(s) `snd`",
            "not found (no module `Rattle.hello.copy_in` in this library)",
            "P.Routine",
            "pub data N : Type 0 where\n  z : N\n  s : N → N\n\n\
            "pub data Q : Type 0 where\n  b : Q\n\npub b2 : Q\nb2 = b\n",
            "pub data Routine : Type 0 where\n  r : Routine\n",
            "pub mod Deep\nunfoldable pub from L use open-two\n",
            "pub mod Nat\nfrom L.Nat use two\npub from L.Nat use two\nuse L.Nat\npub use L.Nat\n",
            "pub mod Nat\nmod Inner\npub from L.Nat use ℕ, two as deux\nfrom L.Nat use suc\npub use L.Nat as N\n",
            "pub record R : Type 1 where\n  pub   f : Type 0\n  g : Type 0\n",
            "pub record R : Type 1 where\n  pub f : Type 0\n  g : Type 0\n",
            "Sample"
            "shut-two",
            "shut-two",
            "shut-two",
            "stands only at the end of a record's pattern",
            "stands only at the end of a record's pattern",
            "stands only at the end of a record's pattern",
            "stands only at the end of a record's pattern",
            "stands only in a record's pattern",
            "syntax ⟦◌⟧, function",
            "the case `f record { .. } (e (suc _))`",
            "the field `snd` of record `P` is private",
            "this import brings syntax, which only a plug-in's module exports, and no plug-in is registered for `Rattle` here",
            "unfoldable   pub  from A use x\npub   mod B\nmod  C\n",
            "unfoldable  abbrev   pub x : Type 1\nx = Type 0\n",
            "unfoldable abbrev pub x : Type 1\nx = Type 0\n",
            "unfoldable pub from A use x\npub mod B\nmod C\n",
            "unfoldable pub from L use open-two as passed\npub from L use open-two as kept\n",
            "unfolding shut-two kept\n",
            "unfolding shut-two\n",
            "unfolding shut-two\n",
            "use A\n\n\nuse B\nx : Type 1\nx = Type 0\n",
            "use A\nuse B\n\nx : Type 1\nx = Type 0\n",
            "{DOUBLE}\nA : ℕ\nA = suc (suc zero)\n\nsame : Eq A (suc (suc zero))\nunfolding A\nsame = λ _. suc (suc zero)\n\nmod _ (A : ℕ) where\n  p : Eq shut-two (suc (suc zero))\n  {line}\n  p = λ _. suc (suc zero)\n"
            "{held}t : (n : N) → Path N n z → H (former z) → H (former n)\nt n e x = simp e x\n"
            "{held}t : (n m : N) → Path N n m → H (former n) → H (former m)\nt n m e x = rw (← e) x\n"
            "{held}t : (n m : N) → Path N n m → H (former n) → H (former m)\nt n m e x = rw e at x\n"
            "{marks}from L use List, [], ◌∷◌\n\n{fixity}pub data All : List → Type 0 where\n  [] : All []\n  ◌∷◌ : {{x xs : List}} → All x → All xs → All (x ∷ xs)\n"
            "{why}"
            "{why}"
            "λ (a, ..). a",
            "λ p. record p { fst = ⊥; .. }",
            "λ p. record { fst = ⊥; .. }",
            "λ record { ..; fst = a }. a",
            "λ record { fst = a .. }. a",
            "ℕ\nf record { .. } (e zero) = zero",
            && !may_not.contains(LINE),
            && !stuck.contains(LINE),
            &[("L", list), ("A", &all("", ""))],
            &a_module_of_that_name,
            &entry,
            &format!("`{name}` is not a definition: only a definition has a body to unfold"),
            &format!("from L use P\nf : P → P\nf = {term}\n"),
            &format!("from L use P\nf : P → Type 0\nf = λ record {{ {fields} }}. a\n"),
            &format!("from Rattle.hello.copy_in use {group}\n"),
            &format!("module `Rattle.hello.copy_in`: {why}"),
            &format!("pub mod Face\n{DOUBLE}\npub record R : Type 0 where\n  pub f : ℕ\n")[..],
            &format!("unfoldable pub from L use {name}\n"),
            &format!("unfoldable pub from L use {written}\n"),
            &format!("{header}\nf : P → Type 0\nf = fst\nx : fst.T\nx = fst.t\n"),
            &lib,
            &lib,
            &lib,
            &lib,
            &lib,
            &lib,
            &lib,
            &mut MemoryModules(map),
            &name,
            &proof("from L use open-two", "open-two", "")
            &self,
            &self,
            &self,
            &self,
            &self,
            &with_a_record,
            (
            (
            ("L", &format!("pub mod Nat\npub mod Way\n{lines}")[..]),
            ("L.A.B", "L.A.B", true),
            ("L.A.H", "L.A.H", false)
            ("L.C", "L.C", true),
            ("L.Nat", NAT),
            ("L.Way", "pub use L.Nat as N\n"),
            (m.accepted(), m.decls.len(), said)
            (record.whole(), spelled(&private)),
            (Some("L.P"), vec!["snd".to_string()])
            (why, knowing.0.take())
            )
            )
            )
            )
            ))
            );
            .any(|d| d.name == "All" && d.errors.is_empty())
            .collect()
            .collect();
            .collect();
            .decls
            .expect("the session opens");
            .expect(tree);
            .iter()
            .iter()
            .map(|(n, s)| (n.to_string(), s.to_string()))
            .map(|(n, s)| (n.to_string(), s.to_string()));
            .map(|(n, s)| (n.to_string(), s.to_string()));
            .map(|item| item.spelled().to_string())
            .map(|names| {
            .map_err(|e| e.message.to_string())
            .map_err(|e| e.message.to_string());
            .replace("mod _ (A : ℕ)", "mod _ (A B : ℕ)")
            .replace("shut-two A", "shut-two B"),
            .to_string(),
            // (the one module, which the plug-in does not build)
            0,
            0,
            0,
            0,
            0,
            ]
            ]
            _ => panic!("{}", e.words()),
            _: &Bracket<'_>,
            _: &Bracket<'_>,
            _: &Bracket<'_>,
            _: &Bracket<'_>,
            _: &mut crate::fmt::FmtScope<'_>,
            _: &mut crate::fmt::FmtScope<'_>,
            _: &mut Scope<'_, '_, '_>,
            _: &mut Scope<'_, '_, '_>,
            _: &str,
            _: crate::names::NameTable<'_, 't>,
            _: Filling<'_, 't>,
            applied: Default::default(),
            assert_eq!(m.path, None);
            below: (0..200_000u32)
            CheckOptions::on(stack),
            column: 4,
            crate::fmt::format(&out, stack).as_deref(),
            crate::fmt::format(src, stack).unwrap_or_else(|e| panic!("{src:?}: {}", e.render(src)));
            deps: Vec::new(),
            deps: Vec::new(),
            false,
            false,
            false,
            false,
            false,
            format!(
            found(&format!("from L use P\nf : P → Type 0\n{clause}\n"))
            found.as_ref().err().cloned().unwrap_or_default()
            from,
            from: None,
            if !out.iter().any(|f| f.written == found.written) {
            if name != "Sample.Uses" {
            in_the_body: false,
            indent: 0,
            kw: crate::token::TokIx(0),
            let (toks, cst) = crate::parse_file(text, stack).expect("parses");
            let c = crate::session::check_modules(
            let c = crate::session::check_modules(&roots, &mut MemoryModules(map), opts)
            let c = crate::session::check_modules(&roots, &mut resolve, CheckOptions::on(stack))
            let files = [
            let files = [
            let found = opened.import(import).expect("a line");
            let inner = Box::new(MemoryModules(Map::from_iter(files)));
            let knowing = std::sync::Arc::new(Knowing::default());
            let level = Some(antt_terms::level::Level::constant(k));
            let lines = [ImportLine {
            let m = c.module("Sample.Uses").expect("reported");
            let m = c.module(&root).expect("every root is accounted for");
            let m = c.module(root).expect("every root is accounted for");
            let mut resolve =
            let mut resolve = crate::session::ProjectModules::new(project, 0);
            let mut resolve = crate::session::ProjectModules::new(project, 0);
            let mut resolve = MemoryModules(Map::from_iter(files));
            let opened = Entry::open(entry, &lines, &mut resolve, CheckOptions::on(stack));
            let opened = opened.unwrap_or_else(|_| panic!("the session opens"));
            let opts = CheckOptions {
            let opts = CheckOptions::on(stack);
            let opts = CheckOptions::on(stack);
            let opts = CheckOptions::on(stack);
            let plugins = Plugins::new(vec![knowing.clone()]).expect("one plug-in");
            let plugins = Plugins::new(vec![std::sync::Arc::new(Stating(import))]).expect("one");
            let roots = [root.clone()];
            let roots = [root.to_string()];
            let row = ModuleRow {
            let said = (m.stopped.as_ref()).map_or(String::new(), |e| e.message.finding());
            let text = (
            let why = refusal(&check_with(entry, "M", &mut resolve, opts));
            lines,
            loose,
            m.stopped.as_ref().expect("refused").message.finding()
            match name {
            mentioned
            name: "host".into(),
            name: "l".into(),
            Ok(())
            Ok(PluginModule {
            Ok(want),
            panic!("another finding")
            path("A"),
            path("Lib")
            reader,
            refusal(&check_with(
            run(entry),
            self.0.borrow_mut().push(name.to_string());
            self.0.borrow_mut().push(name.to_string());
            Some(crate::session::Child::among(["Host.k"], name))
            Some(crate::session::Child::among(["Host.k.f"], name))
            Some(crate::session::Child::among(["Sample.Uses"], name))
            Some(Matter::Scope(finding)) => (**finding).clone(),
            source: crate::project::Source::Folder {
            source: crate::project::Source::Folder {
            super::sexp::file_so(text, &toks, &cst, true)
            theirs,
            told,
            top = table(vec![row]);
            tree: crate::cst::UseTree::Group {
            unreachable!("a walk for what a text needs makes no module whose children are stated")
            unreachable!("it exports no syntax")
            unreachable!("it exports no syntax")
            unreachable!("it exports no syntax")
            unreachable!("it exports no syntax")
            unreachable!("it exports no syntax")
            unreachable!("it exports no syntax")
            vec!["Host.k".to_string(), "Host.k.g".to_string()]
            vec!["Host.k".to_string(), "Host.k.last".to_string()]
            view = view.kept_at(crate::ast::Passes::new(vec![level]), &|_| true);
            why.contains("write `L.Nat.two`") && !why.contains("add `use L.Nat`"),
            }
            }
            }
            })
            })
            },
            },
            },
            };
            };
            }];
         abbrev pub former : N → Tagged\nformer n = record { a = n; tag = z }\n",
         f : (n : N) → I (former n) → N\nf n (i m) = m\n"
         one : Fin (suc (suc zero))\none = suc zero\n\nto : {n : ℕ} → Fin n → ℕ\nto zero = zero\nto (suc k) = suc (to k)\n",
         pub record Shut : Type 0 where\n  pub a : U\n  b : U\n\ninside : U → Shut\ninside x = search\n",
         pub record Tagged : Type 0 where\n  pub a : N\n  tag : N\n\n\
        !taken.is_empty() && !taken.contains("add `use L.Nat`"),
        !unmarked.contains("module `Rattle.hello.copy_in`"),
        ""
        ""
        "(a `pub` line passes it on)",
        "(a `use` line brings a module under it)",
        "`.T` projects from a record, but this has type `L.P → Type 0`",
        "`B` is a local variable here, not a definition",
        "`helper` is private to `L.Nat` and the modules below it, so `pub use` cannot pass it on",
        "`kept` cannot be unfolded here",
        "`mod a_b` is written twice",
        "`mod Sub` is written twice",
        "`Nat` is already a name of this module",
        "`pub` goes on a signature (`pub x : …`, once, above the clauses), not on a clause",
        "`pub` is written once",
        "`Routine` is already a name of this module",
        "`Routine` is already a name of this module",
        "`search`: no proof of `Shut` was found. A deeper search would find nothing either. No hypothesis fits the goal as it stands",
        "`shut-two` cannot be unfolded from here, so `unfoldable` has nothing to pass on",
        "`shut-two` cannot be unfolded here",
        "`shut-two` cannot be unfolded here: take it out of this `unfolding` and use a lemma about it; or, if you can change where it is declared, mark it `unfoldable` there",
        "`shut-two` cannot be unfolded here: take it out of this `unfolding` and use a lemma about it; or, if you can change where it is declared, mark it `unfoldable` there",
        "`shut-two`, `kept` cannot be unfolded here: take them out of this `unfolding` and use a lemma about them; or, if you can change where they are declared, mark them `unfoldable` there",
        "`Sub` is already a name of this module (a `mod` line declares a child module of that name)",
        "`T.Below` in module `L.A` is no item that a `use` line can bring in",
        "`two` is already a name of this module (a `use` line brings it)",
        "`two` is already a name of this module (a `use` line brings it)",
        "`two` is already brought in and names something else",
        "`use` is a reserved word",
        "`x` is an `abbrev` with no `unfolding` line, so it unfolds everywhere already",
        "`zero` is already a name of this module (a `use` line brings it)",
        "a `from` line stands at the top of its file",
        "a `mod` line stands at the top of its file",
        "a `use` line of this file names the module `L.Nat`: write `L.Nat.two`",
        "a `use` line stands at the top of its file",
        "a `use` line stands at the top of its file",
        "a group follows its path with no space round the dot",
        "A",
        "A",
        "abbrev y : Type 1\ny = Type 0\n\nx : Type 1\nunfolding y\nx = y\n",
        "An `abbrev` that has its own `unfolding` line unfolds wherever all that its line names does",
        "block takes no `pub`",
        "block takes no `pub`",
        "brings a constructor `◌∷◌` with `infixr 5`",
        "C",
        "C",
        "C",
        "C",
        "data A : Type 0 where\n  zero : A\ndata B : Type 0 where\n  zero : B\n",
        "expected {with:?} in {why:?}\nfor {entry}"
        "f = λ record { fst = a }. a",
        "f record { fst = a; snd = _ } = a",
        "from L use A.T, A.B.U\nx : T → U → T\nx a _ = a\n",
        "from L use I\nx : I.S\nx = I.s\n",
        "from L use N, Tagged, former\ndata I : Tagged → Type 0 where\n  i : (n : N) → I (former n)\n\
        "from L use P, P.fst as first\nf : P → Type 0\nf = first\n",
        "from L use P, P.fst\nf : P → Type 0\nf = fst\n",
        "from L use P, P.fst\nuse L.fst",
        "from L use P.fst\nx : fst.T\nx = fst.t\n",
        "from L use P.snd\n",
        "from L use P\nf : P → Type 0\nf = P.snd\n",
        "from L use P\nf : P → Type 0\nf = λ record { fst = a; snd = b }. b\n",
        "from L use P\nf : P → Type 0\nf p = p.snd\n",
        "from L use P\nf : P → Type 0\nf p = p.snd\ng : Type 0 → P\ng A = record { fst = A; snd = A }\n",
        "from L use P\nf : Type 0 → P\nf A = record { fst = A; snd = A }\n",
        "from L use P\nmod _ (p : P) where\n  open p use snd\n  f : Type 0\n  f = snd\n",
        "from L use U, Open\nf : U → Open\nf x = search\n",
        "from L use U, Shut\nf : U → Shut\nf x = search\n",
        "from L use ℕ, suc\nx : ℕ → ℕ\nx = suc\n",
        "from L.A use Li, N.z, Li.nil, Li.◌∷◌\nx : Li\nx = z ∷ z ∷ nil\n",
        "from L.A use N, N.z as o, N.s\nf : N → N\nf o = o\nf (s k) = k\n",
        "from L.A use N\nfrom L.A.N use z, s\nx : N\nx = s z\n",
        "from L.A use N\nfrom L.A.N use z\nx : N\nx = z\n",
        "from L.A use T, t, B.U, B.u\nx : T\nx = t\ny : U\ny = u\n",
        "from L.A use T.Below\n",
        "from L.A.C use W\nx : W → W\nx a = a\n",
        "from L.A.Nat use P\nfrom L.B.Nat use Q\nx : Q\nx = Nat.b2\n",
        "from L.F.Sub.G.Internal use S\n",
        "from L.Nat use two\nfrom L.Two use two as deux\n",
        "from L.Nat use two\nfrom L.Two use two\n",
        "from L.Nat use ℕ, helper\nx : ℕ\nx = helper\n",
        "from L.Nat use ℕ, helper\nx : ℕ\nx = helper\n",
        "from L.Nat use ℕ, helper\nx : ℕ\nx = helper\n",
        "from L.Nat use ℕ, suc, two\nx : ℕ\nx = suc two\n",
        "from L.Nat use ℕ, two\ndata B : Type 0 where\n  two : B\n",
        "from L.Nat use ℕ, two\ntwo : ℕ\ntwo = two\n",
        "from L.Nat use ℕ, zero as z\ndata B : Type 0 where\n  zero : B\n",
        "from L.Nat use ℕ, zero, suc\n\nabove : ℕ\nabove = suc zero\n\ndata Fin : ℕ → Type 0 where\n  zero : {n : ℕ} → Fin (suc n)\n  suc : {n : ℕ} → Fin n → Fin (suc n)\n\n\
        "from L.Nat use ℕ, zero\n\ndata B : Type 0 where\n  zero : B\n\ny : ℕ\ny = M.zero\n",
        "from L.Nat use ℕ, zero\n\ndata B : Type 0 where\n  zero : nope\n\ny : ℕ\ny = zero\n",
        "from L.Nat use ℕ, zero\nuse L.Two as zero\n\ndata B : Type 0 where\n  zero : B\n",
        "from L.Nat use ℕ, zero\nzero : ℕ\nzero = ℕ.zero\n",
        "from L.Nat use ℕ\nNat : ℕ\nNat = L.Nat.two\nx : ℕ\nx = Nat.two\n",
        "from L.Nat use ℕ\nuse L.Nat as N\nx : ℕ → ℕ\nx N = Nat.two\n",
        "from L.Nat use ℕ\nuse L.Nat as N\nx : ℕ\nx = Nat.two\n",
        "from L.Nat use ℕ\nuse L.Nat\nx : ℕ\nx = Nat.two\n",
        "from L.Nat use ℕ\nx : ℕ → ℕ\nx n = n\n",
        "from L.Nat use ℕ\nx : ℕ\nx = Nat.two\n",
        "from L.Nat use ℕ\nx : ℕ\nx = Nat.two\nNat : ℕ\nNat = L.Nat.two\n",
        "from L.Open.I use S, s\nx : S\nx = s\n",
        "from L.P.R use T\n",
        "from L.Raw use m\n",
        "from L.Re use P\nf : P → Type 0\nf = P.snd\ng : P → Type 0\ng p = p.snd\n",
        "from L.Z use W\nx : W → W\nx a = a\n",
        "from P.Routine use Routine as R, r\npub mod Routine\nx : R\nx = r\n",
        "from P.Routine use Routine\npub mod Routine\n",
        "from Prim.Axiom use Ac\nx : Type 1\nx = Axiom.Lem {0}\n",
        "from Rattle.hello.copy_in use function\n",
        "import cycle: L.P → L.P",
        "infixr 5 ◌∷◌\npub data List : Type 0 where\n  [] : List\n  ◌∷◌ : List → List → List\n";
        "is not a constructor of `ℕ`",
        "is private to `L` and the modules below it: to be named from `M` it wants `pub mod Nat` in `L`",
        "is private to `L` and the modules below it: to be named from elsewhere it wants `pub mod Hidden` in `L`"
        "it is private to `L.F`",
        "it is private to `L.Nat`",
        "it is private to `L.Nat`",
        "it is private to `L.Nat`",
        "it is private to `L`",
        "it opens the form `unfold f in e`",
        "L",
        "L",
        "L",
        "L.Face.Deep",
        "L.Nat.Sub",
        "L.Nat.Sub",
        "L.Other",
        "L.P",
        "L.Sub",
        "L.Sub",
        "L.Sub",
        "L.Sub",
        "L.Sub.Deep",
        "M",
        "M",
        "M",
        "M",
        "M",
        "M",
        "M",
        "M",
        "M",
        "M",
        "M",
        "M",
        "M",
        "M",
        "M",
        "M",
        "M",
        "M",
        "M",
        "M",
        "M",
        "M",
        "M",
        "M",
        "M",
        "M",
        "M",
        "M",
        "M",
        "M",
        "M",
        "M",
        "M",
        "M",
        "M",
        "M",
        "M",
        "M",
        "M",
        "M",
        "M",
        "M",
        "M",
        "M",
        "M",
        "M",
        "M",
        "M",
        "M",
        "M",
        "M",
        "M",
        "M",
        "M",
        "M",
        "M",
        "M",
        "M",
        "M",
        "M",
        "M",
        "M",
        "M",
        "M",
        "M",
        "M",
        "M",
        "M",
        "M",
        "M",
        "M",
        "M",
        "M",
        "M",
        "M",
        "M",
        "M",
        "M",
        "M",
        "M.*",
        "M.N   as  Y",
        "M.{ -- why\n a, b }",
        "M.{ a ,b  as c }",
        "M.{a {- } ; ) -}, b}",
        "M.{a,\n b}",
        "mod _ (A : Type 0) where\n  use L.T\n",
        "mod a_b\nmod a_b\n",
        "mod Sub\ndata Sub : Type 0 where\n",
        "mod Sub\nmod Sub\n",
        "module `host.More`: DIR/host/More.antt is no regular file (a FIFO, a socket or a device)"
        "module `L.A` has no `C` that can be named from here",
        "module `L.Hidden`: is private to `L` and the modules below it: to be named from elsewhere it wants `pub mod Hidden` in `L`"
        "module `L.Internal` is private to `L` and the modules below it, so `pub use` cannot pass it on",
        "module `L.Loose`: no `mod` line names it, so it is no module: it wants `pub mod Loose` in `L`"
        "module `L.Nat` has no `helper` that can be named from here: it is private to `L.Nat` and the modules below it",
        "module `L.Nope`: not found (no module `L.Nope` in this library)"
        "module `L.Open.Inner`: is private to `L.Open` and the modules below it: to be named from elsewhere it wants `pub mod Inner` in `L.Open`"
        "module `L.Raw`: not found",
        "module `l.X.Y` could not be loaded: the header of module `l` ({}) cannot be read, so it is not known whether this file ({}) is a module: 1:5: Parse",
        "module `L` has no `Z` that can be named from here",
        "names the module `L.B.Nat`: write `L.B.Nat.b2`",
        "names the module `L.Nat`, which is brought in as `N`: write `N.two`",
        "names the module `Prim.Axiom`: add `use Prim.Axiom`, if `Axiom` names nothing else in this file",
        "no `mod` line names it, so it is no module: it wants `pub mod Loose` in `L`"
        "no value of record `P` can be made here with `record { … }`: its field(s) `snd` are private",
        "not found (no module `L.Nope` in this library)"
        "only a definition has a body",
        "P",
        "P",
        "P",
        "P",
        "P",
        "package.lib.M",
        "package.lib.M.{ x }",
        "Prim.Axiom.Lem",
        "Prim.Native.Nat.zero",
        "Prim.Native.Nat.ℕ",
        "Prim.Unit",
        "pub data N : Type 0 where\n  z : N\n  s : N → N\n\n\
        "pub data U : Type 0 where\n  u : U\n\npub record Open : Type 0 where\n  pub a : U\n  pub b : U\n\n\
        "pub data ℕ : Type 0 where\n  zero : ℕ\n\nabbrev pub ab : ℕ\nab = zero\n",
        "pub from L use shut-two\nunfoldable from L use shut-two\n",
        "pub from L use syntax ⟦◌⟧\n",
        "pub from L.Nat use helper\n",
        "pub from L.Nat use ℕ, zero\n\ndata B : Type 0 where\n  zero : B\n",
        "pub mod _ (A : Type 0) where\n  x : Type 1\n  x = Type 0\n",
        "pub mutual\n  x : Type 1\n  x = Type 0\n",
        "pub pub x : Type 1\nx = Type 0\n",
        "pub unfoldable x : Type 1\nx = Type 0\n",
        "pub use L.Way.N\nuse L.Way.N\n",
        "several data types",
        "so `pub use` cannot pass it on",
        "syntax is not passed on",
        "the field `snd` of record `P` is private",
        "the field `snd` of record `P` is private",
        "the field `snd` of record `P` is private",
        "the field `snd` of record `P` is private",
        "the marks are written in the order `pattern unfoldable abbrev pub`",
        "unfold : Type 1\nunfold = Type 0\n",
        "unfoldable abbrev pub use : Type 1\nuse = Type 0\n",
        "unfoldable abbrev pub x : Type 1\nx = Type 0\n",
        "unfoldable from L use open-two\n",
        "unfoldable from L use shut-two\n",
        "unfoldable from L use shut-two\npub from L use shut-two\n",
        "unfoldable pub data T : Type 0 where\n",
        "unfoldable pub from L use Eq\n",
        "unfoldable pub from L use open-two\n",
        "unfoldable pub from L use shut-two\n",
        "unfoldable pub from L use shut-two\n",
        "unfoldable pub from L.Face use open-two\n",
        "use : Type 1\nuse = Type 0\n",
        "use K as fst\nfrom L use P, P.fst",
        "use L.A\n",
        "use L.fst\nfrom L use P, P.fst",
        "use L.fst\nx : fst.T\nx = fst.t\n",
        "use L.Nat\nNat : Type 1\nNat = Type 0\n",
        "use L.Nat\nx : Nat.ℕ\nx = Nat.helper\n",
        "use L.Way.N\npub use L.Way.N\n",
        "use L.x86_64\nabbrev t : Type 0\nt = x86_64.N\n",
        "use L\nx : L.N.ℕ\nx = L.N.helper\n",
        "use P.Routine as PR\npub mod Routine\nx : PR.Routine\nx = PR.r\n",
        "use P.Routine\npub mod Routine\n",
        "write `[] as …` on that line",
        "x : Type 1\npub x = Type 0\n",
        "x : Type 1\nx = Type 0\nfrom L use T\n",
        "x : Type 1\nx = Type 0\nmod Sub\n",
        "x : Type 1\nx = Type 0\nuse L.T\n",
        "y : Prim.Native.Nat.ℕ\ny = Prim.Native.Nat.zero\n\nz : Prim.Unit\nz = Prim.Axiom.Lem\n";
        "y : Type 1\ny = Type 0\n\nunfoldable abbrev pub x : Type 1\nunfolding y\nx = y\n",
        "{- c -} M.{a}",
        "{- c -} package.lib.M",
        "{advice}"
        "{below}"
        "{may_not}"
        "{may}"
        "{NAT}\npub record H : Type 0 where\n  pub a : ℕ\n  secret : ℕ\n\nabbrev pub peek : H → ℕ\npeek h = h.secret\n\npub data F : ℕ → Type 0 where\n  e : (n : ℕ) → F n\n\npub data E : Type 0 where\n\npub record K : Type 0 where\n  pub n : ℕ\n  none : E\n"
        "{stuck}"
        "{taken}"
        "{unmarked}"
        "«use»",
        &[("L", list)],
        &[("L", list)],
        &a_module_of_that_name,
        &a_module_of_that_name,
        &a_module_of_that_name,
        &all("", "infixl 5 ◌∷◌\n"),
        &all("pub ", ""),
        &by_a_road,
        &deep,
        &deep,
        &format!("from L.A use N, keep, z\n{alone}"),
        &given,
        &gone,
        &hops,
        &lib,
        &lib,
        &lib,
        &lib,
        &lib,
        &lib,
        &lib,
        &lib,
        &lib,
        &lib,
        &lib,
        &lib,
        &lib,
        &lib,
        &lib,
        &lib,
        &lib,
        &lib,
        &lib,
        &lib,
        &lib,
        &lib,
        &lib,
        &lib,
        &lib,
        &lib,
        &lib,
        &lib,
        &lib,
        &lib,
        &lib,
        &lib,
        &lib,
        &lib,
        &lib,
        &lib,
        &lib,
        &lib,
        &lib,
        &lib,
        &lib,
        &lib,
        &lib,
        &lib,
        &lib,
        &lib,
        &lib,
        &lib,
        &lib,
        &lib,
        &lib,
        &lib,
        &lib,
        &lib,
        &lib,
        &lib,
        &lib,
        &lib,
        &lib,
        &lib,
        &lib,
        &lib,
        &lib,
        &lib,
        &lib,
        &lib,
        &lib,
        &lib,
        &lib,
        &lib,
        &lib,
        &loose,
        &none,
        &none,
        &none,
        &none,
        &none,
        &none,
        &none,
        &none,
        &none,
        &none,
        &none,
        &none,
        &none,
        &outsider("unfolding through shut-two\n"),
        &proof(
        &proof(
        &proof(
        &proof("from L use open-two", "open-two", "unfolding open-two\n"),
        &proof("from L use shut-two", "shut-two", "unfolding shut-two\n"),
        &proof("from L use shut-two", "shut-two", "unfolding shut-two\n"),
        &proof("from L use shut-two", "shut-two", "unfolding shut-two\n"),
        &proof("from L.Face use kept", "kept", "unfolding kept\n"),
        &proof("from L.Face use passed", "passed", "unfolding passed\n"),
        &proof("use L", "L.open-two", "unfolding L.open-two\n"),
        &rows,
        &text("unfolding shut-two A")
        &two,
        &under,
        &with_the_line,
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
        ("C.Routine", ""),
        ("from A use   x ,y  as z \n", "from A use x, y as z\n"),
        ("from A use -x, y!\n", "from A use -x, y!\n"),
        ("from A use x,\n  y\n", "from A use x, y\n"),
        ("K", "pub data T : Type 0 where\n  t : T\n"),
        ("L", "mod Internal\npub mod F\n"),
        ("L", "mod Internal\npub mod Open\n"),
        ("L", "mod Nat\npub mod Open\n"),
        ("L", "pub mod A\n"),
        ("L", "pub mod A\n"),
        ("L", "pub mod A\nmod B\n"),
        ("L", "pub mod A\npub from L.A use T\n"),
        ("L", "pub mod A\npub mod B\n"),
        ("L", "pub mod A\npub mod B\n"),
        ("L", "pub mod A\npub mod B\npub mod Mid\n"),
        ("L", "pub mod A\npub mod C\npub mod D\npub mod E\n"),
        ("L", "pub mod A\npub mod C\npub mod M\n"),
        ("L", "pub mod Arch\npub use L.Arch.x86_64\n"),
        ("L", "pub mod Nat\n"),
        ("L", "pub mod Nat\n"),
        ("L", "pub mod Nat\npub mod Two\n"),
        ("L", "pub mod P\n"),
        ("L", &format!("mod Sub\npub mod Face\n{DOUBLE}")[..]),
        ("L", &format!("mod Sub\npub mod Re\n{PAIR}")[..]),
        ("L", &format!("pub mod Face\n{DOUBLE}")[..]),
        ("L", &format!("pub mod Face\n{DOUBLE}")[..]),
        ("L", &format!("pub mod Sub\n{DOUBLE}")[..]),
        ("L", &format!("pub use K as fst\n{PAIR}")[..]),
        ("L.A", "from L use T\npub data T : Type 0 where\n"),
        ("L.A", "mod Deep\n"),
        ("L.A", "pub mod B\n"),
        ("L.A", "pub mod B\n"),
        ("L.A", "pub mod B\nmod H\n"),
        ("L.A", "pub mod B\npub data T : Type 0 where\n  t : T\n"),
        ("L.A", "pub mod Nat\n"),
        ("L.A", "use L.B. {T}\n"),
        ("L.A.B", "pub data U : Type 0 where\n  u : U\n"),
        ("L.A.B", "pub x : Type 1\nx = Type 0\n"),
        ("L.A.B", "pub x : Type 1\nx = Type 0\n"),
        ("L.A.B", "pub x : Type 1\nx = Type 0\n"),
        ("L.A.C", "pub data W : Type 0 where\n  w : W\n"),
        ("L.A.Deep", one),
        ("L.A.H", "pub h : Type 1\nh = Type 0\n"),
        ("L.A.Loose", one),
        ("L.A.Nat", "pub data P : Type 0 where\n  a : P\n"),
        ("L.Arch", "pub mod x86_64\n"),
        ("L.Arch.x86_64", "pub data N : Type 0 where\n  z : N\n"),
        ("L.B", "pub data T : Type 0 where\n"),
        ("L.B", "pub from L.A use N, keep, N.z\n"),
        ("L.B", "pub mod Nat\n"),
        ("L.B", one),
        ("L.C", "pub c : Type 1\nc = Type 0\n"),
        ("L.C", "pub c : Type 1\nc = Type 0\n"),
        ("L.C", one),
        ("L.D", "from L.C use c\n\npub d : Type 1\nd = c\n"),
        ("L.E", "pub e : Type 1\ne = Type 0\n"),
        ("L.F", "use L.Internal\npub mod Sub\n"),
        ("L.F.Sub", "pub use L.F as G\n"),
        ("L.Face", ""),
        ("L.Face", ""),
        ("L.Face", "zero", "zero"),
        ("L.Face", "ℕ", "ℕ"),
        ("L.Face", "ℕ.suc", "suc"),
        ("L.Face.Deep", ""),
        ("L.Inner", ""),
        ("L.Mid", "pub from L.A use N, Li\n"),
        ("L.Nat", &format!("mod Sub\n{NAT}")[..]),
        ("L.Nat", &format!("mod Sub\n{NAT}")[..]),
        ("L.Nat", NAT),
        ("L.Nat", NAT),
        ("L.Nat", NAT),
        ("L.Nat", NAT),
        ("L.Nat.Sub", ""),
        ("L.Nat.Sub", ""),
        ("L.Open", ""),
        ("L.Open", "pub use L.Internal as I\n"),
        ("L.P.S", "pub data T : Type 0 where\n  t : T\n"),
        ("L.Re", "pub from L use P\n"),
        ("L.Sub", ""),
        ("L.Sub", ""),
        ("L.Sub", "pub from L use shut-two\npub mod Deep\n"),
        ("L.Sub.Deep", ""),
        ("L.Two", "pub data two : Type 0 where\n"),
        ("M", "ℕ", "ℕ"),
        ("mod _ where", "  "),
        ("mod A {ℓ} where", ""),
        ("mutual", "  "),
        ("P", "pub mod Routine\n"),
        ("snd", "P", Some("L.P"))
        ("use   A.B\n", "use A.B\n"),
        ("use A.B   as  C\n", "use A.B as C\n"),
        ("λ p. record { fst = ⊥; ..p }", "write `record r { x = a }`"),
        ("λ record { nope = a; .. }. a", "has no field `nope`"),
        (checked.accepted(), checked.headers, resolve.1)
        (field.spelled(), record.spelled(), record.whole()),
        (hears.recv_timeout(std::time::Duration::from_secs(60))).expect("the pipe is not opened");
        (record.whole(), spelled(&private)),
        (Some("L.P"), vec!["snd".to_string()])
        (String::new(), vec!["Host.k.f".to_string()])
        (String::new(), vec!["Host.k.f".to_string()])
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
        ) -> Result<(), Refusal> {
        ) -> Result<crate::build::Node, Refusal> {
        ) -> Result<crate::build::Node, Refusal> {
        ) -> Result<String, Refusal> {
        ) -> Result<String, Refusal> {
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
        );
        );
        );
        );
        );
        );
        );
        );
        );
        );
        );
        );
        );
        );
        );
        );
        );
        *self.1.entry(name.to_string()).or_insert(0) += 1;
        .arg(dir.join("host/More.antt"))
        .collect();
        .collect();
        .collect();
        .collect();
        .collect();
        .collect();
        .collect();
        .expect("each root is a library");
        .find_map(|d| d.errors.first())
        .iter()
        .iter()
        .iter()
        .iter()
        .map(|(n, s)| (n.to_string(), s.to_string()))
        .map(|(n, s)| (n.to_string(), s.to_string()))
        .map(|(n, s)| (n.to_string(), s.to_string()))
        .map(|(n, s)| (n.to_string(), s.to_string()))
        .map(|f| (f.written.as_str(), f.at.text(src)))
        .map(|f| (f.written.as_str(), f.at.text(src)))
        .map(|f| (f.written.as_str(), f.at.text(src), f.module.is_ok()))
        .map_or(String::new(), |e| e.message.finding())
        .status();
        // (a module that passes the type on alone has no row for the constructor)
        // (a view that is kept may keep the next)
        // (declared further down; and brought in under a name that a variable hides)
        // (every declaration admitted: this file's `refusal` sees no blank that stays open)
        // (the tree of a line: no tree holds a tree)
        // `rw` in the goal and at a hypothesis, and `simp`, each with a path between two numbers
        // a match on a family that `former n` indexes
        // laid out again it does not change
        [
        [
        ]
        ]
        ];
        accepted(
        accepted(&[("L", &bare)], "A", &text("infixr"));
        accepted(&[("L", list)], "A", &text("infixr"));
        accepted(&by_a_row, "M", "from L.N use ℕ, two\nx : ℕ\nx = two\n");
        accepted(&lib, "L.Face", lines);
        accepted(&lib, "L.P", &format!("{header}x : S.T\nx = S.t\n"));
        advice.contains("`f record { n = zero; .. } = …`"),
        all.extend(
        antt_terms::with_large_stack(move |stack| {
        antt_terms::with_large_stack(move |stack| {
        antt_terms::with_large_stack(move |stack| {
        antt_terms::with_large_stack(move |stack| {
        antt_terms::with_large_stack(move |stack| {
        ask(&mut resolve);
        asked(&given, "G.B"),
        asked(&lib, "L.A.Loose"),
        asked(&lib, "L.C"),
        asked(&lib, "L.Z"),
        asked(&nested, "L.X.Y"),
        assert!(
        assert!(
        assert!(c.accepted(), "{:?} in {text}", refusal(&c));
        assert!(format!("{copy:?}").len() < 1_000);
        assert!(line.clone().leaves(false, false).is_empty());
        assert_eq!(
        assert_eq!(
        assert_eq!(
        assert_eq!(format!("use {out}\n"), file, "{tree:?}");
        assert_eq!(named, [Ok("Host.k".to_string())]);
        assert_eq!(named, [Ok("L.A.B".to_string())]);
        assert_eq!(out, want, "{src:?}");
        assert_eq!(tree(src), tree(&out), "{src:?}");
        assert_eq!(twice.as_deref(), Ok(&*out), "{tree:?}");
        axioms: Vec::new(),
        axioms: Vec::new(),
        below.contains("`shut-two` does not unfold here: ") && below.contains(LINE),
        beside_a_child: Vec::new(),
        block_in: 0,
        Bracket, BuiltModule, Filling, Plugin, PluginModule, Plugins, Refusal, Scope, WithPlugins,
        check_with(
        column: 10,
        column: 12,
        crate::fmt::WIDTH,
        crate::fmt::WIDTH,
        crate::fmt::WIDTH,
        crate::span::Span::new(10, src.len() - 1),
        crate::span::Span::new(12, src.len() - 1),
        crate::span::Span::new(18, src.len() - 1),
        Default::default(),
        drop((view, first));
        drop(copy);
        drop(top);
        e.words().into_owned()
        else {
        field,
        file: dir.join(crate::project::PROJECT_FILE),
        file: dir.join(crate::project::PROJECT_FILE),
        file: FileId(0),
        fn build(
        fn build(
        fn build(&self, _: &Bracket<'_>, _: &mut Scope<'_, '_, '_>) -> Result<Node, Refusal> {
        fn children(&self, name: &str) -> Option<Vec<crate::session::Child>> {
        fn children(&self, name: &str) -> Option<Vec<crate::session::Child>> {
        fn children(&self, name: &str) -> Option<Vec<crate::session::Child>> {
        fn describe(&self) -> String {
        fn describe(&self) -> String {
        fn describe(&self) -> String {
        fn fill<'t>(
        fn format(
        fn format(
        fn format(&self, _: &Bracket<'_>, _: &mut FmtScope<'_>) -> Result<String, Refusal> {
        fn module(&self, _: &str) -> Result<PluginModule, String> {
        fn module(&self, name: &str) -> Result<PluginModule, String> {
        fn module(&self, name: &str) -> Result<PluginModule, String> {
        fn root(&self) -> &str {
        fn root(&self) -> &str {
        fn root(&self) -> &str {
        for _ in 0..200_000 {
        for found in all {
        for k in 1..20_000 {
        format!(
        format!(
        format!(
        format!(
        format!(
        format!(
        format!(
        format!(
        format!("from L use P\nf : P → Type 0\nf = λ record {{ {fields}; .. }}. a\n")
        found("from L use P\nf : Type 0 → P\nf A = record { fst = A; snd = A }\n")
        hidden: Default::default(),
        identity: String::new(),
        importing("Host", "L.Hidden"),
        importing("Host", "L.Loose"),
        importing("Host", "L.Nope"),
        indent: 0,
        indent: 2,
        inner,
        inner,
        items
        let (header, mut tree) = (Header::of_cst(src, &toks, &cst), Tree::new(stack));
        let (toks, cst) = crate::parse_file(src, stack).expect("it parses");
        let _ = said.send(why);
        let again = format!("ghost use {out};");
        let at = crate::span::Span::new(10, 10 + out.len());
        let at = crate::span::Span::new(10, 10 + tree.len());
        let by_a_row = [
        let c = run_as(&lib, "M", &text);
        let c = run_as(&lib, "M", entry);
        let c = run_as(&lib, module, &text);
        let checked = check_with(entry, "M", &mut resolve, CheckOptions::on(stack));
        let copy = top.clone();
        let dir = cache.clone();
        let e = (c.decls.iter().find_map(|d| d.errors.first())).expect("refused");
        let e = (c.decls.iter().find_map(|d| d.errors.first())).expect("refused");
        let file = crate::fmt::format(&format!("use {tree}\n"), stack).expect(tree);
        let Finding::PatternOfARecordWithPrivateFields { record, private } =
        let first = std::sync::Arc::new(table(Vec::new()));
        let line = crate::cst::UseDecl {
        let lines = crate::session::named_by_the_use_lines(src, &toks, &cst, "M", resolve, stack);
        let lines = crate::session::named_by_the_use_lines(src, &toks, &cst, "M", resolve, stack);
        let map: Map<String, String> = (files.iter())
        let mentioned = tree.find_mentioned(&header, &read, &all, module, resolve);
        let mut all = tree.find_all(&header, module, resolve);
        let mut names = asked.0.take();
        let mut out: Vec<Found> = Vec::new();
        let mut top = table(Vec::new());
        let mut view = std::sync::Arc::clone(&first);
        let named: Vec<_> = lines.into_iter().map(|line| line.module).collect();
        let named: Vec<_> = lines.into_iter().map(|line| line.module).collect();
        let out =
        let out = crate::fmt::format_use_tree(&src, at, place, crate::fmt::WIDTH, stack)
        let place = crate::fmt::Place {
        let private = "the field `snd` of record `P` is private";
        let project = project.clone();
        let read = UsePath::all_read_as_paths(src, &read);
        let read: Vec<crate::scope::PathRead> = (read.iter())
        let root = root.to_string();
        let src = format!("ghost use {tree};");
        let stack = antt_terms::StackBudget::UNLIMITED;
        let text = format!(
        let text = format!(
        let text = |line: &str| {
        let tree = |text: &str| {
        let twice = crate::fmt::format_use_tree(&again, at, place, crate::fmt::WIDTH, stack)
        let why = antt_terms::with_large_stack(move |stack| {
        let why = refusal(&run_as(&lib, "M", entry));
        let why = refusal(&run_as(&lib, "M", entry));
        libraries: vec![crate::project::Library {
        libraries: vec![crate::project::Library {
        Map::default(),
        match e.message.matter() {
        may.contains("`open-two` does not unfold here: ") && may.contains(LINE),
        may_not.contains("`shut-two` (of `L`) does not unfold here: if that is in the way, use a lemma about it, or unfold `K`, if the library has a list `pub unfolding K = …` for it (this module may not unfold it by name: not marked `unfoldable`)")
        MemoryModules(Map::default()),
        module,
        module: "M".into(),
        module: &str,
        modules: ModuleRows::new(rows),
        mounts: Vec::new(),
        mounts: Vec::new(),
        names
        names.sort();
        names: Exports::new(Vec::new()),
        namespaces: Default::default(),
        native_extensions: Vec::new(),
        native_extensions: Vec::new(),
        notes,
        Ok("M.{\n    a,  -- c\n    b,\n  }")
        Ok("M.{syntax ⟦◌⟧, f, syntax quote {◌} as ask {◌}}")
        other
        out
        out.map_err(|e| e.message.to_string()).as_deref(),
        out.map_err(|e| e.message.to_string()).as_deref(),
        panic!("another finding")
        panic!("another finding")
        path("Lib"),
        path("X/Y")
        place,
        place,
        place,
        reach: Default::default(),
        read: &[&str],
        record,
        refusal(&run_as(
        refusal(&run_as(&without_it, "M", &outsider("unfolding through\n"))),
        refused(
        refused(
        refused(
        refused(
        refused(
        refused(
        refused(
        refused(
        refused(&[("L", &lib)], "M", &text, told);
        refused(&[("L", list)], "A", &text("infixl"), "share a fixity");
        refused(&lib, "M", &clause(fields), told);
        refused(&lib, "M", &with_a_rest(fields), private);
        refused(&lib, "P", &format!("{line}\n"), &why.replace("{}", no_item));
        resolve: &mut MemoryModules,
        return e.message.finding();
        run("from Host.k.f use T, t\nx : T\nx = t\n"),
        run("from Host.k.g use x\n"),
        run("from Host.k.last.Brackets use syntax ⟦◌⟧\n"),
        run("use Host.k.f as f\nx : f.T\nx = f.t\n"),
        said("l.A"),
        sealed: Default::default(),
        self.0.children_given(name)
        self.0.read(name)
        self.0.resolve(from, import)
        Some(&mut self.2)
        src,
        src,
        src,
        src: &str,
        stack,
        stack,
        stack,
        stating("L.Hidden"),
        stating("L.Loose"),
        stating("L.Nope"),
        stating("L.Open.Inner"),
        std::fs::write(dir.join(format!("src/{file}.antt")), text).expect("a file is written");
        stuck.contains("would have to unfold `L.Ty`, which does not unfold here: use a lemma about it, or unfold `K`, if the library has a list `pub unfolding K = …` for it (this module may not unfold it by name: not marked `unfoldable`)")
        syntax: Vec::new(),
        taken_at: Default::default(),
        takes: Default::default(),
        told,
        unread: Vec::new(),
        unread: Vec::new(),
        whole: true,
        why.contains(with),
        why.replace(&dir.display().to_string(), "DIR"),
        |fields: &str| format!("from L use P\nf : P → Type 0\nf record {{ {fields} }} = a\n");
        |line: &str| format!("{DOUBLE}\nunfoldable pub through : ℕ\n{line}through = shut-two\n");
        |resolve: &Counting| ["L", "L.A", "L.A.B"].map(|m| resolve.1.get(m).copied().unwrap_or(0));
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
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
        };
        };
        };
        };
        };
        }],
        }],
    #[derive(Default)]
    #[derive(Default)]
    (c.decls.iter().filter(|d| d.status != Status::Admitted))
    (crate::session::Modules::kept(&mut resolve).expect("it keeps")).forget();
    )
    ) -> Vec<Found> {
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
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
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
    )];
    .expect_err("refused");
    // (`unfold` is kept for a form that is to come, so that the texts are rewritten once)
    // (a `pub` item of a private module can be passed on: the private module is only where it lives)
    // (a `where` function and a local are no rows)
    // (a file's formatter wants the plug-in of a line that brings syntax; a tree by itself is laid out with none)
    // (a line that brings items brings no qualifier: the refusal says what to write, and that is read; so is the name, once a line brings it)
    // (a member is told by its own name; so is a record's field)
    // (a module's name has no holes, so `a_b` and `a_b` are one name there)
    // (a name that has no text is told so; a library's root module is named by no `mod` line)
    // (a name that is a variable and no definition is still told so)
    // (all such names of a line are told at once)
    // (and after a mark, which nearly every declaration of a library begins with)
    // (and by its own name the row still brings the module)
    // (and of a module that a path reaches down from a qualifier, by its whole name)
    // (and of a native extension's module that a path names, once, whether or not a line names it too; not of `Prim` or of the axioms'
    // (and so in a clause)
    // (another fixity is refused at its line alone)
    // (as the loader asks: the lines, then the names `read`, each where it first stands, less the module's own path; each spelling once)
    // (from a module below the record's it is)
    // (from below the parent it is in reach)
    // (in a module that another needs, too: the header read by itself and the parsed text agree that it is refused)
    // (nor of what stands behind an item that a line brings: `h` is no qualifier, so `h.B.x` is not looked up as `L.A.B.x`)
    // (nothing unfolds by itself, and the outsider's own right to `shut-two` is as it was)
    // (on a thread of its own: whoever opened the pipe would wait for ever, and the test is to fail then, not to hang)
    // (only what the tables bear out: the name under which a line does bring it; the module that has the item; no line that would be
    // (qualified, the same)
    // (So a text that named the field and leaned on the module is refused. The two share the name where both are brought, in either order: the bare name is the
    // (so too a module that comes by a row of another module's table, whichever line stands first)
    // (so too a row that denotes a module, also one whose name is no operator's and is read as one atom)
    // (so too in a block; where none is brought, the file gives it)
    // (so too where the line is a parent's, whose header is read by itself)
    // (such a one named on a line is idle: `an_abbreviation_named_on_a_line_is_idle`)
    // (the brought one serves beside a type that is refused)
    // (the control: with no marked leaf the path's module is not known to be `Rattle.hello.copy_in`)
    // (the first leaf's refusal is the one that is looked at)
    // (the module's own path names what it declares)
    // (the text in hand is its text: what is no child of it is looked up in its table)
    // (where no line names a module above the root, the words name that module)
    // (with `..` it leaves the private one out, and still cannot name it)
    // `pub`: beside a plain `pub use` of the same name the two lines would make one row, with the marks of both
    // a checked file in the cache does not outlive the mark: neither the module's text nor its import's has moved
    // a child that is declared and cannot be had is the module that a path through it is told of
    // a header that does not parse is named by its file too
    // a name that has no text is told so, and not sent to write a `mod` line for it
    // a path may end in a field: the projection function comes under the field's name
    // a refusal names a line of the text, and not one counted from the tree
    // a sibling is not below
    // and cannot be passed on by who does not have it
    // and so does a module below that one, from it
    // constructors share a name however they came, and the type chooses; a constructor and a definition do not
    // field's projection, and before a dot the module answers.)
    // from below, by whatever road the name came: a line that passes it on without the word takes nothing from them
    // from below, by whatever road the record came
    // from below, every definition
    // from below, every name
    // further in, a group that is opened stands on the place's indentation
    // in memory, a module that has no text there is given what lies under its name
    // in other modules the name means those that the module declares; an operator has one fixity
    // It is passed on like any row, and alone.
    // It is the table's own row, so an operator has its fixity.
    // module)
    // No derived definition is an item, so a constructor that is spelled like one is meant here, though not in a term.
    // nor by a module below, which has it for where it stands: else whoever names that module would have it too. So also without
    // nor is one taken apart by a record's pattern, which names every field: whether it names the private one, blanks it or leaves it out
    // nothing unfolds by itself
    // One constructor of the two: where no type is expected, the name is read. (The control: the bare name brings both.)
    // refused; nothing of an item that the module lacks or hides)
    // so too where a type is stuck on such a definition
    // the field is what comes, though the record's module has a row of the field's name that denotes a module
    // The other ways of writing the path, a new name, a pattern.
    // the right goes along a chain of lines only where each says so
    // through a resolver that keeps nothing: once for each walk
    // what is marked where it is declared, or unfolds everywhere, a module below passes on like any other, with `pub` or without
    // what is no definition has no body, from below as from outside
    // What is refused, each for its own reason.
    // what stopped the module, and whether it was loaded from the cache
    // what the prelude brings unasked can be hidden
    // where children are given there is no line to ask for: what is there is a module, and what is not is told so
    // where children go by `mod` lines, those of the text in hand count, whatever an older text of the module says
    // with no plug-in for it, the module that is named is all that stands round the leaf, on whichever side of the other leaves it is written
    /// Its one module, `Sample.Uses`, declares nothing and states this import.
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
    ];
    ];
    ];
    ];
    accepted(
    accepted(
    accepted(
    accepted(
    accepted(
    accepted(
    accepted(
    accepted(
    accepted(
    accepted(
    accepted(
    accepted(
    accepted(
    accepted(
    accepted(
    accepted(
    accepted(
    accepted(
    accepted(
    accepted(
    accepted(
    accepted(
    accepted(
    accepted(
    accepted(
    accepted(
    accepted(
    accepted(
    accepted(
    accepted(
    accepted(
    accepted(&[("L", list), ("A", &all("", ""))], "M", &own);
    accepted(&[("L", list)], "A", &all("", "infixr 5 ◌∷◌\n"));
    accepted(&[], "L", "mod L where\n");
    accepted(&[], "L.a_b", "mod «a_b» where\n");
    accepted(&[], "L.data", "mod «data» where\n");
    accepted(&given, "L.P", uses);
    accepted(&lib, "L.Inner", "from L use ℕ, suc\nx : ℕ → ℕ\nx = suc\n");
    accepted(&lib, "L.Open", "from L.Nat use ℕ\nx : ℕ → ℕ\nx n = n\n");
    accepted(&lib, "M", "from L use P\nf : P → Type 0\nf p = p.fst\n");
    accepted(&lib, "M", "from L use S, s\nx : S\nx = s\n");
    accepted(&lib, "M", "from L use two, Nat.ℕ\nx : ℕ\nx = two\n");
    accepted(&lib, "M", "from L use ℕ, deux\nx : ℕ\nx = deux\n");
    accepted(&lib, "M", "from L.N use ℕ, two\nx : ℕ\nx = two\n");
    accepted(&lib, "M", "from L.Nat use ℕ, two\nx : ℕ → ℕ\nx two = two\n");
    accepted(&lib, "M", "from L.Nat use ℕ\nx : ℕ\nx = L.Nat.two\n");
    accepted(&lib, "M", "from L.Pow ⊥ use it\n\nx : ⊥ → ⊥\nx = it\n");
    accepted(&lib, "M", "mod Sub\n");
    accepted(&lib, "M", "tt : Type 1\ntt = Type 0\n");
    accepted(&lib, "M", "use L.A.B\nx : B.U\nx = B.u\n");
    accepted(&lib, "M", "use L.N\nx : N.ℕ\nx = N.two\n");
    accepted(&lib, "M", "use L.Nat\nx : Nat.ℕ\nx = Nat.two\n");
    accepted(&lib, "M", "use L\nx : L.N.ℕ\nx = L.N.two\n");
    accepted(&lib, "M", &clause("fst = a; .."));
    accepted(&lib, "M", &with_a_rest("fst = a"));
    accepted(&lib, "P", "from L.A use W, W.below\nx : W\nx = below\n");
    accepted(&lib, "P", &format!("from L.A use N, keep, N.z\n{alone}"));
    accepted(&lib, "P", &format!("from L.B use N, keep, z\n{alone}"));
    accepted(&none, "M", "unfoldable pub x : Type 1\nx = Type 0\n");
    accepted(&none, "M", "«unfold» : Type 1\n«unfold» = Type 0\n");
    accepted(&none, "M", "«use» : Type 1\n«use» = Type 0\n");
    accepted(&none, "M", &text("unfolding shut-two A"));
    accepted(&rows, "M", "from L.x86_64 use N\n");
    accepted(&rows, "M", "from L.x86_64 use N\n");
    accepted(&under, "M", "mod a_b\n");
    accepted(&with_the_line, "M", &outsider("unfolding through\n"));
    accepted(&without, "L.P", &format!("mod Q\n{uses}"));
    antt_terms::with_large_stack(move |stack| {
    ask(&mut resolve);
    assert!(
    assert!(
    assert!(
    assert!(
    assert!(
    assert!(
    assert!(
    assert!(
    assert!(
    assert!((c.decls.iter()).any(|d| d.name == "y" && d.errors.is_empty()));
    assert!(accepted);
    assert!(crate::session::Modules::kept(&mut resolve).is_none());
    assert!(files.iter().all(|(m, _)| for_its_header(m)), "{headers:?}");
    assert!(made.is_ok_and(|s| s.success()), "mkfifo");
    assert!(module.is_none());
    assert!(stating("L.Hidden").contains("is private to `L`"));
    assert!(unread.starts_with(&begins), "{unread}");
    assert!(why.contains("is private to `L.A`"), "{why}");
    assert!(words.contains("3:13"), "{words}");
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
    assert_eq!(ask(&mut resolve), [""; 0]);
    assert_eq!(ask(&mut resolve), once);
    assert_eq!(ask(&mut resolve), once);
    assert_eq!(ask(&mut resolve), once);
    assert_eq!(ask(&mut resolve), once);
    assert_eq!(asked(&given, "G.A"), (true, 1, String::new()));
    assert_eq!(asked(&lib, "L.A.Deep"), (true, 1, String::new()));
    assert_eq!(asked(&lib, "L.B"), (true, 1, String::new()));
    assert_eq!(found.len(), 1, "{found:?}");
    assert_eq!(found[1].at.start as usize, src.find("L.A.B.x").unwrap());
    assert_eq!(importing("Host", "L.Open"), "");
    assert_eq!(importing("L.Open.Host", "L.Hidden"), "");
    assert_eq!(kind.as_deref(), Some("Scope"));
    assert_eq!(reads(&resolve), [1, 1, 1]);
    assert_eq!(reads(&resolve), [2, 2, 2]);
    assert_eq!(refusal(&c), "");
    assert_eq!(stating("L"), "");
    assert_eq!(stating("L.Open"), "");
    assert_eq!(stating_under(open, "L.Hidden"), (String::new(), false));
    assert_eq!(stating_under(open, "L.Hidden"), (String::new(), true));
    assert_eq!(times, files.map(|(m, _)| (m, 1)));
    assert_eq!(told, ["L.A"]);
    assert_eq!(told, [("L.A", "L.A"), ("L.A.B", "Q.B.x")]);
    assert_eq!(told, [("Prim.Native.Nat", "Prim.Native.Nat")]);
    assert_eq!(why, "", "in {entry}");
    assert_ne!(
    assert_ne!(
    assert_ne!(refusal(&run_as(&with_the_line, "M", &outsider(""))), "");
    const LINE: &str = "name it on an `unfolding` line";
    done.expect("a thread").join().expect("nothing overflows");
    else {
    else {
    fn children_given(&mut self, name: &str) -> Option<Vec<crate::session::Child>> {
    fn found_for(
    fn kept(&mut self) -> Option<&mut crate::session::tree::Kept> {
    fn read(&mut self, name: &str) -> Result<crate::session::ModuleText, String> {
    fn resolve(&mut self, from: Option<&str>, import: &str) -> Result<String, String> {
    for (block, by) in [
    for (clause, told) in [
    for (fields, told) in [
    for (file, text) in [("Lib", ""), ("A", ""), ("X", "mod Y\n"), ("X/Y", "")] {
    for (from, written, name) in [
    for (group, why) in [
    for (line, why) in [
    for (src, want) in [
    for (term, told) in [
    for _ in 0..5 {
    for clause in [
    for entry in [
    for entry in ["use Host.k.last as last\n", "use Host.k.last\n"] {
    for fields in ["fst = a; snd = b", "fst = a; snd = _", "fst = a"] {
    for fields in ["snd = a", "fst = a; snd = _"] {
    for header in [
    for header in ["mod S\nuse L.P.S\n", "use L.P.S\nmod S\n"] {
    for lines in [
    for lines in [
    for lines in [
    for loose in ["use L. {T}\n", "use L .{T}\n", "use L.\n  {T}\n"] {
    for name in ["R", "R.f"] {
    for reader in ["M", "A.Below"] {
    for text in [
    for tree in [
    if let Some(e) = &c.stopped {
    impl Plugin for Asked {
    impl Plugin for Knowing {
    impl Plugin for Stating {
    let (accepted, headers, reads) = checked;
    let (entry, name) = (entry.to_string(), name.to_string());
    let (said, hears) = std::sync::mpsc::channel();
    let (toks, cst) = crate::parse_file(src, stack).expect("it parses");
    let (toks, cst) = crate::parse_file(src, stack).expect("it parses");
    let _ = std::fs::remove_dir_all(&dir);
    let _ = std::fs::remove_dir_all(&dir);
    let _ = std::fs::remove_dir_all(&dir);
    let _ = std::fs::remove_dir_all(&dir);
    let _ = std::fs::remove_dir_all(&dir);
    let _ = std::fs::remove_dir_all(&dir);
    let a_module_of_that_name = [
    let advice = (c.decls.iter().find_map(|d| d.errors.first()?.advice())).expect("advice");
    let all = |marks: &str, fixity: &str| {
    let alone = "x : N\nx = keep z z\n";
    let ask = |resolve: &mut Counting| {
    let ask = |resolve: &mut WithPlugins<'_>| {
    let asked = std::sync::Arc::new(Asked::default());
    let asked = |files: &[(&str, &str)], root: &str| {
    let bare = list.replace("infixr 5 ◌∷◌\n", "");
    let begins = format!(
    let below = said("L.Sub", "shut-two");
    let by_a_road = [
    let c = run_as(
    let c = run_as(&[("L", &lib)], "M", text);
    let c = run_as(&lib, "M", "from L use Ty\nf : Ty\nf = λ x. x\n");
    let c = run_as(&lib, "M", "from L use ℕ, ab\np : ℕ\nunfolding ab\np = ab\n");
    let c = run_as(&lib, "M", outside);
    let cache = dir.clone();
    let checked = antt_terms::with_large_stack(move |stack| {
    let child = ("L.P.Q", "pub data T : Type 0 where\n  t : T\n");
    let clause =
    let deep = [
    let dir = std::env::temp_dir().join(format!("antt-refused-root-{}", std::process::id()));
    let dir = std::env::temp_dir().join(format!("antt-stated-import-{}", std::process::id()));
    let dir = std::env::temp_dir().join(format!("antt-tree-pipe-{}", std::process::id()));
    let done = small.spawn(move || {
    let e = (c.decls.iter().find_map(|d| d.errors.first())).expect("refused");
    let entry = "use L.C\nfrom L.A.B use x\nfrom L.D use d\nuse L.E\n\ny : Type 1\ny = x\n";
    let files = [
    let files = [
    let files = [
    let Finding::PrivateField {
    let Finding::RecordValueWithPrivateFields { record, private } =
    let for_its_header = |m: &str| headers.iter().any(|h| h.name == m);
    let found = found_for(src, &["h.B.x"], "L.M", &mut resolve);
    let found = found_for(src, &["Prim.Native.Nat.zero"], "L.M", &mut resolve);
    let found = found_for(src, &["Q.B.x"], "L.M", &mut resolve);
    let found = found_for(src, &read, "L.M", &mut resolve);
    let found = found_for(src, &read, "L.M", &mut resolve);
    let found = |entry: &str| -> Finding {
    let given = [("G.A", one)];
    let given = [("L", "pub mod P\n"), child];
    let gone = [("L", "pub mod Raw\n")];
    let held = "from L use N, z, Tagged, former\ndata H : Tagged → Type 0 where\n  h : (y : Tagged) → H y\n";
    let hops = [
    let importing = |entry: &'static str, import: &'static str| {
    let inner = ("L.Internal", "pub data S : Type 0 where\n  s : S\n");
    let keeping = Counting(
    let kind = (c.decls.iter().find_map(|d| d.errors.first())).map(|e| e.kind.name());
    let lib =
    let lib = [
    let lib = [
    let lib = [
    let lib = [
    let lib = [
    let lib = [
    let lib = [
    let lib = [
    let lib = [
    let lib = [
    let lib = [
    let lib = [
    let lib = [
    let lib = [
    let lib = [
    let lib = [
    let lib = [(
    let lib = [(
    let lib = [(
    let lib = [("L", "mod Internal\npub from L.Internal use S, s\n"), inner];
    let lib = [("L", "mod Internal\npub use L.Internal as I\n"), inner];
    let lib = [("L", "pub data T : Type 0 where\n  t : T\n")];
    let lib = [("L", "pub mod Nat\n"), ("L.Nat", NAT)];
    let lib = [("L", "pub mod Nat\npub use L.Nat as N\n"), ("L.Nat", NAT)];
    let lib = [("L", "pub mod Pow\n"), ("L.Pow", pow)];
    let lib = [("L", "pub Ty : Type 1\nTy = Type 0 → Type 0\n")];
    let lib = [("L", &format!("mod Sub\n{DOUBLE}")[..]), ("L.Sub", "")];
    let lib = [("L", &format!("mod Sub\n{PAIR}")[..]), ("L.Sub", "")];
    let lib = [("L", PAIR)];
    let lib = [("M.Sub", "")];
    let lib = format!(
    let list =
    let loose = [
    let made = std::process::Command::new("mkfifo")
    let map: Map<String, String> = (files.iter())
    let map: Map<String, String> = files
    let map: Map<String, String> = files
    let map: Map<String, String> = files
    let may = said("M", "open-two");
    let may_not = said("M", "shut-two");
    let mut resolve = Counting(MemoryModules(map), Map::default(), Default::default());
    let mut resolve = Counting(MemoryModules(map), Map::default(), Default::default());
    let mut resolve = MemoryModules(map);
    let mut resolve = WithPlugins::new(Box::new(keeping), plugins).expect("each root is a library");
    let mut resolve = WithPlugins::new(Box::new(MemoryModules(Map::default())), plugins)
    let nested = [("L", ""), ("L.X", "mod Y\n"), ("L.X.Y", one)];
    let no_item = "is no item that a `use` line can bring in";
    let no_word = |entry: &str| {
    let none: [(&str, &str); 0] = [];
    let none: [(&str, &str); 0] = [];
    let none: [(&str, &str); 0] = [];
    let notes: Vec<&str> = p.notes.iter().map(|(_, n)| n.as_str()).collect();
    let once = ["Host", "Host.k"];
    let one = "pub data T : Type 0 where\n  t : T\n";
    let open = "pub mod Open\npub mod Hidden\n";
    let other = run_as(&[("L", list)], "A", &all("", "infixl 5 ◌∷◌\n"));
    let out = crate::fmt::format_use_tree(
    let out = crate::fmt::format_use_tree(
    let outside = "from L use P\nf : P → Type 0\nf = λ record { fst = a; snd = b }. a\n";
    let outsider = |line: &str| {
    let own = user.replace("List.[] List.∷ List.[]", "List.◌∷◌ List.[] List.[]");
    let p = c.decls.iter().find(|d| d.name == "p").expect("a report");
    let parent = [("L", "pub mod com\n"), ("L.V", "")];
    let path = |file: &str| dir.join(format!("src/{file}.antt")).display().to_string();
    let place = crate::fmt::Place {
    let place = crate::fmt::Place {
    let plugins = Plugins::new(vec![asked.clone()]).expect("one plug-in");
    let plugins = Plugins::new(vec![asked.clone()]).expect("one plug-in");
    let pow = "mod Pow {u} (A : Type u) where\n\nmod _ (a : A) where\n  pub it : A\n  it = a\n";
    let project = crate::project::Project {
    let project = crate::project::Project {
    let proof = |brings: &str, name: &str, line: &str| {
    let read = [
    let read = ["L.A.B.x", "L.M.y", "L.A.H.h"];
    let reads =
    let refused = crate::fmt::format_use_tree(
    let root = format!("host/{}.antt", crate::project::ROOT_FILE);
    let rows = [
    let run = |entry: &'static str| {
    let said = |module: &str, name: &str| {
    let said = |root: &'static str| {
    let small = std::thread::Builder::new().stack_size(64 << 10);
    let spelled = |items: &[crate::matter::NamedItem]| -> Vec<String> {
    let src =
    let src = "  ghost use M.{a, -- c\n b};";
    let src = "from Host.k use a\nfrom Host.k use b\nfrom Host.k.f use c\n";
    let src = "from L.A use h\n\ny : Type 1\ny = h.B.x\n";
    let src = "from L.A.B use x\n";
    let src = "from Prim.Native.Nat use ℕ\n\ny : ℕ\ny = Prim.Native.Nat.zero\n";
    let src = "ghost use M.{syntax ⟦◌⟧,  f , syntax  quote {◌}  as ask {◌}};";
    let src = "one\ntwo\nghost use M.{a b};";
    let src = "use L.A as Q\n\ny : Type 1\ny = Q.B.x\n";
    let src = "use L.C as Q\n\n-- L.A.in-a-comment\ny : Type 1\ny = L.A.B.x\n\nz : Type 1\nz = L.A.B.x \"L.A.in-a-text\" Q.c L.M.y L.A.H.h\n\n\
    let stack = antt_terms::StackBudget::UNLIMITED;
    let stack = antt_terms::StackBudget::UNLIMITED;
    let stack = antt_terms::StackBudget::UNLIMITED;
    let stack = antt_terms::StackBudget::UNLIMITED;
    let stating = |import| stating_under("pub mod Open\nmod Hidden\n", import).0;
    let stating_under = move |root: &'static str, import: &'static str| {
    let stuck = e.words();
    let table = |rows: Vec<ModuleRow>| ModuleExports {
    let taken = refusal(&run_as(
    let text = "from L use ℕ, zero, suc, K\nf : K → ℕ\nf record { n = suc m; .. } = m\n";
    let text = |line: &str| {
    let theirs = "from L use List\nfrom A use []\n\nx : List\nx = []\n";
    let times = files.map(|(m, _)| (m, reads.get(m).copied().unwrap_or(0)));
    let told: Vec<&str> = found.iter().map(|f| f.written.as_str()).collect();
    let told: Vec<(&str, &str)> = (found.iter())
    let told: Vec<(&str, &str)> = (found.iter())
    let told: Vec<(&str, &str, bool)> = found
    let two = [
    let under = [("M.a_b", "")];
    let unmarked = refusal(&run_as(
    let unread = said("l.X.Y");
    let user = "from L use List\nfrom A use All, [], ◌∷◌\n\nx : All (List.[] List.∷ List.[])\nx = [] ∷ []\n";
    let uses = "from L.P.Q use T, t\nx : T\nx = t\n";
    let why =
    let why = found[2].module.as_ref().unwrap_err().words();
    let why = refusal(&run_as(files, name, entry));
    let why = refusal(&run_as(files, name, entry));
    let with = [("L", "pub mod P\n"), ("L.P", "mod Q\n"), child];
    let with_a_record = [
    let with_a_rest = |fields: &str| {
    let with_the_line = [("L", &lib("unfolding shut-two\n")[..])];
    let without = [("L", "pub mod P\n"), ("L.P", ""), child];
    let without_it = [("L", &lib("")[..])];
    let words = refused.message.to_string();
    no_word("from L.Nat use ℕ\nx : ℕ\nx = Nat.helper\n");
    no_word("from L.Nat use ℕ\nx : ℕ\nx = Nat.three\n");
    refused(
    refused(
    refused(
    refused(
    refused(
    refused(
    refused(
    refused(
    refused(
    refused(
    refused(
    refused(
    refused(
    refused(
    refused(
    refused(
    refused(
    refused(
    refused(
    refused(
    refused(
    refused(
    refused(
    refused(
    refused(
    refused(
    refused(
    refused(
    refused(
    refused(
    refused(
    refused(
    refused(
    refused(
    refused(
    refused(
    refused(
    refused(
    refused(
    refused(
    refused(
    refused(
    refused(
    refused(
    refused(
    refused(
    refused(
    refused(
    refused(
    refused(
    refused(
    refused(
    refused(
    refused(
    refused(
    refused(
    refused(
    refused(
    refused(
    refused(
    refused(
    refused(
    refused(
    refused(
    refused(
    refused(
    refused(&[], "L.Pow", "mod Other where\n", "write `mod Pow … where`");
    refused(&lib, "M", "from L use in\n", "«in»");
    refused(&lib, "M", "from L use T\n", "import cycle: L → L.A → L");
    refused(&lib, "M", "mod Gone\n", "module `M.Gone`: not found");
    refused(&none, "M", "mod data\n", "«data»");
    refused(&none, "M", "pub let : Type 1\nlet = Type 0\n", "«let»");
    refused(&parent, "M", "use L.V\n", "«com»");
    refused(&with, "L.P", uses, "import cycle: L.P → L.P");
    resolve.2.forget();
    std::fs::create_dir_all(dir.join("host")).expect("a folder is made");
    std::fs::create_dir_all(dir.join("src/X")).expect("a folder is made");
    std::fs::write(dir.join("src/Lib.antt"), "mod (\n").expect("a file is written");
    std::fs::write(dir.join(root), "pub mod More\npub mod Uses\n").expect("a file is written");
    std::thread::spawn(move || {
    struct Asked(crate::tests::cells::RefCell<Vec<String>>);
    struct Knowing(crate::tests::cells::RefCell<Vec<String>>);
    struct Stating(&'static str);
    use crate::build::Node;
    use crate::fmt::FmtScope;
    use crate::matter::{Matter, scope::Finding};
    use crate::plugin::{
    use crate::plugin::{Bracket, Plugin, PluginModule, Plugins, Refusal, Scope, WithPlugins};
    use crate::plugin::{Bracket, Plugin, PluginModule, Plugins, Refusal, Scope, WithPlugins};
    use crate::scope::{Exports, FileId, ModuleExports, ModuleRow, ModuleRows};
    use crate::session::entry::{Entry, ImportLine};
    use crate::session::tree::{Found, Header, Tree, UsePath};
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    } = found("from L use P\nf : P → Type 0\nf p = p.snd\n")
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
    };
    };
    };
    };
    };
    };
    };
    };
    };
#[cfg(unix)]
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
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! fields, and one name for one thing in a module. In-memory libraries stand in for a project's.
//! Who can name what (docs/packaging.md §1): `pub`, `use` trees, `pub use`, `mod` lines and the tree,
/// `former` is an `abbrev pub` over a record with a private field, so what antt makes of a type that names `former n` can hold the
/// `mod` is read wherever `module` is; a file's own line has the file's name.
/// `mod` lines: a child's name is a row; a child with no text is refused.
/// `pub use` passes a name on, under the name that it has here; a plain `use` passes it to the modules below alone; what
/// `pub use` passes on no module whose `mod` line is not `pub`, and whoever goes through a row that denotes a module sees
/// `search` proves a record by its fields only where its author could write the record's value: not outside the record's module if a
/// a `use` path asks for their children before the graph visits them) or the graph does (`L.C`, which `L.D` names
/// A `use` path may end in a constructor behind the name of its data type. Of the rows that the bare name would bring, it brings the one that
/// A child may be brought under its own name by a `use` line of its parent, above its `mod` line or below.
/// A field that `..` leaves out is told as that where a refusal shows it, and a proposed clause names no private one.
/// A module has one thing under one name.
/// A module that a host asks for by name ([`crate::session::check_modules`]) is held to the `mod` lines as a file is: one that no
/// A name is private to its module and the modules below it; `pub` opens it; a constructor goes with its type.
/// A parent and its child cannot use each other.
/// A plug-in's modules are found by the children that it states ([`crate::plugin::Plugin::children`]), and it is asked for a
/// A record's fields are marked one by one. Outside the record's module and those below it a private field cannot be
/// A refusal advises an `unfolding` line only for what the module may unfold. Of anything else it says to use a lemma.
/// A table holds the tables of the modules that its rows denote, as deep as modules pass one another on; a `use` line's
/// A term goes through a row that denotes a module, and on through that module's rows.
/// afterward). The text of each module that enters the graph counts as read for its header, `L.E`'s too, of whose children no path asks: each scope check is handed its `mod` lines.
/// An `abbrev` with no line, named on a line, is idle there and no error, whosever it is: to make a definition more
/// and brings the same names.
/// and walked without it.
/// as a path, each once, with where the first such path's module ends. Also one that the file may not name, with
/// body of `shut-two` too, though it may not name `shut-two` on a line. Where `through` has no such line the outsider
/// chain of them leads to is no module, and is not checked. A private one is a module like any other.
/// Check `entry` as the module `name` beside the modules `files`.
/// Counts the reads of each module; keeps what the trees saw, as a project's resolver does.
/// decide nothing.
/// Every step of a path is tested: a `pub` name in a private module is out of reach from outside its parent.
/// field is private.
/// for the node, and then for the name that is not among the children, and its own words are what the user is shown.
/// gets as far as `shut-two` and no further.
/// groups nest as deep as the text likes. A table is freed, copied and shown without recursion; a line is freed, copied
/// has the leaf's own name, and the path in front of the list makes no name.
/// however many walks ask. Whoever empties what the resolver kept has it asked again.
/// is not `pub` cannot be passed on.
/// is that type's.
/// its own `unfolding` line names `shut-two`, which is not `unfoldable`. An outsider who unfolds `through` computes with the
/// marks, as the `use` paths of a text checked under the entry's name are.
/// module only where they lead. Where a path leaves the tree at a node that has children and no text, the plug-in is asked
/// On an `unfolding` line a name means a definition: a variable of an enclosing `mod _` block hides none there.
/// on an `unfolding` line; elsewhere it must be marked `unfoldable`, and every line that passes it on must say so.
/// One name, one meaning goes by the local spelling alone: a leaf brought under an alias stands beside a child module that
/// Outside a record's module an honest text over a value that the module shows is admitted.
/// projected, named or opened, and no value of the record can be made.
/// table. What no `mod` line names is no module.
/// that module from outside, though the file that wrote the row stands below it.
/// the `use` paths of a text of the plug-in's are.
/// The formatter on header lines: one space between words; a list stands on one line if it fits, and goes on below if not, with no
/// The import lines that a front end hands over as data ([`crate::session::entry::Entry::open`]) are held to the `mod` lines and their
/// The imports that a plug-in states for a module that it fills with groups are held to the `mod` lines and their marks, as
/// The longest beginning of a path that the `mod` lines make a module is the module, and the rest is looked up in its
/// The report of a root that is refused has no path, so its words give the file, and the file whose header wants the line.
/// The same thing brought twice is one row, with the marks of both lines. Syntax is not passed on.
/// The text that is checked names its own children as any other module of its library does. Where they are given, its `mod` lines
/// The tree of a `use` line that a host's own text holds ([`crate::plugin::use_tree_at`]) is laid out as a file's is behind its `use`, if that is flat and sorted.
/// Through one resolver a header is read once, however many walks ask. Whoever keeps the resolver after the files may have changed empties first
/// Through one resolver the walks ask a plug-in once for a module's children, however many paths go through the module and
/// trailing comma: names are filled, and each path has a line; the lines of the header stay together. What it gives is a fixed point
/// transparent breaks no line that names it. A note says that the name can go.
/// Unfolding goes through `unfoldable` (spec §4.14). `through` is `unfoldable pub`, and
/// value written out. Privacy is about the names that a text writes, and these texts write none that is hidden.
/// What is named like a module's file and is no regular file is told what it is, of the name that was written, and is not opened.
/// what it kept.
/// What stopped the file, or the first error of its first rejected declaration; empty if it is accepted.
/// What the elaborator finds of a private field, as data: the record by its whole name, which no sentence prints, and the fields.
/// What the loader finds for a text: the modules of the `use` lines, and then each module that a dotted name leads to which the scope checker has read
/// Where `unfoldable` has nothing to allow.
/// Where the words stand.
/// While the graph is built a module's text is read once, whether the tree of modules comes to it first (`L.A`, `L.A.B`:
/// Who may unfold what: a definition is abstract; its own module and the modules below it may name it
/// why. Not in it: the module's own path, and what stands behind an item that a line brings.
const DOUBLE: &str = "pub data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\nabbrev pub Eq : ℕ → ℕ → Type 0\nEq a b = (i : 𝕀) → ℕ [ i = 0 ↦ a | i = 1 ↦ b ]\n\nunfoldable pub open-two : ℕ\nopen-two = suc (suc zero)\n\npub shut-two : ℕ\nshut-two = suc (suc zero)\n";
const NAT: &str = "pub data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\nhelper : ℕ\nhelper = suc zero\n\npub two : ℕ\ntwo = suc helper\n";
const PAIR: &str = "pub record P : Type 1 where\n  pub fst : Type 0\n  snd : Type 0\n\npub mk : Type 0 → P\nmk A = record { fst = A; snd = A }\n";
fn a_cycle_is_refused() {
fn a_field_is_private_unless_marked() {
fn a_header_is_read_once_through_one_resolver() {
fn a_hosts_use_tree_is_laid_out() {
fn a_long_chain_of_tables_is_freed_and_shown_on_a_small_stack() {
fn a_module_asked_for_by_name_is_held_to_the_mod_lines() {
fn a_name_is_private_unless_marked() {
fn a_pipe_named_like_a_module_is_told_what_it_is() {
fn a_plug_ins_stated_import_is_held_to_the_mod_lines() {
fn a_plugin_gives_the_reason_in_its_own_words_where_a_path_leaves_its_tree() {
fn a_private_module_is_named_from_its_parent_and_below() {
fn a_private_module_is_not_reached_through_a_row() {
fn a_refusal_advises_no_unfolding_line_that_would_be_refused() {
fn a_refusal_under_a_rest_names_no_private_field_to_write() {
fn a_refused_root_is_told_which_files_are_meant() {
fn a_row_brought_twice_has_the_marks_of_both_lines() {
fn a_source_is_read_once_when_the_graph_is_built() {
fn a_term_goes_through_module_rows() {
fn a_use_line_brings_a_constructor_behind_the_name_of_its_data_type() {
fn a_variable_hides_no_definition_on_an_unfolding_line() {
fn accepted(files: &[(&str, &str)], name: &str, entry: &str) {
fn an_abbreviation_named_on_a_line_is_idle() {
fn an_alias_on_a_leaf_makes_room_for_a_child_of_its_name() {
fn an_entrys_import_line_is_held_to_the_mod_lines() {
fn an_honest_text_over_a_value_that_its_module_shows_is_admitted() {
fn an_outsider_unfolds_through_an_unfoldable_definition() {
fn mod_for_module() {
fn mod_lines() {
fn pub_use_passes_a_name_on() {
fn refusal(c: &Checked) -> String {
fn refused(files: &[(&str, &str)], name: &str, entry: &str, with: &str) {
fn run_as(files: &[(&str, &str)], name: &str, entry: &str) -> Checked {
fn search_builds_no_record_with_a_private_field() {
fn the_formatter_on_header_lines() {
fn the_loader_finds_what_a_text_names_by_a_whole_path() {
fn the_order_of_a_mod_line_and_a_use_line_of_the_child_decides_nothing() {
fn the_text_that_is_checked_names_its_own_child_where_children_are_given() {
fn the_tree_says_which_part_of_a_path_is_the_module() {
fn the_walks_ask_a_plugin_once_for_a_modules_children() {
fn two_rows_of_one_spelling_are_refused() {
fn unfoldable_is_a_right_beside_visibility() {
fn unfoldable_on_what_unfolds_everywhere_is_refused() {
fn what_is_found_of_a_private_field_names_the_record_and_the_fields() {
fn where_the_words_stand() {
impl crate::session::Modules for Counting {
struct Counting(MemoryModules, Map<String, u32>, crate::session::tree::Kept);
use crate::hash::Map;
use crate::session::{CheckOptions, Checked, MemoryModules, Status, check_with};
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
