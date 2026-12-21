








































































                                fixity: r.field_fixities[k],
                                index: k as u32,
                                opened: r.opened(k),
                                public: r.field_public[k],
                                record: rec,
                            *f,
                            add(n, GlobalKind::Con { sort }, globals);
                            GlobalKind::Field {
                            globals,
                            },
                        "+-assoc",
                        "ap",
                        "inl",
                        "inr",
                        "isoToEquiv",
                        "IsSet",
                        "refl",
                        "set-spoke",
                        "sym",
                        "V",
                        "◌∙◌",
                        "◌≡◌",
                        "◌⊎◌"
                        );
                        add(
                        add(*name, GlobalKind::Def, globals);
                        file: FileId(9),
                        for &n in &c.names {
                        format!("◌{n}◌")
                        let (l, c) = lm.line_col(&src, e.span.start);
                        let lm = crate::span::LineMap::new(&src);
                        must itself be a name";
                        n
                        panic!("{l}:{c}: {msg}\n(imported so far: {imported:?})");
                        return Some(g);
                        span: crate::span::Span::at(0),
                        walk(m, add, globals);
                        }
                    "(× #2 [◌≡◌ (#2 #0) #1])"
                    "(Π #2 #2 #2 [◌≡◌ [#3 [#3 #2 #1] #0] [#3 #2 [#3 #1 #0]]])"
                    ". If {part}{IF_A_VARIABLE}{operator} cannot be bound here"
                    ": the left side reads as an operator's application. If `!`{IF_A_VARIABLE}an operator in scope cannot be bound here"
                    "this is a clause of {operator}, standing among `u`'s"
                    "two uses of one binder in one node at different distances"
                    "{imported:?}"
                    "{src}"
                    "{src}"
                    "{src}"
                    (&*add.module, add.renamed.as_deref()),
                    (&*spelled(&path), &*spelled(&item), &*spelled(&last_name)),
                    (last_name_is_taken, first_name_is_the_last),
                    (taken, first_is_last),
                    (whole, "x", last),
                    (whole, line_as),
                    .and_then(|m| m.split_once("` is not in scope"))
                    .find(|g| matches!(&g.kind, ScopedKind::Record(r) if txt(r.name) == "Monoid"))
                    .iter()
                    .map(String::from),
                    .map(|(n, _)| n.to_string());
                    .strip_prefix("`")
                    .unwrap();
                    [
                    ]
                    _ => {
                    add(*name, GlobalKind::Def, globals);
                    add(*name, GlobalKind::Set, globals);
                    assert_ref_tables_agree(&gr.ast);
                    file,
                    file: FileId(9),
                    fixity: None,
                    fixity: None,
                    for (k, (f, _)) in r.fields.iter().enumerate() {
                    for c in &d.cons {
                    for m in ms {
                    global: imported,
                    if fixities.contains_key(format!("◌{n}◌").as_str()) {
                    if let Some(g) = find(ms, name, txt) {
                    if let Some(name) = defines {
                    imported,
                    kind: GlobalKind::Def,
                    labels,
                    let rec = add(r.name, GlobalKind::Record, globals);
                    let sort = add(d.name, GlobalKind::Sort, globals);
                    matches!(e.kind, GlobalKind::Field { .. }) && e.name == s.text(n.field)
                    name: n.clone(),
                    old, k,
                    own: Default::default(),
                    passes: Default::default(),
                    public: true,
                    row,
                    show_with(&globals, &src, &fiber.ast, clauses_of(fiber)[0].body, &ix),
                    show_with(&globals, &src, &monoid.ast, assoc, &ix),
                    site: Site {
                    Some(n) if !imported.contains(&n) => imported.push(n),
                    span: crate::span::Span::at(0),
                    span: s.span(tok),
                    spelling: format!("i{k}"),
                    unfold: true,
                    unreachable!()
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    } else {
                    },
                "_ ".repeat(10 * n)
                "`B` is not in scope: `ar`'s signature binds it, but a signature's names do not reach the clauses; bind it on the left of the clause, at its place among the arguments, `ar … {B = B} … = …`"
                "`lib.Nope.x` is not in scope; no module is found by the path `lib.Nope`: "
                "`{head}` is applied to arguments in a pattern, but {why} (a pattern is made of constructors, variables and `_`){more}"
                "`{name}` is not in scope: it was read as one name; if the `+` in it belongs to the operator in scope, write `{write}`"
                "abbrev f : {{{n} : Type 0}} → {n} → {n}\nf x = x\nabbrev g : Type 0 → Type 0\ng A = f {{{n} = Type 0}} A\n"
                "abbrev pub {n} : Type 1\n{n} = Type 0\nabbrev pub «use» : Type 1\n«use» = {n}\n"
                "imports" => 4 * 10 * n as u64,
                "lib.A.T", "lib.B.U", "lib.C.V", "lib.E.W", "lib.F.x", "lib.G.y",
                "lib.A.T", "lib.B.U", "lib.E.V", "lib.F.e", "lib.C.c", "lib.D.d",
                "many name parts" => (n as u64 / 10 + 8) * (n as u64 / 40 + 8),
                "pub record R : Type 1 where\n  pub {n} : Type 0\nabbrev pub «use» : R → Type 0\n«use» r = r.{n}\n"
                "{declared}abbrev f : ℕ → ℕ\nf x = x where\n  infixl 7 ◌⊕◌\n  ◌⊕◌ : ℕ → ℕ → ℕ\n  zero ⊕ x = x\n  suc y ⊕ x = {both}\n"
                "{declared}abbrev f : ℕ → ℕ\nf x = {both} where\n  infixl 7 ◌⊕◌\n  ◌⊕◌ : ℕ → ℕ → ℕ\n  ◌⊕◌ = λ a b. b\n"
                "{head}abbrev f : N\nf = λ {}. z {sequences}\n",
                "{ite}{}infix 0 if◌\nabbrev if◌ : ℕ → ℕ\nif◌ = λ a. a\n{used}",
                "{module}"
                "{NAT}abbrev ar : {signature}\nar n {{B = B}} b = B\n"
                "{record}mod _ (M : R) where\n  open M use ◌⊕◌\n  abbrev f : ℕ → ℕ\n  f x = {both}\n"
                "{src}\n{errs:?}"
                "{what}: {} walks were charged {} steps, over a text of {} tokens and {} bytes",
                && !e.contains("this fixity names"),
                && !errs[0].contains("→"),
                && e.ends_with(&format!(
                &cst,
                &mut globals,
                &src,
                &toks,
                ))
                ))
                )) && e.ends_with(&format!(
                );
                );
                );
                );
                );
                );
                );
                .collect();
                .contains(&format!(" (note: at {at}, {name}")),
                .expect("scopes");
                .filter(|r| r.occurrence == Span::new(from, from + len)))
                .finding()
                .iter()
                .map(|a| a.map_or("□".into(), |a| show(g, src, ast, a)))
                .to_string()
                // a bare part of a known library operator means the operator is what is missing
                // does, in order (the two tables `Ast::children` and `Ast::graft` rely on)
                // every arena of the page: `Tm::map_refs` visits exactly what `for_each_ref`
                // pin a few trees from the page: a field operator under binders, a Σ body
                // the names the page assumes: a short, known list
                // under A, ε, _·_, x, y, z: _·_ is #3, x y z are #2 #1 #0
                _ => 4 * src.len() as u64,
                _ => {}
                add,
                antt_terms::StackBudget::UNLIMITED,
                ArgPat::Explicit(Pat::Anon(_)),
                ArgPat::Explicit(Pat::Hyp(..))
                assert!(groups.len() > 40, "{} groups", groups.len());
                assert_eq!(
                assert_eq!(
                assert_eq!(
                assert_eq!(
                assert_eq!(
                assert_eq!(
                assert_eq!(
                assert_eq!((&*spelled(&item), hidden), ("it", is_hidden), "{src}")
                assoc: crate::cst::Assoc::Left,
                assoc: crate::cst::Assoc::Non,
                assoc: crate::cst::Assoc::Non,
                assoc: crate::cst::Assoc::Right,
                assoc: crate::cst::Assoc::Right,
                e.starts_with(&format!(
                errs.first().is_some_and(|e| e.starts_with(&refusal)),
                false => GlobalKind::Def,
                FieldOpened {
                file: FileId(7),
                file: FileId(7),
                file: FileId(9),
                file: FileId(9),
                FileId(0),
                first_name_is_the_last,
                fixity: fixities.get(n.as_str()).copied(),
                fixity: None,
                for gr in &groups {
                FurtherOfADottedName::MayBeAWholePath { path } => Some((**path).clone()),
                global,
                global: *g,
                globals.push(GlobalEntry {
                imported.sort();
                item,
                kept.map(|(k, e)| (k, e.module.as_str())),
                kind,
                kind,
                kind: GlobalKind::Def,
                last_name,
                last_name_is_taken,
                LAST_SCOPED.set(Some(toks.clone()));
                let assoc = r.fields.iter().find(|(n, _)| txt(*n) == "assoc").unwrap().1;
                let at = (globals.entries.iter()).rposition(|e| {
                let fiber = fun(&groups, "Fiber", &txt);
                let ix = indices_of_groups(&src, &groups, &globals);
                let labels = Vec::new();
                let monoid = groups
                let msg = e.message.finding();
                let name = msg
                let name = name.map(|n| {
                let row = at.map(|at| GlobalId(at as u32));
                let ScopedKind::Record(r) = &monoid.kind else {
                let txt = |t: TokIx| toks.text(&src, t).to_string();
                level: 1,
                level: 1,
                level: 30,
                level: 4,
                level: 7,
                listed.push(path);
                match name {
                name: "i".into(),
                name: name.into(),
                name: s.text(tok).to_string(),
                op("◌else◌")
                other => panic!("{other:?}"),
                out.insert((at.start, at.end, id.place().expect("a written binder")), k)
                own: Default::default(),
                own: Default::default(),
                passes: Default::default(),
                passes: Default::default(),
                path,
                public: true,
                public: true,
                return;
                s.import(Import {
                s.ops_walked_in_all <= bound && walks.contains(&s.ops_walks),
                s.ops_walked_in_all,
                s.ops_walks,
                ScopedKind::Data(d) => {
                ScopedKind::Function { name, .. } => {
                ScopedKind::Function { name: n, .. } if txt(*n) == name => return Some(g),
                ScopedKind::Mutual(ms) => {
                ScopedKind::Mutual(ms) => {
                ScopedKind::Open { defines, .. } => {
                ScopedKind::Record(r) => {
                ScopedKind::Ruleset { name, .. } => {
                site,
                site: Site {
                site: Site {
                span: crate::span::Span::at(0),
                span: crate::span::Span::new(0, 1),
                span: crate::span::Span::new(0, 1),
                span: Span::at(0),
                spelling: "t".into(),
                spelling: n.clone(),
                src.len()
                toks.len(),
                true => GlobalKind::Con { sort },
                unfold: true,
                unfold: true,
                walked.map(|(k, e)| (k, e.module.as_str())),
                }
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
                });
                });
                },
                },
                };
               \x20   of-the-outer : Type 0 → Type 1\n    of-the-outer = lib.Own.f\n\n\
               \x20 constructor-in-its-block : Type 1\n  constructor-in-its-block = lib.Own.N.z\n\n\
               \x20 data N : Type 0 where\n    z : N\n\n\
               \x20 derived-in-its-block : Type 1\n  derived-in-its-block = lib.Own.N.no_confusion\n\n\
               \x20 f : Type 1\n  f = Type 0\n\n\
               \x20 in-its-block : Type 0 → Type 1\n  in-its-block = lib.Own.f\n\n\
               \x20 mod _ (B : Type 0) where\n    g : Type 1\n    g = Type 0\n\n\
               \x20 of-the-closed-inner : Type 0 → Type 0 → Type 1\n  of-the-closed-inner = lib.Own.g\n\n\
               \x20 of-the-file : Type 1\n  of-the-file = lib.Own.top\n\n\
               \x20 projection-in-its-block : Type 1\n  projection-in-its-block = lib.Own.R.p\n\n\
               \x20 record R : Type 0 where\n    p : A\n\n\
               \x20 ruleset S = (f)\n\n\
               \x20 ruleset T = (lib.Own.S)\n\n\
               after-its-block : Type 0 → Type 1\nafter-its-block = lib.Own.f\n\n\
               at-the-top : Type 1\nat-the-top = lib.Own.top\n\n\
               derived-after-its-block : Type 1\nderived-after-its-block = lib.Own.N.no_confusion\n\n\
               mod _ (A : Type 0) where\n\
               mod _ (C : Type 0) where\n  in-another-block : Type 0 → Type 1\n  in-another-block = lib.Own.f\n";
               projection-after-its-block : Type 1\nprojection-after-its-block = lib.Own.R.p\n\n\
             before `run`; if a variable `σ` was meant, write `(σ)` for an existing one, or give a new one another name",
             before `run`; if a variable `σ` was meant, write `(σ)` for an existing one, or give a new one another name",
             one before `run`; if a variable `σ` was meant, write `(σ)` for an existing one, or give a new one another name",
             {RULE}: rename it"
            !part.is_empty() && part == name,
            !said(declaration).1.contains("did you mean"),
            "  data D (op : ℕ) : Type 0 where\n    d : D\n",
            "  mod _ (op : A → A) where\n    abbrev thrice : A → A\n    thrice x = op x\n",
            "  mod _ {A : Type 0} (y : A) where\n    abbrev k : A\n    k = y\n",
            "  record M : Type 0 where\n    op : A → A → A\n",
            "  record R (A : Type 0) : Type 1 where\n    el : A\n",
            "((◌>>=◌ #0) (λ1 #1))",
            "((◌>>=◌ #0) (λ1 ((◌>>◌ (suc #0)) ((◌>>=◌ [◌+◌ #0 #1]) (λ1 [◌+◌ #0 #1])))))",
            "((◌>>=◌ #0) (λ1 ((◌>>◌ (suc #0)) ((◌>>=◌ [◌+◌ #0 #1]) (λ1 [◌+◌ #0 #1])))))",
            "((◌>>=◌ #0) (λ1 (suc ((◌>>=◌ #0) (λ1 [◌+◌ #0 #1])))))",
            "((◌>>=◌ ((◌>>=◌ #0) (λ1 #0))) (λ1 #0))",
            "((◌>>=◌ (suc #0)) (λ1 #0))",
            "(Ext {} {} {}faces)",
            "(suc ((◌>>=◌ #0) (λ1 #0)))",
            "(λ1 (λ1 (λ1 #2)))",
            "10: the name `◌do◌` has the part `do`, which is a reserved word (it opens a `do` block); \
            "1:30",
            "1:30",
            "2:1",
            "; if it is from a goal, it may be an outer `n` that a nearer one hides: bind the one at 20:11 under another name, then read the goal again",
            "[if◌then◌else◌ #0 #0 (λ1 #0)]",
            "[◌>>=◌ #0 (λ1 [◌>>=◌ [◌+◌ #0 #0] (λ1 #0)])]",
            "[◌>>=◌ [◌+◌ #0 #0] (λ1 #0)]",
            "`_]` is not in scope: it was read as one name; to write `]` itself beside a `_`, put a space between them"
            "`_]` is one name",
            "`_]` is one name",
            "`d` is not a constructor, nor declared `pattern abbrev`",
            "`d` is not a constructor, nor declared `pattern abbrev`",
            "`h` is not in scope inside a `where` block of a function of its `mutual` block"
            "`max◌len`? An argument place is written `◌`: a `_` in a name marks nothing",
            "`n` is not in scope: `ex`'s signature binds it, but a signature's names do not reach the clauses; use what the left of the clause writes for that argument"
            "`pick_k`? A `◌` marks an argument place, so `pick◌k` is another name",
            "`sF` is not in scope inside a `where` block of a function of its `mutual` block"
            "`x` is applied to arguments in a pattern, but no constructor `x` is in scope (a pattern is made of constructors, variables and `_`)"
            "`ℓ` is a level parameter here, in scope already: nothing binds it again (a clause does not repeat its signature's level parameters on the left of `=`), and a term variable needs another name"
            "`⊕` is a name part of `◌⊕◌`, which is not in scope inside its own `where` block"
            "`◌⊛◌`'s clauses stand apart from this signature, after `D`'s declaration"
            "`⟨i` is not in scope: `⟨i⟩ t` and `⟨i j⟩ t` are how antt's core text format writes"
            "a block's",
            "a data type, a record and a mutual block",
            "a long name part",
            "a module parameter",
            "a mutual block with a line of its own, of which nothing is resolved",
            "a parameter over a block's",
            "a pending member",
            "a probe's contents, up to the first refusal, which here is that of the first path: the second is listed once the first has its table",
            "a term",
            "a where block's over a block's",
            "a where block's pending member over a block's",
            "abbrev f : Type 0 → Type 0\nf n = go n where\n  go : Type 0 → Type 0\n  go m = m\n\nabbrev g : Type 0 → Type 0\ng n = {body}\n"
            "abbrev f : ℕ → ℕ\nf n = p n where\n  p : ℕ → ℕ\n  p k = q k\n  q : ℕ → ℕ\n  q k = k\n"
            "abbrev pub {declared} : Type 1\n{declared} = Type 0\nabbrev pub «use» : Type 1\n«use» = {used}\n"
            "abbrev suc-le10 : ℕ\nsuc-le10 = zero\nabbrev t : ℕ\nt = suc-le103\n",
            "abbrev t : ℕ → ℕ\nt counter = countre\n",
            "abbrev t : ℕ → ℕ\nt counter' = counter\n",
            "abbrev t : ℕ → ℕ\nt pick_k = pickK\n",
            "abbrev t : ℕ\nt = nothing-like-it\n",
            "an open line, and what uses its names",
            "an opened field",
            "an operand is missing before `+`: `σ` is the first name part of `σ◌run`, which wants \
            "an operand is missing here: `σ` is the first name part of `σ◌run`, which wants one \
            "an operand is missing here: `σ` is the first name part of `σ◌run`, which wants one \
            "an unfolding line, and the body below it",
            "behind the keyword",
            "binders with no name",
            "binders, a let and a where block",
            "c",
            "counter",
            "countre",
            "data D : lib.A.T where\n  c : lib.B.U → D\n\nrecord R : Type 1 where\n  f : lib.C.V\n\nmutual\n  a : lib.E.W\n  a = b lib.F.x\n  b : Type 1\n  b = lib.G.y\n",
            "data own : Type 0 where\n  c : own\n\nt : Type 1 → Type 1\nt lib = lib.f own.c\n",
            "data P : Type 0 where\n  pair : ℕ → ℕ → P\nabbrev fst : P → ℕ\nfst = elim [ pair x x ↦ x ]\n"
            "do suc (← m)",
            "do x ← m ; suc do y ← x ; y + x",
            "do x ← m ; suc x ; y ← x + m ; y + x",
            "do\n    _ ← m\n    m",
            "do\n    m ← suc m\n    m",
            "do\n    x ← do\n      y ← m\n      y\n    x",
            "do\n    x ← m\n    suc x\n    y ← x + m\n    y + x",
            "expected `run` to continue `σ◌run` begun here; if a variable `σ` was meant, write `(σ)` for an existing one, or give a new one another name",
            "f (d m) = z",
            "f : lib.A.T → Type 1\nf (lib.B.c x) = lib.C.g x\nf lib.B.d = lib.E.y\n",
            "f : lib.A.T → Type 1\nf = λ x. elim x [ lib.B.c y ↦ lib.C.g y | lib.B.d ↦ lib.E.z ]\n",
            "f : Type 1 → Type 1\nf a__b = lib.A.x\n",
            "f n = elim n [ z ↦ z | d m ↦ z ]",
            "f n = elim n [ z ↦ z | succ m ↦ z ]",
            "h : Type 1\nunfolding lib.X.DD.p lib.Y.q\nh = unfold lib.Z.r in lib.D.y\n",
            "if m then m else (λ a. a)",
            "if m then m else λ a. a",
            "infix 4 ◌←◌\nabbrev ◌←◌ : ℕ → ℕ → ℕ\na ← b = a\n",
            "infix 9 tr◌\nabbrev tr◌ : ℕ → ℕ\ntr◌ n = n\nabbrev t : ℕ\nt = tr zero\n".to_string(),
            "infixl 20 ◌o{k}◌\nabbrev ◌o{k}◌ : N → N → N\n◌o{k}◌ = λ x y. x\n\nabbrev u{k} : N\nu{k} = z o{k} z\n\n"
            "infixl 6 ◌+◌\nabbrev ◌+◌ : Type 0 → Type 0 → Type 0\n◌+◌ a b = a\n\nabbrev f : Type 0 → Type 0\nf n = {body}\n"
            "infixl 6 ◌-◌\nabbrev ◌-◌ : Type 0 → Type 0 → Type 0\n◌-◌ a b = a\n\nabbrev one : Type 1\none = Type 0\n\nabbrev f : Type 0 → Type 0\nf n = {body}\n"
            "infixr 2 ◌↦◌\n◌↦◌ : Type 0 → Type 0 → Type 0\nA ↦ B = A\n",
            "it : Type 1\nit = Type 0\n\nt : Type 1 → Type 1\nt it = lib.Own.it\n",
            "it : Type 1\nit = Type 0\n\nt : Type 1\nt = lib.Own.it\n"
            "it : Type 1\nit = Type 0\n\nt : Type 1\nt = lib.Own.it\n",
            "k n = elim n [ z ↦ z | s m ↦ _]\n",
            "k n = elim n [ z ↦ z | s m ↦ _]\nj = z\n",
            "lib",
            "lib.lib",
            "lib.Nope",
            "lib.Nope",
            "m + m >>= (λ a. a)",
            "m + m >>= λ a. a",
            "m >>= (λ a. a + a >>= (λ b. b))",
            "m >>= λ a. a + a >>= λ b. b",
            "many name parts",
            "max_len",
            "max◌len",
            "mod _ (m : record {{ ◌⊕◌ : ℕ → ℕ → ℕ }}) where\n{fixity}  open m use ◌⊕◌\n\n  abbrev q : ℕ\n  q = zero ⊕ zero\n"
            "no constructor `succ` is in scope",
            "node {i}: {tm:?}"
            "Nope : Type 1\nNope = Type 0\n\nt : Type 1\nt = lib.Nope.x\n",
            "Nope",
            "Nope",
            "nothing was read since the walk at the file's end"
            "nothing-like-it",
            "open lib.P.r use f\n\nt : Type 1\nt = lib.Q.g f\n",
            "operator-named binders nested",
            "p's type in {:?}",
            "pick_k",
            "pickK",
            "pick◌k",
            "q's type in {:?}",
            "suc (◌>>=◌ m (λ (x : ℕ). x))",
            "suc do\n    (x : ℕ) ← m\n    x",
            "suc-le103",
            "t : (x : lib.A.T) → lib.B.U\nt = λ x. let y = lib.C.c in g lib.D.d\n  where\n    g : lib.E.V\n    g = lib.F.e\n",
            "t : lib.A.T\nt = lib.B.f lib.C.x (lib.D.g nope lib.E.y)\n",
            "t : Type 1 → Type 1\nt lib = package.lib.A.x\n",
            "t : Type 1\nt = lib.lib.x\n",
            "t : Type 1\nt = lib.Nope.x\n",
            "t : Type 1\nt = lib.Own.later\n\nlater : Type 1\nlater = Type 0\n"
            "t : Type 1\nt = {! lib.A.x lib.B.y !}\n\nu : Type 1\nu = lib.C.z\n",
            "the cases of an elim",
            "the head of a pattern, and the clauses below it",
            "the name `◌↦◌` has the part",
            "this data declaration's parameter",
            "this inner block's parameter",
            "this inner block's parameter",
            "this record's field",
            "this record's parameter",
            "under a nearer binding of its first name a dotted name is no path",
            "unfoldable abbrev mutual\n  unfolding lib.Y.q\n  a : lib.A.T\n  a = lib.B.x\n",
            "what is refused in a pattern is a plain name",
            "{body}: {errs:?}"
            "{body}: {e}"
            "{clause}"
            "{clause}: {errs:?}"
            "{declaration}"
            "{found}; if it is from a goal, it may be the `{binder}` that `t`'s signature binds, shown so because `{binder}` means something else there: bind it on the left of the clause, `t {{{binder} = {written}}} … = …`; or it is one that a pattern or a λ passes over: name it there"
            "{found}no module is found by the path `lib.Nope`: a path begins with a `mod` child of this module, with a module that a `use` line brings, or with the name of this file's library or of a library that it declares as a dependency, and goes down by `mod` lines"
            "{fx}: {e}"
            "{n : ℕ} → ℕ → ℕ\nt zero = n\n  where\n    n : ℕ\n    n = zero\nt (suc m) = n'",
            "{n : ℕ} → ℕ\nt = u\n  where\n    u : {n : ℕ} → ℕ\n    u = n'",
            "{n : ℕ} → ℕ\nt {n} = λ n. n'",
            "{NAT}\nabbrev mutual\n  data T : Type 0 where\n    c : T\n    d : T → T\n  f : T → ℕ\n  f x = go x where\n    go : T → ℕ\n    go c = zero\n    go (d t) = {body}\n  h : T → ℕ\n  h t = zero\n"
            "{NAT}\nabbrev mutual\n  f : T → T\n  f c = c\n  data T : Type 0 where\n    c : T\n"
            "{NAT}abbrev idL {{ℓ}} : {{A : Type ℓ}} → A → A\nidL x = x\nabbrev useL {{ℓ}} : {{A : Type ℓ}} → A → A\nuseL x = idL {{ℓ}} x\n"
            "{NAT}abbrev one : (n : ℕ) → ℕ\none k = k\nabbrev two : ℕ\ntwo = n\n"
            "{NAT}infixl 20 ◌!\nabbrev ◌! : ℕ → ℕ\nn ! = n\nabbrev u : ℕ → ℕ → ℕ\n{clause}\n"
            "{opre}{fx}    cube : A → A\n    cube x = x · x · x\n"
            "{plus}record R : Type 0 where\n  one : N\nmod _ (r : R) where\n  open r use one as +\n  abbrev u : N\n  u = {used}\n"
            "{src}"
            "{src}\n{}",
            "{tail}: {e}"
            "{what}: the part {part:?}, the name {name:?}"
            "λ a (b : ℕ) c. a",
            "λ a. (λ (b : ℕ). λ c. a)",
            "◌>>=◌ (suc m) (λ m. m)",
            "◌>>=◌ (◌>>=◌ m (λ y. y)) (λ x. x)",
            "◌>>=◌ m (λ _. m)",
            "◌>>=◌ m (λ x. suc (◌>>=◌ x (λ y. y + x)))",
            "◌>>=◌ m (λ x. ◌>>◌ (suc x) (◌>>=◌ (x + m) (λ y. y + x)))",
            "◌>>=◌ m (λ x. ◌>>◌ (suc x) (◌>>=◌ (x + m) (λ y. y + x)))",
            "◌∙◌",
            "◌≃◌",
            "◌≡◌",
            "◌⊎◌",
            && !e.contains("this fixity names"),
            && e.contains("reaches as far right as it can, so parenthesize the λ"),
            && errs[0].ends_with(arrow),
            &[
            &[
            &["lib.A.T", "lib.B.c", "lib.C.g", "lib.B.d", "lib.E.y"],
            &["lib.A.T", "lib.B.c", "lib.C.g", "lib.B.d", "lib.E.z"],
            &["lib.A.T", "lib.B.f", "lib.C.x", "lib.D.g", "lib.E.y"][..],
            &["lib.A.x", "lib.C.z"],
            &["lib.A.x"],
            &["lib.P.r", "lib.Q.g"],
            &["lib.X.DD.p", "lib.Y.q", "lib.Z.r", "lib.D.y"],
            &["lib.Y.q", "lib.A.T", "lib.B.x"],
            &["package.lib.A.x"],
            &[],
            &[BlockBinds],
            &[LocalBinds, LocalBinds],
            &[LocalBinds],
            &[LocalLeaves, LocalLeaves],
            &[LocalLeaves],
            &cst,
            &cst,
            &cst,
            &mut globals,
            &mut globals,
            &mut globals,
            &src,
            &src,
            &toks,
            &toks,
            &toks,
            (Err(e), _) => Err(e.message.finding()),
            (Finding::NothingBeforeTheDotIsInScope { what }, []) => match &what.further {
            (Finding::NotInScope { .. }, []) => None,
            (Finding::NotInScope { .. }, [Added::OfAWholePath { path }]) => Some((**path).clone()),
            (Ok(_), None) => Ok(()),
            (Ok(_), Some(e)) => Err(e),
            (Ok(_), Some(e)) => Err(e.message.finding()),
            (r, _) => r,
            (res.iter()
            )
            ))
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
            )],
            ..spelling("x")
            ..table("P", false)
            .all(|w| w[0].occurrence.start <= w[1].occurrence.start)
            .any(|e| e.contains("an `open` cannot stand in a `mutual` block")),
            .any(|e| e.contains(&format!(". If `⁇` or `‼`{IF_A_VARIABLE}`◌⁇◌‼`"))),
            .any(|e| e.contains(&format!(". If `⁇` or `‼`{IF_A_VARIABLE}`◌⁇◌‼◌⁇◌`"))),
            .any(|r| r.kind == ResKind::Sort && r.occurrence == r.site.span)
            .collect()
            .collect();
            .collect();
            .contains("`f` is declared but not defined")
            .contains("`f` is not in scope")
            .contains("a `use` line stands at the top of its file")
            .contains("already declared")
            .contains("already declared")
            .contains("already declared")
            .contains("an operand is missing at the end")
            .contains("fresh name")
            .contains("has the part `in`, which is a reserved word")
            .contains("is a name part of an operator in scope")
            .contains("is not an operator name")
            .contains("name part")
            .contains("parenthesize")
            .contains("stands under")
            .count(),
            .ends_with("if the signs in it are the operators in scope, write `n + n + 1`")
            .ends_with("names the module: add `use lib.lib`, and write `lib.x`"),
            .ends_with("names the module; `Nope` means something else here, so choose a name that is free here, say `X`: add `use lib.Nope as X`, and write `X.x` or the path as it stands"),
            .ends_with("only if a `use` line of this file names the module: add `use lib.Nope`, and write `Nope.x` or the path as it stands"),
            .ends_with("this module's own path cannot stand in a term: `it` is declared in this module, but here another `it` hides it (a variable, a `where`-bound function or a name that an `open` line brings): give that one another name, and write `it`"),
            .expect("scopes");
            .expect("the file goes on");
            .file(&cst.file, &mut FakeSession { file: FileId(0) })
            .filter(|r| r.occurrence == Span::new(from, from + len)))
            .filter(|r| r.site.span == site("◌>>◌") && r.occurrence != r.site.span)
            .get(&(at.start, at.end, id.place().expect("a written binder")))
            .is_empty()
            .is_empty()
            .iter()
            .join(" / "),
            .map(|(_, id)| *id)
            .map(|n| {
            .map(|r| r.site)
            .map_or("#?".to_string(), |k| format!("#{k}")),
            .named("lib.Own")
            .reading_on();
            .to_string()
            .to_string()
            .to_string()
            .unwrap_or_else(|e| panic!("{what}: {}", e.message.finding()));
            .with_mentioned(Vec::new())
            // (Each walk except the last two is paid for by the items read after it, and an item is at
            // least a byte. A walk costs a few steps per byte of the names in scope, except the name
            // of many parts, charged its length once per part, and the imports, which are no text.)
            [
            [
            [format!(
            ]
            ]
            ],
            ],
            _ => None,
            a.all_of(t);
            a.named(t, "x");
            add: &mut dyn FnMut(TokIx, GlobalKind, &mut GlobalTable) -> GlobalId,
            antt_terms::StackBudget::UNLIMITED,
            antt_terms::StackBudget::UNLIMITED,
            antt_terms::StackBudget::UNLIMITED,
            ArgPat::Explicit(Pat::Con { .. }),
            ArgPat::Explicit(Pat::Hyp(..))
            asked_if_left_out: ["x".to_string()].into(),
            assert!(
            assert!(
            assert!(s.errors.is_empty(), "{what}: {:?}", s.errors.first());
            assert_eq!(
            assert_eq!(heads, listed);
            assert_eq!(scope_errs(&src), [""; 0], "{src}");
            assert_eq!(whole, AskedOfView::default());
            beside_a_child: Vec::new(),
            block_in: 0,
            cases[1].pats.as_slice(),
            contents: Some(_), ..
            dims.len(),
            e.contains("`←` is also a name in scope here"),
            e.contains("is a parameter of an enclosing `mod _` block")
            e.contains("is a parameter of an enclosing `mod _` block") && e.contains(what),
            e.message
            e.message.finding()
            e.starts_with("this clause follows the signature of `u` but does not define it")
            Err(e) => {
            errs.iter().any(|e| {
            errs[0].starts_with("expected `⌝` to continue `⌜◌⌝` begun here")
            false => "`(← e)` is no term here",
            false => ("", ""),
            false => ("d", "; a constructor that it hides is written `T.c`"),
            false => p.names,
            false => Vec::new(),
            false,
            false,
            false,
            false,
            false,
            false,
            false,
            FIELDS_OPENED.set(Some(names.iter().map(field).collect()));
            file: FileId(0),
            file: FileId(7),
            file: FileId(9),
            file: FileId(9),
            file: FileId(9),
            FileId(0),
            FileId(0),
            FileId(0),
            Fixity {
            Fixity {
            Fixity {
            Fixity {
            fixity: None,
            fixity: None,
            fixity: Some(Fixity {
            for k in 0..if what == "imports" { 10 * n } else { 0 } {
            format!(
            format!(
            format!(
            format!(
            format!(
            format!(
            format!(
            format!(
            format!(
            format!("({} {{={}}})", show(g, src, ast, *f), show(g, src, ast, *a))
            format!("({} {})", show(g, src, ast, *f), show(g, src, ast, *a))
            format!("({} {})", show(g, src, ast, *of), toks.text(src, *field))
            format!("(× {})", cs.join(" "))
            format!("(Π {} {})", ds.join(" "), show(g, src, ast, *c))
            format!("[{} {}]", head(op), args.join(" "))
            format!("abbrev f : ({name} : Type 0) → Type 0\nf a = a\n"),
            format!("abbrev f : ({n} : Type 0) → {n} → {n}\nf a b = b\n"),
            format!("abbrev f : Type 0 → Type 0\nf = λ {name}. {name}\n"),
            format!("abbrev f : Type 0 → Type 0\nf = λ {n}. {n}\n"),
            format!("abbrev f : Type 0 → Type 0\nf {name} = {name}\n"),
            format!("abbrev f : Type 0 → Type 0\nf {n} = {n}\n"),
            format!("abbrev f : Type 1\nf = g where\n  {name} : Type 1\n  {name} = Type 0\n"),
            format!("abbrev f : Type 1\nf = let {name} = Type 0 in {name}\n"),
            format!("abbrev f : Type 1\nf = let {n} = Type 0 in {n}\n"),
            format!("abbrev f : Type 1\nf = {n} where\n  {n} : Type 1\n  {n} = Type 0\n"),
            format!("abbrev f {{{name}}} : Type 1\nf = Type 0\n"),
            format!("abbrev f {{{n}}} : Type ({n} + 1)\nf = Type {n}\n"),
            format!("abbrev {name} : Type 1\n{name} = Type 0\n"),
            format!("data D ({name} : Type 0) : Type 0 where\n"),
            format!("data D ({n} : Type 0) : Type 0 where\n  c : {n} → D {n}\n"),
            format!("data D : Type 0 where\n  {name} : D\n"),
            format!("data {name} : Type 0 where\n"),
            format!("infixl 7 ◌⊕◌\nabbrev ◌⊕◌ : ℕ → ℕ → ℕ\nzero ⊕ x = x\nsuc y ⊕ x = {both}\n"),
            format!("mod _ ({name} : Type 0) where\n  abbrev f : Type 1\n  f = Type 0\n"),
            format!("mod _ ({n} : Type 0) where\n  abbrev f : Type 0\n  f = {n}\n"),
            format!("mod _ (◌⊕◌ : ℕ → ℕ → ℕ) where\n{in_block}"),
            format!("pub data D : Type 0 where\n  {n} : D\nabbrev pub «use» : D\n«use» = {n}\n"),
            format!("pub data {n} : Type 0 where\nabbrev pub «use» : Type 1\n«use» = {n} → {n}\n"),
            format!("record R : Type 1 where\n  {name} : Type 0\n"),
            format!("record {name} : Type 0 where\n"),
            format!("record {n} : Type 0 where\n"),
            format!("{declared}abbrev f : ℕ → ℕ\nf x = {both}\n"),
            format!("{declared}mod _ (◌⊕◌ : ℕ → ℕ → ℕ) where\n{in_block}"),
            format!("{head}abbrev _{long}_ : N\n_{long}_ = z\n\n{uses}"),
            format!("{head}abbrev f : N\nf = {nested}z{}\n", ")".repeat(n)),
            format!("{head}{many}_ : N\n{many}_ = z\n\n{uses}"),
            format!("{mark}{}.{:?}", g.get(it.sort).name, it.which)
            format!("{tm:?}").matches("TmRef(").count(),
            fs.len()
            g: &Scoped,
            global,
            global: imported,
            global: imported,
            globals.push(GlobalEntry {
            globals: &mut GlobalTable,
            gr.declared_names()
            gr.declared_names()
            hidden: Default::default(),
            id
            identity: String::new(),
            if !listed.contains(&path) {
            if let Some(old) =
            kind,
            kind: GlobalKind::Def,
            kind: GlobalKind::Def,
            kind: GlobalKind::Def,
            l.get(g);
            left_by(&|l| assert_eq!(l.is_namespace(g), is_one)),
            let (toks, cst) = parse_file(&src, antt_terms::StackBudget::UNLIMITED).expect("parses");
            let args: Vec<String> = args
            let bound = OPS_CHECK_SHARE * src.len() as u64 + 2 * unpaid;
            let cs: Vec<String> = bs.iter().map(|b| show(g, src, ast, b.ty)).collect();
            let ds: Vec<String> = bs.iter().map(|b| show(g, src, ast, b.ty)).collect();
            let e = GlobalEntry {
            let errs = scope_errs(&src);
            let escaped = body.replace("(← m)", "(«←» m)");
            let field = |n: &OpenedName| {
            let heads: Vec<OpenedFrom> = g.opened.iter().map(|o| o.head.clone()).collect();
            let id = globals.push(e);
            let imported = globals.push(GlobalEntry {
            let kept = named.of_module(module);
            let mark = if it.from_outside { "^" } else { "" };
            let mut globals = GlobalTable::default();
            let mut s = Scoper::new(
            let site = Site {
            let unpaid = match what {
            let walked = named.sorted().find(|(_, e)| e.module == module);
            let walks = 3..=toks.len() as u64 / 32;
            match &g.kind {
            match &g.kind {
            match a_constructor {
            module: module.into(),
            modules: Default::default(),
            name: "◌⊕◌".into(),
            name: "◌⊕◌".into(),
            name: format!("x{k}"),
            name: name.into(),
            names: Default::default(),
            namespaces: Default::default(),
            nat_zero,
            nat_zero,
            None => found.clone(),
            None => {}
            None,
            None,
            None,
            None,
            Ok(groups) => {
            other => panic!("{other:?}"),
            other => panic!("{src}: {other:?}"),
            other => panic!("{src}: {other:?}"),
            other => panic!("{src}: {other:?}"),
            out.push((tok, id));
            outer,
            outer,
            own: Default::default(),
            own: Default::default(),
            own: Default::default(),
            panic!("no matter: {message}")
            panic!("{}", show(&g, &src, &gr.ast, ty))
            panic!("{}", show(&g, &src, &gr.ast, z))
            passes: Default::default(),
            passes: Default::default(),
            passes: Default::default(),
            public
            public: true,
            public: true,
            public: true,
            reach: Default::default(),
            rows(&[g])
            run_together(body),
            s = s.with_mentioned(Vec::new());
            s.errors[0].message.finding(),
            s.errors[0].message.to_string(),
            s.file(&cst.file, &mut FakeSession { file: FileId(0) })
            s.import(Import {
            s.import(Import {
            s.ops_walks, walks,
            scope(&text(&escaped)).unwrap_or_else(|e| panic!("{escaped}: {e}"));
            scope_errs(&format!(
            scope_errs(&format!("{data}abbrev f : N → N\n{clause}\n")),
            scope_errs(&format!("{NAT}abbrev ar : {signature}\nar n b = B\n")),
            Scoper::new(&src, &toks, &cst, FileId(0), &mut globals, stack).telling_what_it_brings();
            sealed: Default::default(),
            seen.len(),
            show(g, src, ast, *a),
            site,
            site: Site {
            site: Site {
            site: Site {
            Some("counter"),
            Some("counter'"),
            Some("pick_k"),
            Some("X"),
            Some((names.iter().map(|n| (txt(n.field), txt(n.name)))).collect::<Vec<_>>())
            Some(_) => moved += 1,
            Some(guess) => format!("{found}; did you mean `{guess}`?"),
            Some(was) if was.module == module => again += 1,
            Some(WholePath::OfNoModule { path }) => assert_eq!(spelled(&path), "lib.Nope", "{src}"),
            Some(WholePath::OfTheModuleAtHand { item, hidden }) => {
            Some(WholePath::WantsALine {
            span: crate::span::Span::at(0),
            span: crate::span::Span::at(0),
            span: crate::span::Span::at(0),
            span: crate::span::Span::new(0, 1),
            spelling: "◌⊕◌".into(),
            spelling: "◌⊕◌".into(),
            spelling: format!("i{k}"),
            src += &format!("  g{g} : Type 1\n  g{g} = Type 0\n");
            src,
            syntax: vec!["⟦◌⟧".into()],
            syntax: Vec::new(),
            taken_at: Default::default(),
            takes: Default::default(),
            the_panic_of(|| after_a_file(&[&[LocalBinds], &[LocalLeaves, Listed(key)]], false));
            Tm::Head(h) => Some(h),
            told(true, src).starts_with(
            true => "a nested action `(← t)` runs just before the statement",
            true => (" (◌·◌ : Type 0)", "  infixl 7 ◌·◌\n"),
            true => ("succ", ""),
            true => format!("package.{}", p.names),
            true => vec![OpenedFrom::Parameter(PARAMS as u32)],
            true,
            true,
            true,
            true,
            true,
            unfold: true,
            unfold: true,
            unfold: true,
            unreachable!()
            whole: false,
            z = *zz;
            zeros(gr, 0),
            zeros(gr, 1),
            {
            |body: &str| format!("{NAT}\n{OPS}{named}\nabbrev t : ℕ → 𝕀 → ℕ\nt m i = {body}\n");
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
            }) => {
            }),
            }),
            });
            });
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
            };
            };
            };
            };
         0 means the search is not counted, and over {a_search_each} means more than one full search for each group"
         abbrev if◌then : ℕ → ℕ\nif n then = n\nabbrev suc-le : ℕ\nsuc-le = zero\n"
         abbrev k2 : ℕ → ℕ → ℕ\nk2 σ n = n\nabbrev u2 : ℕ\nu2 = suc σ + zero\n"
        !e.message.finding().contains("has the part"),
        !errs.is_empty() && !errs.iter().any(|e| e.contains(IF_A_VARIABLE)),
        !errs.is_empty() && !errs.iter().any(|e| e.contains(IF_A_VARIABLE)),
        "    data T : Type 0 where\n      infixr 6 ◌·◌\n      t : T\n",
        "    infixr 6 ◌·◌\n",
        "    infixr 6 ◌·◌\n",
        "((λ1 ((#0 #1) (λ1 #0))) #0)"
        "((◌>>=◌ #0) (λ1 ((◌>>=◌ #1) (λ1 #0))))"
        "(Ext 1 ~S¹ 2faces)"
        "(n : ℕ) → {B : Type 0} → B → Type 0",
        "(suc [~◌+◌ #1 #0])"
        "(× A [◌≈◌ [#2 #0 #1] #0])"
        "(λ («←» : 𝕀). [ (← = 0 ∧ i = 1) ↦ m ]) i",
        "(λ («←» : 𝕀). [ (← = 0) ↦ m ]) i",
        "(λ «←». (←)) m",
        "(λ «←». ←.0) (m, m)",
        "(λ1 (#1 (#1 #0)))"
        "(λ1 [#2 #1 #0])"
        "(← m)",
        "[(#1 ◌·◌) #0 #1.f]"
        "[◌+◌ #0 #0]"
        "[◌+◌ #0.f (fst #0)]"
        "[◌∷◌ #2 [~◌++◌ #1 #0]]"
        "[◌∷◌ #3 #0]"
        "`⟨i⟩` is not in scope: `⟨i⟩ t` and `⟨i j⟩ t` are how antt's core text format writes an abstraction over dimensions; in a source file they are `λ i. t` and `λ i j. t`"
        "`⟨n` is not in scope: it was read as one name; if the `⟨` in it belongs to the operator in scope, write `⟨ n`"
        "abbrev A : Type 0\nA = ?\nabbrev B : A → Type 0\nB = ?\nabbrev f : (p : (x : A) × B x) → B x\nf = ?\n",
        "abbrev A : Type 0\nA = ?\nabbrev B : A → Type 0\nB = ?\ninfixr 1 ◌⊎◌\nabbrev ◌⊎◌ : Type 0 → Type 0 → Type 0\n◌⊎◌ = ?\nabbrev k : (x : A) × B x ⊎ B x\nk = ?\n",
        "abbrev B : N → N\nB = λ a. a\nabbrev f : N → N\nf = λ max. max\n",
        "abbrev f : (B : N) → (max : N) → N\nf a b = b\n",
        "abbrev f : N → N → N\nf = λ B. λ max. max\n",
        "abbrev f : N → N → N\nf B max = max\n",
        "abbrev f : N\nf = let B = z in let max = z in max\n",
        "abbrev f : Type 0\nf = (B : N) × (max : N) × N\n",
        "abbrev f : {B : N} → {max : N} → N\nf = z\n",
        "abbrev idw {ℓ} : {A : Type ℓ} → A → A\nidw a = go a\n  where\n    go : A → A\n    go x = x\n",
        "abbrev idw {ℓ} : {A : Type ℓ} → A → Type ℓ\nidw a = A\n",
        "abbrev latter : ℕ\nlatter = zero\nabbrev t : ℕ\nt = later\nabbrev later : ℕ\nlater = zero\n",
        "abbrev prop : ℕ\nprop = zero\nabbrev t : ℕ\nt = Prop\n",
        "another name is not mentioned"
        "antt's list of operators in scope disagrees with the names in scope about `◌⊕◌⊖◌`; found by the full check before an expression"
        "antt's list of operators in scope is missing `◌⊗◌`, which is in scope; found by the full check at the end of the file"
        "data D (B : N) (max : N) : Type 0 where\n",
        "do elim (suc (← m)) as (λ a. ℕ) [ zero ↦ m | suc a ↦ a ]",
        "do elim (← m) as (λ a. ℕ → ℕ) [ zero ↦ suc | suc a ↦ suc ] (← m)",
        "do suc (([ i = 0 ]) → (← m))",
        "do suc ((a : ℕ) × (ℕ → (← m)))",
        "do suc ((a : ℕ) × (← m))",
        "do suc ((a : ℕ) → (← m))",
        "do suc ((a : ℕ) → ℕ → (← m))",
        "do suc ((ℕ → (← m)) → (← m))",
        "do suc ((← m) → ℕ → suc (← m))",
        "do suc ((← m) → ℕ)",
        "do suc ([ i = 0 ] → (← m))",
        "do suc ([ i = 0 ] → ℕ → (← m))",
        "do suc (coe 0 1 (i. (← m)) m)",
        "do suc (coe 0 1 (j. ℕ) (← m))",
        "do suc (elim (← m) [ zero ↦ (← m) | suc a ↦ a ])",
        "do suc (elim (← m) [ zero ↦ m | suc a ↦ a ])",
        "do suc (elim (← m) as (λ a. (← m)) [ zero ↦ m | suc a ↦ a ])",
        "do suc (elim [ zero ↦ (← m) | suc a ↦ a ])",
        "do suc (elim m [ zero ↦ (← m) | suc a ↦ a ])",
        "do suc (elim m as (λ a. (← m)) [ zero ↦ m | suc a ↦ a ])",
        "do suc (hcom 0 1 m [ i = 0 ↦ j. (← m) ])",
        "do suc (let a = m in (← m))",
        "do suc (record { a : (← m) })",
        "do suc (unfold shut in (← m))",
        "do suc ({a : ℕ} → (← m))",
        "do suc (λ a. (← m))",
        "do suc (ℕ → (a : ℕ) → (← m))",
        "do suc (ℕ → (← m))",
        "do suc (ℕ → [ i = 0 ] → (← m))",
        "do suc (ℕ → do suc (← m))",
        "do suc (ℕ → elim (← m) [ zero ↦ m | suc a ↦ a ])",
        "do suc (ℕ → {a : ℕ} → (← m))",
        "do suc (ℕ → λ a. (← m))",
        "do suc [ i = 0 ↦ (← m) ]",
        "do suc λ a. (← m)",
        "do ℕ → (← m)",
        "do\n    let a : (← m) = m\n    a",
        "mod _ (B : N) (max : N) where\n  abbrev f : N\n  f = max\n",
        "nothing was read since the walk at the file's end"
        "record R (B : N) (max : N) : Type 0 where\n",
        "record S : Type 1 where\n  P : ℕ → Type 0\n  ◌⊗◌ : ℕ → ℕ → ℕ\n  e : P (zero ⊗ zero)\n",
        "suc (← m)",
        "t : Type 1\nt = unfold lib.Nope.x in Type 0\n",
        "t : Type 1\nt = unfold lib.Nope.x in Type 0\n",
        "t : Type 1\nunfolding lib.Nope.x\nt = Type 0\n",
        "t : Type 1\nunfolding lib.Nope.x\nt = Type 0\n",
        "use Prim.Axiom as ◌+◌\n",
        "x",
        "{:?}",
        "{:?}",
        "{:?}",
        "{:?}",
        "{:?}",
        "{errors:?}"
        "{errs:?}"
        "{errs:?}"
        "{errs:?}"
        "{errs:?}"
        "{errs:?}"
        "{errs:?}"
        "{errs:?}"
        "{errs:?}"
        "{errs:?}"
        "{errs:?}"
        "{errs:?}"
        "{errs:?}"
        "{errs:?}"
        "{errs:?}"
        "{errs:?}"
        "{errs:?}"
        "{errs:?}"
        "{errs:?}"
        "{errs:?}"
        "{errs:?}"
        "{errs:?}"
        "{errs:?}"
        "{e}"
        "{e}"
        "{e}"
        "{e}"
        "{e}"
        "{e}"
        "{e}"
        "{e}"
        "{e}"
        "{e}"
        "{e}"
        "{e}"
        "{e}"
        "{found}"
        "{GROUPS} groups in a block of {PARAMS} parameters and then an operator compared {found} parameters in all to find the operator's place: \
        "{GROUPS} groups in a block of {PARAMS} parameters, none of them an operator, list no parameter, so they should compare none"
        "{NAT}\nabbrev double : ℕ → ℕ\ndouble x = x + x\n\nabbrev twice : (ℕ → ℕ) → ℕ → ℕ\ntwice f = λ x. f (f x)\n"
        "{NAT}\nabbrev if◌then◌else◌ : ℕ → ℕ → ℕ → ℕ\nif◌then◌else◌ c t e = t\nabbrev then : ℕ\nthen = zero\nabbrev g : ℕ\ng = (then)\n"
        "{NAT}\nabbrev IsZ : ℕ → Type 0\nIsZ n = ℕ\n\nmod _ (p : IsZ zero) (q : IsZ (suc zero)) where\n  abbrev early : ℕ\n  early = zero\n  data D : Type 0 where\n    zero : D\n  abbrev late : D\n  late = zero\n  mod _ (r : D) where\n    abbrev inner : D\n    inner = zero\n"
        "{NAT}\ninfixl 1 ◌>>=◌\nabbrev ◌>>=◌ : ℕ → (ℕ → ℕ) → ℕ\nm >>= f = f m\n\ninfix 0 if◌then◌else◌\nabbrev if◌then◌else◌ : ℕ → ℕ → (ℕ → ℕ) → ℕ\nif◌then◌else◌ c t e = t\n\ninfix 8 -◌\nabbrev -◌ : (ℕ → ℕ) → ℕ\n-◌ f = zero\n"
        "{NAT}\nmod _ (A : Type 0) (a : A) where\n  infixl 7 ◌·◌\n  abbrev pub ◌·◌ : A → A → A\n  x · y = a\n  abbrev pub const : ℕ → A\n  const n = go n where\n    go : ℕ → A\n    go zero = a · a\n    go (suc k) = go k\n\ntwice : (A : Type 0) → A → A\ntwice A v = v · v\n\npub record R : Type 0 where\n  infix 4 ◌≈◌\n  pub fst : ℕ\n  pub ◌≈◌ : ℕ → ℕ → Type 0\n  pub law : fst ≈ fst\n\nabbrev pub proj : R → ℕ\nproj r = r.fst + R.fst r\n"
        "{NAT}\nmod _ (A : Type 0) (op : A → A → A) where\n  abbrev twice : A → A\n  twice x = op x x\n"
        "{NAT}\nmod _ (A : Type 0) (◌·◌ : A → A → A) where\n  infixl 7 ◌·◌\n  abbrev f : A → A\n  f x = x · x where\n    infixr 6 ◌·◌\n    ◌·◌ : A → A → A\n    a · b = b\n"
        "{NAT}\nmod _ (A : Type 0) (◌·◌ : A → A → A) where\n  infixl 7 ◌·◌\n  abbrev sq : A → A\n  sq x = x · x\n  mod _ (◌·◌ : A → A → A) where\n"
        "{NAT}\nmutual\n  data Even : Type 0 where\n    ezero : Even\n    esuc : Odd → Even\n  data Odd : Type 0 where\n    osuc : Even → Odd\n\nabbrev mutual\n  ev : ℕ → ℕ\n  ev zero = zero\n  ev (suc n) = od n\n  od : ℕ → ℕ\n  od zero = zero\n  od (suc n) = ev n\n\ndata S¹ : Type 0 where\n  base : S¹\n  loop : (i : 𝕀) → S¹ [ i = 0 ↦ base | i = 1 ↦ base ]\n"
        "{NAT}\npub record R : Type 0 where\n  pub u : ℕ\n\nmutual\n  open M use u as v\n  w : ℕ\n  w = zero\n\nlast : ℕ\nlast = nowhere\n"
        "{NAT}\nrecord Ops : Type 0 where\n  op : ℕ → ℕ → ℕ\n\nabbrev mk : (ℕ → ℕ → ℕ) → Ops\nmk f = record {{ op = f }}\n\nmod _ (m : ℕ → ℕ → ℕ) where\n  open mk ◌⋆◌ use op as ◌⋆◌\n\n  abbrev keep : ℕ → ℕ → ℕ\n  keep = m\n\nlast : ℕ\nlast = nowhere\n"
        "{NAT}\nrecord R (x : ℕ) : Type 0 where\n  x : ℕ\n"
        "{NAT}\nrecord R : Type 0 where\n  infixl 7 ◌·◌\n  u : ℕ\n  ◌·◌ : ℕ → ℕ → ℕ\n\nmod _ (M N : R) where\n  open N use ◌·◌, u as e\n  abbrev f : ℕ → ℕ\n  f x = x · e\n  abbrev T : Type 0\n  T = e · e × (b : ℕ) × ℕ\n"
        "{NAT}abbrev f : ℕ → ℕ\nabbrev g : ℕ → ℕ\ng x = suc x\nf x = g (g x)\n"
        "{NAT}abbrev f : ℕ → ℕ\nf zero = zero\nf (suc n) = go n\n  where\n    go : ℕ → ℕ\n    go x = f x\n      where\n        f : ℕ → ℕ\n        f y = y\n"
        "{NAT}abbrev f : ℕ\nabbrev g : ℕ\ng = zero\nabbrev f : ℕ\nf = zero\n"
        "{NAT}abbrev f : ℕ\ninfixl 7 ◌⊛◌\nabbrev ◌⊛◌ : ℕ → ℕ → ℕ\nf ⊛ y = y\n"
        "{NAT}abbrev h◌1 : ℕ\nh◌1 = zero\nabbrev k : ℕ → ℕ\nk h = suc h\n"
        "{NAT}abbrev idL {{ℓ}} : {{A : Type ℓ}} → A → A\nidL {{ℓ}} x = x\n"
        "{NAT}abbrev le-trans : ℕ\nle-trans = zero\nabbrev cast-left : ℕ\ncast-left = zero\nabbrev cost-left : ℕ\ncost-left = zero\n\
        "{NAT}abbrev out : (n : ℕ) → ℕ\nout k = go k\n  where\n    go : (n : ℕ) → ℕ\n    go m = n\n"
        "{NAT}abbrev tF : ℕ → ℕ\ntF zero = zero\ntF (suc n) = h zero\n  where\n    h : ℕ → ℕ\n    h m = k m\n      where\n        k : ℕ → ℕ\n        k j = suc (tF n)\n"
        "{NAT}abbrev tF : ℕ → ℕ\ntF zero = zero\ntF (suc n) = h zero\n  where\n    h : ℕ → ℕ\n    h m = suc (tF n)\n"
        "{NAT}abbrev tF : ℕ → ℕ\ntF zero = zero\ntF (suc n) = h zero\n  where\n    h : ℕ → ℕ\n    h m = suc (tG n)\n"
        "{NAT}abbrev tw : (A : ℕ) → {{A : Type 0}} → A → Type 0\ntw n a = A\n"
        "{NAT}abbrev σ◌run : ℕ\nσ◌run = zero\nabbrev k : ℕ → ℕ\nk σ = suc zero\nabbrev u : ℕ\nu = suc σ\n\
        "{NAT}infixl 20 u◌\nabbrev u◌ : ℕ → ℕ\nu n = n\nabbrev u : ℕ → ℕ\nu x = x\n"
        "{NAT}infixl 20 ◌!\nmutual\n  ◌! : ℕ → ℕ\n  n ! = n\n  u : ℕ → ℕ → ℕ\n  u ! = zero\n"
        "{NAT}infixl 20 ◌⁇◌‼\nabbrev ◌⁇◌‼ : ℕ → ℕ → ℕ\nn ⁇ m ‼ = n\nabbrev u : ℕ → ℕ\nu ⁇ x ‼ = x\n"
        "{NAT}infixl 20 ◌⁇◌‼◌⁇◌\nabbrev ◌⁇◌‼◌⁇◌ : ℕ → ℕ → ℕ → ℕ → ℕ\nn ⁇ m ‼ k ⁇ l = n\nabbrev u : ℕ → ℕ\nu ⁇ x ‼ y ⁇ z = x\n"
        "{NAT}infixl 6 ◌⊕◌\nabbrev ◌⊕◌ : ℕ → ℕ → ℕ\nzero ⊕ m = m\nsuc n ⊕ m = h zero\n  where\n    h : ℕ → ℕ\n    h k = suc (n ⊕ k)\n"
        "{NAT}infixl 7 ◌⊕◌\nabbrev ◌⊕◌ : ℕ → ℕ → ℕ\nzero ⊕ x = x\nsuc y ⊕ x = (λ ◌⊕◌. (x ⊕ x)) y\n"
        "{NAT}infixl 7 ◌⊛◌\nabbrev ◌⊛◌ : ℕ → ℕ → ℕ\nabbrev g : ℕ → ℕ\ng x = suc x\nx ⊛ y = y\n"
        "{NAT}infixl 7 ◌⊛◌\nabbrev ◌⊛◌ : ℕ → ℕ → ℕ\ndata D : Type 0 where\n  d : D\nx ⊛ y = y\n"
        "{NAT}mutual\n  data T : Type 0 where\n    t : F → T\n  data F : Type 0 where\n    nil : F\n    cons : T → F → F\nabbrev mutual\n  sT : T → ℕ\n  sT (t f) = h zero\n    where\n      h : ℕ → ℕ\n      h m = sF f\n  sF : F → ℕ\n  sF nil = zero\n  sF (cons x f) = sT x\n"
        "{NAT}mutual\n  data T : Type 0 where\n    t : F → T\n  data F : Type 0 where\n    nil : F\n    cons : T → F → F\nabbrev mutual\n  sT : T → ℕ\n  sT (t f) = sF f\n    where\n      sF : F → ℕ\n      sF x = zero\n  sF : F → ℕ\n  sF nil = zero\n  sF (cons x f) = sT x\n"
        "{NAT}{declared}abbrev T : ℕ → Type 0\nT x = ⌈ x ⌉ × (⌈◌⌉ : ℕ → ℕ) × ⌈ x ⌉ + ⌈◌⌉ x\n"
        "{NAT}{LIST}\nabbrev length : {{A : Type 0}} → List A → ℕ\nlength = elim [ [] ↦ zero | _ ∷ (_ → n) ↦ suc n ]\n\nabbrev heads : {{A : Type 0}} → List (List A) → List A\nheads ((x ∷ _) ∷ (xs → r)) = x ∷ r\nheads _ = []\n"
        "{NAT}{LIST}abbrev len : List ℕ → ℕ\nlen x ∷ xs = zero\n"
        "{nested:?}"
        "{pre}  f : (op : A → A) → A → A\n  f g x = g x\n  h : A → A\n  h = λ op. op\n  p : A → A\n  p A = A\n\nmod _ (op : ℕ) where\n  q : ℕ\n  q = op\n"
        "{pre}\nabbrev t : ℕ → ℕ\nt m = if λ a. a then m else m\n"
        "{refused}"
        "{res:?}"
        "{res:?}"
        "{said}"
        "{}",
        "{}",
        "{}",
        "{}",
        "{}",
        "ℕ → {B : Type 0} → B → Type 0",
        &[
        &[&[BlockBinds][..], &[IndexForgets]][..],
        &[&[IndexInvents]],
        &cst,
        &cst,
        &cst,
        &cst,
        &cst,
        &cst,
        &cst,
        &ModuleExports {
        &mut globals,
        &mut globals,
        &mut globals,
        &mut globals,
        &mut globals,
        &mut globals,
        &mut globals,
        &mut self,
        &src,
        &src,
        &toks,
        &toks,
        &toks,
        &toks,
        &toks,
        &toks,
        &toks,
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
        ("", "(λ «←». do suc (← m)) suc"),
        ("- λ a. a", "- (λ a. a)", "[-◌ (λ1 #0)]"),
        (":: (one x)", "no constructor `one`"),
        (":: x x", "bound twice"),
        ("[◌]", "[", "a reserved word"),
        ("a", 9),
        ("a", 9),
        ("abbrev t : (n : ℕ) → ℕ\nt m = n'\n", "n'", None),
        ("abbrev t : (n : ℕ) → ℕ\nt n = n'\n", "n'", None),
        ("abbrev t : ℕ → ℕ\nt n' = n''\n", "n''", None),
        ("abbrev t : ℕ → ℕ\nt pick_k = pick_k'\n", "pick_k'", None),
        ("abbrev t : ℕ → ℕ\nt xs = xz\n", "xz", None),
        ("abbrev t : ℕ\nt = cist-left\n", "cist-left", None),
        ("abbrev t : ℕ\nt = ifThen\n", "ifThen", None),
        ("abbrev t : ℕ\nt = le-trans3\n", "le-trans3", None),
        ("abbrev t : ℕ\nt = leTrans\n", "leTrans", Some("le-trans")),
        ("abbrev t : ℕ\nt = suc-lt\n", "suc-lt", Some("suc-le")),
        ("abbrev t : ℕ\nt = zero'\n", "zero'", None),
        ("abbrev t : ℕ\nt = zreo\n", "zreo", Some("zero")),
        ("abbrev ← : ℕ → ℕ\n← n = n\n", "do suc (← m)"),
        ("abbrev ← : ℕ → ℕ\n← n = n\n", "suc (← m)"),
        ("after-its-block", "f"),
        ("an import", format!("abbrev f : ℕ → ℕ\nf x = {both}\n")),
        ("and◌elim◌left", "elim", "a reserved word"),
        ("at-the-top", "top"),
        ("b", 7),
        ("b", 7),
        ("constructor-in-its-block", "z"),
        ("derived-after-its-block", "N.NoConfusionFn"),
        ("derived-in-its-block", "^N.NoConfusionFn"),
        ("do m", "m", "#0"),
        ("f (succ m) = z", "no constructor `succ` is in scope"),
        ("imports", format!("{head}{uses}")),
        ("in-another-block", "f"),
        ("in-its-block", "^f"),
        ("k = λ_. zero\n", "1:5", "`λ_` is one name"),
        ("m + λ a. a", "m + (λ a. a)", "[◌+◌ #0 (λ1 #0)]"),
        ("m", 1),
        ("m", 1),
        ("m", 3),
        ("m", 3),
        ("m", 4),
        ("m", 4),
        ("members of a group", format!("{head}mutual\n{group}")),
        ("mm", 2),
        ("mm", 2),
        ("n +n", "+n", "+ n"),
        ("n", "n'"),
        ("n", "n''"),
        ("n", "n3"),
        ("n+ n", "n+", "n +"),
        ("n+n", "n+n", "n + n"),
        ("n10", "n103"),
        ("names of a block", records),
        ("of-the-closed-inner", "^g"),
        ("of-the-file", "top"),
        ("of-the-outer", "^f"),
        ("open◌", "open", "a reserved word"),
        ("operators declared", format!("{head}{declared}")),
        ("operators that share a part", format!("{head}{sharing}")),
        ("pick_k", "pick_k'"),
        ("projection-after-its-block", "p"),
        ("projection-in-its-block", "^p"),
        ("suc λ a. a", "suc (λ a. a)", "(suc (λ1 #0))"),
        ("u ! + x = x", "`+`"),
        ("u ! = zero", "`!`"),
        ("u x ! = x", "`!`"),
        ("x◌1", "1", "a numeral"),
        ("z", 0),
        ("z", 0),
        ("{n : ℕ} → ℕ → ((n : ℕ) → ℕ)\nt m _ = n'", ""),
        ("{n : ℕ} → ℕ → {n : ℕ} → ℕ\nt m = n'", ""),
        ("{n : ℕ} → ℕ\nt = n'", another),
        ("{n : ℕ} → ℕ\nt {n} = n'", another),
        ("«x»◌0", "has the part `0`, which is a numeral"),
        ("«x»◌in", "has the part `in`, which is a reserved word"),
        ("◌>>=◌ m λ a. a", "◌>>=◌ m (λ a. a)", "((◌>>=◌ #0) (λ1 #0))"),
        ("◌?a◌", "?a", "a hole"),
        ("◌↦◌", "↦", "a reserved word"),
        ("◌≃[◌]◌", "]", "a reserved word"),
        (1..=a_search_each).contains(&found),
        (format!("{cons}f (big n) = n\n"), true),
        (format!("{cons}f (n ⊕ big m) = n\n"), true),
        (format!("{cons}f (n ⊕ d) = n\n"), false),
        (format!("{cons}f (zero ⊕ d) = zero\n"), true),
        (format!("{ite}{used}"), false),
        (format!("{ite}{}{used}", op("if◌else◌")), true),
        (format!("{ite}{}{used}", op("◌else◌")), false),
        (res.iter()
        (res.iter())
        (res.iter()).any(|r| r.occurrence.start == arrow && r.site.span == site("◌>>=◌")),
        (s.file(&cst.file, &mut FakeSession { file: FileId(0) }))
        (state >> 16) % n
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
        ) {
        ))
        ))
        ))
        ))
        )),
        ));
        ));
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
        );
        );
        );
        );
        );
        );
        );
        );
        ..alone.clone()
        ..Default::default()
        ..Default::default()
        ..Default::default()
        .collect()
        .collect();
        .contains("`q` is not in scope")
        .contains("bound twice")
        .count();
        .ends_with("this module's own path cannot stand in a term: `it` is declared in this module: write `it`"),
        .entries
        .expect("scopes");
        .expect("scopes");
        .expect("the set");
        .file(&cst.file, &mut sess)
        .file(&cst.file, &mut sess)
        .filter(|r| r.kind == ResKind::OperatorPart && r.site.span == plus_site)
        .filter_map(|k| match set.ast.get(TmRef(k)) {
        .find(|e| e.name == "◌+◌")
        .find(|g| matches!(&g.kind, ScopedKind::Ruleset { name, .. } if txt(*name) == "T"))
        .is_empty()
        .is_ok()
        .iter()
        .iter()
        .join(" / ")
        .join(" / ")
        .map(|r| r.site.span.start as usize)
        .map_err(|e| format!("{}: {}", e.span.start, e.message.finding()))?;
        .named("lib.Own")
        .site
        .span;
        .starts_with("`lib.Own.later`: no `later` is declared above this line in this module"),
        .unwrap()
        .unwrap_or_else(|e| panic!("{}", e.message.finding()));
        .unwrap_or_else(|e| panic!("{}", e.render(&src)));
        .with_mentioned(Vec::new());
        // (a base that itself ends in a digit: `suc-le103` may be the display's `suc-le10` with the suffix 3)
        // (a group's scope error does not stop the file: it is recorded)
        // (Also refused in a hole `{! … !}`, where the refusal is the probe's and stops nothing, and in a tactic's call: tests/rw_list.rs.)
        // (an explicit argument of the signature is written by the clause: nothing is said of a goal)
        // (antt's display tells a variable by a suffix from the very name that means something else at the place: the name without the suffix is no guess)
        // (each once, at its first reading: an `open` line that is refused is walked once more when its names are entered)
        // (suc zero): one application deeper
        // (the forms of the test below, which refuses the last four written bare)
        // (the other way round it is one)
        // (the prelude's `tr`)
        // (without this the file's operators are never gathered, and no parameter is listed)
        // a block inside a block
        // a group's scope error no longer stops the file; for this loop the first recorded one is
        // a right side does not see what its own statement binds
        // a tighter operator before it, which a looser PREFIX operator there could not follow
        // and both against the node itself: every reference it holds, however nested
        // as another keyword's argument
        // every place that declares or binds: a function, a data type, a constructor, a record, a
        // field, a `where` function, a level parameter; a λ's, a Π's, a `let`'s and a pattern's
        // in a case or a motive of an `elim` whose scrutinee holds one too
        // in the type of a `let` statement
        // on one line: a `;` is a new line, and an inner block takes the rest
        // outside any block
        // so is the scrutinee of an `elim`
        // the file's error (it names the next missing library name)
        // under an arrow that binds nothing, and then under something that binds or assumes
        // under what assumes
        // under what binds
        // variable, a data and a module parameter
        // … and an action after an `elim` in one sequence is lifted as one before it is
        // ℕ's `zero` alone — before and after `data D` declared its own
        0,
        1, // its own clause's head
        [
        [
        [
        [
        [
        [""; 0]
        ["`_+_` is a name part of an operator in scope and cannot be bound here; rename it"]
        ["`count◌0` is not in scope"]
        ["`len` is not in scope"]
        ["`max_len` is not in scope"]
        ["`max◌len` is not in scope"]
        ["`n` is not in scope"]
        ["`n` is not in scope"]
        ["`zzz` is not in scope"]
        ["`×_prop` is not in scope"]
        ["an operand is missing before `+`"]
        [(Span::new(3, 4), sibling)]
        [format!("`_+_` {old} `◌+◌`")]
        [format!("`⊕` {old} `◌⊕◌`")]
        ]
        ]
        ]
        ]
        ]
        ]
        ] {
        ] {
        ],
        _ => None,
        a.for_what_only_a_refusal_tells(|| {
        a.named(t, "y");
        all.remove("M").map(|[public, whole]| {
        antt_terms::StackBudget::UNLIMITED,
        antt_terms::StackBudget::UNLIMITED,
        antt_terms::StackBudget::UNLIMITED,
        antt_terms::StackBudget::UNLIMITED,
        antt_terms::StackBudget::UNLIMITED,
        antt_terms::StackBudget::UNLIMITED,
        antt_terms::StackBudget::UNLIMITED,
        antt_terms::StackBudget::UNLIMITED,
        antt_terms::with_large_stack(move |_| {
        ask(&asked, &t);
        asked.taken().remove("M"),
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
        assert!(all.keys().all(|module| module == "M"), "{all:?}");
        assert!(e.contains(told), "{body}: {e}");
        assert!(e.contains(why), "{name}: {e}");
        assert!(e.starts_with(&format!("{at}:")), "{body}: {e}");
        assert!(m.contains("`t` is ambiguous"), "{src}: {m}");
        assert!(nat(&src).contains("cannot stand in a pattern"), "{n}");
        assert!(s.errors.is_empty(), "{:?}", s.errors.first());
        assert!(s.errors.is_empty(), "{what}: {:?}", s.errors.first());
        assert!(said.contains(why), "{said}");
        assert!(said.has_members(t) && !said.has_members(plain));
        assert_eq!(
        assert_eq!(
        assert_eq!(
        assert_eq!(
        assert_eq!(
        assert_eq!(
        assert_eq!(
        assert_eq!(
        assert_eq!((said.is_some(), so), (refused, refused), "{text}{said:?}");
        assert_eq!((said.name(c), said.data_type_of(c)), ("c", Some(t)));
        assert_eq!(body(&both, plain), tree, "{plain}");
        assert_eq!(body(&both, sugar), tree, "{sugar}");
        assert_eq!(body(bare), body(parenthesized), "{bare}");
        assert_eq!(body(bare), tree, "{bare}");
        assert_eq!(body(name), tree, "{name}");
        assert_eq!(clause(&told(false, src)), None, "{src}");
        assert_eq!(errs.len(), 1, "{body}: {errs:?}");
        assert_eq!(found, filtered, "{spelling}");
        assert_eq!(gr.modules[0].1.len(), 2);
        assert_eq!(groups.len(), GROUPS);
        assert_eq!(part[0].file == FileId(9), what == "an import", "{what}");
        assert_eq!(paths(src), listed, "{what}:\n{src}");
        assert_eq!(s.errors.len(), 1, "{declaration}");
        assert_eq!(said(&declaration), (found, whole), "{written}");
        assert_eq!(said(&declaration), (found, whole), "{written}");
        assert_eq!(said(declaration), (found, whole), "{declaration}");
        assert_eq!(said, [format!("`::` {old} `◌::◌`")], "{pattern}");
        assert_eq!(said.data_type_of(plain), None);
        assert_eq!(scope_errs(&src), [""; 0], "{src}");
        assert_eq!(scope_errs(&src), [""; 0], "{src}");
        assert_eq!(scope_errs(&with("max_len")), [""; 0], "{text}");
        assert_eq!(scope_errs(&with("max◌len")), [taken], "{text}");
        assert_eq!(scope_errs(text), [braces], "{text}");
        assert_eq!(seen, rebuilt, "node {i}: {tm:?}");
        assert_eq!(show(&g, &src, &gr.ast, gr.modules[0].1[0].ty), "(IsZ zero)");
        assert_eq!(told(false, src), "`lib.Nope.x` is not in scope", "{src}");
        assert_eq!(whole, format!("{found}{advice}"), "{declaration}");
        assert_eq!(words, AT_ITS_SPELLING);
        assert_eq!(words, AT_ITS_SPELLING, "bound and not listed, {key:?}");
        assert_eq!(words, AT_ITS_SPELLING, "listed and not bound, {key:?}");
        assert_eq!(words, BY_THE_LAST_WALK);
        assert_ref_tables_agree(&gr.ast);
        ast.mentions(&[prev], &[sibling]),
        ast.mentions(&[prev], &[TokIx(8)]).is_empty(),
        beside_a_child: Vec::new(),
        block_in: 0,
        body(&both, "(λ ◌>>=◌. do\n    x ← m\n    x) m"),
        body(&both, "do\n    ◌>>=◌ ← m\n    y ← m\n    y"),
        cases[1].pats
        ClauseLhs::Alias => 0,
        ClauseLhs::Patterns { pats, .. } => pats.len(),
        compared(false),
        cs.clone()
        drop(s);
        e,
        e.contains("`◌⊕◌` is used as an operator but no fixity for it is in scope"),
        e.contains("a `where`-bound function needs a fresh name")
        e.contains("a nested action `(← e)` stands for `e >>= λ x. …` before its statement, and no `◌>>=◌` is in scope where this block stands"),
        e.contains("a parameter of an enclosing `mod _` block"),
        e.contains("an `open` or `use` line brought it without one: declare one among the declarations of that line's block (`infixl 20 ◌⊕◌`"),
        e.contains("name part")
        e.contains("no `◌>>=◌` is in scope where this block stands"),
        e.contains("no `◌>>◌` is in scope where this block stands"),
        e.contains("no fixity") && e.contains("declare one where it is declared (`infixl 20 ◌⊕◌`"),
        e.contains("this is not a pattern") && e.contains("`«←»`"),
        e.message.finding()
        e.starts_with(&format!("{}:", src.find("(← m)").unwrap())),
        e.starts_with(&format!("{}:", src.find("suc x\n").unwrap())),
        e.starts_with(&format!("{}:", src.find("x ← m").unwrap())),
        Err(e) => e,
        errors.map(|e| e.words()).collect::<Vec<_>>().join(" / ")
        errs,
        errs,
        errs.iter()
        errs.iter()
        errs.iter()
        errs.iter().any(|e| e.contains("`nowhere` is not in scope")),
        errs.iter().any(|e| e.contains("`nowhere` is not in scope")),
        errs.iter().any(|e| e.contains("`◌⋆◌` is not in scope")),
        errs.iter().any(|e| {
        errs[0]
        errs[0].contains("`f` is declared but not defined"),
        errs[0].contains("`f` is declared but not defined"),
        errs[0].contains("this clause follows the signature of `g` but does not define it"),
        errs[0].starts_with(
        errs[0].starts_with(
        errs[0].starts_with(
        errs[0].starts_with("`f` is a function this `where` block stands under"),
        errs[0].starts_with("`f`'s clauses stand apart from this signature, after `g`'s declaration: a definition's clauses go directly below its signature — move those declarations above it"),
        errs[0].starts_with("`sF` is already a member of the group being defined"),
        errs[0].starts_with("`tF` is not in scope inside its own `where` block"),
        errs[0].starts_with("`tF` is not in scope inside its own `where` block: a `where`-bound function is lifted out of the clause as a definition of its own over the clause's variables, so it cannot use `tF`"),
        errs[0].starts_with("expected `⌝` to continue `⌜◌⌝` begun here")
        errs[1]
        errs[1].starts_with("this is a clause of `f`, standing among `g`'s"),
        errs[1].starts_with("this is a clause of `◌⊛◌`, standing among `g`'s"),
        errs[1].starts_with("this is a clause of `◌⊛◌`, whose signature stands further up"),
        FIELDS_OPENED.take()
        file: FileId(0),
        file: FileId(9),
        file: FileId(9),
        FileId(0),
        FileId(0),
        FileId(0),
        FileId(0),
        FileId(0),
        FileId(0),
        FileId(0),
        fixity: None,
        fixity: None,
        fixity: None,
        fixity: None,
        fn walk(
        for (at, id, k) in crate::incr::key::GroupKey::indices(Toks::new(src, &toks), &name_of, gr)
        for (n, g) in imported.iter().zip(&prelude) {
        for g in &groups {
        for g in 0..GROUPS {
        for g in [plain, r, c, r] {
        for g in gs {
        for global in [one, sort] {
        for module in modules {
        for path in s.paths().into_iter().map(written) {
        for src in [
        for src in [
        for_the_help(a, t);
        format!(
        format!(
        format!(
        format!(
        format!(
        format!(
        format!("abbrev + : Type 1\n+ = Type 0\n{plus}abbrev u : Type 1\nu = {used}\n")
        found.contains("the file declares it further down"),
        fun(&groups, "early", &txt),
        fun(&groups, "inner", &txt),
        fun(&groups, "late", &txt),
        g: &Scoped,
        global: GlobalId(*id),
        global: s_,
        global: z,
        globals.push(GlobalEntry {
        globals: &mut GlobalTable,
        Head::Con(cs) => g.get(cs[0]).name.to_string(),
        Head::Derived(it) => {
        Head::FromOutside(id) => format!("^{}", g.get(*id).name),
        Head::Global(id, _) => g.get(*id).name.clone(),
        Head::Hole {
        Head::Hole { .. } => "?".into(),
        Head::Local(id) => ix
        Head::Opened { k } => format!("opened#{k}"),
        Head::Placeholder => "_".into(),
        Head::ProjOf { of, field } => {
        Head::Sibling(t) => format!("~{}", toks.text(src, *t)),
        Head::Where(t) => format!("W{}", toks.text(src, *t)),
        hidden: Default::default(),
        identity: String::new(),
        if !named.contains("◌←◌") {
        if let ScopedKind::Open { names, .. } = &g.kind {
        if let Tm::App(_, Arg::Explicit(zz)) = gr.ast.get(z) {
        if scanned {
        index,
        IndexForgetsUntold,
        inner.as_slice(),
        kind: GlobalKind::Con { sort },
        kind: GlobalKind::Con { sort },
        kind: GlobalKind::Def,
        kind: GlobalKind::Def,
        kind: GlobalKind::Sort,
        left_by(&|a, t| _ = a.behind_a_qualifier(t)),
        left_by(&|a, t| _ = a.if_hidden(t, "x")),
        left_by(&|a, t| _ = a.is_namespace(t, &row)),
        left_by(&|a, t| _ = a.module_named(t, &Unmarked::of("x"))),
        left_by(&|l| _ = l.for_words_and_the_editor().get(c)),
        left_by(&|l| assert!(l.whole_row(none).is_none())),
        left_by(&|l| assert_eq!(l.con_of(none, "c"), None)),
        left_by(&|l| assert_eq!(l.con_of(t, "c"), Some(c))),
        left_by(&|l| assert_eq!(l.field_of(none, "a"), None)),
        left_by(&|l| assert_eq!(l.field_of(other, "a"), Some(others))),
        left_by(&|l| assert_eq!(l.field_of(r, "b"), Some(b))),
        left_by(&|l| assert_eq!(l.field_of(r, "z"), None)),
        left_by(&|l| assert_eq!(l.fields_of(r), [a, b])),
        let (asked, t) = (Asked::default(), table("M", false));
        let (found, whole) = said(&format!("abbrev t : {declaration}\n"));
        let (groups, _, g) = scope(&src).unwrap_or_else(|e| panic!("{e}\n--- in: {body}"));
        let (groups, _, g) = scope(&src).unwrap_or_else(|e| panic!("{e}\n--- in: {line}"));
        let (head, more) = match why.contains("succ") {
        let (key, module) = (name(&mut below), modules[below(6) as usize]);
        let (operator, fixity) = match and_an_operator {
        let (toks, _) = parse_file(&src, antt_terms::StackBudget::UNLIMITED).unwrap();
        let (toks, _) = parse_file(&src, antt_terms::StackBudget::UNLIMITED).unwrap();
        let (toks, cst) = parse_file(&src, antt_terms::StackBudget::UNLIMITED).expect("parses");
        let (toks, cst) = parse_file(&src, antt_terms::StackBudget::UNLIMITED).expect("parses");
        let (toks, cst) = parse_file(&src, stack).expect("parses");
        let (toks, cst) = parse_file(src, antt_terms::StackBudget::UNLIMITED).expect("parses");
        let (toks, cst) = parse_file(src, antt_terms::StackBudget::UNLIMITED).unwrap();
        let (toks, cst) = parse_file(src, stack).expect("parses");
        let at = src.rfind("(← m)").unwrap();
        let at = src.rfind(both).expect("the two uses");
        let declaration = format!("abbrev t : {{{binder} : ℕ}} → ℕ\nt = λ {binder}. {written}\n");
        let declaration = format!("abbrev t : ℕ → ℕ\nt = λ {binder}. {written}\n");
        let e = parse_file(src, antt_terms::StackBudget::UNLIMITED).expect_err("does not parse");
        let e = scope_err(&format!(
        let e = scope_err(&format!("abbrev {name} : Type 1\n{name} = Type 0\n"));
        let e = scope_err(&format!("{pre}{tail}"));
        let e = scope_err(&src);
        let e = scope_err(&text(body));
        let errors = (report.decls.iter().flat_map(|d| d.errors.iter())).chain(&report.stopped);
        let errs = scope_errs(&format!(
        let errs = scope_errs(&format!("{pre}abbrev t : Type 0\nt = {body}\n"));
        let f = fun(&groups, name, &txt);
        let file = self.file;
        let filed = s.file(&cst.file, &mut FakeSession { file: FileId(0) });
        let filtered: Vec<u32> = (in_order.iter().filter(|(s, _)| *s == spelling))
        let found = format!("`{name}` is not in scope");
        let found = format!("`{written}` is not in scope");
        let found = format!("`{written}` is not in scope");
        let found: Vec<u32> = set.named(spelling).iter().map(|i| i.global.0).collect();
        let g = fun(&groups, name, &txt);
        let groups = s
        let imported = globals.push(GlobalEntry {
        let key = Unmarked::of(&key);
        let listed = match and_an_operator {
        let m = scoped(true, src).expect_err(src);
        let marks = LookedAt::default();
        let mut add = |tok: TokIx, kind: GlobalKind, globals: &mut GlobalTable| {
        let mut all = asked.taken();
        let mut globals = GlobalTable::default();
        let mut globals = GlobalTable::default();
        let mut globals = GlobalTable::default();
        let mut globals = GlobalTable::default();
        let mut globals = GlobalTable::default();
        let mut globals = GlobalTable::default();
        let mut globals = GlobalTable::default();
        let mut listed: Vec<String> = Vec::new();
        let mut out = Vec::new();
        let mut push = |name: &str, kind: GlobalKind| {
        let mut rebuilt = Vec::new();
        let mut s =
        let mut s = Scoper::new(
        let mut s = Scoper::new(
        let mut s = Scoper::new(
        let mut s = Scoper::new(&src, &toks, &cst, FileId(0), &mut globals, stack);
        let mut s = Scoper::new(src, &toks, &cst, FileId(0), &mut globals, stack)
        let mut s = Scoper::new(src, &toks, &cst, FileId(0), &mut globals, stack).named("lib.Own");
        let mut seen = Vec::new();
        let mut sess = FakeSession { file: FileId(0) };
        let mut sess = FakeSession { file: FileId(0) };
        let mut sess = FakeSession { file: FileId(0) };
        let mut src = format!("mod _ ({names} : Type 0){operator} where\n{fixity}");
        let mut z = *z;
        let n = 1 + below(3);
        let n = format!("«{name}»");
        let name = sites(at + "x ⊕ x + ".len(), "◌⊕◌".len());
        let names = names.join(" ");
        let names: Vec<String> = (0..PARAMS).map(|k| format!("a{k}")).collect();
        let one = push(
        let operator = if part == "`+`" { "`◌+◌`" } else { "`◌!`" };
        let part = sites(at + "x ".len(), "⊕".len());
        let parts: Vec<&str> = (0..n).map(|_| segments[below(3) as usize]).collect();
        let prelude: Vec<GlobalId> = imported
        let refusal = format!("the name `{name}` has the part `{part}`, which is {what}; {RULE}: ");
        let report = crate::session::check_file(&src, antt_terms::StackBudget::UNLIMITED);
        let res = s.finish();
        let result = match (result, s.errors.first().cloned()) {
        let result = s.file(&cst.file, &mut sess);
        let said = l.as_its_table_says();
        let said = scope(&format!("{NAT}{text}")).err();
        let said = scope_err(&format!("{list}u {sides} = z\n"));
        let said = scope_errs(&format!("{list}u ({pattern}) = z\n"));
        let ScopedKind::Function { ty, .. } = &f.kind else {
        let sites = |from: usize, len: usize| -> Vec<Site> {
        let so = (said.as_ref()).is_some_and(|e| e.contains("is both a name and a part"));
        let Some(Matter::Scope(finding)) = message.matter() else {
        let sort = push("M", GlobalKind::Sort);
        let src = format!(
        let src = format!(
        let src = format!("abbrev f : ℕ → ℕ\nf {n} = zero\n");
        let src = format!("{NAT}\n{OPS}\nabbrev t : ℕ → 𝕀 → ℕ\nt m i = {body}\n");
        let src = format!("{NAT}\n{OPS}\nabbrev t : ℕ → 𝕀 → ℕ\nt m i = {body}\n");
        let src = format!("{NAT}\n{OPS}\nabbrev t : ℕ → 𝕀 → ℕ\nt m i = {body}\n");
        let src = format!("{NAT}{text}");
        let src = format!("{odd}abbrev u : N\nu = {body}\n");
        let src = format!("{pre}\nabbrev t : ℕ → ℕ\nt m = {line}\n");
        let src = format!("{pre}{declaration}");
        let src = text(pre, body);
        let stack = antt_terms::StackBudget::UNLIMITED;
        let stack = antt_terms::StackBudget::UNLIMITED;
        let stack = antt_terms::StackBudget::UNLIMITED;
        let stack = antt_terms::StackBudget::UNLIMITED;
        let t = fun(&groups, "t", &txt);
        let t = fun(&groups, "t", &txt);
        let text =
        let tm = ast.get(TmRef(i as u32));
        let Tm::App(_, Arg::Explicit(z)) = gr.ast.get(ty) else {
        let Tm::Head(Head::Con(cs)) = gr.ast.get(z) else {
        let told = match body.starts_with("do") {
        let txt = |t: TokIx| toks.text(&src, t).to_string();
        let txt = |t: TokIx| toks.text(&src, t).to_string();
        let ty = gr.modules[0].1[k].ty;
        let whole = format!(
        let whole = format!("{found}; did you mean {guess}");
        let whole = match guess {
        let with = |binder: &str| format!("{n}{}", text.replace('B', binder));
        let words =
        let words = the_panic_of(|| after_a_file(&[&[BlockBinds, Unlisted(key)]], false));
        let words = the_panic_of(|| after_a_file(&[&[BlockBinds], &[fault]], true));
        let words = the_panic_of(|| after_a_file(rounds, false));
        let written = |p: PathRead| match p.rooted {
        lifted("n.in.go")
        lifted("n.where.go").replace("where", "in"),
        listed
        Listed(OpsKey::OtherRole),
        long.push(GlobalEntry {
        look(Looks::new(&table, &marks));
        Looks::new(&long, &marks).get(GlobalId(k));
        marks.rows()
        match (&**finding, message.added()) {
        match (filed, s.errors.first()) {
        match clause(&told(false, src)) {
        match clause(&told(false, src)) {
        match clause(&told(true, src)) {
        match named.get(&key) {
        match result {
        matches!(
        matches!(&errors[..], [one] if one.contains("`⊕`")),
        matches!(&pats[0], ArgPat::Explicit(Pat::Con { .. })),
        matches!(&pats[0], ArgPat::Explicit(Pat::Con { con: PatHead::Con(_), pats, .. }) if pats.len() == 2),
        matches!(&pats[0], ArgPat::Explicit(Pat::Con { pats, .. }) if pats.len() == 1),
        matches!(&pats[0], ArgPat::Explicit(Pat::Con { pats, .. }) if pats.len() == 1),
        module: module.into(),
        modules: Default::default(),
        name: "d".into(),
        name: "i".into(),
        name: "M".into(),
        name: "s".into(),
        name: "z".into(),
        named.enter(&key, table(module));
        names: Default::default(),
        namespaces: Default::default(),
        nat(
        nat(
        nat("abbrev F : Type 0\nF = ℕ\nmod _ (A : Type 0) where\n  abbrev F : Type 0\n  F = A\n")
        nat("abbrev f : ℕ → ℕ\nf n = g n where\n  g : ℕ → ℕ\n  g k = f k\n")
        nat("abbrev f : ℕ → ℕ\nf x = f zero where\n  f : ℕ → ℕ\n  f y = y\n")
        nat("abbrev if◌then◌else◌ : ℕ → ℕ → ℕ → ℕ\nif◌then◌else◌ c t e = t\nabbrev g : ℕ → ℕ\ng then = zero\n")
        nat("abbrev mutual\n  use Foo\n  pub g : ℕ\n  g = zero\n")
        nat("infix 5 ¬◌\nabbrev ¬◌ : ℕ → ℕ\n¬◌ n = n\nabbrev t : ℕ\nt = zero + ¬ zero\n")
        nat("mod _ (A : Type 0) where\n  abbrev zero : A → A\n  zero v = v\n")
        nat("mod _ (p : ℕ) where\n  abbrev f : ℕ → ℕ\n  f x = p where\n    p : ℕ\n    p = zero\n")
        nat("record M (◌⊗◌ : ℕ → ℕ → ℕ) : Type 1 where\n  P : ℕ → Type 0\n  e : P (zero ⊗ zero)\n");
        nested[0].starts_with("`n` is not in scope: `go`'s signature binds it"),
        None
        Ok(_) => panic!("expected a scope error for:\n{src}"),
        Ok(out)
        opened: None,
        other => format!("{other:?}"),
        other => panic!("{other:?}"),
        own: Default::default(),
        own: Default::default(),
        own: Default::default(),
        panic!("not a function")
        panic!("{:?}", groups[2].kind)
        panic!("{:?}", groups[4].kind)
        panic!("{:?}", groups[5].kind)
        panic!("{:?}", pats[0])
        panic!("{}", show(&g, &src, &late.ast, clauses[0].body))
        panic!()
        panic!()
        panic!()
        panic!()
        panic!()
        panic!()
        panic!()
        panic!()
        parse_file(src, antt_terms::StackBudget::UNLIMITED).map_err(|e| e.render(src))?;
        parts.join(".")
        passes: Default::default(),
        passes: Default::default(),
        passes: Default::default(),
        pats[0]
        pats[0]
        pats[0]
        pats[0]
        prev = ast.push(Span::new(0, 5 + k), Tm::Tuple(vec![prev, prev]));
        public: true,
        public: true,
        public: true,
        public: true,
        qualifies: true,
        reach: Default::default(),
        read("page-1-1-nat.antt"),
        read("page-1-2-list.antt"),
        read("page-1-3-vec.antt"),
        read("page-1-4-hits.antt"),
        read("page-1-5-records.antt"),
        read("page-1-6-cubical.antt"),
        record,
        refused.contains(
        res.iter()
        res.windows(2)
        return Default::default();
        return Err(format!("{}: {}", e.span.start, e.message.finding()));
        return vec![e.message.finding()];
        round.iter().for_each(|what| s.plant(*what));
        rows(&[])
        rows(&[])
        rows(&[])
        rows(&[])
        rows(&[b])
        rows(&[c])
        rows(&[others])
        rows(&[r, a, b])
        rows(&[r])
        run_together("n+n+1")
        run_together("⟨i j⟩ n")
        run_together("⟨i j⟩ n").starts_with(
        run_together("⟨i⟩ n"),
        s.check_ops_as_at_a_sequence(0);
        s.check_ops_as_at_a_sequence(1_000)
        s.errors[0].message.clone()
        s.file(&[], &mut sess).expect("scopes");
        s.file(&cst.file, &mut NamesOnly::new(FileId(0)))
        s.file(&cst.file, &mut sess).expect("the file goes on");
        s.file(&cst.file, &mut sess).expect("the file goes on");
        s.import(Import {
        s.import(Import {
        s.import(Import {
        s.ops_walks, walks,
        s.places_compared.get()
        s: Toks<'_>,
        said.starts_with("a name such as `f.@where.g` is how antt shows `g` of the `where` block"),
        scope(&format!(
        scope(&src).unwrap_or_else(|e| panic!("{body}: {e}"));
        scope(&src).unwrap_or_else(|e| panic!("{body}: {e}"));
        scope_err("abbrev f : Type κ\nf = ?\n").contains("`κ` is not a level parameter in scope")
        scope_err("abbrev «x» : Type 1\n«x» = Type 0\nabbrev x : Type 1\nx = Type 0\n")
        scope_err("data N : Type 0 where\n  z : N\ninfixl 6 ◌+◌\nabbrev ◌+◌ : N → N → N\na + b = a\nabbrev u : N → N\nu = (z +)\n")
        scope_err(&format!("{NAT}abbrev f : ℕ → ℕ\nabbrev g : ℕ\ng = zero\n"))
        scope_err(&format!("{n}abbrev ◌«in»◌ : N → N → N\n◌«in»◌ a b = a\n"))
        scope_err(&format!("{n}infixl 6 _+_\nabbrev _+_ : N\n_+_ = z\n"))
        scope_err(&format!("{plus}abbrev u : N → N\nu = λ «+». z\n"))
        scope_errs("abbrev f : Type 1\nf = _]\n"),
        scope_errs("abbrev f : Type 1\nf = count◌0\n"),
        scope_errs("abbrev f : Type 1\nf = ×_prop\n"),
        scope_errs("abbrev ok {ℓ} : {A : Type ℓ} → A → A\nok {A = A} a = go a\n  where\n    go : A → A\n    go x = x\n")
        scope_errs("infix 4 ⟨◌⟩◌\nabbrev ⟨◌⟩◌ : Type 0 → Type 0 → Type 0\n⟨ a ⟩ b = a\n\nabbrev f : Type 0 → Type 0\nf n = ⟨n ⟩ n\n")
        scope_errs(&format!(
        scope_errs(&format!(
        scope_errs(&format!(
        scope_errs(&format!(
        scope_errs(&format!("{data}abbrev f : N → N\nf (x ∷ xs) = z\n")),
        scope_errs(&format!("{NAT}abbrev ex : ℕ → (n : ℕ) → ℕ\nex k m = n\n")),
        scope_errs(&format!("{NAT}abbrev in' : ((n : ℕ) → ℕ) → ℕ\nin' f = n\n")),
        scope_errs(&format!("{NAT}abbrev no : (n : ℕ) → ℕ\nno k = zzz\n")),
        scope_errs(&format!("{odd}abbrev u : N → N\nu = λ _+_. z\n")),
        scope_errs(&format!("{pre}abbrev t : Type 0\nt = ⌜ (ℕ → ℕ) ⌝\n")),
        scope_errs(&under("(λ _⊕_. z ⊕ z) z")),
        scope_errs(&under("(λ max_len_. len) z")),
        scope_errs(&under("+")),
        scope_errs(&under("_+_ z z")),
        scope_errs(&used("max_len", "max◌len")),
        scope_errs(&used("max◌len", "max_len")),
        ScopedKind::Open { names, .. } => {
        sealed: Default::default(),
        show(&g, &src, &app.ast, cl[1].body),
        show(&g, &src, &double.ast, clauses_of(double)[0].body),
        show(&g, &src, &f.ast, clauses_of(f)[0].body),
        show(&g, &src, &groups[4].ast, s1.cons[1].ty),
        show(&g, &src, &heads.ast, clauses_of(heads)[0].body),
        show(&g, &src, &p.ast, clauses_of(p)[0].body),
        show(&g, &src, &plus.ast, clauses[1].body),
        show(&g, &src, &t.ast, clauses_of(t)[0].body)
        show(&g, &src, &t.ast, clauses_of(t)[0].body)
        show(&g, &src, &t.ast, clauses_of(t)[0].body)
        show(&g, &src, &t.ast, clauses_of(t)[0].body).starts_with("(× [(#0 ◌·◌) #0.f #0.f]"),
        show(&g, &src, &twice.ast, clauses_of(twice)[0].body),
        show(&g, src, &f.ast, *ty)
        show(&g, src, &sq.ast, clauses_of(sq)[0].body),
        show(&g, src, &t.ast, clauses_of(t)[0].body),
        show(&globals, src, &g.ast, clauses_of(g)[0].body)
        site,
        site: Site {
        site: Site {
        site: Site {
        site: Site {
        Some([spelling("x"), spelling("y")])
        Some(AskedOfView {
        Some(qualifies)
        Some(spelling("x"))
        Some(spelling("x"))
        Some(WholePath::OfNoModule { path }) => assert_eq!(spelled(&path), "lib.Nope"),
        span: crate::span::Span::at(0),
        span: crate::span::Span::at(0),
        spelling: "s".into(),
        spelling: "z".into(),
        spelling: spelling.to_string(),
        spellings: [s.to_string()].into(),
        src,
        src,
        src,
        src,
        src,
        state = state.wrapping_mul(1_664_525).wrapping_add(1_013_904_223);
        std::sync::Arc::new(ModuleExports {
        syntax: Vec::new(),
        table.push(GlobalEntry {
        taken_at: Default::default(),
        takes: Default::default(),
        tm.clone().map_refs(&mut |r| rebuilt.push(*r));
        tm.for_each_ref(&mut |r| seen.push(r));
        Tm::App(f, Arg::Explicit(a)) => {
        Tm::App(f, Arg::Levels(ls)) => format!("({} {{{}}})", show(g, src, ast, *f), ls.len()),
        Tm::App(f, Arg::Named(_, a)) => {
        Tm::Coe { .. } => "(coe…)".into(),
        Tm::Dim(Dim::One) => "1".into(),
        Tm::Dim(Dim::Zero) => "0".into(),
        Tm::Elim { cases, .. } => format!("(elim {}cases)", cases.len()),
        Tm::Ext(dims, a, fs) => format!(
        Tm::Hcom { .. } => "(hcom…)".into(),
        Tm::Head(h) => head(h),
        Tm::I => "𝕀".into(),
        Tm::Lam(bs, b) => format!("(λ{} {})", bs.len(), show(g, src, ast, *b)),
        Tm::OpApp { op, args, .. } => {
        Tm::Pi(bs, c) => {
        Tm::Proj(e, _) => format!("{}.f", show(g, src, ast, *e)),
        Tm::ProjN(e, k, _) => format!("{}.{k}", show(g, src, ast, *e)),
        Tm::Sub(a, fs) => format!("(Sub {} {}faces)", show(g, src, ast, *a), fs.len()),
        Tm::Times(bs) => {
        Tm::Type(_) => "Type…".into(),
        Tm::Type(Level::Num(n)) => format!("Type{n}"),
        Tm::Type(Level::Param(k)) => format!("Typeℓ{k}"),
        told(
        told(
        told(false, "it : Type 1\nit = Type 0\n\nt : Type 1 → Type 1\nt it = lib.Own.it\n")
        told(false, "Nope : Type 1\nNope = Type 0\n\nt : Type 1\nt = lib.Nope.x\n")
        told(false, "t : Type 1\nt = lib.lib.x\n")
        told(false, "t : Type 1\nt = lib.Nope.x\n")
        told(true, "t : Type 1\nt = lib.Nope.x\n"),
        true,
        unfold: true,
        unfold: true,
        unfold: true,
        Unlisted(OpsKey::LastPart),
        unreachable!()
        unreachable!()
        unreachable!()
        unreachable!()
        vec![
        walk(g, &mut add, globals);
        walked: true,
        went_on: true,
        whole,
        words,
        words,
        {
        |r| r.kind == ResKind::Def && r.occurrence.start == src.find("double").unwrap() as u32
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        } => "{!…!}".into(),
        })
        })
        })
        })
        })
        })
        })
        }),
        });
        });
        });
        });
        });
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
        };
        };
        };
        };
        };
        };
    ) -> Result<Vec<(TokIx, GlobalId)>, ScopeError> {
    ));
    ));
    ));
    ));
    ));
    ));
    ));
    ));
    ));
    ));
    ));
    ));
    ));
    ));
    ));
    ));
    ));
    ));
    ));
    ));
    ));
    ));
    ));
    ));
    ));
    ));
    ));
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
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    ); // x _ xs r
    *caught.downcast::<String>().expect("a message")
    .collect();
    .into_iter()
    .join("\n");
    // (`where` behind a dot is a name like `in`)
    // (a `let` is shown with its token numbers, which the parentheses shift)
    // (a bare word with a hole that is no operator's name is read as the atom of its characters)
    // (a dash between two declared names is a lemma's name; beside a variable it may be the operator)
    // (a name that an `open` line brought: in that line's block; with such a line the text is accepted)
    // (a near name is advised instead)
    // (an id past the first word of bits)
    // (an id that is no row has nothing inside it, and leaves nothing)
    // (an operator in scope that begins so comes first)
    // (an operator nothing is known of: the head is what the refusal speaks of)
    // (an operator that is no finished definition of the file: a sibling of a `mutual` block)
    // (and each spelling once)
    // (each has a near name at hand, which would be offered if nothing surer were said: `prop`, `latter`)
    // (each part of a mixfix operator is named)
    // (i : 𝕀) → (A [sys]) parenthesized stays a Π over a subtype
    // (in scope in the clause's body, with nothing written on the left)
    // (likewise a name that an `open` line gave)
    // (no fixity: the sugar applies the names, it writes no operator)
    // (not where what stands beside the operator is itself unknown)
    // (nothing else in scope has that spelling: no note)
    // (so too where a name can only be bound; the text is only scoped, with no prelude, so no `×`)
    // (the branch where something else of that name hides the item: no other test spells it whole)
    // (the clause on a whole path, as data: in the finding of a term's name, or as an entry behind the refusal of a name on a line)
    // (the entry of the set `T`, inside the block that declares `S`)
    // (the line's own name is free; it is taken; it is also the path's first name)
    // (the same characters, with a hole for a `_` or the other way round)
    // (the text just ends; and a parenthesis ends it, with an arrow only after that)
    // (this one first: it collects nothing, so a walk that takes every path spins at constant
    // (what each is then asked: `a_name_that_is_not_in_scope_is_asked_whether_a_near_one_was_meant`)
    // (what is no row leaves nothing: there is nothing that a read could be of)
    // (what is surer comes first: the file declares the name further down)
    // (written bare, with Lean's joint)
    // _·_ is #2 under x and y
    // `(← m)` can also be read as applying the name `←`. Where that names anything, the text is refused as ambiguous, in a statement and outside one, so
    // `_` in a binder group takes a slot and has a name token
    // `a + b` is `◌+◌ a b`, and is not `_+_ a b`.
    // `f`'s signature, then `g`'s whole declaration, then `f`'s clause: `f`'s error says where
    // `g`, so `g` is rejected too)
    // `max_len` is one atom. It has no parts, so the words `max` and `len` stay free, under every kind of binder and under a declaration.
    // a `use` line inside mutual (the parser's refusal)
    // a `where`-bound helper named like an operator parameter, with a fixity line for it: the
    // a binder further in binds
    // a clause that does not define the signature's function
    // a constructor's name on the left would read as a match, which it is not
    // a field-block fixity is in force for the later fields
    // a file that does not parse never reaches the scope checker: the syntax error names the
    // a first item that is a constructor names no function: the plain message
    // a fixity line (an import's bare names: tests/modules.rs)
    // A fixity line names an operator, and an atom is none.
    // a fixity naming a module parameter is fine and dies with the module
    // a fixity naming nothing
    // a group's scope error no longer stops the file; for these tests the first one recorded is
    // a hypothesis pattern as a function argument
    // a later data's constructors are visible to an earlier member of the mutual block
    // a later name part is the body's, where no operator is open: refused, as R1 has it
    // a level that nothing binds
    // a local operator (module parameter) used after a Σ binder in the same sequence
    // a loose prefix operator under a tighter one
    // a module body may not redeclare an enclosing block's name (checked at the declaration)
    // A module's name has no hole.
    // a name is asked for only by a statement that needs it, and the refusal stands at that statement
    // A name that a goal may have shown: the signature binds it in braces, without the display's suffix. It is said with an "if", in each of the
    // a name that is no constructor, applied in a pattern
    // A name that is spelled like a part and was declared before the operator is written in parentheses, and the refusal says so.
    // a numeral in a pattern
    // a pattern holds none
    // a question about what lies inside an item marks what it finds, or else the item
    // a record field named like the record's OWN parameter: refused likewise (one telescope)
    // a signature with no definition
    // a use of such a name that nothing declares is not in scope, like any other
    // a where block inside a mutual member sees the block's sorts and constructors, not its other functions (D10)
    // a Π binder, a λ binder and a pattern variable of that name are fine (they stand in no
    // a Σ binder's name is gone after the binder's type: B y is #1, not #2
    // after the function's clauses its signature is forgotten
    // among a data declaration's constructors) is refused at the inner header — never with the
    // An arrow that binds nothing is lifted through, from both sides. A block right of one lifts its own.
    // An atom is a part of an operator's name like any other: `◌_+_◌ a b` and `a _+_ b` are one thing.
    // An atom that is written bare is a name, in a name with an escape too.
    // an explicit argument; one behind an arrow; the nearest function's signature is the one named
    // an implicit behind an explicit argument is bound at its place (before it, it is refused later)
    // an operator in scope run together with names in scope: what to write
    // an operator is shown by its whole name, as its clause then has to be written
    // an operator used infix in its own where block is named by the operator; a nested where
    // an operator used infix with no fixity: the message says where one could be declared — a
    // an operator with no operand after it
    // an operator-form clause taken in by `g`'s group: the resolved head is named
    // any question put to a table that has syntax counts as going through it
    // before the binder b the value N is #0 (M is #1): the application's own depth, not the end's
    // block still names the outer function; any other unbound name there keeps the plain message
    // bound on the left it is in scope; another name keeps the plain message; so does a name that only
    // but beside a word it is part of a name
    // clause merely uses `f` as a pattern variable, and when a second signature of `f` follows
    // declaration sites are rows too
    // declared name by a declaration, a module parameter in its block, a λ-bound name nowhere
    // declared telescope beside Γ), as is the same name in a SIBLING block after this one
    // fixity line's "a parameter's fixity is declared in the block that binds it"
    // implicit by position reads as a level
    // imported constructors are pattern heads
    // in a `where` helper's signature, and in the body
    // in a pattern, in words that say how a name `←` is written there
    // inner one's. Of two variables so named the nearer is to get another name. Of two binders of one signature nothing is said.
    // inside a pattern's parentheses it is no pattern
    // it asks for `◌>>=◌`, at its own brackets
    // It is another name than `max◌len`: each is written as it was bound, and both can be declared.
    // its clauses went and `g`'s says whose clause it took in (the stray clause is grouped with
    // level parameters: duplicates and shadowing
    // linearity in clauses and cases
    // looks for what may be printed count once something is, also in a list that took them in; and they stand in for no other look
    // marks come out in the order of the ids, whatever the order of the looks, and each once
    // memory and the test is seen to hang, where the next call would exhaust memory)
    // module names clash with the enclosing block
    // name is refused, not the fixity
    // nearest such name before it, a likely cause, in the refusal's words
    // nor is the sentence added where the operator is a constructor: most often such a side is a pattern that lacks its parentheses
    // Not a reserved word: its marks are dropped, as of any atom, and `◌in◌` is no operator's name.
    // Odd's constructor sees Even as a sibling; loop's boundary sees base
    // of two binders of one name the later, which shadows the other
    // one `←` binds a name once
    // one atom, two ways to write it
    // one declaration is refused, not the file: what stands below is read
    // one list takes in another's
    // one of its name parts was meant as a variable. The refusal says both
    // operator form at both ends, and a data declaration in between (no group takes the clause in)
    // operator-form left sides: one pattern per hole, constructor patterns recognized
    // punctuation glued to a placeholder is more often a missing space
    // R1 and its escape
    // re-binding an OPERATOR parameter with a fixity line for it in the inner block (plain, private,
    // resolution table: sorted, every `+` part recorded against _+_'s signature name
    // suffix's forms. (That the group to write is read: `tests::modules`, `a_variable_out_of_scope_keeps_off_whatever_its_spelling_means_at_the_hole`.)
    // that nothing changes its meaning in silence; escaped it is the name.
    // the constructor set `zero` resolves to in a telescope type `IsZ zero` / `IsZ (suc zero)`
    // The control: `max◌len`, two atoms around a hole, takes them.
    // the core text format's notation for an abstraction over dimensions, pasted into a source file: what to write
    // the editor's table: `←` stands for `◌>>=◌`; `◌>>◌` has no token and no row
    // the enclosing function is hidden from its where block (D10)
    // the file's error all the same
    // the function's own name stands first and the side reads as another operator's application: it may be that operator's clause, or
    // the group holds the whole list: each field's name, and the name that the field gets
    // the inner block's telescope is read at ITS header, after `data D`: `D` resolves
    // the list is empty once it has been taken
    // The marks are a way of writing: `«+»` and `+` are one atom, as a part, in the operator's name and at a binder.
    // the module's fixity travels out with _·_
    // the other functions of a `mutual` block are hidden with it
    // the page's order; §1.1–1.5 use §1.6's path vocabulary, which is imported until it is met
    // the place is the part's, in bytes, also after multi-byte characters
    // the printer's name for a `where`-bound function, pasted back from a goal
    // the refused name is no operator, so its parts stay ordinary words: one error
    // the rows that `look` marks
    // the three doors that leave no mark
    // the two views of one module are kept apart
    // under x (index 0) the value N is #1; the atom `e` is N .u
    // what `ask` leaves of the `pub` view of a module `M`. (`None`: nothing at all of `M`.)
    // what could only be the name stays the name: alone in brackets, in a formula, before a projection
    // what is asked for the unfolding help's lists is not written down, and what is asked afterward is
    // whatever is in scope WHERE THE BLOCK STANDS: a variable around it…
    // where names that a local or the enclosing function would shadow
    // where the part that is read is the function's own name, no variable is in question
    // Where the plain name means nothing else, or the clause writes the argument, a goal's suffix tells another variable from it. An outer function's argument gives way to an
    // where: forward reference and self reference in own signature are not in scope
    // whereas a USE after the declaration resolves as the body goes: `late = zero` names both
    // with and without the parentheses: one tree
    // with nothing of `f`'s further down, the plain message stands — also when a later operator's
    // would neither reach the rest of the outer block consistently nor die with the inner one)
    // × does not flatten through parentheses
    // … and, hidden, are members all the same: a helper does not take the name of one
    // … nor, however deep, the name of a function it stands under
    // …a parenthesized single name is the identifier even when an operator makes it a name part
    // …and is an error where something of the sequence follows its body
    // …and no binder of a statement of its own
    // …declared in the block that binds the parameter, not in one inside it (from where it
    /// How many parameters the groups compared in their searches, in a block of `PARAMS` parameters and, if `and_an_operator`, one more that is an operator.
    /// The tokens of the text that was scoped last, with those that the scope check made: the labels of `r.f`.
    /// What [`FakeSession`] says of the `open` line that it was offered last: for each name the last field so labeled.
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
    ] {
    ] {
    ] {
    ] {
    ];
    ];
    above.absorb(&marks);
    above.something_is_printed();
    after_a_file(
    asked.named(
    asked.named(&table("M", false), "x");
    asked.named(&table("M", true), "y");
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
    assert!(
    assert!(
    assert!(!dashed("f-one").contains("f - one"));
    assert!(again > 0 && moved > 0, "again={again} moved={moved}");
    assert!(asked.taken().is_empty());
    assert!(between[0].ends_with("`◌⊕◌ {A = A} … = …`"), "{between:?}");
    assert!(bs[1].name.is_some());
    assert!(clause.contains("written `◌`: `◌⊕◌`"), "{clause}");
    assert!(cs.len() == 2 && cs.starts_with(&nat_zero), "{cs:?}");
    assert!(dashed("n-one").ends_with("write `n - one`"));
    assert!(e.contains("`x` is not in scope"), "{e}");
    assert!(e.contains("bound twice in one `←`"), "{e}");
    assert!(e.contains("bound twice"), "{e}");
    assert!(e.contains("declare one among the record's fields"), "{e}");
    assert!(e.contains("declare one in its `mod _` block"), "{e}");
    assert!(e.contains("does not define it"), "{e}");
    assert!(e.contains("is a parameter of this record"), "{e}");
    assert!(e.contains("parenthesize the Σ type"), "{e}");
    assert!(e.contains("the left side of `←` only binds names"), "{e}");
    assert!(e.contains("this is not a pattern"), "{e}");
    assert!(e.contains("this is not a pattern"), "{e}");
    assert!(e.contains("this name is bound by another binder"), "{e}");
    assert!(e.contains("this name is bound by another binder"), "{e}");
    assert!(errs[1].contains("`nope` is not in scope"), "{errs:?}");
    assert!(matches!(
    assert!(matches!(heads[..], [Head::Global(..)]), "{heads:?}");
    assert!(nat("abbrev f : ℕ → ℕ\nf (n → h) = h\n").contains("directly under a constructor"));
    assert!(nat("abbrev f : ℕ → ℕ\nf x = x where\n  x : ℕ\n  x = zero\n").contains("fresh name"));
    assert!(nat("abbrev foo : ℕ\ndata Q : Type 0 where\n").contains("declared but not defined"));
    assert!(nat("infixl 6 ◌⊛◌\n").contains("not declared in this block"));
    assert!(ok.is_ok(), "{}", ok.err().unwrap_or_default());
    assert!(ok.is_ok(), "{}", ok.err().unwrap_or_default());
    assert!(public.walked);
    assert!(res.iter().any(
    assert!(res.iter().any(|r| r.kind == ResKind::Field));
    assert!(s.syntax_global(GlobalId(1000)).is_none());
    assert!(said.words().contains("cannot stand in a module's name"));
    assert!(scope("abbrev A : Type 0\nA = ?\nmod _ (◌·◌ : A → A → A) where\n  infixl 7 ◌·◌\n  abbrev sq : A → A\n  sq x = x · x\nabbrev z : A\nz = ?\n").is_ok());
    assert!(scope("abbrev A : Type 0\nA = ?\nmod _ (◌·◌ : A → A → A) where\n  infixl 7 ◌·◌\n  mod _ (u : A) where\n    abbrev sq : A\n    sq = u · u\n").is_ok());
    assert!(scope(&member("go (d t)")).is_ok());
    assert!(scope_err("abbrev f : A\nf = ?").contains("`A` is not in scope"));
    assert!(scope_err("abbrev f {ℓ ℓ} : Type ℓ\nf = ?\n").contains("already in scope"));
    assert!(scope_err("abbrev idn : {A : Type 0} → A → A\nidn {A} a = a\nabbrev z : {B : Type 0} → B → B\nz {B} b = idn {B} b\n").contains("given by name"));
    assert!(scope_err("abbrev ∷∷◌do : Type 1\n∷∷◌do = Type 0\n").starts_with("16: "));
    assert!(scope_err("infixl 5 ◌0◌\n").contains("has the part `0`, which is a numeral"));
    assert!(scope_errs(&format!("{operator}◌⊕◌ {{A = A}} a b = A\n")).is_empty());
    assert!(t.starts_with("[◌>>=◌ #0 Let {"), "{t}");
    assert!(t.starts_with("Let {"), "{t}");
    assert!(twice[0].ends_with("`tw … {A = A} … = …`"), "{twice:?}");
    assert!(whole.ends_with("; did you mean `le-trans`?"), "{whole}");
    assert!(whole.ends_with("`t {n = n} … = …`"), "{whole}");
    assert!(whole.ends_with(writes), "{whole}");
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
    assert_eq!((npats(&cl[0]), npats(&cl[1])), (2, 2));
    assert_eq!((npats(&clauses[0]), npats(&clauses[1])), (2, 2));
    assert_eq!(above.rows(), [r, a, b, t, c]);
    assert_eq!(all, in_order);
    assert_eq!(body("", "do m"), "#0");
    assert_eq!(body(BIND, "do\n    x ← m\n    x"), "((◌>>=◌ #0) (λ1 #0))");
    assert_eq!(body(THEN, "do\n    m\n    m"), "((◌>>◌ #0) #0)");
    assert_eq!(c.modules.len(), 1);
    assert_eq!(c.modules[0].1.len(), 2);
    assert_eq!(cases.len(), 2);
    assert_eq!(cl[0].where_.len(), 1);
    assert_eq!(dashed("one-one"), "`one-one` is not in scope");
    assert_eq!(dropped, Some(walked.clone()));
    assert_eq!(errors, Vec::<String>::new());
    assert_eq!(errs.len(), 1, "{errs:?}");
    assert_eq!(errs.len(), 1, "{errs:?}");
    assert_eq!(errs.len(), 1, "{errs:?}");
    assert_eq!(errs.len(), 2, "{errs:?}");
    assert_eq!(errs.len(), 2, "{errs:?}");
    assert_eq!(errs[0], "`tG` is not in scope", "{errs:?}");
    assert_eq!(found, whole);
    assert_eq!(inner.modules.len(), 2);
    assert_eq!(left_by(&for_the_help), None);
    assert_eq!(left_by(&said), rows(&[]));
    assert_eq!(left_by(&then_asked), Some(spelling("y")));
    assert_eq!(left_by(&twice), rows(&[r, c, plain]));
    assert_eq!(left_by(&|a, t| _ = a.all_of(t)), Some(walked.clone()));
    assert_eq!(left_by(&|a, t| _ = a.has_names(t, false)), Some(alone));
    assert_eq!(left_by(&|a, t| _ = a.named(t, "x")), Some(spelling("x")));
    assert_eq!(left_by(&|l| assert!(!l.is_namespace(none))), rows(&[]));
    assert_eq!(left_by(&|l| assert!(l.row(c).is_some())), rows(&[c]));
    assert_eq!(left_by(&|l| assert!(l.row(none).is_none())), rows(&[]));
    assert_eq!(left_by(&|l| assert!(l.whole_row(c).is_some())), rows(&[c]));
    assert_eq!(left_by(&|l| assert_eq!(l.con_of(t, "z"), None)), rows(&[t]));
    assert_eq!(left_by(&|l| assert_eq!(l.fields_of(none), [])), rows(&[]));
    assert_eq!(left_by(&|l| assert_eq!(l.file_of(c), FileId(7))), rows(&[]));
    assert_eq!(left_by(&|l| assert_eq!(l.get(c).name, "c")), rows(&[c]));
    assert_eq!(listed, Some(vec![pair("◌·◌", "◌·◌"), pair("u", "e")]));
    assert_eq!(marks.rows(), [0, 5, 63, 64, 129].map(GlobalId));
    assert_eq!(marks.rows(), [0, 63, 64, 129].map(GlobalId));
    assert_eq!(marks.rows(), []);
    assert_eq!(marks.rows(), [t, c]);
    assert_eq!(nat_zero.len(), 1);
    assert_eq!(near, "`n+n+1` is not in scope");
    assert_eq!(parts, 4); // two clause heads, two uses (clause 2's body, double's body)
    assert_eq!(plus.fixities.len(), 1);
    assert_eq!(run_together("add-comm"), "`add-comm` is not in scope");
    assert_eq!(run_together("n++n"), "`n++n` is not in scope");
    assert_eq!(run_together("n+m"), "`n+m` is not in scope");
    assert_eq!(s.looked_at().rows(), []);
    assert_eq!(s.looked_at().rows(), []);
    assert_eq!(s.looked_at().rows(), [row]);
    assert_eq!(s.ops_walks, 0, "too little was read");
    assert_eq!(s.ops_walks, 1);
    assert_eq!(s.syntax_global(row).map(|e| e.name.as_str()), Some("d"));
    assert_eq!(scope_errs(&both), [""; 0]);
    assert_eq!(scope_errs(&field), [format!("`·` {old} `◌·◌`")]);
    assert_eq!(scope_errs(&hidden("(+)")), [""; 0]);
    assert_eq!(scope_errs(&hidden("+")), [hint]);
    assert_eq!(scope_errs(&hidden("z +")), [at_the_end]);
    assert_eq!(scope_errs(&hidden("«+»")), [hint]);
    assert_eq!(scope_errs(&opened("(+)")), [""; 0]);
    assert_eq!(scope_errs(&opened("+")), [hint]);
    assert_eq!(scope_errs(&under("(_+ z) z")), [format!("`_+` {old} `◌+`")]);
    assert_eq!(scope_errs(&under("(λ _+. _+) z")), [""; 0]);
    assert_eq!(scope_errs(&under("(λ _+_. z + z) z")), [""; 0]);
    assert_eq!(scope_errs(&under("z «+» z")), [""; 0]);
    assert_eq!(scope_errs(&under("◌+◌ z z")), [""; 0]);
    assert_eq!(scope_errs(&under("◌«+»◌ z z")), [""; 0]);
    assert_eq!(scope_errs(&used("max_len", "max_len")), [""; 0]);
    assert_eq!(scope_errs(&used("max◌len", "max◌len")), [""; 0]);
    assert_eq!(scope_errs(src), [""; 0]);
    assert_eq!(scoped(false, clause), Ok(()));
    assert_eq!(show(&g, &src, &c.ast, cl[0].body), "(Wgo #0)");
    assert_eq!(show(&g, &src, &ev.ast, clauses_of(ev)[1].body), "(~od #0)");
    assert_eq!(show(&g, &src, &go.ast, gcl[0].body), "[◌·◌ #1 #1]"); // a under n
    assert_eq!(show(&g, &src, &go.ast, gcl[1].body), "(~go #0)");
    assert_eq!(show(&g, &src, &groups[5].ast, r.fields[2].1), "[#0 #1 #1]");
    assert_eq!(show(&g, &src, &inner.ast, inner.modules[1].1[0].ty), "D");
    assert_eq!(show(&g, &src, &ms[1].ast, odd.cons[0].ty), "(Π ~Even ~Odd)");
    assert_eq!(show(&g, &src, &od.ast, clauses_of(od)[1].body), "(~ev #0)");
    assert_eq!(show(&g, &src, &plus.ast, *ty), "(Π ℕ (Π ℕ ℕ))");
    assert_eq!(show(&g, &src, &plus.ast, clauses[0].body), "#0"); // n
    assert_eq!(show(&g, &src, &u.ast, clauses_of(u)[0].body), "[◌·◌ #0 #0]");
    assert_eq!(show(&g, src2, &k.ast, *ty), "(Π A A (B #1))");
    assert_eq!(show(&g, src4, &p.ast, *ty), "(Π 𝕀 (Sub A 1faces))");
    assert_eq!(site_of(before, "⌈".len()), [signature]);
    assert_eq!(site_of(behind, "⌈".len()), [binder]);
    assert_eq!(site_of(plain, "⌈◌⌉".len()), [binder]);
    assert_eq!(ty("N"), "(× A (× A A))");
    assert_eq!(ty("P"), "(Ext 2 A 2faces)");
    assert_eq!(ty("S"), "(× A A (B #1))");
    assert_eq!(ty("T"), "(Π A (Π (× A (B #0)) (B #1)))");
    assert_eq!(words, AT_ITS_SPELLING);
    assert_eq!(words, AT_ITS_SPELLING);
    ast: &Ast,
    clauses
    const BIND: &str = "abbrev ◌>>=◌ : ℕ → (ℕ → ℕ) → ℕ\n◌>>=◌ m f = f m\n";
    const GROUPS: usize = 20;
    const IF_A_VARIABLE: &str = " was meant as a variable, rename it: a name part of ";
    const OPS: &str = "abbrev ◌>>=◌ : ℕ → (ℕ → ℕ) → ℕ\n◌>>=◌ m f = f m\nabbrev ◌>>◌ : ℕ → ℕ → ℕ\n◌>>◌ m n = n\nshut : ℕ\nshut = zero\n";
    const PARAMS: usize = 100;
    const RULE: &str = "in a name `◌` marks an argument place and each part between those places \
    const THEN: &str = "abbrev ◌>>◌ : ℕ → ℕ → ℕ\n◌>>◌ m n = n\n";
    drop(s);
    find(groups, name, txt).unwrap_or_else(|| panic!("no function {name}"))
    fn admit(
    fn compared(and_an_operator: bool) -> u64 {
    fn fields_of_the_open(&mut self) -> Option<FieldsOpened> {
    fn find<'g>(gs: &'g [Scoped], name: &str, txt: &dyn Fn(TokIx) -> String) -> Option<&'g Scoped> {
    for (bare, parenthesized, tree) in [
    for (binder, written) in [
    for (binder, written, guess) in [
    for (body, name, write) in [
    for (clause, part) in [
    for (clause, why) in [
    for (declaration, advice) in [
    for (declaration, name, guess) in [
    for (declared, used) in [("count_0", "count_0"), ("«x»", "x"), ("x", "«x»")] {
    for (g, is_one) in [(r, true), (t, true), (plain, false)] {
    for (name, part, what) in [
    for (name, tree) in [
    for (name, why) in [
    for (named, body) in [
    for (sides, why) in [
    for (src, at, name) in [
    for (src, is_hidden) in [
    for (src, whole, line_as, last, taken, first_is_last) in [
    for (sugar, plain, tree) in [
    for (tail, what) in [
    for (text, refused) in [
    for (what, src) in [
    for (what, src, listed) in [
    for (what, text) in [
    for _ in 0..2_000 {
    for _ in 0..40 {
    for body in [
    for body in [
    for body in [
    for body in ["z _+_ z", "◌_+_◌ z z", "z _+_ z _+_ z", "(◌_+_ z) z"] {
    for body in ["⌜ ℕ", "(⌜ ℕ) → ℕ"] {
    for declaration in [
    for fault in [
    for fx in [
    for global in two {
    for gr in [early, late, inner] {
    for gr in groups {
    for i in 0..ast.len() {
    for k in 0..130 {
    for k in 0..60 {
    for k in 0..imports {
    for k in [129, 0, 64, 63] {
    for key in [FirstPart, LastPart, Role, Skeleton] {
    for n in ["0", "1", "2"] {
    for name in ["in", "λ", "--x", "count_0", "kind_held_as", "a__b", "open_"] {
    for pattern in ["x :: xs", "_ :: xs", "x :: y :: xs"] {
    for round in rounds {
    for rounds in [
    for signature in [
    for spelling in ["a", "b", "m", "mm", "z", "", "l", "n", "zz"] {
    for src in [
    for src in [
    for src in [clause, tuple] {
    for text in [
    for text in [
    g: &GlobalTable,
    g: &GlobalTable,
    given[5..].iter().for_each(|i| set.insert(import(i)));
    groups: &[Scoped],
    if let Err(e) = s.file(&cst.file, &mut sess) {
    if let Some(e) = s.errors.first() {
    if to_the_end {
    indices_of_groups(src, &groups, &g)
    ix: &crate::hash::Map<(u32, u32, u32), u32>,
    LAST_SCOPED.set(Some(toks));
    let (_, res, _) = scope(&src).unwrap();
    let (_, res, g) = scope(&src).unwrap();
    let (_, whole) = said("abbrev t : {n : ℕ} → ℕ\nt {n = _} = n\n");
    let (_, whole) = said("abbrev t : {n : ℕ} → ℕ\nt {n = m} = n\n");
    let (_, whole) = said("abbrev t : ℕ\nt = le_trans\n");
    let (a, b) = (row("a", field(r, 0)), row("b", field(r, 1)));
    let (early, late, inner) = (
    let (found, a_search_each) = (compared(true), (GROUPS * (PARAMS + 1)) as u64);
    let (found, whole) = said("abbrev t : {h : ℕ} → ℕ\nt = h3\nabbrev h3 : ℕ\nh3 = zero\n");
    let (groups, _, g) = scope(&src).unwrap();
    let (groups, _, g) = scope(&src).unwrap();
    let (groups, _, g) = scope(&src).unwrap();
    let (groups, _, g) = scope(&src).unwrap();
    let (groups, _, g) = scope(src).unwrap();
    let (groups, _, g) = scope(src).unwrap();
    let (groups, _, g) = scope(src).unwrap();
    let (groups, _, g) = scope(src2).unwrap();
    let (groups, _, g) = scope(src4).unwrap();
    let (groups, res, g) = scope(&src).unwrap();
    let (groups, res, g) = scope(&src).unwrap();
    let (long, many) = ("a".repeat(10 * n), "◌a".repeat(n / 10));
    let (marks, above) = (LookedAt::default(), LookedAt::default());
    let (mut again, mut moved) = (0, 0);
    let (toks, _) = parse_file(&src, antt_terms::StackBudget::UNLIMITED).unwrap();
    let (toks, _) = parse_file(&src, antt_terms::StackBudget::UNLIMITED).unwrap();
    let (toks, _) = parse_file(&src, antt_terms::StackBudget::UNLIMITED).unwrap();
    let (toks, _) = parse_file(&src, antt_terms::StackBudget::UNLIMITED).unwrap();
    let (toks, _) = parse_file(&src, antt_terms::StackBudget::UNLIMITED).unwrap();
    let (toks, _) = parse_file(&src, antt_terms::StackBudget::UNLIMITED).unwrap();
    let (toks, _) = parse_file(src, antt_terms::StackBudget::UNLIMITED).unwrap();
    let (toks, _) = parse_file(src, antt_terms::StackBudget::UNLIMITED).unwrap();
    let (toks, _) = parse_file(src, antt_terms::StackBudget::UNLIMITED).unwrap();
    let (toks, _) = parse_file(src, antt_terms::StackBudget::UNLIMITED).unwrap();
    let (toks, _) = parse_file(src2, antt_terms::StackBudget::UNLIMITED).unwrap();
    let (toks, _) = parse_file(src4, antt_terms::StackBudget::UNLIMITED).unwrap();
    let (toks, cst) =
    let (toks, cst) = parse_file("", antt_terms::StackBudget::UNLIMITED).expect("parses");
    let (toks, cst) = parse_file(&src, antt_terms::StackBudget::UNLIMITED)
    let (toks, cst) = parse_file(&src, antt_terms::StackBudget::UNLIMITED).expect("parses");
    let (toks, cst) = parse_file(&src, antt_terms::StackBudget::UNLIMITED).unwrap();
    let (toks, cst) = parse_file(src, antt_terms::StackBudget::UNLIMITED).expect("parses");
    let (toks, cst) = parse_file(src, antt_terms::StackBudget::UNLIMITED).expect("parses");
    let (toks, cst) = parse_file(src, antt_terms::StackBudget::UNLIMITED).expect("parses");
    let (toks, cst) = parse_file(src, antt_terms::StackBudget::UNLIMITED).expect("parses");
    let (toks, cst) = parse_file(src, antt_terms::StackBudget::UNLIMITED).expect("parses");
    let [public, _] = asked.taken().remove("P").expect("it was asked");
    let all: Vec<(&str, u32)> = (set.iter().map(|i| (i.spelling.as_str(), i.global.0))).collect();
    let alone = AskedOfView {
    let another = "; if it is from a goal, it is not the `n` that `t`'s signature binds, but one that a pattern or a λ passes over; name it there, in place of its `_` or by its label, as in `{n = n'}`";
    let app = fun(&groups, "◌++◌", &txt);
    let ArgPat::Explicit(Pat::Con { pats: inner, .. }) = &pats[0] else {
    let arrow = " (`⌜◌⌝` cannot hold a bare `→`: put the arrow and its two sides in parentheses)";
    let arrow = src.find('←').unwrap() as u32;
    let asked = Asked::default();
    let asked = Asked::default();
    let at = ast.span(t);
    let at_the_end = hint.replace("before `+`", "at the end");
    let before = src.rfind("⌈ x ⌉ ×").expect("the use before the binder");
    let behind = src.rfind("⌈ x ⌉ +").expect("the use behind it");
    let between = scope_errs(&format!("{operator}a ⊕ b = A\n"));
    let binder = src.rfind("(⌈◌⌉ :").expect("the binder") + 1;
    let body = |line: &str| {
    let body = |name: &str| {
    let body = |pre: &str, body: &str| {
    let both = "x ⊕ x + ◌⊕◌ x x";
    let both = format!("{BIND}{THEN}");
    let both = format!("{n}abbrev a_b : N\na_b = z\nabbrev a◌b : N → N\na◌b x = x\n");
    let braces = "`A` is not in scope: `idw`'s signature binds it, but a signature's names do not reach the clauses; bind it on the left of the clause, `idw {A = A} … = …`";
    let c = fun(&groups, "const", &txt);
    let c = row("c", GlobalKind::Con { sort: t });
    let caught = std::panic::catch_unwind(look).expect_err("a panic");
    let cl = clauses_of(app);
    let cl = clauses_of(c);
    let cl = clauses_of(f);
    let clause = "abbrev f : Type 0 → Type 0\nf t = t\n";
    let clause = scope_err(&format!("{n}abbrev _⊕_ : N → N → N\na ⊕ b = a\n"));
    let clause = |message: &crate::message::Message| -> Option<WholePath> {
    let ClauseLhs::Patterns { pats, .. } = &cl[0].lhs else {
    let ClauseLhs::Patterns { pats, .. } = &cl[1].lhs else {
    let ClauseLhs::Patterns { pats, .. } = &cl[1].lhs else {
    let ClauseLhs::Patterns { pats, .. } = &clauses[1].lhs else {
    let ClauseLhs::Patterns { pats, .. } = &clauses_of(heads)[0].lhs else {
    let cons = "infix 9 big◌\ninfixr 5 ◌⊕◌\ndata D : Type 0 where\n  big◌ : ℕ → D\n  big : ℕ → D\n  ◌⊕◌ : ℕ → D → D\n  ⊕ : D\nabbrev f : D → ℕ\n";
    let dashed = |body: &str| {
    let data = "data N : Type 0 where\n  z : N\n  s : N → N\n\nabbrev d : N → N\nd n = n\n\n";
    let declared = "abbrev ⌈◌⌉ : ℕ → ℕ\n⌈◌⌉ = λ a. a\n";
    let declared = "infixl 7 ◌⊕◌\nabbrev ◌⊕◌ : ℕ → ℕ → ℕ\n◌⊕◌ = λ a b. a\n";
    let declared = each(&|k| {
    let dir = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fmt");
    let double = fun(&groups, "double", &txt);
    let dropped = left_by(&|a, t| _ = a.has_syntax(t, "x", true));
    let e =
    let e = nat(
    let e = nat("abbrev foo : ℕ\nbar = zero\n");
    let e = nat("abbrev k : ℕ → ℕ → ℕ\nk x x = x\n");
    let e = nat("abbrev q : (ℕ → ℕ → ℕ) → ℕ\nq = λ ◌⊕◌. zero ⊕ zero\n");
    let e = nat("abbrev ◌⊕◌ : ℕ → ℕ → ℕ\n◌⊕◌ a b = a\nabbrev q : ℕ\nq = zero ⊕ zero\n");
    let e = nat("mod _ (◌⊕◌ : ℕ → ℕ → ℕ) where\n  abbrev q : ℕ\n  q = zero ⊕ zero\n");
    let e = nat(&opened(""));
    let e = parse_file("k = λ. zero\n", antt_terms::StackBudget::UNLIMITED).expect_err("no parse");
    let e = scope("abbrev A : Type 0\nA = ?\nmod _ (◌·◌ : A → A → A) where\n  mod _ (u : A) where\n    infixl 7 ◌·◌\n    abbrev sq : A\n    sq = u · u\n").err().unwrap_or_default();
    let e = scope_err(
    let e = scope_err(
    let e = scope_err("abbrev ◌do◌ : Type 0 → Type 0 → Type 0\n◌do◌ a b = a\n");
    let e = scope_err(&format!(
    let e = scope_err(&format!(
    let e = scope_err(&format!(
    let e = scope_err(&format!(
    let e = scope_err(&format!("{NAT}\n{OPS}\nabbrev t : ℕ → ℕ\nt (← m) = zero\n"));
    let e = scope_err(&format!("{pre}\nabbrev t : ℕ → ℕ\nt (suc λ a. a) = zero\n"));
    let e = scope_err(&src);
    let e = scope_err(&src);
    let e = scope_err(&src);
    let e = scope_err(&text(&both, "do\n    (x , x) ← m\n    x"));
    let e = scope_err(&text(&both, "do\n    zero ← m\n    m"));
    let e = scope_err(&text(&both, "m").replace("t m =", "t (suc do m) ="));
    let each = |f: &dyn Fn(usize) -> String| (0..n).map(f).collect::<String>();
    let errors: Vec<String> = s.errors.iter().map(|e| e.message.finding()).collect();
    let errors: Vec<String> = s.errors.iter().map(|e| e.message.to_string()).collect();
    let errs = scope_errs("abbrev h◌1 : Type 1\nh◌1 = Type 0\nabbrev ok : Type 1\nok = nope\n");
    let errs = scope_errs(&format!(
    let errs = scope_errs(&format!(
    let errs = scope_errs(&format!(
    let errs = scope_errs(&format!(
    let errs = scope_errs(&format!(
    let errs = scope_errs(&format!(
    let errs = scope_errs(&format!(
    let errs = scope_errs(&format!(
    let errs = scope_errs(&format!(
    let errs = scope_errs(&format!(
    let errs = scope_errs(&format!(
    let errs = scope_errs(&format!(
    let errs = scope_errs(&format!(
    let errs = scope_errs(&format!(
    let errs = scope_errs(&format!(
    let errs = scope_errs(&format!(
    let errs = scope_errs(&format!(
    let errs = scope_errs(&format!(
    let errs = scope_errs(&format!(
    let errs = scope_errs(&format!(
    let errs = scope_errs(&format!(
    let errs = scope_errs(&format!(
    let errs = scope_errs(&format!("{NAT}abbrev g : ℕ → ℕ\ng x = suc x\nzero y = y\n"));
    let errs = scope_errs(&format!("{pre}abbrev t : Type 0\nt = ⌜ ℕ → ℕ ⌝\n"));
    let ev = fun(&groups, "ev", &txt);
    let f = fun(&groups, "f", &txt);
    let f = groups.iter().find(|g| matches!(&g.kind, ScopedKind::Function { name, .. } if toks.text(&src, *name) == "f")).unwrap();
    let field = format!("{n}record M : Type 0 where\n  _·_ : N → N → Type 0\n  law : z · z\n");
    let field = |record, index| GlobalKind::Field {
    let fixities: crate::hash::TextMap<&str, Fixity> = [
    let for_the_help = |a: &Asked, t: &ModuleExports| {
    let found = "`lib.Nope.x`: no module, record or data type `lib.Nope` is in scope; ";
    let gcl = clauses_of(go);
    let given = [
    let go = &cl[0].where_[0];
    let group = each(&|k| format!("  g{k} : N\n  g{k} = z\n"));
    let groups = s
    let groups = s
    let groups = s.file(&cst.file, &mut sess).expect("the file goes on");
    let head = "data N : Type 0 where\n  z : N\n\n";
    let head = |h: &Head| match h {
    let heads = fun(&groups, "heads", &txt);
    let heads: Vec<&Head> = (0..set.ast.len() as u32)
    let hidden = |used: &str| {
    let hint = "an operand is missing before `+` (here `+` is read as part of an operator; to use the name `+` that is in scope, write `(+)`)";
    let import = |(spelling, id): &(&str, u32)| Import {
    let imported = globals.push(GlobalEntry {
    let imports = 1_000 * OPS_CHECK_SHARE as usize;
    let in_block = format!("  infixl 7 ◌⊕◌\n  abbrev f : ℕ → ℕ\n  f x = {both}\n");
    let in_order = [
    let ite = "abbrev then : ℕ\nthen = zero\ninfix 0 if◌then◌else◌\nabbrev if◌then◌else◌ : ℕ → ℕ → ℕ → ℕ\nif◌then◌else◌ = λ a b c. a\n";
    let k = fun(&groups, "k", &txt);
    let left_by = |ask: &dyn Fn(&Asked, &ModuleExports)| {
    let left_by = |look: &dyn Fn(Looks<'_>)| {
    let length = fun(&groups, "length", &txt);
    let lifted = |body: &str| {
    let list = format!("{n}data L : Type 0 where\n  _::_ : N → L → L\nabbrev u : L → N\n");
    let listed = groups.iter().find_map(|g| match &g.kind {
    let looks = Looks::new(&table, &marks);
    let marks = LookedAt::default();
    let member = |body: &str| {
    let modules = ["M0", "M1", "M2", "M3", "M4", "M5"];
    let more = LookedAt::default();
    let mut ast = Ast::default();
    let mut below = |n: u32| {
    let mut globals = GlobalTable::default();
    let mut globals = GlobalTable::default();
    let mut globals = GlobalTable::default();
    let mut globals = GlobalTable::default();
    let mut globals = GlobalTable::default();
    let mut globals = GlobalTable::default();
    let mut globals = GlobalTable::default();
    let mut globals = GlobalTable::default();
    let mut globals = GlobalTable::default();
    let mut imported: Vec<String> = Vec::new();
    let mut long = GlobalTable::default();
    let mut named = NamedTables::default();
    let mut out = crate::hash::Map::new();
    let mut prev = ast.push(Span::new(3, 4), Tm::Head(Head::Sibling(sibling)));
    let mut row = |name: &str, kind: GlobalKind| {
    let mut s = Scoper::new(
    let mut s = Scoper::new(
    let mut s = Scoper::new(
    let mut s = Scoper::new(
    let mut s = Scoper::new(
    let mut s = Scoper::new(
    let mut s = Scoper::new(
    let mut s = Scoper::new(src, &toks, &cst, FileId(0), &mut globals, stack)
    let mut sess = FakeSession { file: FileId(0) };
    let mut sess = FakeSession { file: FileId(0) };
    let mut sess = FakeSession { file: FileId(0) };
    let mut sess = FakeSession { file: FileId(0) };
    let mut sess = FakeSession { file: FileId(0) };
    let mut set = Exports::new(given[..5].iter().map(import).collect());
    let mut state = 1u32;
    let mut table = GlobalTable::default();
    let n = "data N : Type 0 where\n  z : N\n";
    let n = 2_000;
    let name = |below: &mut dyn FnMut(u32) -> u32| {
    let name_of = |id: GlobalId| -> std::sync::Arc<str> { g.get(id).name.as_str().into() };
    let nat = |more: &str| scope_err(&format!("{NAT}\n{more}"));
    let nat = |more: &str| scope_err(&format!("{NAT}\n{more}"));
    let nat_zero = zeros(early, 0);
    let near = run_together("let n+n+0 = n in n+n+1");
    let nested = each(&|k| format!("λ ◌a{k}_. z ("));
    let nested = scope_errs(&format!(
    let none = GlobalId(1000);
    let od = fun(&groups, "od", &txt);
    let odd = format!("{n}infixl 6 ◌_+_◌\nabbrev ◌_+_◌ : N → N → N\na _+_ b = a\n");
    let ok = format!(
    let ok = scope(&format!(
    let ok = scope(&format!("{NAT}\n{}", opened("  infixl 20 ◌⊕◌\n")));
    let Ok((groups, _, g)) = scope(src) else {
    let old = "is not in scope: an operator's argument places are written `◌`, as in";
    let op = |name: &str| format!("infix 0 {name}\nabbrev {name} : ℕ → ℕ → ℕ\n{name} = λ a b. a\n");
    let opened = |fixity: &str| {
    let opened = |used: &str| {
    let operator = "infixl 6 ◌⊕◌\nabbrev ◌⊕◌ {ℓ} : {A : Type ℓ} → A → A → Type ℓ\n";
    let opre = format!(
    let other = row("S", GlobalKind::Record);
    let others = row("a", field(other, 0));
    let outer = "; if it is from a goal, it may be the `n` that `t`'s signature binds, shown so because `n` means something else there: bind it on the left of the clause, `t {n = n'} … = …`; or it is one that a pattern or a λ passes over: name it there";
    let p = fun(&groups, "P", &txt);
    let p = fun(&groups, "proj", &txt);
    let pair = |field: &str, name: &str| (field.to_string(), name.to_string());
    let parts = res
    let paths = |src: &str| -> Vec<String> {
    let plain = row("d", GlobalKind::Def);
    let plain = src.rfind("⌈◌⌉ x").expect("the plain name");
    let plus = format!("{n}infixl 6 ◌+◌\nabbrev ◌+◌ : N → N → N\na + b = a\n");
    let plus = fun(&groups, "◌+◌", &txt);
    let plus_site = g
    let pre = format!(
    let pre = format!(
    let pre = format!(
    let pre = format!("{NAT}abbrev ⌜◌⌝ : Type 0 → Type 0\n⌜ A ⌝ = A\n");
    let qualifies = AskedOfView {
    let r = row("R", GlobalKind::Record);
    let read = |n: &str| std::fs::read_to_string(dir.join(n)).unwrap();
    let record = "record R : Type 0 where\n  infixl 7 ◌⊕◌\n  ◌⊕◌ : ℕ → ℕ → ℕ\n";
    let records = each(&|k| format!("record R{k} : Type 1 where\n  f : Type 0\n\n"));
    let refused = scope(&member("h t")).expect_err("hidden");
    let report = crate::session::check_file(
    let res = s.finish();
    let row = globals.push(GlobalEntry {
    let row = Import::lent(&super::nm("x"), GlobalId(0), None);
    let rows = |rows: &[GlobalId]| rows.to_vec();
    let run_together = |body: &str| {
    let s = Scoper::new("", &toks, &cst, FileId(0), &mut globals, stack);
    let s_ = globals.push(GlobalEntry {
    let said = lifted("f.@where.go.@where.h n");
    let said = report.stopped.expect("it is refused");
    let said = |declaration: &str| {
    let said = |l: Looks<'_>| {
    let scoped = |a_constructor: bool, src: &str| -> Result<(), String> {
    let ScopedKind::Data(odd) = &ms[1].kind else {
    let ScopedKind::Data(s1) = &groups[4].kind else {
    let ScopedKind::Function { clauses, .. } = &g.kind else {
    let ScopedKind::Function { clauses, .. } = &late.kind else {
    let ScopedKind::Function { clauses, ty, .. } = &plus.kind else {
    let ScopedKind::Function { ty, .. } = &k.kind else {
    let ScopedKind::Function { ty, .. } = &p.kind else {
    let ScopedKind::Mutual(ms) = &groups[2].kind else {
    let ScopedKind::Record(r) = &groups[5].kind else {
    let segments = ["a", "b", "ab"];
    let sequences = each(&|_| "(λ ◌b◌. z) ".to_string());
    let set = (groups.iter())
    let sharing = each(&|k| format!("abbrev ◌o◌a{k}_ : N → N → N → N\n◌o◌a{k}_ = λ x y w. x\n\n"));
    let show = |g: &GlobalTable, src: &str, ast: &Ast, t: TmRef| show_with(g, src, ast, t, ix);
    let sibling = TokIx(7);
    let signature = src.find(" ⌈◌⌉ :").expect("the declaration") + 1;
    let site = Site {
    let site = Site {
    let site = |name: &str| g.entries.iter().find(|e| e.name == name).unwrap().site.span;
    let site_of = |from: usize, len: usize| -> Vec<usize> {
    let sort = globals.push(GlobalEntry {
    let spelled = |item: &crate::matter::NamedItem| item.spelled().to_string();
    let spelling = |s: &str| AskedOfView {
    let sq = fun(&groups, "sq", &txt);
    let src = "abbrev A : Type 0\nA = ?\nabbrev B : A → Type 0\nB = ?\nabbrev P : (i j : 𝕀) → A [ i = 0 ↦ ? | j = 1 ↦ ? ]\nP = ?\nabbrev S : (a : A) × (b : A) × B a\nS = ?\nabbrev T : (y : A) → (x : (a : A) × B a) → B y\nT = ?\nabbrev N : A × (A × A)\nN = ?\nabbrev h : (i : 𝕀) → A\nh = λ i. hcom 0 1 ? [ i = 0 ↦ j. ? | ∀ k. k = i ↦ j. ? ]\n";
    let src = "abbrev A : Type 0\nA = ?\nmod _ (◌·◌ : A → A → A) (e : A) where\n  infixl 7 ◌·◌\n  infix 4 ◌≈◌\n  abbrev ◌≈◌ : A → A → Type 0\n  ◌≈◌ = ?\n  abbrev T : Type 0\n  T = (x : A) × x · e ≈ x\n";
    let src = "abbrev A : Type 0\nA = ?\nmod _ (◌·◌ : A → A → A) where\n  infixl 7 ◌·◌\n  abbrev sq : (x : A) → A → A\n  sq x = λ y. x · y\n";
    let src = "abbrev a : Type 1\na = Type 0\n";
    let src = "abbrev a : Type 1\na = Type 0\n";
    let src = "abbrev a : Type 1\na = Type 0\n";
    let src = "data ℕ : Type 0 where\n  zero : ℕ\n\nabbrev f : ℕ → ℕ → ℕ → ℕ\nf rw x y = rw\n";
    let src = "top : Type 1\ntop = Type 0\n\n\
    let src = [
    let src = format!(
    let src = format!(
    let src = format!(
    let src = format!(
    let src = format!(
    let src = format!(
    let src = format!(
    let src = format!("{NAT}\nabbrev f : ℕ → ℕ\nf z = z\nf (s n) = n\n");
    let src = format!("{NAT}\nabbrev t : ℕ → ℕ\nt m = do suc (← m)\n");
    let src = format!("{NAT}abbrev f : ℕ → ℕ\nf x = x ⊕ x\n");
    let src = text(&both, "do\n    x ← m\n    suc x\n    x");
    let src = text(BIND, "do\n    x ← m\n    suc x\n    x");
    let src = text(THEN, "do\n    m\n    x ← m\n    x");
    let src2 = "abbrev A : Type 0\nA = ?\nabbrev B : A → Type 0\nB = ?\nabbrev k : (a : A) (_ : A) → B a\nk = ?\n";
    let src4 = "abbrev A : Type 0\nA = ?\nabbrev P : (i : 𝕀) → (A [ i = 0 ↦ ? ])\nP = ?\n";
    let stack = antt_terms::StackBudget::UNLIMITED;
    let stack = antt_terms::StackBudget::UNLIMITED;
    let t = body("m >>= let k = m in λ a. k");
    let t = body(&both, "do\n    let k = suc m\n    x ← k\n    x");
    let t = fun(&groups, "T", &txt);
    let t = fun(&groups, "T", &txt);
    let t = row("T", GlobalKind::Sort);
    let table = |module: &str, whole: bool| ModuleExports {
    let table = |module: &str| {
    let taken = "`max` is a name part of an operator in scope and cannot be bound here; rename it";
    let text = |pre: &str, body: &str| format!("{NAT}\n{pre}\nabbrev t : ℕ → ℕ\nt m = {body}\n");
    let then_asked = |a: &Asked, t: &ModuleExports| {
    let Tm::Elim { cases, .. } = length.ast.get(clauses_of(length)[0].body) else {
    let Tm::Head(Head::Con(cs)) = late.ast.get(clauses[0].body) else {
    let Tm::Pi(bs, _) = k.ast.get(*ty) else {
    let toks = LAST_SCOPED.take().expect("a text was scoped");
    let told = |scanned: bool, src: &str| told(scanned, src).to_string();
    let told = |scanned: bool, src: &str| {
    let tuple = "abbrev f : Type 0\nf = λ (t , y). y\n";
    let twice = fun(&groups, "twice", &txt);
    let twice = scope_errs(&format!(
    let twice = |l: Looks<'_>| {
    let two = [(); 2].map(|()| {
    let txt = |t: TokIx| toks.text(&src, t).to_string();
    let txt = |t: TokIx| toks.text(&src, t).to_string();
    let txt = |t: TokIx| toks.text(&src, t).to_string();
    let txt = |t: TokIx| toks.text(&src, t).to_string();
    let txt = |t: TokIx| toks.text(&src, t).to_string();
    let txt = |t: TokIx| toks.text(&src, t).to_string();
    let txt = |t: TokIx| toks.text(src, t).to_string();
    let txt = |t: TokIx| toks.text(src, t).to_string();
    let txt = |t: TokIx| toks.text(src, t).to_string();
    let txt = |t: TokIx| toks.text(src, t).to_string();
    let txt = |t: TokIx| toks.text(src2, t).to_string();
    let txt = |t: TokIx| toks.text(src4, t).to_string();
    let ty = |name: &str| {
    let u = fun(&groups, "twice", &txt);
    let under = |body: &str| format!("{plus}abbrev u : N\nu = {body}\n");
    let used = "abbrev t : ℕ\nt = if zero then zero else zero\n";
    let used = |binder: &str, body: &str| format!("{n}abbrev f : N → N\nf = λ {binder}. {body}\n");
    let uses = format!("abbrev f : N\nf = z {sequences}\n");
    let walked = AskedOfView {
    let walks = s.ops_walks;
    let walks = s.ops_walks;
    let words = the_panic_of(std::panic::AssertUnwindSafe(|| {
    let words = the_panic_of(|| after_a_file(&[&[BlockBinds, Listed(OtherRole)]], false));
    let words = the_panic_of(|| after_a_file(&[&[LocalBinds, LocalBinds, AnotherSlot]], false));
    let words = the_panic_of(|| after_a_file(&[&[OpsFault::LayerDoesNotReport]], true));
    let writes = "use what the left of the clause writes for that argument";
    let z = globals.push(GlobalEntry {
    let zeros = |gr: &Scoped, k: usize| -> Vec<GlobalId> {
    looks.again(t, &[c]);
    Looks::new(&long, &more).get(GlobalId(5));
    marks.absorb(&more);
    marks.for_what_is_printed(|| looks.again(r, &[a, b]));
    marks.for_what_is_printed(|| looks.again(t, &[c]));
    match &c.lhs {
    match ast.get(t) {
    match clause(&told(true, "t : Type 1\nt = lib.Nope.x\n")) {
    match scope(src) {
    Ok((groups, res, globals))
    out
    panic!("too many missing names: {imported:?}");
    pub(super) file: FileId,
    s.check_ops_as_at_a_sequence(0);
    s.check_ops_as_at_a_sequence(1);
    s.check_ops_as_at_a_sequence(999);
    s.errors.iter().map(|e| e.message.finding()).collect()
    s.file(&cst.file, &mut FakeSession { file: FileId(0) })
    s.file(&cst.file, &mut FakeSession { file: FileId(0) })
    s.file(&cst.file, &mut sess).expect("scopes");
    s.import(Import {
    s.import(Import {
    s.plant(OpsFault::BlockBinds);
    s.plant(OpsFault::IndexForgetsUntold);
    scope(&ok).unwrap_or_else(|e| panic!("{e}"));
    show_with(g, src, ast, t, &indices_of(src))
    src: &str,
    src: &str,
    static FIELDS_OPENED: std::cell::RefCell<Option<FieldsOpened>> = const { std::cell::RefCell::new(None) };
    static LAST_SCOPED: std::cell::RefCell<Option<crate::token::Tokens>> = const { std::cell::RefCell::new(None) };
    t: TmRef,
    use crate::matter::scope::{Finding, FurtherOfADottedName, WholePath};
    use crate::matter::{Added, Matter};
    use crate::span::Span;
    use crate::span::Span;
    use crate::span::Span;
    use OpsFault::*;
    use OpsFault::*;
    use OpsFault::*;
    use OpsFault::*;
    use OpsFault::*;
    use OpsKey::*;
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }));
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
) -> crate::hash::Map<(u32, u32, u32), u32> {
) -> String {
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! a fake session that admits every group by handing out fresh global ids.
//! left-hand sides through their declared fixities, patterns, the resolution table — driven by
//! Scope-checking tests (spec §3): names to binders and globals, operators and
/// ([`Scoper::with_mentioned`]): that no module is found by the path, and how such a path is made; of the file's own module, that no such name is declared
/// [`indices_of`] for groups already scoped (a text that needs imports to scope), whose tokens are [`LAST_SCOPED`].
/// `=` is refused, and the refusal says that they need not be written there.
/// `_`, otherwise joined. And what gets nothing: two that are as near as each other; nothing near; a short name; an operator; and a spelling of which
/// `Ast::mentions` walks a term shared between two places once. A chain of sixty tuples, each
/// `open t use …` at the scope checker (docs/surface-syntax.md §2.2 "record", open): an
/// `open_declarations`.)
/// `open` in `mutual` is refused without stopping the file. A value that is more than a name is scoped before the `open`'s own names
/// `tests/entry.rs`): a string passes only if the scope checker chose the right binder and the
/// `Tm::for_each_ref` and `Tm::map_refs` name the same references in the same order, node by
/// `unfolding` line, at the head of a pattern, on an `open` line. What is no path is not listed. The one exception here: a probe's contents are
/// `x ⊕ x` beside `◌⊕◌ x x`; an imported `◌⊕◌` is in scope in all, and only the first uses it.
/// A `mod _` telescope is scoped once, at the header, and every group of the block gets a
/// A drift that no event reports is also caught by the next walk that the items read pay for, where a
/// A drift that no event reports is missed by the per-spelling check and caught by the walk at the
/// A local comes before a pending member: inside the definition of `◌⊕◌`, a λ binder of that name is
/// A module's exports are in the order of their spellings however they are given, those of one
/// A name is a sequence of atoms and holes, and `« »` makes one atom of what stands inside.
/// A name that is not in scope is asked whether the one name at hand that is near was meant. The guess is advice: what was found is
/// A name that the signature binds and the clause does not: the message says that a signature's names do not
/// A reading that goes on ([`Scoper::reading_on`]) lists every dotted name that it reads as a path ([`Scoper::paths`]) with no module's table at
/// A scope checker's first walk waits until the items read cover a step for each imported name: a short
/// A signature's level parameters are in scope in its clauses; writing one again on the left of
/// A spelling that a session's imports leave ambiguous, one of them a constructor, is an error in a
/// A tactic's name in a clause's PATTERN binds afresh, like any name that is no constructor's, also with patterns after it.
/// A word that is a name and a part of an operator is refused where the text could be read either way, and only there (spec §2.4, R1).
/// A Σ binder that is named like an operator binds the operator behind it, as it binds the plain name. Before it the declared one is meant.
/// above. In any other text, the older advice: a `use` line has to name the module; and there the own module's path is not read.
/// Admits everything: a function becomes a `Def`, a data declaration a `Sort` and its
/// admitter, kept separate as the scope checker's own oracle (these tests also import names,
/// After `unfold` and on an `unfolding` line the first kind of text gets the same advice, and the other kind none: nothing was fetched for it.
/// After an event that enters the spelling into the part maps, the per-spelling check looks into each
/// After each of many `enter` calls, [`NamedTables`]'s lookup by module answers as a walk of the whole map does. The names
/// after the spelling has passed one check.
/// An arrow inside a closed operator's hole: the parser cuts the text at the arrow before the operators are resolved, so the operator never meets its
/// An operator applied resolves to the binding that its name has written plainly at the same place,
/// An operator that a layer binds and never reported is caught by a walk.
/// and the last, a spelling that is a prefix of another, and none.
/// and there are walks besides the first and the last, but far fewer than sequences. Each text makes
/// antt has something surer to say (a habit from another language; a declaration further down). A name of the same characters, otherwise cut into
/// are bound, so it cannot mention them. (`pub open` is the parser's to refuse: tests/parse.rs,
/// are few enough that they recur, for the same module and for another.
/// atoms and holes, is offered however short it is, with a word on the marks.
/// Bruijn index, counted by the cache key's walk (`incr/key.rs`). A use holds its binder's id and
/// by the first and `Ast::graft` shifts by the second.
/// by the index and by the scope alike, so its name part is read as a name, which nothing binds.
/// check runs. If `to_the_end`, then scope an empty file, which ends with a walk.
/// closing part. The refusal says that the operator cannot hold a bare arrow, and what to write; in parentheses the function type is read. Where the
/// constructors, a record a `Record` and its fields. The same walk as `session.rs`'s syntactic
/// copy: a declaration inside the block spelled like a name the telescope used (here the block's
/// counted (`Scoper::places_compared`), not timed, so every machine gives the same verdict. Nothing else that is done with the block is counted.
/// discovered from the "not in scope" errors and imported as plain definitions (operator names
/// Each way of asking a table leaves its own mark on the list ([`Asked`]), under the table's module and view, and no other.
/// Every scope error the file's groups recorded, in order (the file goes on after each).
/// Every way of looking at the session's table of globals through [`Looks`] leaves its mark, found or not, and the three doors that are to leave
/// file's end: a lost binding, a list that lacks the spelling, and a list that holds it and should not.
/// For every use of a local in `src`'s groups, the span of the node that holds it and its de
/// hand. So a path whose module is still to be fetched hides none of the paths behind it, wherever it stands: in a term, on an
/// holding the one before it twice, has two to the power of sixty paths over sixty-one nodes: the
/// In a name antt's own text declares or binds, each part between `_` places is itself a name. The
/// Inside `mod _ (Γ)`, a binder that will share a kernel telescope with Γ — an inner block's
/// it is lifted: fixtures/surface/accept/core/DoNestedAction.antt, by `refl`. This file's `show` knows written binders alone.)
/// it lists, and never for another: a search for every parameter would cost the square of their number for each group. The comparisons are
/// it stands for.
/// item as other modules see it, shown `^f` here. Anywhere else the place shares no block with the item, and the tree is the bare name's, `f`. A `ruleset` takes
/// left at the first refusal, as the check that elaborates leaves them.
/// level of the operator before it; what follows it in the text is its own body's.
/// lexer reads that as a name, means the same.
/// list that should hold it, and the one that should not; after one that takes it out, into each again.
/// name are refused there.
/// no index; these tests' hand-written `#k` say which binder each variable must resolve to, and go
/// node, and as many as the node holds (counted off its `Debug` text) — `Ast::children` walks
/// none leave none. A marking that is dropped fails here.
/// nothing of its blocks. A projection function or a derived definition goes by the block of its record or data type; a point constructor takes nothing of the blocks.
/// on saying it. They now check the walk's count too (with the ten pinned keys of
/// one thing that a walk visits many or long, so a charge that is lost shows as too many walks.
/// opened atom is the projection from the opened value rebuilt at the use's depth, an opened
/// operator application heads `Head::ProjOf` over the same — also when a `×` binder earlier in
/// Over a whole file the walks over the operator index are charged a bounded number of steps per byte,
/// own constructor `zero`, which shares the name with ℕ's from there on; an imported or Prim name
/// parameter, a data or record declaration's parameter, a record field — may not repeat one of
/// pattern as in a term. With no constructor among them the pattern binds a variable in every
/// pattern or as an argument — leaves that operator's argument place empty, or the operator unfinished.
/// Print a term: locals as `#k`, globals and siblings by name, operator applications bracketed.
/// reach the clauses, and what to write.
/// read it.
/// reading. No `use` line can bring this about: two different things under one
/// refusal is the scope checker's, at the part, for the declaration it stands in; the file goes on.
/// Reported bindings pass the checks, whether they come, go, shadow or are shadowed.
/// run in dependency order with the few library names they assume imported. Missing names are
/// Scope a small text, whose end runs a walk. Then plant each round of `rounds` and run the check as
/// sequence begins.
/// shadowed by a definition works the same) leaves the telescope of later groups as the header
/// spelling as they were given; and `named` finds all of a spelling and nothing else: also the first
/// start of a comment, a name with a part that is none. It is the name it spells: the bare spelling, where the
/// term under many imports, such as one another front end hands in, is read without a walk.
/// text just ends, or something else follows, the refusal is as ever.
/// The first name part of a closed operator, written where a variable was meant — in a clause
/// The per-spelling check catches an index that has the operator's innermost local in the wrong slot.
/// The per-spelling check catches an index that wrongly says the operator is bound or unbound, also
/// the same with it and without. The rows: a binder; a definition of the file's, otherwise joined; a constructor; a sibling, one edit away; an atom that holds a
/// the scope checker's language.
/// the sequence makes the application's depth smaller than the sequence's final one —, and
/// The surface page's §1.1–1.6 examples (committed as `tests/fmt/page-*.antt`) scope-check when
/// To list the operators for a group of a `mod _` block ([`Scoped::opened`]), the scope checker searches the block's parameters once for each one that
/// Two imports of one spelling that are not both constructors leave it ambiguous: it is no operator,
/// walk has the right binders in force, in the right order, between the use and it.
/// walk must report the pending sibling at the bottom of the chain once, and must finish.
/// What `look` panics with.
/// what `x ⊕ x` under it means, and such a binder can have no fixity.
/// What a dotted name is told that may be meant for a module's whole path and leads nowhere. In a text that the loader has looked through
/// What a plug-in asks the scope checker of a row ([`crate::plugin::Scope::global`]) is marked.
/// where a sequence of no items begins: nothing was read since the walk, so only the per-spelling
/// which the session does not do yet). The clause compiler's tests drive it too.
/// Which tree a file's own whole path makes. Where a `mod _` block that is still open declares the item, it is the head that means the
/// whichever layer binds it, and in the pairs below when one binding shadows another. Each text puts
/// with a fixity from the table below), so that an edit to the page cannot silently fall out of
/// Written escaped, a name is declared, bound and used whatever it spells (§2.1): a reserved word, the
/// §2.3 "`do`": a nested action is lifted through what binds and assumes nothing, and is refused everywhere else, at its own brackets. (What it stands for where
/// §2.3 "`do`": the sugar is gone after scope checking, and what it leaves is the tree of the text that
/// §2.4: the λ or `let` that ends a sequence is an operand like a parenthesized one, whatever the
/// Γ's names, as a declaration of the block may not (s3 (4)); ordinary Π/λ/pattern binders may.
const AT_ITS_SPELLING: &str = "antt's list of operators in scope disagrees with the names in scope about `◌⊕◌⊖◌`, after `◌⊕◌⊖◌` was bound or went out of scope";
const BY_THE_LAST_WALK: &str = "antt's list of operators in scope disagrees with the names in scope about `◌⊕◌⊖◌`; found by the full check at the end of the file";
const LIST: &str = "infixr 5 ◌∷◌ ◌++◌\ndata List (A : Type 0) : Type 0 where\n  [] : List A\n  ◌∷◌ : A → List A → List A\n\nabbrev ◌++◌ : {A : Type 0} → List A → List A → List A\n[] ++ ys = ys\n(x ∷ xs) ++ ys = x ∷ (xs ++ ys)\n";
const NAT: &str = "pub data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\ninfixl 6 ◌+◌\nabbrev ◌+◌ : ℕ → ℕ → ℕ\nzero + n = n\nsuc m + n = suc (m + n)\n";
fn a_clause_apart_from_its_signature_is_named_at_both_ends() {
fn a_drift_that_no_event_tells_of_is_caught_at_the_end_of_the_file() {
fn a_drift_that_no_event_tells_of_is_caught_by_the_next_walk_that_is_paid_for() {
fn a_group_searches_for_the_place_of_a_parameter_only_if_it_lists_it() {
fn a_lambda_that_ends_a_sequence_is_an_operand() {
fn a_level_parameter_repeated_on_a_clauses_left_is_told_it_is_in_scope_already() {
fn a_local_operator_shadows_the_pending_member_of_its_name() {
fn a_name_that_is_not_in_scope_is_asked_whether_a_near_one_was_meant() {
fn a_name_the_signature_binds_is_said_to_be_that() {
fn a_nested_action_is_refused_wherever_it_cannot_be_lifted_from() {
fn a_part_that_is_a_name_too_is_refused_where_either_could_be_meant() {
fn a_path_that_leads_nowhere_is_told_by_whether_the_loader_has_looked() {
fn a_reading_that_goes_on_lists_every_path_with_no_table_at_hand() {
fn a_sigma_binder_rebinds_an_operator_applied_behind_it() {
fn a_tactics_name_is_a_pattern_variable() {
fn a_variable_spelled_like_a_first_name_part_is_told_how_to_be_written() {
fn a_where_helper_naming_its_own_function_says_why_it_is_out_of_scope() {
fn after_a_file(rounds: &[&[OpsFault]], to_the_end: bool) {
fn an_ambiguous_import_is_no_operator() {
fn an_ambiguous_spelling_that_may_be_a_constructor_binds_no_pattern_variable() {
fn an_arrow_that_cuts_a_closed_operator_short_is_named() {
fn an_escape_makes_one_atom() {
fn an_escaped_name_is_declared_bound_and_used() {
fn an_operator_applied_denotes_what_its_spelling_denotes_as_a_name() {
fn an_operator_that_a_layer_does_not_report_is_caught_at_the_end_of_the_file() {
fn an_operator_that_the_index_forgets_or_invents_is_caught_at_its_spelling() {
fn an_operator_that_the_part_maps_have_wrong_is_caught_at_its_spelling() {
fn an_operator_whose_local_the_index_has_in_another_slot_is_caught_at_its_spelling() {
fn an_own_path_makes_the_bare_names_tree_where_no_open_block_declares_the_item() {
fn assert_ref_tables_agree(ast: &Ast) {
fn binders_beside_module_parameters_are_fresh() {
fn clauses_of(g: &Scoped) -> &[Clause] {
fn do_is_sugar_for_the_two_names_in_scope_where_the_block_stands() {
fn each_way_of_asking_a_table_leaves_its_mark() {
fn each_way_of_looking_at_the_table_of_globals_leaves_its_mark() {
fn errors() {
fn every_part_of_a_declared_or_bound_name_is_itself_a_name() {
fn exports_are_found_by_their_spelling_however_they_were_given() {
fn fun<'g>(groups: &'g [Scoped], name: &str, txt: &dyn Fn(TokIx) -> String) -> &'g Scoped {
fn imported_constructors() {
fn indices_of_groups(
fn infix_constructor_patterns() {
fn locals_globals_and_operators() {
fn mentions_walks_a_shared_term_once() {
fn module_telescope_is_scoped_at_its_header() {
fn mutual_blocks_and_path_constructors() {
fn npats(c: &Clause) -> usize {
fn open_of_a_record_value() {
fn operator_named_binders() {
fn pi_sigma_and_cubical_binders() {
fn reported_operators_pass_the_checks() {
fn review_regressions_scope() {
fn scope_err(src: &str) -> String {
fn scope_errs(src: &str) -> Vec<String> {
fn show(g: &GlobalTable, src: &str, ast: &Ast, t: TmRef) -> String {
fn show_with(
fn the_first_walk_waits_until_what_is_read_covers_the_imports() {
fn the_panic_of(look: impl FnOnce() + std::panic::UnwindSafe) -> String {
fn the_surface_page_scopes() {
fn the_walks_over_the_operator_index_are_paid_for_by_what_is_read() {
fn what_a_plugin_asks_of_a_row_is_marked() {
fn what_named_tables_keep_is_what_a_walk_of_the_map_finds() {
fn where_blocks_modules_records() {
impl Admit for FakeSession {
pub(super) fn indices_of(src: &str) -> crate::hash::Map<(u32, u32, u32), u32> {
pub(super) fn scope(src: &str) -> Result<(Vec<Scoped>, Vec<Resolution>, GlobalTable), String> {
pub(super) struct FakeSession {
thread_local! {
use antt_text::atoms::Unmarked;
use crate::ast::*;
use crate::parse_file;
use crate::scope::*;
use crate::token::TokIx;
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
