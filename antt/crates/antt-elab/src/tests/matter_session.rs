















                                .contains("generated from this declaration was refused")
                                [crate::message::RunLimit::Steps]
                                e.message.raising().collect::<Vec<_>>(),
                            (matter_of(e), head.to_string())
                            );
                            // (what follows is the kernel's sentence, or that of the code which builds the definition)
                            assert!(said.contains("limit"), "{words}");
                            assert_eq!(
                            assert_eq!(e.limit, Some(crate::elab::error::Limit::Steps));
                            e.words()
                            let (head, said) = words.split_at(so_far + colon);
                            let colon = words[so_far..].find(": ").expect("a sentence follows");
                            let so_far = words.find("will not elaborate").expect("both say so");
                            let words = e.words();
                        .collect::<Vec<_>>()
                        .filter(|e| {
                        .map(|e| {
                        assert!(whole.starts_with(&format!("{module}.")), "{name:?}");
                        crate::session::CheckOptions::under(limits),
                        format!("{spelled} = {whole}").into()
                        Some(Value::String(module)),
                        Some(Value::String(whole)),
                        text,
                        Value::String(spelled),
                        || said.starts_with("in the kernel's check of it"))
                        })
                        })
                    "this file lies under library `l`'s `src/` as module `Prim`, which is not a usable module name — {why}; rename or move the file"
                    (
                    ("reason", Value::Array(clauses)) => (key, clauses.len().into()),
                    (_, field) => (key, walk(field)),
                    (said.starts_with("in its elaboration")
                    (spelled, None, None) => spelled.clone(),
                    ) => {
                    );
                    .then(|| (steps, e.clone()))
                    antt_terms::ErrorKind::ResourceLimit
                    errors
                    former: Former::PartialElement,
                    let bad = c.decls.iter().find(|d| d.name == "bad")?;
                    let c = crate::session::check_file_with(
                    let c = crate::session::check_file_with(text, opts);
                    let e = bad.errors.first()?;
                    let errors = c.decls.iter().flat_map(|d| d.errors.iter());
                    let limits = antt_terms::store::Limits::on(stack).with_max_steps(steps);
                    let limits = antt_terms::store::Limits::on(stack).with_max_steps(steps);
                    let opts = crate::session::CheckOptions::under(limits);
                    let said = e.words();
                    other => panic!("{other:?}"),
                    serde_json::json!({ "not_yet_data": "the-comparison-that-a-limit-stopped" }),
                    }
                "clauses",
                "confirmation",
                "data N : Type 0 where\n  z : N\n  s : N → N\n\n{numbers}record B : Type 0 where\n{fields}"
                "signature",
                "terms",
                "the definition `{name}` generated from this declaration was refused — the type and its constructors are admitted, but nothing is derived for it (no congruences, `NoConfusion` or `Below`), so matches that need injectivity or disjointness of its constructors, and structural calls more than one constructor deep, will not elaborate"
                "unification",
                "zonking"
                "{steps}: {found:?}"
                &crate::elab::error::ElabErrorKind::KernelRejected(
                )
                ),
                .collect()
                .collect()
                .collect();
                .collect::<serde_json::Map<_, _>>()
                .filter(its_own)
                .filter_map(|share| share["steps"].as_u64())
                .filter_map(|steps| {
                .flat_map(|steps| {
                .into(),
                .iter()
                .map(|(key, field)| match (&*key, field) {
                .map(|e| (e.span, code(e), e.expected(), e.actual()));
                .map(|k| format!("abbrev n{k} : N\nn{k} = {}\n\n", number(k)))
                .step_by(100)
                .step_by(3)
                .sum::<u64>(),
                abbrev big : N\nbig = dbl (dbl (dbl (dbl (dbl (dbl (dbl (dbl (dbl (dbl (s z))))))))))\n\n\
                abbrev dbl : N → N\ndbl z = z\ndbl (s n) = s (s (dbl n))\n\n\
                abbrev have : P big\nhave = mk big\n\nabbrev bad : P (s big)\nbad = have\n";
                assert!(!name.contains_key("out_of_reach"), "{name:?}");
                assert_eq!(raising, [crate::message::RunLimit::Steps])
                checked.stopped.expect("it is no module")
                compared: boundary_mismatch::ComparedOnAFace::PartAndAnEarlierPart {
                cut_short: cut_short()
                cut_short: cut_short(),
                data P : N → Type 0 where\n  mk : (n : N) → P n\n\n\
                face,
                false => serde_json::Value::Null,
                format!(
                found.iter().all(|it| whole.contains(it)),
                let checked = crate::session::check_path(&file, "", opts);
                let opts = crate::session::CheckOptions::on(stack);
                match (&name["spelled"], name.get("whole"), name.get("module")) {
                met: met.into(),
                r#"{{"code":"derived-definition-met-a-limit","definition":{{"module":"scratch.T","spelled":"{name}","whole":"scratch.T.{name}"}},"limit":"steps","sentence":{{"not_yet_data":"sentence-of-the-kernel"}}}}"#
                r#"{{"code":"file-in-no-library-of-its-project","file":{},"libraries":[{l}],"project_file":{}}}"#,
                r#"{{"code":"no-mod-lines-lead-to-the-file","file":{},"library":{l},"module":{{"spelled":"l.A","whole":"l.A"}},"why":{{"not_yet_data":"why-of-the-loader"}}}}"#,
                r#"{{"code":"path-is-no-module-name","file":{},"library":{l}}}"#,
                r#"{{"code":"project-file-cannot-be-used","file":{},"why":{{"not_yet_data":"why-a-project-file-cannot-be-used"}}}}"#,
                r#"{{"code":"unusable-module-name","file":{},"library":{l},"module":{{"spelled":"Prim","whole":"l.Prim"}},"why":{{"not_yet_data":"why-a-module-name-is-not-usable"}}}}"#,
                Some(crate::elab::error::Limit::Steps)
                stopped.words(),
                text(&project)
                text(file)
                text(file)
                text(file)
                text(file)
                text(file),
                true =>
                }
                })
                })
                })
                },
             abbrev add : N → N → N\nadd z n = n\nadd (s m) n = s (add m n)\n\
             abbrev big : N\nbig = dbl (dbl (dbl (dbl (dbl (dbl (dbl (dbl (s z))))))))\n\
             abbrev dbl : N → N\ndbl z = z\ndbl (s n) = s (s (dbl n))\n\
             abbrev Q : N → Type 0\nQ n = P (add big n)\n\
             data D : Type 0 where\n  c : (n : N) → Q n → D\n"
            "building this record's projection functions was refused — the record and its fields are admitted, but no `R.f` is: stopped at the step limit (8 steps a task, where the default is {})",
            "{at}"
            "{matter}"
            "{text}"
            "{}",
            &matter["met"]["bytes"],
            &matter["met"]["stood_at"],
            &matter["met"]["table"]
            &serde_json::json!("nodes")
            &serde_json::json!("table-full")
            &serde_json::json!("term-arena"),
            &serde_json::json!(1 << 16),
            &serde_json::Value::Null,
            &src[e.span.start as usize..e.span.end as usize],
            (
            (&e.kind, e.limit),
            (&matter["met"]["limit"], &matter["met"]["stood_at"]),
            (&serde_json::json!("steps"), &serde_json::json!(steps))
            (1..900)
            (200..1_500)
            (report.errors.first()).unwrap_or_else(|| panic!("{declaration} has no error: {text}"));
            )
            )
            )
            )
            )
            )
            ),
            ),
            );
            );
            );
            *place,
            .collect();
            .contains(" — it stopped while comparing two types");
            .expect("the session opens");
            .filter_map(|share| share["phase"]["form"].as_str())
            .find(|d| d.name == *declaration)
            .into()
            .into()
            .iter()
            .starts_with(&format!("{}: ", derived("E.NoConfusion").1)),
            .unwrap_or_else(|| panic!("no report of {declaration}: {text}"));
            .with_arena(antt_terms::syntax::ArenaCapacity::with_nodes(1 << 16));
            .words()
            [
            ]
            _ => assert!(raising.is_empty(), "{resource:?}: {raising:?}"),
            antt_terms::store::Limits::DEFAULT_MAX_STEPS
            assert!(
            assert!(c.stopped.is_none(), "{:?}", c.stopped);
            assert_eq!(
            boundary_mismatch::Finding::PrintingTheTwoValuesMetALimit {
            bytes: 9,
            bytes: 9,
            count(&stopped["steps"]) <= 2 * count(&matter["met"]["steps"]),
            crate::elab::error::ElabErrorKind::KernelRejected(antt_terms::ErrorKind::ResourceLimit),
            crate::elab::error::ElabErrorKind::NoModule,
            crate::matter::kernel_rejected::Finding::BuildingProjectionFunctionsMetALimit {
            data.collect::<Vec<_>>()
            e.words()
            failed_within: 7,
            format!(
            format!(
            format!(
            format!(
            format!(
            format!(
            format!(
            format!(r#"{{"code":"building-projection-functions-met-a-limit","met":{met}}}"#)
            format!(r#"{{"code":"no-project-file","file":{}}}"#, text(file))
            kinds,
            let c = crate::session::check_file_with(&text, options);
            let c = crate::session::check_file_with(&text, opts);
            let code = |e: &crate::elab::error::ElabError| e.message.matter().map(|it| it.code());
            let data = first
            let e = (c.decls.iter().find(|d| d.name == "B")?.errors.first())?;
            let file = file.clone();
            let first = c.decls.iter().filter_map(|d| d.errors.first());
            let found = under(steps);
            let its_own = |e: &&crate::elab::error::ElabError| e.kind.name().ends_with("Mismatch");
            let limits = antt_terms::store::Limits::on(stack).with_max_steps(steps);
            let numbers: String = (0..numbers)
            let options = crate::session::CheckOptions::under(limits);
            let opts = crate::session::CheckOptions::under(limits);
            let text = format!(
            let why = crate::project::check_module_name("Prim").expect_err("it is antt's own");
            limit: 8,
            limit: 8,
            match shown {
            matter_of(&e),
            met: met.into(),
            move |stack| {
            other => other,
            r#"{"arena":"ids-spent","bytes":null,"limit":"term-arena","steps":5,"stood_at":8}"#,
            r#"{"arena":"not-committed","bytes":null,"limit":"term-arena","steps":5,"stood_at":8}"#,
            r#"{"arena":"scratch-ids-spent","bytes":null,"limit":"term-arena","steps":5,"stood_at":8}"#,
            r#"{"arena":"table-full","bytes":null,"entries":7,"limit":"term-arena","steps":5,"stood_at":8,"table":"nodes"}"#,
            r#"{"bytes":9,"limit":"memory","steps":5,"stood_at":null}"#,
            r#"{"bytes":9,"limit":"memory-limit","steps":5,"stood_at":8}"#,
            r#"{"bytes":9,"limit":"rows","steps":5,"stood_at":8}"#,
            r#"{"bytes":9,"limit":"stack","steps":5,"stood_at":8}"#,
            r#"{"bytes":9,"limit":"steps","steps":5,"stood_at":8}"#,
            r#"{"bytes":9,"limit":"toil","steps":5,"stood_at":8}"#,
            r#"{"bytes":null,"limit":"ids","steps":5,"stood_at":8}"#,
            r#"{{"code":"printing-the-two-values-met-a-limit","compared":{{"form":"part-and-an-earlier-part","former":{{"form":"partial-element"}}}},{cut},"face":{{"not_written":"too-many-steps"}}}}"#
            resource,
            resource: antt_terms::store::Resource::StoreBytes,
            Resource::Ids,
            Resource::Memory,
            Resource::Rows,
            Resource::Stack,
            Resource::Steps | Resource::Toil => {
            Resource::Steps,
            Resource::StoreBytes => assert_eq!(raising, [crate::message::RunLimit::Memory]),
            Resource::StoreBytes,
            Resource::TermArena(ArenaFull::Commit),
            Resource::TermArena(ArenaFull::IdSpace),
            Resource::TermArena(ArenaFull::ScratchIds),
            Resource::TermArena(table),
            Resource::Toil,
            serde_json::json!([at.start, at.end])
            serde_json::json!({ "from": [body, body + 4], "to": [body + 4, body + 4] }),
            shares
            Some((e.kind.clone(), e.limit, matter_of(e)))
            Some(crate::elab::error::Limit::Arena)
            steps: 5,
            steps: 5,
            stopped.kind,
            stopped["compared"],
            stopped["steps"].as_u64().expect("a count")
            type_mismatch::Finding::PrintingTheTwoTypesMetALimit {
            Value::Array(items) => items.into_iter().map(walk).collect(),
            Value::Object(fields) => (fields.into_iter())
            Value::Object(name) if name.contains_key("spelled") => {
            with_places["matter"]["stopped"]["at"],
            }
            }
            }
            }
            }
            }
            };
         cap : (i : 𝕀) → N\ncap i = hcom 0 1 (s (s (s (s z)))) [ i = 0 ↦ j. dbl (s (s z)) ]\n\n\
         ccap : (i : 𝕀) → N\nccap i = com 0 1 (_. N) (s (s (s (s z)))) [ i = 0 ↦ j. dbl (s (s z)) ]\n\n\
         data Fam : N → Type 0 where\n  fam : (n : N) → Fam n\n\n\
         Ext : Type 0\nExt = (i k : 𝕀) → N [ i = 0 ↦ s (s z) | k = 0 ↦ dbl (s z) ]\n\n\
         faces : (i k : 𝕀) → [ i = 0 ∨ k = 0 ] → N\nfaces i k = [ i = 0 ↦ s (s z) | k = 0 ↦ dbl (s z) ]\n\n\
         have : Fam ({1})\nhave = fam ({1})\n\ntypes : Fam ({0})\ntypes = have\n\n\
         path : (i : 𝕀) → N [ i = 0 ↦ s z | i = 1 ↦ s z ]\npath i = dbl (s (s z))\n\n\
         sub : (i : 𝕀) → (N [ i = 0 ↦ s z ])\nsub i = dbl (s (s z))\n",
         Sub : (i k : 𝕀) → Type 0\nSub i k = N [ i = 0 ↦ s (s z) | k = 0 ↦ dbl (s z) ]\n\n\
         tubes : (p : (j : 𝕀) → N [ j = 0 ↦ z ]) (i k : 𝕀) → N\ntubes p i k = hcom 0 1 z [ i = 0 ↦ j. z | k = 0 ↦ j. p j ]\n\n\
        !found.is_empty(),
        "2 constructors in scope here share this name, and an entry of a `ruleset` names one item. Say which is meant: write it behind the name of its data type, as `ℕ.zero` is written",
        "`bad` was not admitted (it has holes or undetermined implicits, or was rejected), so this cannot be checked",
        "`g`'s result type lives in another universe than the block's earlier functions': one eliminator serves the whole block, with ONE motive universe — the result types of a `mutual` block's functions must all be in the same `Type κ`; declare `g` before the block: the block's functions do not all call each other",
        "`←` marks one equation, and `Good` is a set; mark its members where it is declared",
        "a `mutual` block holds data declarations only (one kernel signature) or definitions only (mutually recursive functions), not both; this block's data declarations mention none of its functions, so move them out, into a block of their own ahead of this one",
        "a `ruleset` lists lemmas, constructors, definitions to open and other sets, and `ℕ` is none of these",
        "a `ruleset` lists the bare names of declared lemmas, of constructors, of definitions to open and of other sets, and this entry is none of those. An applied lemma, a hypothesis, or a name that `open` brings in is written in the form's own list, beside the set",
        "abbrev bad : ℕ\nbad = true\n\nruleset OnBad = (bad)\n",
        "abbrev mutual\n  data E : Type 0 where\n    mk : (n : ℕ) → IsE n → E\n\n  IsE : ℕ → Type 0\n  IsE n = Help n\n\n  Help : ℕ → Type 0\n  Help n = ℕ\n",
        "abbrev mutual\n  data E : Type 0 where\n    mk : (n : ℕ) → IsE n → E\n\n  IsE : ℕ → Type 0\n  IsE n = ℕ\n",
        "abbrev mutual\n  data E : Type 0 where\n    mk : P zero → Q zero → E\n\n  P : ℕ → Type 0\n  P n = ℕ\n\n  Q : ℕ → Type 0\n  Q n = ℕ\n",
        "abbrev mutual\n  data Tree : Type 0 where\n    leaf : Tree\n\n  double : ℕ → ℕ\n  double n = n\n",
        "abbrev mutual\n  data U : Type 0 where\n    nat : U\n    pi : (a : U) → (El a → U) → U\n\n  El : U → Type 0\n  El nat = ℕ\n  El (pi a b) = (x : El a) → El (b x)\n",
        "abbrev mutual\n  data U : Type 0 where\n    nat : U\n    pi : El zero → U\n\n  El : ℕ → Type 0\n  El n = Aux n\n\n  Aux : ℕ → Type 0\n  Aux n = Aux2 n\n\n  Aux2 : ℕ → Type 0\n  Aux2 n = Prim.IsSet U\n",
        "abbrev mutual\n  data U : Type 0 where\n    nat : U\n    pi : El zero → U\n\n  El : ℕ → Type 0\n  El n = Aux n\n\n  Aux : ℕ → Type 0\n  Aux n = Prim.IsSet (Prim.Path _ nat nat)\n",
        "abbrev mutual\n  data U : Type 0 where\n    nat : U\n    pi : El zero → U\n\n  El : ℕ → Type 0\n  El n = Prim.IsSet (Prim.Path _ nat nat)\n",
        "Applied",
        "axiom l : 𝕀 → ℕ\n",
        "B",
        "B",
        "BackSet",
        "bad",
        "bad",
        "base",
        "by ℕ other",
        "data Bad : Type 0 where\n  bad : zero → Bad\n\nruleset OnBadCon = (bad)\n",
        "data Even : Type 0 where\n  base : Even\n\ndata Odd : Type 0 where\n  base : Odd\n\nruleset Shared = (base, nset)\n",
        "data N : Type 0 where\n  z : N\n  s : N → N\n\ndbl : N → N\ndbl n = n\n\n\
        "double",
        "double",
        "E",
        "E",
        "E",
        "El",
        "El",
        "El",
        "El",
        "g",
        "g",
        "g",
        "g",
        "Good",
        "IsE",
        "IsE",
        "l",
        "m",
        "mod _ (i : 𝕀) where\n  axiom m : ℕ\n",
        "mutual\n  data A {ℓ} : Type ℓ where\n    a : A\n  data B {ℓ κ} : Type ℓ where\n    b : B\n",
        "mutual\n  data E : Type 0 where\n    ez : E\n    es : O → E\n  data O : Type 0 where\n    os : E → O\n\nmutual\n  f : E → ℕ\n  f ez = zero\n  f (es o) = zero\n\n  g : O → Type 0\n  g (os e) = ℕ\n",
        "mutual\n  f {ℓ} : ℕ → ℕ\n  f zero = zero\n  f (suc n) = g n\n\n  g : ℕ → ℕ\n  g zero = zero\n  g (suc n) = f n\n",
        "no sampled limit stops that declaration's elaboration"
        "OnBad",
        "OnBadCon",
        "P",
        "ruleset Applied = (← by ℕ other, nset)\n",
        "ruleset Good = (nset, bset)\n\nruleset BackSet = (← Good)\n",
        "ruleset Sort = (ℕ, nset)\n",
        "Shared",
        "Sort",
        "the data declaration `E` mentions the function `IsE` of the same `mutual` block, and no signature, right-hand side or `where` block of it, or of anything it uses, mentions `E` — so the data type and the function are not defined through each other, and the block only needs splitting in order: declare `IsE` before `E`, outside this block (a `mutual` block holds data declarations only, or definitions only)",
        "the data declaration `E` mentions the function `IsE` of the same `mutual` block, and no signature, right-hand side or `where` block of it, or of anything it uses, mentions `E` — so the data type and the function are not defined through each other, and the block only needs splitting in order: declare `IsE`, `Help` before `E`, outside this block (a `mutual` block holds data declarations only, or definitions only)",
        "the data declaration `E` mentions the functions `P`, `Q` of the same `mutual` block, and no signature, right-hand side or `where` block of them, or of anything they use, mentions `E` — so the data type and the functions are not defined through each other, and the block only needs splitting in order: declare `P`, `Q` before `E`, outside this block (a `mutual` block holds data declarations only, or definitions only)",
        "the data declaration `U` mentions `El`, a function of the same `mutual` block, and `El` leads back to `U` through `Aux`, `Aux2`: a data type and a function each defined through the other — induction-recursion — which the kernel's theory of signatures does not admit (antt's docs/kernel/signatures.md R5)",
        "the data declaration `U` mentions `El`, a function of the same `mutual` block, and `El` leads back to `U` through `Aux`, `Aux` naming `nat` — inside this block `U`'s constructor, whatever else bears the name: a data type and a function each defined through the other — induction-recursion — which the kernel's theory of signatures does not admit (antt's docs/kernel/signatures.md R5)",
        "the data declaration `U` mentions `El`, a function of the same `mutual` block, and `El` leads back to `U`, `El` naming `nat` — inside this block `U`'s constructor, whatever else bears the name: a data type and a function each defined through the other — induction-recursion — which the kernel's theory of signatures does not admit (antt's docs/kernel/signatures.md R5)",
        "the data declaration `U` mentions `El`, a function of the same `mutual` block, and `El` leads back to `U`: a data type and a function each defined through the other — induction-recursion — which the kernel's theory of signatures does not admit (antt's docs/kernel/signatures.md R5)",
        "the data declarations of one `mutual` block form one kernel signature with ONE list of level parameters: `B` declares `{ℓ κ}` where `A` declares `{ℓ}`",
        "the data type of constructor `bad` was not admitted (it has holes or undetermined implicits, or was rejected), so this cannot be checked",
        "the functions of one `mutual` block share ONE list of level parameters (one eliminator serves them all): `g` declares `{}` where `f` declares `{ℓ}`",
        "the parameters of the `mod _` blocks around an axiom lead its type, and with them the type of `m` is a pretype, which is in no universe: an axiom's type lies in some `Type ℓ` (a pretype is, or has inside it, a cubical subtype, a partial type, or a function from `𝕀` or `𝔽`)",
        "the type of the axiom `l` is a pretype, which is in no universe: an axiom's type lies in some `Type ℓ` (a pretype is, or has inside it, a cubical subtype, a partial type, or a function from `𝕀` or `𝔽`)",
        "U",
        "U",
        "U",
        "U",
        "{matter}"
        "{matter}"
        "{text}\ndata P : N → Type 0 where\n  p : (n : N) → P n\n\
        "{}",
        "{}",
        "ℕ",
        "ℕ",
        "𝕀 → ℕ",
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
        ("ill/A.antt", &|file| {
        ("none/A.antt", &|file| {
        ("p/elsewhere/A.antt", &|file| {
        ("p/src/A.antt", &|file| {
        ("p/src/a.b/C.antt", &|file| {
        ("p/src/Prim.antt", &|file| {
        ("ResourceLimit", Some(crate::elab::error::Limit::Steps))
        (&matter["met"]["limit"], &matter["met"]["arena"]),
        (e.kind.name().as_str(), e.limit),
        (kind, limit),
        )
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
        *"module `L.Z` could not be loaded: not found (no module `L.Z` in this library)"
        *stopped.words(),
        // (a figure that a limit does not have is null)
        // (a host that asks only which module the file is gets the same sentence)
        // (a limit of memory is spoken of as one to raise too)
        // (one sentence whole, with the clause that is not data yet)
        // (the place: the body, `have`; its end is a place by itself. `matter_of` writes no place, so once more with the bytes)
        // (the sentence speaks of raising a limit only where whoever runs antt may set it; toil is allowed by the step)
        // (the two types are shown where a second run could reach the comparison)
        // (those of the run that left the comparison to the kernel, and of the run that says where)
        [crate::message::RunLimit::Steps]
        [crate::message::RunLimit::Steps]
        antt_terms::with_large_stack(move |stack| {
        antt_terms::with_large_stack(move |stack| {
        assert!(
        assert!(stopped["deciding"].is_null(), "{matter}");
        assert_eq!(
        assert_eq!(
        assert_eq!(
        assert_eq!(
        assert_eq!(
        assert_eq!(
        assert_eq!(
        assert_eq!(
        assert_eq!(
        assert_eq!(*e.words(), **words, "{text}");
        assert_eq!(asked.err().as_deref(), Some(&*stopped.words()), "{at}");
        assert_eq!(e.message.since(), Since::Whole, "{text}");
        assert_eq!(matter["code"], "elaboration-met-a-limit");
        assert_eq!(matter_of(&stopped), data(&file), "{at}");
        assert_eq!(raising, [crate::message::RunLimit::Memory]);
        assert_eq!(short(e, &src).to_string(), *matter, "{text}");
        assert_eq!(under(1200), whole);
        assert_eq!(whole.len(), 9, "{whole:?}");
        Box::new(PrintingMetALimit {
        c.decls.last().expect("D").errors[0].clone()
        check_file_with(&src, CheckOptions::under(limits))
        codes.push(e.message.matter().expect("a matter").code().to_string());
        compared += usize::from(shown);
        crate::elab::error::ElabError::of(crate::span::Span::new(0, 0), finding)
        crate::elab::error::ElabErrorKind::KernelRejected(antt_terms::ErrorKind::LevelTooLarge)
        crate::elab::error::ElabErrorKind::KernelRejected(antt_terms::ErrorKind::ResourceLimit)
        crate::report::matter_json(&mut with_places, &e.message, &|at| {
        deep(40)
        deep(41),
        e.kind,
        e.kind,
        e.message.raising().collect::<Vec<_>>(),
        e.message.raising().collect::<Vec<_>>(),
        e.words()
        e.words()
        e.words()
        e.words(),
        e.words().starts_with("the definitions that are generated from this declaration were refused before any was built — the type and its constructors are admitted, but nothing is derived for it (no congruences, `NoConfusion` or `Below`), so matches that need injectivity or disjointness of its constructors, and structural calls more than one constructor deep, will not elaborate: stopped at the step limit (1750 steps a task, "),
        entries: 7,
        for steps in (1..1200).step_by(37) {
        format!(
        format!(
        format!("{}{before}{}", "s (".repeat(300), ")".repeat(300))
        format!(r#"{{"code":"printing-the-two-types-met-a-limit",{cut}}}"#)
        if at == "p/src/Prim.antt" {
        json(
        json(
        let asked = crate::session::resolver_for(&file, antt_terms::StackBudget::UNLIMITED);
        let before = k.checked_sub(1).map_or("z".into(), |k| format!("n{k}"));
        let body = text.rfind("have").expect("the body") as u32;
        let c = crate::session::check_file_with(&read, opts);
        let c = crate::session::check_modules(&["L.Z".to_string()], &mut modules, opts)
        let checked = check(src.clone(), None);
        let count = |steps: &serde_json::Value| steps.as_u64().expect("a count of steps");
        let e =
        let e = crate::elab::error::ElabError::of(crate::span::Span::new(0, 0), matter);
        let e = of(resource);
        let file = put(at, "");
        let finding =
        let kinds: Vec<&str> = shares
        let limits = antt_terms::store::Limits::on(stack)
        let limits = antt_terms::store::Limits::on(stack).with_max_steps(1_750);
        let limits = antt_terms::store::Limits::on(stack);
        let limits = max_steps.map_or(limits, |most| limits.with_max_steps(most));
        let m = c.module("L.Z").expect("every root is accounted for");
        let matter: serde_json::Value = serde_json::from_str(&matter_of(&e)).expect("JSON");
        let met = antt_terms::store::ResourceLimitExceeded {
        let met = ResourceLimitExceeded {
        let mut modules = crate::session::MemoryModules(texts);
        let mut with_places = serde_json::json!({});
        let opts = crate::session::CheckOptions::on(stack);
        let opts = crate::session::CheckOptions::under(limits);
        let path = room.join(at);
        let raising: Vec<_> = e.message.raising().collect();
        let raising: Vec<_> = e.message.raising().collect();
        let refused = (170..216).step_by(4).find_map(|numbers| {
        let report = (checked.decls.iter().rev())
        let shares = stopped["phases"].as_array().expect("a list");
        let shown = e
        let src = format!("{BASE}{text}");
        let stopped = &matter["stopped"];
        let stopped = antt_terms::with_large_stack({
        let texts = [("L".to_string(), String::new())].into_iter().collect();
        let under = |steps| {
        let whole = under(antt_terms::store::Limits::DEFAULT_MAX_STEPS);
        m.stopped.clone().expect("it is stopped")
        match resource {
        match value {
        matter_of(&e)
        matter_of(&e),
        matter_of(&e),
        matter_of(&stopped),
        matter_of(&stopped),
        path
        r#"{"as_written":false,"axiom":"m = scratch.T.m","code":"type-of-an-axiom-is-a-pretype"}"#,
        r#"{"as_written":true,"axiom":"l = scratch.T.l","code":"type-of-an-axiom-is-a-pretype"}"#,
        r#"{"back":false,"code":"ruleset-entry-of-a-kind-that-no-ruleset-lists","entry":"ℕ"}"#,
        r#"{"back":false,"code":"ruleset-entry-shared-by-constructors","data_types":["Even","Odd"],"entry":"base"}"#,
        r#"{"back":true,"code":"ruleset-entry-is-no-bare-name"}"#,
        r#"{"before":["IsE = scratch.T.IsE","Help = scratch.T.Help"],"code":"mutual-block-only-needs-splitting","data":"E = scratch.T.E","functions":["IsE = scratch.T.IsE"]}"#,
        r#"{"before":["IsE = scratch.T.IsE"],"code":"mutual-block-only-needs-splitting","data":"E = scratch.T.E","functions":["IsE = scratch.T.IsE"]}"#,
        r#"{"before":["P = scratch.T.P","Q = scratch.T.Q"],"code":"mutual-block-only-needs-splitting","data":"E = scratch.T.E","functions":["P = scratch.T.P","Q = scratch.T.Q"]}"#,
        r#"{"closed_by":null,"code":"induction-recursion","data":"U = scratch.T.U","function":"El = scratch.T.El","through":["Aux = scratch.T.Aux","Aux2 = scratch.T.Aux2"]}"#,
        r#"{"closed_by":null,"code":"induction-recursion","data":"U = scratch.T.U","function":"El = scratch.T.El","through":[]}"#,
        r#"{"closed_by":{"constructor":"nat","named_by":"Aux = scratch.T.Aux"},"code":"induction-recursion","data":"U = scratch.T.U","function":"El = scratch.T.El","through":["Aux = scratch.T.Aux"]}"#,
        r#"{"closed_by":{"constructor":"nat","named_by":"El = scratch.T.El"},"code":"induction-recursion","data":"U = scratch.T.U","function":"El = scratch.T.El","through":[]}"#,
        r#"{"code":"back-on-a-set-in-a-ruleset","set":"Good"}"#,
        r#"{"code":"data-type-of-a-constructor-not-admitted","constructor":"bad","data_type":"Bad","one_of_several":false}"#,
        r#"{"code":"derived-definition-at-too-large-a-level","definition":{"module":"scratch.T","spelled":"E.NoConfusion","whole":"scratch.T.E.NoConfusion"},"sentence":{"not_yet_data":"sentence-of-the-kernel"}}"#
        r#"{"code":"host-says-that-the-file-is-no-module","file":"generated/Z.antt","why":{"not_yet_data":"why-a-host-says-that-a-text-is-no-module"}}"#
        r#"{"code":"module-could-not-be-loaded","module":{"spelled":"L.Z","whole":"L.Z"},"why":{"not_yet_data":"why-of-the-loader"}}"#
        r#"{"code":"mutual-block-of-data-and-definitions","first_function":"double = scratch.T.double"}"#,
        r#"{"code":"mutual-data-differ-in-level-parameters","declared":"B = scratch.T.B","first":"A = scratch.T.A","first_levels":["ℓ"],"levels":["ℓ","κ"]}"#,
        r#"{"code":"mutual-functions-differ-in-level-parameters","declared":"g = scratch.T.g","first":"f = scratch.T.f","first_levels":["ℓ"],"levels":[]}"#,
        r#"{"code":"mutual-functions-in-different-universes","first":"f = scratch.T.f","function":"g = scratch.T.g","parted":{"first":["g = scratch.T.g"],"then":["f = scratch.T.f"]}}"#,
        r#"{"code":"not-admitted","item":"bad"}"#,
        r#"{"code":"preparing-the-derived-definitions-met-a-limit","limit":"steps","sentence":{"not_yet_data":"sentence-of-the-kernel"},"sorts":[{"module":"scratch.T","spelled":"D","whole":"scratch.T.D"}]}"#
        refused.expect("refused")
        src[at.start as usize..at.end as usize].into()
        std::fs::create_dir_all(path.parent().expect("a folder")).expect("made");
        std::fs::write(&path, text).expect("written");
        table: ArenaTable::Nodes,
        }
        }
        }
        }
        })
        }),
        }),
        }),
        }),
        }),
        }),
        });
        });
        });
        });
        });
        };
        };
        };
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
    // (920 fields, after more and more numbers: the projection functions are the first thing for which the arena has no room)
    // (`big` is 1024 in unary: to tell `P big` from `P (s big)` walks both numerals)
    // (a declaration that was still being read for its derived definitions: no definition is named, since none was begun)
    // (at the largest level: the derived definitions stand a level above the type)
    // (directly, with a constructor named: no member stands between, and it is the function that names it)
    // (each stands on the one before it, so that no two share their nodes)
    // (one function that it mentions, and what that one uses)
    // (one function that it mentions, which uses no other)
    // (the type is none as it is written: the block's parameter makes it one)
    // (the way back is direct, and by the type's own name)
    // (through a second function, which names a constructor alone)
    // (through two, in the order of the way)
    // (two types that take steps to read back: forty constructors in each)
    // (two)
    // (what no word prints: whose constructors they are)
    // (what was not admitted is the data type: a constructor is no declaration)
    /// where the file lies in the room, and its matter, given its path
    ] {
    ];
    antt_terms::with_large_stack(move |stack| {
    antt_terms::with_large_stack(move |stack| {
    assert!(
    assert!(
    assert!(
    assert!(codes.is_sorted(), "{codes:?}");
    assert!(compared > 0, "no sampled limit shows the two types");
    assert!(found.contains(&derived("N.NoConfusion")), "{found:#?}");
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
    assert_eq!((e.limit, e.message.raising().count()), (None, 0));
    assert_eq!(e.message.since(), Since::Whole, "{}", e.words());
    assert_eq!(matter["code"], "building-projection-functions-met-a-limit");
    assert_eq!(stopped.kind, crate::elab::error::ElabErrorKind::NoModule);
    assert_eq!(stopped.words(), "this is no crate's");
    crate::report::matter_json(&mut o, &e.message, &|_| serde_json::Value::Null);
    crate::report::matter_json(&mut o, &e.message, &|at| {
    fn walk(value: Value) -> Value {
    for (at, data) in rows {
    for (resource, met) in [
    for (steps, e) in found {
    for (text, declaration, place, words, matter) in ROWS {
    let (kind, limit, matter) = antt_terms::with_large_stack(move |stack| {
    let _ = std::fs::remove_dir_all(&room);
    let _ = std::fs::remove_dir_all(&room);
    let cut = r#""cut_short":{"failed_within":7,"met":{"bytes":9,"limit":"memory-limit","steps":5,"stood_at":8}}"#;
    let cut_short = || {
    let deep = |n: usize| format!("{}z{}", "s (".repeat(n), ")".repeat(n));
    let derived = |name: &str| {
    let e = antt_terms::with_large_stack(move |stack| {
    let e = of(Resource::Steps);
    let e = super::matter_decl::first_error(text).expect("refused");
    let face = crate::matter::ShownTerm::NotWritten(crate::matter::NotWritten::TooManySteps);
    let fields: String = (0..920).map(|k| format!("  a{k} : N\n")).collect();
    let found: std::collections::BTreeSet<(String, String)> =
    let found: Vec<(u64, crate::elab::error::ElabError)> =
    let json = |matter: Matter| {
    let l = r#"{"spelled":"l"}"#;
    let matter: serde_json::Value = serde_json::from_str(&matter).expect("JSON");
    let mut codes: Vec<String> = Vec::new();
    let mut compared = 0;
    let mut o = serde_json::json!({});
    let mut o = serde_json::json!({});
    let no = crate::session::NoModule::by_a_host(path, "this is no crate's".to_string());
    let number = |k: usize| {
    let of = |resource| {
    let path = std::path::Path::new("generated/Z.antt");
    let project = put("p/antt-project.json", r#"{"name":"l"}"#);
    let put = |at: &str, text: &str| {
    let read = format!(
    let room = std::env::temp_dir().join(format!("antt-matter-no-module-{}", std::process::id()));
    let rows: [Row<'_>; 6] = [
    let stopped = antt_terms::with_large_stack(|stack| {
    let stopped = no.refusal();
    let table = ArenaFull::Table {
    let text = "data E : Type 16777216 where\n  ez : E\n  es : E → E\n";
    let text = "data N : Type 0 where\n  z : N\n  s : N → N\n";
    let text = "data N : Type 0 where\n  z : N\n  s : N → N\n\n\
    let text = format!(
    let text = |path: &std::path::Path| serde_json::json!(path.display().to_string());
    o["matter"].take().to_string()
    put("ill/antt-project.json", "{");
    put("p/src/Lib.antt", "");
    type Row<'a> = (&'a str, &'a dyn Fn(&std::path::Path) -> String);
    use antt_terms::store::{Resource, ResourceLimitExceeded};
    use antt_terms::syntax::{ArenaFull, ArenaTable};
    use crate::matter::clauses::{Former, PrintingMetALimit};
    use crate::matter::{Matter, boundary_mismatch, type_mismatch};
    walk(o["matter"].take())
    }
    }
    }
    }
    }
    })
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
//! its wording from changing unnoticed. Nothing but these rows reads a field that no word prints. Those that no text is known to reach have their words pinned in `matter/tests.rs`.)
//! The findings that `session.rs` itself makes, each on a real text: what a Rust caller gets, field by field. (These rows hold the words too: only a test that spells a finding's sentence keeps
/// ([`short`]). In the order of the codes.
/// (A record's projection functions: `a_limit_met_while_projection_functions_are_built_has_its_data`.) The data, and each sentence whole
/// `tactics.rs`, `plugin.rs`, `native_key.rs`; or its words pinned in `matter/tests.rs`.)
/// A declaration whose own elaboration met a limit: the frame of its data by a text, swept over some limits: the limit's figures, the place, the six shares, which add up to the task's steps, and
/// A limit that is met while a record's projection functions are built: the finding with the limit's figures, its kind, and its sentence whole, by hand, with each kind of limit's figures as the
/// A module that a host asks for by name, and that cannot be loaded. (What else stops a module has its data held where a test draws it: `tests/carried.rs`, `below.rs`, `modules.rs`,
/// An error's `matter` as the report writes it ([`crate::report::matter_json`]), made short, for a row that can be read. A name is its spelling, and `spelled = whole` if it has a whole
/// An error's `matter` as the report writes it ([`crate::report::matter_json`]), whole but for its places, each of which is `null`: for the tests of other files too.
/// being read for them, and one at too large a level.
/// Each row: a text, which stands after [`BASE`]; the declaration that carries the error; the text at the error's place; its words, whole; the matter of its first error, EVERY FIELD
/// name, which then begins with its module's; a place is the text that stands there; a reason, whose data has tests of its own, is the number of its clauses.
/// report writes them; and then by a text, under a small term arena. (A step limit falls on the record first.)
/// takes a type that nothing determines.
/// the comparison that it stopped in, which is not data yet.
/// The numbers and the truth values, each with a proof that it is a set; a second proof of that for the numbers, of which antt knows nothing; and a function that passes a proof on and
/// The rest of such a finding's data, which the sweep above takes for granted: one refusal of each kind, whole.
/// The seventh reason: what a host's own resolver says of a text ([`crate::ide::Surface::with_resolver`]; that the words reach an editor's session: `tests/ide.rs`).
/// The words have steps of their own: a refusal that is found under a step limit has the place and the matter that it has under none.
/// up to what the kernel, or the code that builds the definition, said.
/// What is refused, for no fault of antt's, of the definitions that antt makes for a declaration: a derived definition that met a limit (swept over the limits), a declaration that was still
/// Why a file is no module of a library: each of the six, drawn by a file on the disk. (Their words, whole: `matter/tests.rs`; from the command line: `crates/antt/tests/cli_no_module.rs`.)
];
const BASE: &str = "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\nabbrev nset : Prim.IsSet ℕ\nnset = hlevel\n\ndata Bool : Type 0 where\n  true false : Bool\n\nabbrev bset : Prim.IsSet Bool\nbset = hlevel\n\naxiom other : Prim.IsSet ℕ\n\nabbrev by : (A : Type 0) → Prim.IsSet ℕ → Prim.IsSet ℕ\nby A h = h\n\n";
const ROWS: &[(&str, &str, &str, &str, &str)] = &[
fn a_generated_definition_that_the_kernel_refuses_has_its_data() {
fn a_limit_met_while_projection_functions_are_built_has_its_data() {
fn a_refusal_whose_printing_met_a_limit_has_all_its_fields() {
fn a_root_that_cannot_be_loaded_has_its_data() {
fn an_elaboration_that_met_a_limit_has_its_data() {
fn check(src: String, max_steps: Option<u64>) -> Checked {
fn each_finding_of_the_session_has_its_data() {
fn each_reason_why_a_file_is_no_module_has_its_data() {
fn no_step_limit_takes_a_refusals_data() {
fn short(e: &crate::elab::error::ElabError, src: &str) -> Value {
fn what_the_resolver_of_a_host_says_has_its_data() {
pub(super) fn matter_of(e: &crate::elab::error::ElabError) -> String {
use crate::message::Since;
use crate::session::{CheckOptions, Checked, check_file_with};
use serde_json::Value;
}
}
}
}
}
}
}
}
}
}
}
}
