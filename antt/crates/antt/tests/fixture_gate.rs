



































                                "; decided by {}",
                                "{}: {msg}",
                                "{}: {msg}",
                                antt_elab::report::edit_text(e)
                                p.strip_prefix(&root).unwrap_or(p).display()
                                p.strip_prefix(&root).unwrap_or(p).display()
                            ": `{}` is {:?} and not admitted by its signature: {}",
                            "normal form of `{name}` differs from {}:\n  expected: {}\n  actual:   {}",
                            "unknown fixture flag `{other}` (known: --allow-holes)"
                            "{}: orphan .core.nf sidecar (no .core.antt beside it)",
                            "{}: {msg}",
                            "{}: {msg}",
                            && p.with_extension("").with_extension("antt").exists() => {}
                            )),)
                            ));
                            ));
                            .chain(o.decided_by.iter().map(|e| format!(
                            .chain(o.note.iter().map(|h| format!("; note {h}")))
                            .collect::<String>()
                            .iter()
                            .map(|c| format!("; tried {}", antt_elab::report::constraint_text(c)))
                            _ => "HasHoles".into(),
                            d.name,
                            d.status,
                            failures.push(format!(
                            failures.push(format!(
                            got.trim_end()
                            nf_path.display(),
                            p.display()
                            p.strip_prefix(&root).unwrap_or(p).display()
                            p.strip_prefix(&root).unwrap_or(p).display()
                            rendered(d)
                            run_surface_file(p, Some(under), Default::default(), &mut count, stack)
                            run_surface_file(p, Some(under), natives, &mut count, stack)
                            Status::Unsolved => "Unsolved".into(),
                            want.trim_end(),
                        "`-- code: {code} {of}`: neither line 1 nor an `-- also:` line names `{of}`"
                        "`-- message: {m}`: `{user}`'s depends_on_axioms is {:?}",
                        "`-- message: {m}`: `{user}`'s depends_on_holes is {:?}",
                        "`-- nf: {name}` but no sidecar {}",
                        "`{name}` was admitted; expected rejection [{kind}]"
                        "`{name}`: expected [{kind}], got [{got}]: {}",
                        "`{name}`: no error line contains the pinned message `{m}`; the errors were:\n{text}"
                        "`{of}`: expected its first error to have the code `{code}`, got {got:?}"
                        "`{}` was also rejected: {}",
                        "an accept-with-axioms fixture's `-- message:` lines read `<user> -> <axiom>` (a depends_on_axioms entry) or `<user> ->` (it rests on none), found `{m}`"
                        "an accept-with-holes fixture's `-- message:` lines read `<user> -> <holed>` (a depends_on_holes entry), found `{m}`"
                        "module `{}`: the first check did not accept it (this test says nothing of why: check `lib` itself)",
                        "module `{}`: the first check, over an empty cache, took some of it from the cache",
                        "module `{}`: the second check did not load it from the cache that the first filled (its origin: {:?}; its cached file: {:?})",
                        "sidecar {} but no `-- nf: <definition>` header on line 2",
                        "Unsolved: {} — {} : {} was not determined{}",
                        "{name}: its content hashes in the first session ({}) are not those in the second ({})",
                        "{name}: the first session took it on trust, so it did not elaborate it"
                        "{name}: the second session checked it, so it did not take it from its cached file"
                        "{name}: the {has} session holds it, and the {lacks} does not"
                        "{shown}: `{}` is {:?}: {}",
                        "{}: a core-format file (.core.antt/.core.nf) under fixtures/surface/{under}/; surface fixtures are plain .antt",
                        "{}: unexpected file in fixtures/native/{under}/",
                        "{}: unexpected file in fixtures/surface/{under}/",
                        "{}: unexpected file in fixtures/{under}/ (kernel fixtures are <Name>.core.antt with an optional <Name>.core.nf; a plain .antt is the surface language's and lives under fixtures/surface/)",
                        && p.with_file_name(antt_elab::project::PROJECT_FILE).exists() => {}
                        && p.with_file_name(antt_elab::project::PROJECT_FILE).exists() => {}
                        )
                        ));
                        ));
                        ));
                        ));
                        ));
                        .and_then(|l| l.trim().strip_prefix("-- nf:"))
                        .find(|d| d.status != Status::Admitted)
                        .first()
                        .into(),
                        .iter()
                        .map(str::trim);
                        .map(|d| format!("`{}` {:?}", d.name, d.status))
                        .map(|e| e.kind.name())
                        .map_err(|e| format!("`-- nf: {name}`: {e}"))?;
                        .normal_form(&name, core_text::BY)
                        .unwrap_or_else(|| match d.status {
                        a.hashes, b.hashes
                        antt_elab::session::check_path(p, &m.src, opts.clone()).normal_form(n)
                        d.depends_on_axioms
                        d.depends_on_holes
                        d.name,
                        d.status,
                        errs.join("; ")
                        failures.push(format!(
                        failures.push(format!(
                        failures.push(format!(
                        failures.push(format!("{shown}: {msg}"));
                        false => ("second", "first"),
                        format!(
                        if let Err(msg) =
                        if let Err(msg) =
                        if name.ends_with(".report.json")
                        m.name
                        m.name
                        m.name, m.origin, m.checked_file
                        nf_path.display()
                        nf_path.display()
                        o.constraints
                        o.id,
                        o.origin.describe,
                        o.ty.glued,
                        other.name,
                        p.display()
                        p.display()
                        p.display()
                        p.display()
                        rendered(d)
                        rendered(other)
                        return Err(format!(
                        return Err(format!(
                        run_surface_file(p, None, Default::default(), &mut count, stack)
                        true => ("first", "second"),
                        {
                        {
                        }
                        }
                        });
                    "" => d.depends_on_axioms.is_empty(),
                    "--allow-holes" => allow = true,
                    "accepted, but it declares nothing — an accept fixture must admit something, or pass something on by a `pub use` line"
                    "expected every declaration admitted, but `{}` is {:?}: {}",
                    "expected the verdict accepted:with-axioms, got {}{why}",
                    "expected the verdict accepted:with-holes, got {}{why}",
                    "it rests on the axiom `{}`: such a fixture says `-- expect: accept-with-axioms`",
                    "LIBRARY-GATE: lib/{}: {e}",
                    "normal form of `{name}` differs from {}:\n  expected: {}\n  actual:   {}",
                    "rejected with [{kind}] as expected, but before any definition was being read, not in `{want}`: {e}"
                    "rejected with [{kind}] as expected, but in `{got}`, not in `{want}`: {e}"
                    "the run lists the axioms {listed:?}, and the kernel holds with no body {held:?}"
                    "{}: unexpected file in fixtures/surface/libraries/",
                    && !names_its_children_alone(&code.join("\n"))
                    && !passes_names_on_alone(&m.src)
                    && m.decls.iter().all(|d| !d.reused);
                    (checked.decls.iter().find(|d| d.name == of)).and_then(|d| d.errors.first());
                    )
                    )),
                    )),
                    )),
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
                    ..antt_elab::session::CheckOptions::on(stack)
                    .decls
                    .decls
                    .expect("all three are offered"),
                    .find(|d| !matches!(d.status, Status::Admitted | Status::Axiom))
                    .find(|d| d.status != Status::Admitted && !d.assumed)
                    .iter()
                    .iter()
                    .map(|d| format!(": `{}` is {:?}: {}", d.name, d.status, rendered(d)))
                    .map(|d| {
                    .select("nat,char,string")
                    .unwrap_or_default();
                    .unwrap_or_default();
                    .unwrap_or_else(|e| panic!("LOADED-GRAPHS: the {which} check: {e}"))
                    // (by the road that `antt nf` takes: a check of the file)
                    // a report golden beside its fixture (tests/report.rs `report_goldens`)
                    _ => d.depends_on_axioms.iter().any(|a| a == axiom),
                    _ => failures.push(format!(
                    _ => failures.push(format!(
                    _ if *p == root.join(under).join(antt_elab::project::PROJECT_FILE) => {}
                    _ if *p == root.join(under).join(antt_elab::project::PROJECT_FILE) => {}
                    _ if core => failures.push(format!(
                    admitted = false;
                    allow_holes: header_allow_holes(&src).expect("a header"),
                    antt_elab::project::PROJECT_FILE
                    axiom.whole_name()
                    continue;
                    continue;
                    continue;
                    count += 1;
                    d.errors
                    d.name,
                    d.status,
                    decoded += 1;
                    failures.push(e.to_string());
                    failures.push(format!(
                    failures.push(format!(
                    failures.push(format!(
                    failures.push(format!(
                    failures.push(format!(
                    failures.push(format!(
                    failures.push(format!(
                    failures.push(format!(
                    failures.push(format!(
                    failures.push(format!("{shown}: declares nothing"));
                    failures.push(format!("{shown}: stopped: {}", e.render(&m.src)));
                    format!(
                    got.trim_end()
                    if !p.with_extension("antt").exists() {
                    if got.trim_end() != want.trim_end() {
                    if let Err(msg) =
                    if let Err(msg) = check_nf(p, nf_name, by_a_file_check) {
                    if let Err(msg) = run_one(p, under, stack) {
                    if name == "EDITS.jsonl"
                    if name == "README.md"
                    let (has, lacks) = match made.contains_key(name) {
                    let by_a_file_check = |n: &str| {
                    let errs: Vec<String> = d.errors.iter().map(|e| e.render(&m.src)).collect();
                    let got = session
                    let nf_name = (src.lines().next())
                    let want = std::fs::read_to_string(&nf_path).map_err(|e| format!("{e}"))?;
                    m.decls
                    natives,
                    nf_path.display(),
                    other => {
                    others += 1;
                    p.display()
                    panic!("lib/native-text/{}: {e}", antt_elab::project::PROJECT_FILE)
                    rendered(d)
                    return Err("accepted, but it contains no definitions — an accept fixture must admit something".into());
                    return Err(format!(
                    return Err(format!(
                    return Err(format!(
                    return Err(format!(
                    return Err(format!(
                    return Err(format!(
                    return Err(format!(
                    return Err(format!(
                    return Err(format!(
                    return Err(format!(
                    return Err(format!(
                    return Err(format!(
                    return Err(format!("`-- message: {m}`: no declaration `{user}`"));
                    return Err(format!("`-- message: {m}`: no declaration `{user}`"));
                    return Err(format!("no declaration `{name}` was reached"));
                    Some("antt") => {
                    Some("antt") => {
                    Some("json")
                    Some("nf") if p.with_extension("antt").exists() => {}
                    Some("nf") if p.with_extension("antt").exists() => {}
                    verdict.name()
                    verdict.name()
                    want.trim_end(),
                    {
                    |p| p.strip_prefix(&root).unwrap_or(p).display().to_string(),
                    || m.name.clone(),
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    })
                    };
                    };
                "` (`Prim.Native.Nat.",
                "a `{kind}` line must stand right after line 1, among the other header lines (`-- message:`, `-- nf:`, `-- flags:`, `-- also:`, `-- code:`)"
                "expected rejection [{kind}], got [{}]: {e}",
                "expected to be rejected with [{kind}], but it was accepted"
                "FIXTURE-GATE: {} failure(s):\n{}",
                "header says {expect:?} but the file is under {under}/"
                "header says {expect:?} but the file is under {under}/"
                "imported module `{}` was not admitted: {why}",
                "LIBRARY-GATE: {} failure(s):\n{}",
                "LOADED-GRAPHS: {} failure(s) (this test's comment says what a red means):\n{}",
                "no fixtures found under {} — the gate refuses to pass vacuously",
                "no fixtures found under {} — the gate refuses to pass vacuously",
                "no library fixture (a tree with an {}) under {}/libraries — the gate refuses to pass vacuously",
                "no modules under {}/src — the gate refuses to pass vacuously",
                "of `native.Nat`",
                "SURFACE-FIXTURE-GATE: {} failure(s):\n{}",
                "the two sides may simply be different. If they should be equal, what stands between them may be `",
                "Then: write `simp unary_clauses at h` to rewrite the type of a term `h`, or `simp unary_clauses t` to rewrite the goal for `t` to prove, with `from native.Numerals use unary_clauses`.",
                "{fixture}: no note of the kind {kind:?} among {kinds:?}"
                "{name}: {said}"
                &path,
                &src,
                (None, false) => {}
                (None, true) => {
                (Some(name), false) => {
                (Some(name), true) => {
                (Some(want), None) => Err(format!(
                (Some(want), Some(got)) if want != *got => Err(format!(
                )),
                )),
                )),
                ));
                ));
                ));
                ));
                ));
                ));
                ),
                );
                );
                .as_ref()
                .chain(by_no_test)
                .chain(d.obligations.iter().map(|o| {
                .chain(elsewhere)
                .chain(read.keys().filter(|n| !made.contains_key(*n)))
                .collect()
                .collect();
                .collect();
                .collect::<Vec<_>>()
                .collect::<Vec<_>>()
                .errors
                .expect("nat is offered"),
                .expect("nat is offered"),
                .expect("nat is offered"),
                .expect("read above");
                .expect("the project file");
                .filter(|(_, name)| !name.is_empty())
                .filter(|(kind, name)| !kind.is_empty() && !name.is_empty())
                .first()
                .into(),
                .into(),
                .iter()
                .join("\n")
                .join("\n");
                .keys()
                .map(K::key)
                .map(|(code, name)| (code, name.trim()))
                .map(|(kind, name)| (kind.trim(), name.trim()))
                .map(|e| e.render(&m.src))
                .map(|e| e.render(&src))
                .map(|name| name.to_string())
                .map(|note| note.kind)
                .map_or(String::new(), |e| e.render(&module.src));
                .ok_or_else(|| format!("`-- also:{l}` does not read `-- also: [Kind] <name>`"))
                .ok_or_else(|| format!("`-- code:{l}` does not read `-- code: <code> <name>`"))
                .or_else(|| {
                .select("nat")
                .select("nat")
                .select("nat")
                .stopped
                .unwrap_or_default();
                .unwrap_or_else(|e| panic!("lib/native/{}: {e}", antt_elab::project::PROJECT_FILE));
                .unwrap_or_else(|e| panic!("lib/native/{}: {e}", antt_elab::project::PROJECT_FILE));
                .unwrap_or_else(|e| panic!("the library outside: {e}"));
                .unwrap_or_else(|e| panic!("the library outside: {e}"));
                .unwrap_or_else(|e| {
                .unwrap_or_else(|| panic!("no {name}"));
                .unwrap_or_else(|| panic!("no {name}"));
                // (as for a surface fixture: any report of an internal fault of antt's, which the verdict may not show)
                // a declaration withheld for undetermined metavariables (spec §5.7) has no error:
                // a library may say what it is for beside its project file
                // against the obligations' text; one with goals alone is `HasHoles`
                // and there the incremental oracle writes its edits of the library down (`the_edits_of_the_fixture_are_written_down`)
                // its pinned kind is the pseudo-kind `Unsolved`, and the pinned messages are matched
                // the extension alone makes a file core format: `.core.antt`, sidecar `.core.nf`
                1,
                _ => failures.push(format!(
                _ => failures.push(format!("{shown}: unexpected file under lib/src/")),
                _ => Ok(()),
                _ if name == antt_elab::project::PROJECT_FILE => libraries += 1,
                antt_elab::project::PROJECT_FILE,
                antt_elab::session::check_library(&project, lib, opts.clone())
                antt_elab::session::CheckOptions {
                assert!(refusal.contains("`omega`"), "{name}: {refusal}");
                assert!(said.contains(words), "{name}: no {words:?} in: {said}");
                assert_eq!(said, "", "{name}");
                continue;
                copy(&entry.path(), &to.join(entry.file_name()));
                count += 1;
                dir: dir.clone(),
                e.kind.name()
                Err(e) => panic!(
                Err(e) => return Err(format!("expected to be accepted, but: {e}")),
                Err(e) => {
                failures.extend(internal::in_caught(&shown, &m.caught));
                failures.extend(internal::in_decls(&shown, &m.decls));
                failures.join("\n")
                failures.join("\n")
                failures.join("\n")
                failures.join("\n")
                failures.len(),
                failures.len(),
                failures.len(),
                failures.len(),
                failures.push(format!("{shown}: {why} (docs/packaging.md §2.2)"));
                failures.push(format!("{}: `{}` {:?}: {why}", m.name, d.name, d.status));
                failures.push(format!("{}: `{}` {:?}: {why}", m.name, d.name, d.status));
                failures.push(format!("{}: {}", m.name, e.render(&m.src)));
                failures.push(format!("{}: {}", m.name, e.render(&m.src)));
                false => Default::default(),
                for d in m.decls.iter().filter(|d| d.status != Status::Admitted) {
                if !a.of_the_library {
                if !d.depends_on_holes.iter().any(|h| h == holed) {
                if !from_source {
                if !holds {
                if !m.accepted() {
                if !matches!(m.origin, ModuleOrigin::Artifact { .. }) {
                if !named && other.status.is_rejected() && !other.errors.is_empty() {
                if !text.lines().any(|l| l.contains(m)) {
                if a.hashes != b.hashes {
                if admitted && let Some(p) = &m.path {
                if d.status == Status::Admitted {
                if got != kind {
                if got != Some(code) {
                if let Some(e) = &m.stopped {
                if m.decls.is_empty()
                if name.ends_with(".core.antt") {
                if of != name && !also.iter().any(|(_, n)| *n == of) {
                items_of(&elaborated.globals, library),
                items_of(&loaded.globals, library),
                kinds.contains(&kind),
                let (Some(a), Some(b)) = (made.get(name), read.get(name)) else {
                let (user, axiom) = (user.trim(), axiom.trim());
                let (user, holed) = (user.trim(), holed.trim());
                let code: Vec<&str> = (src.lines().filter(|l| !l.starts_with("--"))).collect();
                let core = name.ends_with(".core.antt") || name.ends_with(".core.nf");
                let first =
                let from_source = !matches!(m.origin, ModuleOrigin::Artifact { .. })
                let got =
                let got = first.and_then(|e| e.message.matter()).map(|m| m.code());
                let holds = match axiom {
                let mut admitted = true;
                let name = p.file_name().and_then(|n| n.to_str()).unwrap_or("");
                let name = p.file_name().and_then(|n| n.to_str()).unwrap_or("");
                let named = other.name == name || also.iter().any(|(_, n)| other.name == *n);
                let shown = m.path.as_ref().map_or_else(
                let shown = p.strip_prefix(&root).unwrap_or(p).display().to_string();
                let Some((user, axiom)) = m.split_once("->") else {
                let Some((user, holed)) = m.split_once("->") else {
                let Some(d) = checked.decls.iter().find(|d| d.name == name) else {
                let Some(d) = checked.decls.iter().find(|d| d.name == user) else {
                let Some(d) = checked.decls.iter().find(|d| d.name == user) else {
                let src = below_the_license(&m.src);
                let why = checked
                let why = checked
                let why = d.errors.first().map_or(String::new(), |e| e.render(&m.src));
                let why = d.errors.first().map_or(String::new(), |e| e.render(&m.src));
                m.name
                match f {
                match p.extension().and_then(|e| e.to_str()) {
                match p.extension().and_then(|e| e.to_str()) {
                modules += 1;
                Ok(_) => {}
                Ok(c) => c,
                Ok(d)
                Ok(o) if o.is_empty() => {
                Ok(p) => p,
                refused(kind, name)?;
                return Err(
                return Err("a surface reject fixture must name the declaration: `-- expect: reject [Kind] <name>`".into());
                return Err(format!(
                return Err(format!(
                return Err(format!(
                return Err(format!(
                return Err(format!(
                return Err(format!(
                root.display()
                root.display()
                root.display()
                root.display()
                said.matches("simp unary_clauses at h").count(),
                Some("antt") => {}
                Some("antt") if !name.ends_with(".core.antt") => {
                Some("jsonl")
                Some("md")
                Some("nf") if p.with_extension("antt").exists() => {}
                Some("nf") if p.with_extension("antt").exists() => {}
                std::fs::copy(entry.path(), to.join(entry.file_name())).expect("a copy");
                threads: 0,
                true => antt_terms::native::NativeRegistry::new(antt_native::ALL)
                {
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                } else if !b.on_trust {
                } else if a.on_trust {
                } else if name.ends_with(".core.nf") {
                } else {
                } else {
                })
                }))
                });
                },
                };
                };
                };
                };
                };
                };
                };
            "`-- expect: accept-with-axioms` is for surface fixtures; a core fixture that declares an axiom says `-- expect: accept`"
            "`-- expect: accept-with-holes` is for surface fixtures; a core file has no holes"
            "`-- nf: {name}` but no sidecar {}",
            "abbrev F : ℕ → Type 0\nF zero = ℕ → ℕ\nF (suc _) = ℕ → ℕ → ℕ\n\nabbrev x : F (2 ^ 2 ^ 40)\nx = λ y. y\n",
            "abbrev g : {n : ℕ} → Id ℕ (n + 1) (2 ^ 2 ^ 40) → ℕ\ng _ = 0\n\nabbrev x : ℕ\nx = g refl\n",
            "from Prim.Native.Nat use ℕ, suc, ◌+◌, ◌-◌, ◌≤◌
            "line 1 must be `-- expect: accept` or `-- expect: reject [Kind] <definition>`, found `{first}`"
            "LOADED-GRAPHS: {decoded} item(s) of {modules} module(s) elaborated, then decoded from the cache; {others} of the prelude"
            "NATIVE-FIXTURE-GATE: {} failure(s):\n{}",
            "native/accept/EachCallOfARowHasItsLastTries.antt",
            "native/accept/RewritingBesideNumerals.antt",
            "native/reject/ACallAtAVariableIsNoNumeral.antt",
            "run this gate with debug assertions on, as plain `cargo test` does: without them the kernel does not check again what it derives for a data declaration"
            "run this gate with debug assertions on, as plain `cargo test` does: without them the kernel does not check again what it derives for a data declaration"
            "sidecar {} but no `-- nf:` header",
            "stopped before the end of the file: {}",
            "stopped before the end of the file: {}",
            "SURFACE-FIXTURE-GATE: {count} fixture(s) under {} ({libraries} librar{})",
            "surface/accept/axioms/AnAxiomOnAnUnfoldingLineIsIdle.antt",
            "surface/accept/clauses/ABlankOfACallIsLeftToATactic.antt",
            "surface/accept/core/APrintedBlankIsReadAsABlank.antt",
            "surface/accept/holes/ABlankAmongAHolesArgumentsWaitsForTheHole.antt",
            "surface/accept/holes/InASketchAClauseThatLeavesABlankOpenIsCompiledAsBefore.antt",
            "surface/accept/holes/InASketchAClauseThatLeavesABlankOpenIsCompiledAsBefore.antt",
            "surface/reject/axioms/AnAxiomInAMutualBlock.antt",
            "surface/reject/core/TwoPairsFitAConjunctionOfBlanks.antt",
            "surface/reject/hits/AClashBesideAProbeIsTheDeclarationsError.antt",
            &dir,
            (!name.is_empty()).then(|| name.to_string()),
            (drawn.iter().map(|(kind, _)| *kind))
            (l.trim().split_once(' '))
            (l.trim().strip_prefix('[').and_then(|r| r.split_once(']')))
            )),
            )),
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
            ..antt_elab::session::CheckOptions::on(stack)
            ..antt_elab::session::CheckOptions::on(stack)
            ..antt_elab::session::CheckOptions::on(stack)
            ..antt_elab::session::CheckOptions::on(stack)
            ..antt_elab::session::CheckOptions::on(stack)
            ..antt_elab::session::CheckOptions::on(stack)
            ..CheckOptions::on(stack)
            ..CheckOptions::under(limits)
            .expect("a folder")
            .expect("all three are offered");
            .expect("all three are offered");
            .expect("the module");
            .expect("the module");
            .expect("the module");
            .find(|m| m.name == "native.Numerals")
            .find(|m| m.name == "outside")
            .find(|m| m.name == "outside.Outside")
            .map(|e| e.expect("an entry"))
            .select("nat,char,string")
            .select("nat,char,string")
            .unwrap_or_else(|e| panic!("lib/native-text: {e}"));
            .unwrap_or_else(|e| panic!("lib/native: {e}"));
            .unwrap_or_else(|e| panic!("LOADED-GRAPHS: {}: {e}", file.display()));
            .unwrap_or_else(|e| panic!("the copy of lib/native: {e}"));
            // (a member of a `mutual` block refused as a whole shares the verdict with no error of
            // (and one with axioms: the fixture's own verdict says whether it rests on them)
            // (the advice stands once, in the note under the refusal, after the words that the two sides may simply be different)
            // (the first check must have elaborated everything and the second loaded everything)
            // axioms. (This run has no cache, so its session holds every module that it reports.)
            // its own: that is the named declaration's rejection, not another one)
            // the declaration `name`, which must have ended rejected with `kind` as the kind of its first error
            // The run's list, which is made from the reports, names what the kernel holds with no body, and no more, but for the built-in
            0, 0x7f, 0x80, 0x7ff, 0x800, 0xd7ff, 0xe000, 0xffff, 0x10000, 0x10ffff,
            ] {
            allow_holes,
            antt_elab::project::Project::read(&root.join(antt_elab::project::PROJECT_FILE))
            antt_elab::project::Project::read(&root.join(antt_elab::project::PROJECT_FILE))
            antt_elab::project::Project::read(&root.join(antt_elab::project::PROJECT_FILE))
            antt_elab::project::Project::read(&root.join(antt_elab::project::PROJECT_FILE))
            antt_elab::project::Project::read(&root.join(antt_elab::project::PROJECT_FILE))
            antt_elab::session::check_library(&project, project.libraries.len() - 1, opts)
            antt_elab::session::check_library(&project, project.libraries.len() - 1, opts)
            antt_elab::session::Verdict::Accepted => true,
            antt_elab::session::Verdict::AcceptedWithAxioms => true,
            antt_elab::session::Verdict::AcceptedWithHoles => allow_holes,
            antt_elab::session::Verdict::RejectedUser
            assert!(
            assert!(!refusal.contains("unary_clauses"), "{name}: {refusal}");
            assert!(!said.contains("use a lemma about"), "{name}: {said}");
            assert!(words.contains("(10000000000000000 steps a task"), "{words}");
            assert_eq!(
            assert_eq!((checked.verdict(), broke), (Verdict::Accepted, vec![]));
            assert_eq!(checked.verdict(), Verdict::StepLimit);
            assert_eq!(d.status, Status::Admitted, "{name}: {why}");
            assert_eq!(d.status, Status::Admitted, "{}", d.name);
            assert_eq!(d.status, Status::Rejected, "{name}");
            cache: Some(Cache {
            check_nf(path, nf_name.as_deref(), |n| checked.normal_form(n))
            check_nf(path, nf_name.as_deref(), |n| checked.normal_form(n))
            check_nf(path, nf_name.as_deref(), |n| checked.normal_form(n))
            d.errors
            deps,
            deps: vec![0],
            dir.join("Outside.antt"),
            e.render(&src)
            e.render(&src)
            Err(e) => match (name, &e.definition) {
            Err(e) if e.kind.name() != kind => Err(format!(
            failures.is_empty(),
            failures.join("\n")
            failures.len(),
            failures.push("nothing was decoded: the test refuses to pass vacuously".to_string());
            failures.push(format!(
            failures.push(format!(
            failures.push(format!(
            failures.push(format!(
            for (code, of) in codes {
            for (kind, name) in &also {
            for (p, why) in &checked.unusable {
            for d in m.decls.iter().filter(|d| d.status != Status::Admitted) {
            for d in m.decls.iter().filter(|d| d.status != Status::Admitted) {
            for f in flags.split_whitespace() {
            for m in &checked.modules {
            for m in &elaborated.modules {
            for m in &loaded.modules {
            for m in messages {
            for m in messages {
            for m in messages {
            for name in made
            for other in &checked.decls {
            for p in &files {
            for p in &files {
            for p in &files {
            for words in [
            for_a_report: true,
            held.sort();
            if !["a_power_at_a_successor", "a_sum_at_a_small_numeral"].contains(&name) {
            if checked.decls.is_empty() && !passes_names_on_alone(&src) {
            if entry.path().is_dir() {
            if got.trim_end() != want.trim_end() {
            if let Some(axiom) = checked.axioms_rested_on().first() {
            if let Some(d) = checked.decls.iter().find(|d| d.status != Status::Admitted) {
            if let Some(e) = &m.stopped {
            if let Some(e) = &m.stopped {
            if libraries == 1 { "y" } else { "ies" }
            if listed != held {
            if verdict != Verdict::AcceptedWithAxioms {
            if verdict != Verdict::AcceptedWithHoles {
            K::NotChecked,
            K::PatternRead,
            K::ProbeNotJudged,
            K::UnfoldingHelp,
            K::UnfoldsNothing,
            K::WaitedFor,
            K::WaitingTerm,
            K::WhichRunIsTold,
            K::WithItsBlock,
            kind.trim().to_string(),
            let (elaborated, loaded) = (check("first"), check("second"));
            let (iface, body) = (hex(g.iface_hash(DefId(i))), hex(g.body_hash(DefId(i))));
            let (made, read) = (
            let broke = internal::in_checked("an internal fault of antt's", &checked);
            let bytes: String = c.to_string().bytes().map(|b| format!("{b} ∷ ")).collect();
            let check = |which: &str| {
            let checked = antt_elab::session::check_path(
            let checked = check_file_with(&src, opts());
            let checked = check_path(&path, &src, opts());
            let checked = match antt_elab::session::check_library(&project, lib, opts.clone()) {
            let d = (module.decls.iter().find(|d| d.name == name))
            let d = (module.decls.iter().find(|d| d.name == name))
            let d = refused(&kind, &name)?;
            let got = normal_form(name).map_err(|e| format!("`-- nf: {name}`: {e}"))?;
            let item = shown(&d.name, d.admission, format!("{iface} {body}"));
            let item = shown(&r.name, r.admission, hex(g.record_hash(RecordId(i))));
            let item = shown(name, d.admission, hex(g.data_hash(DataId(i))));
            let kinds: Vec<K> = (checked.decls.iter().flat_map(|d| &d.noted))
            let library = &project.libraries[lib].name;
            let literal = c.escape_unicode();
            let mut files = Vec::new();
            let mut files = Vec::new();
            let mut files = Vec::new();
            let mut held: Vec<String> = (checked.globals.trust_report().assumed.iter())
            let mut listed: Vec<String> = checked.axioms().iter().map(|a| a.whole_name()).collect();
            let name = &d.sorts[0].name;
            let name = p.file_name().and_then(|n| n.to_str()).unwrap_or("");
            let natives = match fixture.starts_with("native/") {
            let path = fixtures_root().join(fixture);
            let path = fixtures_root().join(name);
            let refusal = d.errors[0].render(&module.src);
            let refused = |kind: &str, name: &str| {
            let said = (d.notes.iter().map(|(_, words)| words.as_str()))
            let shown = p.strip_prefix(&root).unwrap_or(p).display().to_string();
            let Some(name) = name else {
            let src = format!("from Prim.Native.Nat use ℕ, zero, suc, ◌+◌, ◌^◌\n\n{huge}");
            let src = std::fs::read_to_string(&path).expect("a text");
            let src = std::fs::read_to_string(&path).unwrap_or_else(|e| panic!("{fixture}: {e}"));
            let text = rendered(d);
            let verdict = checked.verdict();
            let verdict = checked.verdict();
            let want = std::fs::read_to_string(&nf_path).map_err(|e| format!("{e}"))?;
            let why = d
            let why = m
            let words = checked.decls.last().expect("x").errors[0].render(&src);
            listed.extend(antt_elab::session::BUILT_IN_AXIOMS.map(String::from));
            listed.sort();
            match (nf_name, nf_path.exists()) {
            match antt_elab::project::Project::read(&root.join(antt_elab::project::PROJECT_FILE)) {
            match p.extension().and_then(|e| e.to_str()) {
            match p.extension().and_then(|e| e.to_str()) {
            match result {
            MET.len() + 1
            name: "outside".to_string(),
            name: "outside".to_string(),
            natives,
            natives,
            natives: antt_terms::native::NativeRegistry::new(antt_native::ALL)
            natives: antt_terms::native::NativeRegistry::new(antt_native::ALL)
            natives: antt_terms::native::NativeRegistry::new(antt_native::ALL)
            natives: antt_terms::native::NativeSet::none_of(registry),
            natives: antt_terms::native::NativeSet::none_of(registry),
            nf_path.display()
            nf_path.display()
            Ok(())
            Ok(())
            Ok(())
            Ok(_) => Err(format!(
            out.insert(format!("data declaration `{name}`"), item);
            out.insert(format!("definition `{}`", d.name), item);
            out.insert(format!("record declaration `{}`", r.name), item);
            out.push(p);
            panic!(
            panic!(
            panic!(
            panic!(
            project.libraries[0].src().expect("a library of files"),
            return Err(format!(
            return Err(format!(
            return Err(format!(
            return Err(format!(
            root.display(),
            session_wanted: true,
            source: antt_elab::project::Source::Folder { src: dir.clone() },
            source: antt_elab::project::Source::Folder { src: dir.clone() },
            text += &format!("\nat{i} : bytes \"{literal}\" ≡ {bytes}[]\nat{i} = refl\n");
            text.matches(at_h).count() + text.matches(of_the_goal).count(),
            use antt_elab::session::Verdict;
            use antt_elab::session::Verdict;
            walk(&p, out);
            walk(&root.join(under), &mut files);
            walk(&root.join(under), &mut files);
            walk(&root.join(under), &mut files);
            {
            | antt_elab::session::Verdict::BodyNotHanded
            | antt_elab::session::Verdict::MemoryLimit
            | antt_elab::session::Verdict::NoModule => false,
            | antt_elab::session::Verdict::OutOfMemory
            | antt_elab::session::Verdict::OutOfStack
            | antt_elab::session::Verdict::RejectedElaboratorBug
            | antt_elab::session::Verdict::StepLimit
            || l.starts_with("--")
            || l.starts_with([' ', '}'])
            || names_its_children_alone(l)
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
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
            }),
            },
            };
            };
            };
            };
            };
            };
        "a_power_at_a_successor",
        "a_product_at_a_successor",
        "a_sum_at_a_small_numeral",
        "a_sum_at_a_successor",
        "less_nothing",
        "one_more",
        &src,
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (_, None)
        (_, Some(under)) => {
        (Expect::Accept, "accept") | (Expect::Reject(..), "reject") => {}
        (K::NeverHolds, "surface/accept/cubical/DeadBinders.antt"),
        (K::Tactic, "surface/accept/core/Simp.antt"),
        (K::TacticIdleEntry, "surface/accept/core/Simp.antt"),
        (K::TacticReadByOthers, "surface/accept/core/Cc.antt"),
        (None, false) => Ok(()),
        (None, true) => Err(format!(
        (Some(name), false) => Err(format!(
        (Some(name), true) => {
        )
        )
        )),
        )),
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
        );
        );
        );
        );
        );
        );
        );
        *count += 1;
        .and_then(|l| l.trim().strip_prefix("-- nf:"))
        .and_then(|r| r.split_once(']'))
        .any(|kind| rest.starts_with(kind))
        .collect()
        .collect()
        .collect();
        .expect("written");
        .iter()
        .map(str::trim)
        .map(|l| {
        .map(|l| {
        .map(|n| n.trim().to_string());
        .next()
        .strip_prefix("-- expect: reject [")
        .to_string();
        // (a core file that declares an axiom is accepted or rejected like any other: that front end has no verdict of its own for it)
        // (an imported module with holed declarations admitted by their signatures is in order
        // (the core format has no holes)
        // (the six, and one that is made up for the order of the set)
        // `<user> -> <holed>`
        // `<user> ->` for a declaration that rests on none
        // `accepted:with-axioms`; `-- message:` lines pin `depends_on_axioms`, as `<user> -> <axiom>` for an entry and as
        // `accepted:with-holes`; `-- message:` lines pin `depends_on_holes` entries, as
        // for a fixture stated under --allow-holes)
        // header and is checked as `antt check` would check it, through the project file
        // library fixtures (docs/packaging.md §2.2): trees with an `antt-project.json` at their
        // once, dependencies first — the verdicts `antt check` gives file by file — with the
        // root and modules under `src/`, importing each other; every module carries the usual
        // signature (status has-holes, `assumed`), at least one of the latter — the verdict
        // The lines as another library writes them, with the `use` line that the refusal names and no other for the set's members.
        // the whole library in ONE session (session::check_library): every module elaborated
        // thread's stack budget in the kernel's default limits, as `antt check` passes them
        // under --allow-holes: every declaration admitted or a holed one admitted by its
        // under no flag: every declaration admitted or an axiom, and the file declares an axiom or rests on one — the verdict
        // what lies under src/ that is neither a module nor a pinned normal form's sidecar
        ] {
        ] {
        ];
        _ => {
        antt_elab::session::CheckOptions {
        any = true;
        assert!(
        assert!(!checked.modules.is_empty());
        assert!(checked.modules.iter().any(|m| m.name == "text.Text"));
        assert!(count > 0, "no fixtures under {}", root.display());
        assert!(failures.is_empty(), "{}", failures.join("\n"));
        assert!(failures.is_empty(), "{}", failures.join("\n"));
        assert!(module.decls.len() > 250);
        assert!(module.stopped.is_none(), "{:?}", module.stopped);
        assert!(module.stopped.is_none(), "{:?}", module.stopped);
        assert_eq!(
        assert_eq!(project.libraries[0].name, "text");
        copy(
        eprintln!(
        eprintln!(
        eprintln!("FIXTURE-GATE: {count} fixture(s) under {}", root.display());
        eprintln!("LIBRARY-GATE: {count} module(s) under {}", root.display());
        Expect::Accept
        Expect::Accept => {
        Expect::Accept => {
        Expect::AcceptWithAxioms
        Expect::AcceptWithAxioms => Err(
        Expect::AcceptWithAxioms => {
        Expect::AcceptWithHoles
        Expect::AcceptWithHoles => Err(
        Expect::AcceptWithHoles => {
        Expect::Reject(
        Expect::Reject(kind, name) => match result {
        Expect::Reject(kind, name) => {
        failures.extend(internal::in_library(&checked));
        failures.extend(internal::in_library(&checked));
        false => text,
        for (i, c) in characters.filter_map(char::from_u32).enumerate() {
        for (kind, fixture) in drawn {
        for d in &module.decls {
        for entry in std::fs::read_dir(from)
        for huge in [
        for lib in 0..project.libraries.len() {
        for lib in 0..project.libraries.len() {
        for m in &checked.modules {
        for m in &checked.modules {
        for name in [
        for name in ["of-a-term", "of-the-goal"] {
        for name in MET {
        for p in &files {
        for p in &files {
        for under in ["accept", "reject"] {
        for under in ["accept", "reject"] {
        for under in ["accept", "reject"] {
        hashes,
        if !failures.is_empty() {
        if !failures.is_empty() {
        if !failures.is_empty() {
        if !failures.is_empty() {
        if !usable {
        if (after_line_one(src).skip(in_header)).any(|l| l.trim().starts_with(kind)) {
        if count == 0 {
        if count == 0 {
        if count == 0 {
        if let Some(d) = d {
        if let Some(d) = d {
        if let Some(flags) = rest.strip_prefix("flags:") {
        if let Some(r) = r {
        if libraries == 0 {
        if modules == 0 || decoded == 0 {
        if p.is_dir() {
        K::CasesNotChecked,
        K::ElimOnATerm,
        K::ImplicitBinders,
        K::Internal,
        K::LargeSolution,
        K::NoTypesRecorded,
        K::SolvedLate,
        K::TacticChoseData,
        K::VariableLikeAConstructor,
        keys
        keys.sort_unstable();
        l.is_empty()
        l.starts_with("pub use ") || l.starts_with("pub from ")
        let (at_h, of_the_goal) = (" = simp unary_clauses at h\n", " = simp unary_clauses h\n");
        let (mut modules, mut decoded, mut others) = (0, 0, 0);
        let _ = std::fs::remove_dir_all(&dir);
        let _ = std::fs::remove_dir_all(&dir);
        let _ = std::fs::remove_dir_all(&dir);
        let _ = std::fs::remove_dir_all(&dir);
        let _ = std::fs::remove_dir_all(&dir);
        let _ = std::fs::remove_dir_all(&dir);
        let bare = text.replace(at_h, " = h\n").replace(of_the_goal, " = h\n");
        let characters = ends.into_iter().chain((0..0x110000).step_by(4099));
        let checked =
        let checked =
        let checked = antt_elab::session::check_library(&project, 0, opts)
        let checked = antt_elab::session::check_library(&project, 0, opts)
        let checked = antt_elab::session::check_library(&project, 0, opts)
        let deps = (0..project.libraries.len()).collect();
        let dir = std::env::temp_dir().join(format!("antt-loaded-graphs-{}", std::process::id()));
        let dir = std::env::temp_dir().join(format!("antt-native-advice-{}", std::process::id()));
        let dir = std::env::temp_dir().join(format!("antt-text-bytes-{}", std::process::id()));
        let ends = [
        let file = dir.join("Numerals.antt");
        let file = root.join(antt_elab::project::PROJECT_FILE);
        let l = l.strip_prefix("unfoldable ").unwrap_or(l);
        let limits = antt_terms::store::Limits::on(stack).with_max_steps(u64::MAX);
        let module = (checked.modules.iter())
        let module = (checked.modules.iter())
        let module = (checked.modules.iter())
        let mut count = 0;
        let mut count = 0;
        let mut count = 0;
        let mut count = 0;
        let mut failures = Vec::new();
        let mut failures = Vec::new();
        let mut failures = Vec::new();
        let mut failures = Vec::new();
        let mut failures = Vec::new();
        let mut failures = Vec::new();
        let mut failures = Vec::new();
        let mut files = Vec::new();
        let mut files = Vec::new();
        let mut libraries = 0;
        let mut project =
        let mut project =
        let mut project =
        let mut text = "from std.Path use ◌≡◌, refl
        let name = rest.trim();
        let natives = antt_terms::native::NativeRegistry::new(antt_native::ALL)
        let natives = antt_terms::native::NativeRegistry::new(antt_native::ALL)
        let opts = antt_elab::session::CheckOptions {
        let opts = antt_elab::session::CheckOptions {
        let opts = antt_elab::session::CheckOptions {
        let opts = antt_elab::session::CheckOptions {
        let opts = antt_elab::session::CheckOptions {
        let opts = antt_elab::session::CheckOptions::on(stack);
        let opts = CheckOptions {
        let opts = || CheckOptions {
        let project =
        let project =
        let project =
        let project = antt_elab::project::Project::read(&file)
        let registry = antt_terms::native::NativeRegistry::new(antt_native::ALL);
        let registry = antt_terms::native::NativeRegistry::new(antt_native::ALL);
        let root = fixtures_root().join("native");
        let root = fixtures_root().join("surface");
        let root = fixtures_root();
        let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../lib");
        let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../lib");
        let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../lib/native");
        let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../lib/native");
        let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../lib/native-text");
        let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../lib/native-text");
        let text = std::fs::read_to_string(&file).expect("the module");
        let usable = match m.verdict() {
        None => Ok(()),
        of_the_library: name.starts_with(&format!("{library}.")),
        on_trust: matches!(admission, Admission::Trusted),
        panic!(
        panic!(
        path,
        project.libraries.push(antt_elab::project::Library {
        project.libraries.push(antt_elab::project::Library {
        project.libraries[0].source = antt_elab::project::Source::Folder { src: dir.clone() };
        return Err("`-- also:` and `-- code:` lines are for a reject fixture".into());
        return Err("`-- expect: accept-with-axioms` takes no `-- flags:` line: an axiom needs no flag, and beside a hole that is let through the verdict is the holes'".into());
        return Err("`-- expect: accept-with-holes` needs `-- flags: --allow-holes` (without the flag a hole is never admitted)".into());
        return Err(format!(
        return Err(format!(
        return Err(told.clone());
        return run_surface(path, under, natives, stack);
        return;
        Some(e) => Err(format!(
        sorted(
        sorted(K::ALL.map(K::key).to_vec())
        std::fs::create_dir_all(&dir).expect("a folder");
        std::fs::create_dir_all(&dir).expect("a folder");
        std::fs::create_dir_all(to).expect("a folder");
        std::fs::write(
        std::fs::write(&file, bare).expect("written");
        std::fs::write(dir.join("Lib.antt"), "pub mod Outside\n").expect("written");
        std::fs::write(dir.join("Lib.antt"), text).expect("written");
        true => text.split_once("\n\n").map_or(text, |it| it.1),
        walk(&root.join("libraries"), &mut files);
        walk(&root.join("src"), &mut files);
        {
        | (Expect::Accept | Expect::AcceptWithHoles | Expect::AcceptWithAxioms, Some("accept"))
        | (Expect::Reject(..), Some("reject")) => {}
        |d: &antt_elab::session::DeclReport| -> String {
        |d: Option<antt_text::hash::Digest>| d.expect("an item that is held has a hash").to_hex();
        |l: &str| l.strip_prefix("pub ").unwrap_or(l).starts_with("mod ") && !l.ends_with(" where");
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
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
        });
        });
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
    !src.is_empty() && src.lines().all(is_mod_line)
    (header_lines(src).filter_map(|l| l.strip_prefix("also:")))
    (header_lines(src).filter_map(|l| l.strip_prefix("code:")))
    );
    );
    // (a long group goes on over lines that begin with a space or with its closer)
    // (This gate is also what checks again all that the kernel derives for a library's data declarations, which only a kernel with
    // (This gate is also what checks again all that the kernel derives for a library's data declarations, which only a kernel with
    // `antt check` would — the one path; a file with no imports never consults it
    // a header line anywhere else would be silently ignored: refuse it instead
    // Any report of an internal fault of antt's, which the verdict may not show (s7 §7.2), fails a fixture whatever it expects.
    // debug assertions does.)
    // debug assertions does.)
    // through the project file above it when there is one (a library fixture's imports), as
    /// admitted by its signature, at least one of the latter (the verdict `accepted:with-holes`)
    /// antt's own content hashes of it: a definition's interface and body, a declaration's one
    /// axiom (the verdict `accepted:with-axioms`)
    /// error kind, and optionally the definition it must arise in
    /// surface files only, under no flag: every declaration admitted or an axiom, and the file or a module that it imports declares an
    /// surface files under `--allow-holes` only: every declaration admitted or a holed one
    /// whether it is the library's own, and not the prelude's: its name begins with the library's
    /// whether the session took it on trust, as it takes what it decodes from a cached file, and did not check it
    ["message:", "nf:", "flags:", "also:", "code:"]
    ];
    ];
    ];
    Accept,
    AcceptWithAxioms,
    AcceptWithHoles,
    after_line_one(src).map_while(|l| l.trim().strip_prefix("-- ").filter(|r| is_header_line(r)))
    antt_terms::with_large_stack(move |stack| {
    antt_terms::with_large_stack(|stack| {
    antt_terms::with_large_stack(|stack| {
    antt_terms::with_large_stack(|stack| {
    antt_terms::with_large_stack(|stack| {
    antt_terms::with_large_stack(|stack| {
    antt_terms::with_large_stack(|stack| {
    antt_terms::with_large_stack(|stack| {
    antt_terms::with_large_stack(|stack| {
    antt_terms::with_large_stack(|stack| {
    antt_terms::with_large_stack(|stack| {
    assert_eq!(
    const MET: [&str; 6] = [
    count: &mut usize,
    entries.sort();
    fn copy(from: &Path, to: &Path) {
    for (d, i) in g.datas().iter().zip(0..) {
    for (d, i) in g.defs().iter().zip(0..) {
    for (r, i) in g.records().iter().zip(0..) {
    for kind in ["-- flags:", "-- also:", "-- code:"] {
    for m in &checked.modules {
    for p in entries {
    for rest in header_lines(src) {
    g: &antt_terms::Globals,
    hashes: String,
    if !antt_terms::DEBUG_ASSERTIONS {
    if !antt_terms::DEBUG_ASSERTIONS {
    if !names_its_children_alone(below_the_license(&src)) {
    if has_a_reject_line && !matches!(expect, Expect::Reject(..)) {
    if let Some(e) = &checked.stopped {
    if let Some(told) = internal::in_checked("an internal fault of antt's", &checked).first() {
    if matches!(expect, Expect::AcceptWithAxioms) && allow_holes {
    if matches!(expect, Expect::AcceptWithHoles) && !allow_holes {
    let (also, codes) = (header_also(&src)?, header_codes(&src)?);
    let (expect, nf_name) = header(&src)?;
    let (expect, nf_name) = header(&src)?;
    let allow_holes = header_allow_holes(&src)?;
    let beside = |l: &str| {
    let by_no_test = [K::SignatureNotAdmitted];
    let checked = antt_elab::session::check_path(
    let checked = antt_elab::session::check_path(path, &src, opts);
    let drawn = [
    let elsewhere = [
    let expect = if first == "-- expect: accept" {
    let first = lines.next().unwrap_or("").trim();
    let has_a_reject_line = !also.is_empty() || !codes.is_empty();
    let hex =
    let in_header = header_lines(src).count();
    let is_license = |l: &str| l.starts_with("-- Copyright ") || l.starts_with("-- SPDX-");
    let is_mod_line =
    let messages: Vec<&str> = (header_lines(&src).filter_map(|l| l.strip_prefix("message:")))
    let mut allow = false;
    let mut any = false;
    let mut entries: Vec<_> = entries.filter_map(Result::ok).map(|e| e.path()).collect();
    let mut lines = src.lines().filter(|l| !beside(l));
    let mut lines = src.lines();
    let mut out = std::collections::BTreeMap::new();
    let mut session = core_text::session(stack);
    let nf = lines
    let nf_path = path.with_extension("nf");
    let nf_path = path.with_extension("nf");
    let Ok(entries) = std::fs::read_dir(dir) else {
    let opts = antt_elab::session::CheckOptions::on(stack);
    let rendered =
    let result = session.load(&src);
    let shown = |name: &str, admission: Admission, hashes: String| ItemShown {
    let sorted = |mut keys: Vec<&'static str>| {
    let src = std::fs::read_to_string(path).map_err(|e| format!("cannot read: {e}"))?;
    let src = std::fs::read_to_string(path).map_err(|e| format!("cannot read: {e}"))?;
    let src = std::fs::read_to_string(path).map_err(|e| format!("cannot read: {e}"))?;
    library: &str,
    lines.all(|l| {
    match &checked.stopped {
    match (&expect, under) {
    match (&expect, under) {
    match (nf_name, nf_path.exists()) {
    match expect {
    match expect {
    match text.starts_with("-- Copyright ") || text.starts_with("-- Modified by ") {
    natives: antt_terms::native::NativeSet,
    natives: antt_terms::native::NativeSet,
    nf_name: Option<&str>,
    normal_form: impl Fn(&str) -> Result<String, antt_text::refusal::Refusal>,
    of_the_library: bool,
    Ok((expect, nf))
    Ok(allow)
    on_trust: bool,
    out
    path: &Path,
    path: &Path,
    path: &Path,
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../../fixtures")
    Reject(String, Option<String>),
    src.lines().skip(1).filter(move |l| !is_license(l))
    stack: antt_terms::StackBudget,
    stack: antt_terms::StackBudget,
    under: Option<&str>,
    under: Option<&str>,
    use antt_elab::report::NoteKind as K;
    use antt_elab::session::Status;
    use antt_elab::session::Status;
    use antt_elab::session::Status;
    use antt_elab::session::Status;
    use antt_elab::session::Status;
    use antt_elab::session::Status;
    use antt_elab::session::{Cache, CheckOptions, ModuleOrigin};
    use antt_elab::session::{CheckOptions, Verdict, check_file_with, check_path};
    use antt_terms::syntax::{DataId, DefId, RecordId};
    use antt_terms::trust::Admission;
    use antt_text::digest::HashedAsStored as _;
    {
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    } else if first == "-- expect: accept-with-axioms" {
    } else if first == "-- expect: accept-with-holes" {
    } else if let Some((kind, rest)) = first
    } else {
    }) && any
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
    });
    };
    };
    };
    };
    };
"
",
#[derive(Debug)]
#[path = "../../antt-elab/tests/common/internal.rs"]
#[path = "common/core_text.rs"]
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
) -> Result<(), String> {
) -> Result<(), String> {
) -> Result<(), String> {
) -> std::collections::BTreeMap<String, ItemShown> {
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//!
//!
//!   accept fixtures only; a `.core.nf` without that header, or without its `.core.antt`, fails
//!   an accept fixture must admit at least one definition, and an empty fixture tree fails;
//!   the gate;
//!   unfolded) must equal the sidecar `<Name>.core.nf` byte for byte, trailing whitespace aside —
//!   which the rejection must arise; optional but customary), and must agree with the directory;
//! - an optional line 2 `-- nf: <definition>` names a definition whose β-normal form (everything
//! - line 1 is `-- expect: accept` or `-- expect: reject [Kind] <definition>` (the definition in
//! - the file is loaded into a fresh session on the kernel's large stack.
//! `.antt` under these trees is the surface language's and fails the gate as misplaced):
//! `fixtures/accept/` must check and every one under `fixtures/reject/` must be rejected with
//! every commit.
//! exactly the error kind its header names. Only *expected* behavior is committed; a fixture
//! joins this gate in the change that makes the kernel agree with it, so the gate is green at
//! Per fixture `<area>/<Name>.core.antt` (the extension alone makes a file core format; a plain
//! The fixture gate (`fixtures/README.md` at the antt root): every `.core.antt` file under
//! The walk is sorted and every failure is reported at the end, so the log is the same text
//! whatever the order of discovery.
///
///
///
/// (`antt_text::digest::HashedAsStored`), and they see SHARING: under each term that is hashed, a node that is met again is written
/// [`surface_fixture_gate`] reads its own (a file that holds `mod` lines alone is no fixture here either), in a run that
/// `-- nf: NAME` and a sidecar `<Name>.nf` (lib/README.md says which do and why: the goldens that
/// `.nf` sidecar work as for core fixtures. `natives`: the native extensions the run enables.
/// `bytes` of `lib/native-text` is an ordinary definition. This holds it to the bytes that Rust gives, at both ends of each of
/// `lib/antt-project.json` meets a module it cannot check without the flag.
/// `text` without the license lines at its top, which end at a blank line.
/// A host that wants no limit names the largest number: what is accepted stays so, and one charge past every limit stops at the limit that holds.
/// A note has the kind that the code which made it gave it. For each kind that some fixture draws: one fixture that draws it. The kinds in `elsewhere` are
/// a project that reaches `native` needs `nat` alone.
/// a record declaration they hash the formation type and each parameter's and field's type.
/// A surface-language fixture `fixtures/surface/{accept,reject}/…/<Name>.antt`: the same header
/// An item as [`items_of`] shows it.
/// and has no `-- expect:` line.
/// antt loads a module it makes anew the hashes of what the module read of its imports and holds them to those that the
/// as a reference back to its first meeting. So an item has equal hashes in two sessions only if each of those terms is
/// assertions, as `cargo test` makes, that failure is a panic, which ends the second check before this test compares anything.
/// be outside the decoder: the library is not accepted, the cache folder cannot be written. It may also be the decoder: as
/// Both checks ask for the session (`CheckOptions::session_wanted`), so every cached file is opened, in the import graph's
/// Both were seen with the decoder made to copy one node of each application.
/// cached file records; a file that fails this is set aside, and its module is elaborated again. In a build with debug
/// cannot yet live under fixtures/ because a fixture tree cannot import the library).
/// convention, checked through the elaborator (`antt_elab::session::check_file`). `-- expect:
/// declaration costs, and whether it stays under the step limit, could then turn on whether its import was elaborated or
/// differ, of an item that the second session decoded, means that the decoder gave it another graph than the elaborator made:
/// each constructor's type and term, the faces and both sides of each computation rule, and no other term that it holds. Of
/// each pin one line that the rendered errors of the declaration of line 1 must contain, and `-- code: <code> <name>` lines the code
/// enables the `nat`, `char` and `string` extensions. A tree of their own, because the other tests that walk `fixtures/surface` enable nothing.
/// error (an elaborator kind, or the kernel's kind when the kernel rejected the elaborated term);
/// Every `.antt` file under `fixtures/surface/{accept,reject,libraries}` is a fixture ([`run_surface`]), but for the files
/// Every item that the kernel holds, by kind and name. The hashes are made anew from the session's terms at each call
/// fails as a fixture.) Any other is a fixture, counted in `count` and run by [`run_surface`].
/// line about one of them means that two elaborations differ.)
/// lines has its file. (That each file has its line is seen at the file: what no `mod` line names is not checked, and so
/// lines of these five kinds that follow it without a gap.
/// loaded. (The prelude's items are compared too. Both sessions elaborate those, so such a
/// loads every module from it. Every item must have the same hashes in both sessions ([`items_of`]).
/// module's first): NAME's β-normal form must equal the sidecar `<Name>.nf` beside the file,
/// no `-- expect:` header — but every module must be admitted in full, checked through its
/// no other declaration may be rejected (one with holes is fine: that is how a dependent's
/// node. Of a definition they hash the type and the body. Of a data declaration they hash the formation and eliminator types,
/// nothing else (a file is a module because its parent's header names it). Such a file is no fixture
/// nothing else. Such an accept fixture admits nothing: that its header is read to the end is what it shows.
/// of the first error of a declaration that line 1 or an `-- also:` line names. `-- nf:` and a
/// One `.antt` file of a surface fixture tree. A file that [`names_its_children_alone`] must be accepted, so each of its
/// Optional `-- message: <text>` lines after line 1
/// or that the second did not load a module or decode an item. Then less was compared than the test is for. The cause may
/// order. NOT HELD HERE: `antt check DIR`, which does not ask for it, leaves a module unopened until another needs it.
/// over a cache directory that is new and empty: the first check elaborates every module and fills the cache, the second
/// project file exactly as `antt check` checks it, so the library cannot fall behind the language
/// refused. Where `omega` reads the goal and its operations the refusal names that (`tests/omega.rs` follows that advice); else its note names the laws' module, the rule set and both lines.
/// reject [Kind] <name>` names the DECLARATION that must end rejected and the kind of its first
/// rejected beside the one that line 1 names.
/// rejection is provoked), but for those that `-- also: [Kind] <name>` lines name, each of which must be, with that kind.
/// run that enables the `nat` extension. It has a project file of its own, so that nothing that reads
/// step for each node that they meet for the first time. So what a
/// that hold `mod` lines alone, which make the others modules ([`run_surface_file`]).
/// that its project file names, `nat`, `char` and `string`. It stands apart from `native`, so that
/// The `-- also: [Kind] <name>` lines of a SURFACE reject fixture's header, as (kind, name): the declarations that must end
/// The `-- code: <code> <name>` lines of a SURFACE reject fixture's header, as (code, name): the code of the first error of
/// The `-- flags:` header lines of a SURFACE fixture ([`header_lines`]): the command-line switches its verdict is stated
/// The `-- nf: NAME` pin of a surface file (a fixture's second header line, a library
/// The cache's decoder held against the elaborator, item by item, over the library under `lib/`. The library is checked twice
/// the declaration `name` (`docs/elaborator/messages-as-data.md`).
/// The fixtures under `fixtures/native/{accept,reject}/`: surface fixtures, read as
/// The library `native` under `lib/native/` (`lib/README.md`): every module admitted in full, in a
/// The library `text` under `lib/native-text/` (`lib/README.md`): every module admitted in full, with the extensions
/// The lines of `src` after line 1, without the two license lines, which may stand inside a long header.
/// The lines of a SURFACE fixture's header after line 1, each without its `-- ` ([`is_header_line`]).
/// The other lines say that an item is in one session only, or that the first check did not elaborate and accept everything,
/// the same graph in both, with the same binders' names. They do not see whether two of those terms, or the terms of two items, share a
/// the same tree, perhaps, with a node shared in one session and copied in the other. Some walks of the elaborator count a
/// The surface LIBRARY under `lib/` (docs/packaging.md §2.2; `lib/README.md`): not fixtures —
/// those that no fixture happens to draw: they are met in antt-elab's own tests. No text is known that draws the one in `by_no_test`: a limit
/// trailing whitespace apart, and a sidecar without the header (or the reverse) is a failure.
/// two lines that the refusal names, and [`native_library_gate`] has those admitted. Here each is given `h` alone, in a copy of the library: it is
/// under. One exists: `--allow-holes`.
/// unnoticed, and must declare something, unless, comments aside, it [`names_its_children_alone`] or [`passes_names_on_alone`]. A module MAY pin one normal form the way a surface fixture does, by a first line
/// UTF-8's four ranges and at every 4,099th character.
/// WHAT A FAILURE MEANS. The panic lists one line for each thing that is wrong. A line that says that an item's hashes
/// What a refusal at a native operation advises is what works. `Numerals.antt` proves six mismatches that authors met by the
/// Whether `rest`, a comment line without its `-- `, is a line of a SURFACE fixture's header. The header is line 1 and the
/// Whether `src` is the text of a module that is there for the tree alone: `mod` and `pub mod` lines, at least one, and
/// Whether `src` is the text of a module that only passes names on: beside comments, blank lines and `mod` lines it holds `pub use` lines, `unfoldable` or not, at least one, and
/// would have to stop the kernel at a constant within which the elaboration of the whole declaration had stayed. The three lists are all the kinds there are.
enum Expect {
fn after_line_one(src: &str) -> impl Iterator<Item = &str> {
fn an_item_loaded_from_the_cache_has_the_graph_that_was_elaborated() {
fn below_the_license(text: &str) -> &str {
fn check_nf(
fn fixture_gate() {
fn fixtures_pass_under_the_largest_step_limit() {
fn fixtures_root() -> PathBuf {
fn for_each_kind_of_note_that_the_fixtures_draw_there_is_one_that_draws_it() {
fn header(src: &str) -> Result<(Expect, Option<String>), String> {
fn header_allow_holes(src: &str) -> Result<bool, String> {
fn header_also(src: &str) -> Result<Vec<(&str, &str)>, String> {
fn header_codes(src: &str) -> Result<Vec<(&str, &str)>, String> {
fn header_lines(src: &str) -> impl Iterator<Item = &str> {
fn is_header_line(rest: &str) -> bool {
fn items_of(
fn library_gate() {
fn names_its_children_alone(src: &str) -> bool {
fn native_fixture_gate() {
fn native_library_gate() {
fn native_text_library_gate() {
fn passes_names_on_alone(src: &str) -> bool {
fn run_one(path: &Path, under: &str, stack: antt_terms::StackBudget) -> Result<(), String> {
fn run_surface(
fn run_surface_file(
fn surface_fixture_gate() {
fn the_advice_at_a_native_operation_is_what_the_library_runs() {
fn the_bytes_of_a_text_are_those_that_rust_gives() {
fn walk(dir: &Path, out: &mut Vec<PathBuf>) {
from native.Numerals use unary_clauses
from std.List use [], ◌∷◌
from text.TextBytes use bytes
mod core_text;
mod internal;
of-a-term : (a n p : ℕ) → a + suc n ≤ p → suc (a + n) ≤ p
of-a-term a n p h = simp unary_clauses at h
of-the-goal : (k l : ℕ) → k ≤ l → k ≤ l - 0
of-the-goal k l h = simp unary_clauses h
struct ItemShown {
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
