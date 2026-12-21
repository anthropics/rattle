






















                                dir: scratch.clone(),
                                return check_file_with(text, options);
                                threads: 0,
                            .display()
                            .strip_prefix(&dir)
                            .to_string();
                            .unwrap_or(path)
                            .unwrap_or_else(|e| panic!("{shown}: {e}"));
                            check_path(path, text, options)
                            Err(_) => tally.failures.push(format!("{shown}: a panic")),
                            if !in_a_library {
                            let mut options = CheckOptions::on(stack);
                            Ok(one) => tally.add(one),
                            options.cache = Some(Cache {
                            }
                            });
                        "λ {}. {name}{}",
                        (0..leading.len()).map(|k| format!("v{k}")).collect();
                        .map(|(k, x)| format!(" {}", x.given(format!("v{k}"))));
                        // (a panic is that text's failure, and the others are still run)
                        binders.join(" "),
                        given.collect::<String>()
                        let check = |text: &str| {
                        let one = || one_text(&shown, &text, stack, &check);
                        let shown = path
                        let text = std::fs::read_to_string(path)
                        let text = with_its_module_line_as_a_block(text);
                        match std::panic::catch_unwind(std::panic::AssertUnwindSafe(one)) {
                        None => format!("p{k}"),
                        Some(x) => x.given(format!("p{k}")),
                        }
                        };
                    "λ {}. {name}{} {}",
                    && signature.contains(&format!("{{{}' :", x.name))
                    && telescope[..k].iter().flatten().any(|it| it.name == x.name)
                    )
                    .filter(|(k, _)| !proofs.contains(k))
                    .map(|(k, x)| match x {
                    e.message.finding()
                    e.message.finding()
                    format!(
                    given(levels),
                    let binders: Vec<String> =
                    let given = (leading.iter().enumerate())
                    let mut tally = Tally::default();
                    places(&shown),
                    places(&telescope)
                    return false;
                    tally
                    while let Some(path) = files.get(next.fetch_add(1, Ordering::Relaxed)) {
                    x.name.push('\'');
                    }
                    });
                "\nrb·{which}{k}{levels} : {ty}\nrb·{which}{k} = {name}\n"
                "\nrb·{which}{k}{} : {ty}\nrb·{which}{k} = {body}\n",
                "{root}: only {} checks put the rule to the test, and at least {floor} should: the tree's line says why the others were passed over",
                "{root}: only {} signatures were put to the test, and at least {floor} should be: the tree's line says why the others were passed over",
                "{shown}: the signature of `{}`, pasted as a signature, {wrong}\n    the signature: {}\n    all explicit:  {}",
                "{shown}: the type of `{name}` reads back with every implicit argument written and operators prefix, and not with whole operators kept:\n    kept:    {kept}\n    written: {full}\n    {why}"
                "{shown}: the type of `{name}` reads back with every implicit argument written, and not as the rule prints it:\n    the rule: {rule}\n    written:  {full}\n    {why}"
                "{shown}: with the checks pasted the text stops outside them: {said}"
                "{shown}: with the checks pasted the text stops outside them: {said}"
                "{}{}",
                &term,
                &term.in_full_with_whole_operators_kept(),
                &term.with_every_implicit_written(),
                'r' => rule,
                's' => (&s.signature, &s.handed_on),
                'w' => full,
                (antt_terms::globals::DefBody::Sealed, antt_terms::syntax::Tm::SubTy(a, _, _)) => a,
                (files.clone(), next.clone(), dir.clone(), scratch.clone());
                (None, None) => format!("{:?}", found(&pasted).map(|d| d.status)),
                (None, Some(stopped)) => format!("it stops the text: {stopped}"),
                (Some(e), _) => e.message.finding(),
                ),
                .and_then(|d| d.errors.first())
                .and_then(|d| d.errors.first())
                .and_then(|d| d.errors.first())
                .at_home(c.table.home.clone())
                .is_some_and(|it| !matches!(it, "use" | "as") && !line.contains(".{"))
                .knowing_implicits(c.table.telescopes(&c.globals, |_| ()))
                .map_or("it is no surface syntax".to_string(), |e| {
                .map_or("it is no surface syntax".to_string(), |e| {
                .map_or("no surface syntax".to_string(), |e| format!("{:?}", e.kind));
                .map_or("no surface syntax".to_string(), |e| format!("{:?}", e.kind));
                .nth(2)
                .then(|| format!("gives the positions {got:?}, and not {:?}", s.telescope))
                .with_level_names(def.level_names.to_vec());
                .writing_names(antt_elab::names::written)
                _ => (&s.explicit, &s.fits_it),
                _ => def.ty,
                _ => kept,
                antt_elab::names::written(&decl.name),
                antt_terms::with_large_stack(move |stack| {
                base.globals.def(d).is_some()
                explicit: explicit.clone(),
                false => format!(" {}", braces(&def.level_names.join(" "))),
                false => {
                fits_it: fits_it.clone(),
                given(&levels)
                handed_on: format!(
                if let Some(x) = x
                let (KernelRef::Def(d) | KernelRef::Sealed(d)) = row.kernel else {
                let places = (telescope.iter().enumerate())
                levels: levels.clone(),
                name,
                places.collect::<Vec<_>>().join(" ")
                return None;
                return None;
                s.levels
                s.name, s.signature, s.explicit
                signature,
                telescope: shown.into_iter().collect(),
                tree.tested
                tree.tested
                true => name,
                true => String::new(),
                {
                }
                }
                })
                });
                });
                };
            "antt-read-back-{}-{}",
            "PRINTED-SIGNATURES-READ-BACK {root}: {} texts; {} definitions with an implicit position; {} of them read back with every binder explicit, and put the signature to the test",
            "PRINTED-TYPES-READ-BACK {root}: {} texts; {} definitions; the two prints differ for {}; {} of those read back with every implicit argument written, and put the rule to the test",
            (got != Some(&s.telescope))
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
            *self.passed_over.entry(why).or_default() += n;
            *tally.passed_over.entry(why).or_default() += 1;
            *tally.passed_over.entry(why).or_default() += 1;
            .map(|term| layout_as(Syntax::Surface, term, write, write));
            .skip_while(|it| !matches!(*it, "use" | "from"));
            .split(' ')
            .then_some((at + 1, 5 + name.len()))
            // (of a sealed constant, the type as declared: `Checked::type_of`)
            ]
            all.texts, all.definitions, all.differ, all.tested
            all.texts, all.definitions, all.tested
            at.push(from..with_checks.len());
            at.push(from..with_checks.len());
            break again;
            break again;
            continue;
            continue;
            failures.push(format!(
            failures.push(format!(
            for (k, x) in shown.iter_mut().enumerate() {
            if telescope.iter().all(Option::is_none) {
            let (files, next, dir, scratch) =
            let (KernelRef::Def(d) | KernelRef::Sealed(d)) = row.kernel else {
            let (signature, mut shown) = (base.type_of(&name, stack).ok()?, telescope.to_vec());
            let (telescope, proofs) = (row.telescope.clone(), proof_positions(&base, row.kernel));
            let (ty, body) = match which {
            let [name, levels, rule, full, kept] = differ[k];
            let [rule, full, kept] = [
            let body = match leading.is_empty() {
            let copier = Copier::of(&c.globals, stack)
            let declared = match (&def.body, ts.get(def.ty)) {
            let def = c.globals.def(d)?;
            let from = with_checks.len();
            let from = with_checks.len();
            let got = own_row(&again, &pasted).map(|row| &row.telescope);
            let leading: Vec<_> = row.telescope.iter().map_while(Option::as_ref).collect();
            let levels = match def.level_names.is_empty() {
            let name = antt_elab::names::written(name).into_owned();
            let name = format!(
            let places = |telescope: &[Option<ImplicitBinder>]| {
            let refused = found(&pasted).and_then(|d| d.errors.first());
            let row = own_row(&base, name)?;
            let row = own_row(c, &decl.name)?;
            let s = &signatures[k];
            let said = stopped.message.finding();
            let said = stopped.message.finding();
            let term = copier.term(&[], declared).with_numerals_written_out();
            let ty = match which {
            let why = (again.decls.iter().find(|d| d.name == format!("rb·k{k}")))
            let why = (again.decls.iter().find(|d| d.name == format!("rb·r{k}")))
            let why = (again.decls.iter().find(|d| d.name == format!("rb·w{k}")))
            let why = (found(&control).and_then(|d| d.errors.first()))
            let why = match (refused, stopped_at.get(&(k, 's'))) {
            out.push(path);
            own_row(&base, &decl.name).is_some_and(|row| {
            proofs.push(k);
            return tally;
            return tally;
            root.replace('/', "-"),
            Some([body, levels, rule, full, kept])
            Some(format!("is not admitted: {why}"))
            Some(Signature {
            std::process::id()
            std::thread::spawn(move || {
            tally.failures.push(format!(
            tally.failures.push(format!(
            tally.failures.push(format!(
            tally.failures.push(format!(
            tally.failures.push(format!(
            texts_under(&path, out);
            with_checks.push_str(&format!(
            with_checks.push_str(&format!(
            || words
            }
            }
            })
            })
            })
            };
            };
            };
            };
            };
            };
            };
            };
        " }"
        "{ "
        "{"
        "{put_to_the_test}; the others: {:?}; {} failure(s); {:.1} s ({jobs} at a time)",
        "}"
        &text[..at],
        (again.decls.iter()).any(|d| d.name == name && d.status == Status::Admitted)
        (antt_terms::globals::DefBody::Sealed, Tm::SubTy(a, _, _)) => a,
        (base.decls.iter()).filter(|d| matches!(d.status, Status::Admitted | Status::Axiom));
        (c.decls.iter()).filter(|d| matches!(d.status, Status::Admitted | Status::Axiom));
        (lines[head.len()..].lines().skip(1)).partition(applies);
        (name != "_" && text[at + 5 + name.len()..].starts_with(" {"))
        (ty, k) = (codomain, k + 1);
        ));
        ),
        ),
        ..Tally::default()
        ..Tally::default()
        .and_then(|j| j.parse().ok())
        .collect()
        .collect();
        .collect();
        .collect();
        .collect();
        .collect();
        .collect();
        .filter(|&(k, which)| which != 'k' || third(k))
        .filter(|decl| {
        .filter_map(|(name, [fits_it, levels, explicit, ..])| {
        .filter_map(|decl| {
        .flat_map(|k| [(k, 'r'), (k, 'w'), (k, 'k')])
        .flat_map(|k| [(k, 's'), (k, 'c')])
        .join("../..")
        .join(format!(
        .join(root);
        .lines()
        .map(|_| {
        .map(|decl| decl.name.as_str())
        .map(|e| e.expect("an entry").path())
        .map_or_else(std::env::temp_dir, PathBuf::from)
        .skip(1)
        .take_while(|line| line.starts_with(' '));
        .unwrap_or(8);
        .unwrap_or_else(|e| panic!("{}: {e}", dir.display()))
        _ => def.ty,
        all.add(w.join().unwrap_or_else(|p| std::panic::resume_unwind(p)));
        all.failures.len(),
        all.passed_over,
        failures.extend(tree.failures);
        failures.extend(tree.failures);
        false => format!(" {}", braces(&Vec::from_iter(names).join(", "))),
        for &(k, which) in &pasted {
        for &(k, which) in &pasted {
        for (why, n) in other.passed_over {
        head[before..].trim_end_matches("where").trim_end(),
        if !admitted(&control) {
        if !reads_back(k, 'r') {
        if !reads_back(k, 'w') {
        if let Some(wrong) = wrong {
        if matches!(ts.get(domain), Tm::PrfType(_)) {
        if path.is_dir() {
        if third(k) && !reads_back(k, 'k') {
        if tree.tested < floor {
        if tree.tested < floor {
        let (mut with_checks, mut at) = (format!("{text}\n"), Vec::new());
        let (mut with_checks, mut at) = (format!("{text}\n"), Vec::new());
        let again = check(&with_checks);
        let again = check(&with_checks);
        let control = format!("rb·c{k}");
        let mut words = line
        let name = format!("rb·{which}{k}");
        let name = text[at + 5..].split([' ', '\n']).next()?;
        let pasted = format!("rb·s{k}");
        let place = stopped.span.start as usize;
        let place = stopped.span.start as usize;
        let Some(culprit) = at.iter().position(|at| at.contains(&place)) else {
        let Some(culprit) = at.iter().position(|at| at.contains(&place)) else {
        let Some(stopped) = &again.stopped else {
        let Some(stopped) = &again.stopped else {
        let tree = run(root, in_a_library, Pasted::Signatures);
        let tree = run(root, in_a_library, Pasted::Types);
        let wrong = if admitted(&pasted) {
        line.contains("use (")
        pasted.remove(culprit);
        Pasted::Signatures => format!(
        Pasted::Signatures => signatures_of_one_text,
        Pasted::Types => format!(
        Pasted::Types => one_text,
        return tally;
        return tally;
        return text;
        return text;
        return Vec::new();
        return Vec::new();
        self.definitions += other.definitions;
        self.differ += other.differ;
        self.failures.extend(other.failures);
        self.tested += other.tested;
        self.texts += other.texts;
        started.elapsed().as_secs_f64()
        stopped_at.insert(pasted.remove(culprit), stopped.message.finding());
        tally.tested += 1;
        tally.tested += 1;
        texts: 1,
        texts: 1,
        true => String::new(),
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        } else if path.extension().is_some_and(|x| x == "antt") {
        } else {
        })
        })
        })
        })
        };
        };
        };
        };
        };
    ("fixtures/surface/accept", false, 200),
    ("lib/src", true, 1_800),
    ("port/collections/src", true, 620),
    ("port/cubical/src", true, 900),
    );
    );
    // (each mode in its own words)
    // (only where the two prints differ is there anything to test)
    // (the definitions in `printed_types`' order, which passes over the same ones)
    // (the line may go on over several, and lines below it may apply modules to its parameters)
    // (where the line begins, and how much stands before its binders)
    // (why a pasted check stopped the whole text, and so was taken out)
    // the checks that are still in the text: a print that is no surface syntax stops the whole text, and is taken out
    /// [`one_text`]
    /// [`signatures_of_one_text`]
    /// `Checked::type_of`'s text. `telescope` has its names: the second of two positions of one name may have a prime.
    /// `λ {A = p0} p1 {b = p2}. f {A = p0} p1 {b = p2}`. A proof `[φ]` is neither bound nor handed on: the surface language never writes one.
    /// and the one with every implicit argument written reads back
    /// as a text writes it
    /// its level parameters, as a signature writes them
    /// of the others: by the kind of the refusal, how many
    /// the control: the type with every binder explicit, and a term that fits it
    /// the definition with every position of its telescope bound and handed on, an implicit one by its name, so that nothing is left to be found:
    /// the two prints differ
    admitted
    all
    all.failures.sort();
    assert!(!files.is_empty(), "no text under {}", dir.display());
    assert!(failures.is_empty(), "{}", failures.join("\n"));
    assert!(failures.is_empty(), "{}", failures.join("\n"));
    assert!(failures.is_empty(), "{}", failures.join("\n"));
    assert_eq!(names.len(), types.len(), "{shown}");
    check: &dyn Fn(&str) -> Checked,
    definitions: usize,
    differ: usize,
    drop(base);
    drop(base);
    entries.sort();
    eprintln!(
    explicit: String,
    failures: Vec<String>,
    fits_it: String,
    fn add(&mut self, other: Tally) {
    for ((root, in_a_library, _), floor) in TREES.into_iter().zip(SIGNATURES) {
    for (k, [name, _, rule, full, kept]) in differ.iter().enumerate() {
    for (k, s) in signatures.iter().enumerate() {
    for (root, in_a_library, floor) in TREES {
    for path in entries {
    for w in workers {
    format!("{above}{plain}\nmod _ {binds} where\n{body}")
    format!("{open}{inside}{close}")
    handed_on: String,
    if base.stopped.is_some() {
    if base.stopped.is_some() {
    let (above, binds) = (
    let (applied, plain): (Vec<&str>, Vec<&str>) =
    let (files, next) = (Arc::new(files), Arc::new(AtomicUsize::new(0)));
    let (KernelRef::Def(d) | KernelRef::Sealed(d)) = item else {
    let (mut proofs, mut k) = (Vec::new(), 0);
    let (ts, Some(def)) = (c.globals.terms(), c.globals.def(d)) else {
    let _ = std::fs::remove_dir_all(&scratch);
    let _ = std::fs::remove_dir_all(&scratch);
    let admitted =
    let admitted =
    let admitted = |name: &str| found(name).is_some_and(|d| d.status == Status::Admitted);
    let again = loop {
    let again = loop {
    let applied = applied.iter().map(|line| line.trim_start_matches("pub "));
    let applies = |line: &&str| {
    let base = check(text);
    let base = check(text);
    let body: String = (applied.chain(body.lines()).map(|it| format!("  {it}\n"))).collect();
    let close = if inside.ends_with(['-', '!']) {
    let differ: Vec<&[String; 5]> = types.iter().filter(|t| t[2] != t[3]).collect();
    let dir = Path::new(env!("CARGO_MANIFEST_DIR"))
    let failures = run("port/seplogic/src", true, Pasted::Types).failures;
    let found = |name: &str| again.decls.iter().find(|d| d.name == name);
    let further = lines
    let head = Vec::from_iter(lines.lines().take(1).chain(further)).join("\n");
    let jobs: usize = (std::env::var("ANTT_ORACLE_JOBS").ok())
    let mut all = Tally::default();
    let mut entries: Vec<PathBuf> = std::fs::read_dir(dir)
    let mut failures = Vec::new();
    let mut failures = Vec::new();
    let mut files = Vec::new();
    let mut pasted: Vec<(usize, char)> = (0..differ.len())
    let mut pasted: Vec<(usize, char)> = (0..signatures.len())
    let mut stopped_at = std::collections::BTreeMap::new();
    let mut tally = Tally {
    let mut tally = Tally {
    let mut ty = match (&def.body, ts.get(def.ty)) {
    let named = c.table.rows().filter(|(_, row)| row.name == name);
    let names = levels.trim_matches([' ', '{', '}']).split(' ');
    let names: Vec<&str> = admitted
    let old = text.find("\nmodule {").map(|at| (at + 1, "module ".len()));
    let one_text: OneText = match pasted {
    let open = if inside.starts_with(['-', '!']) {
    let own = |(at, _): (usize, &str)| {
    let plain: String = plain.iter().map(|line| format!("{line}\n")).collect();
    let put_to_the_test = match pasted {
    let reads_back = |k: usize, which: char| {
    let scratch = option_env!("CARGO_TARGET_TMPDIR")
    let signatures: Vec<Signature> = (names.iter().zip(&types))
    let Some((at, before)) = old.or_else(|| text.match_indices("\nmod ").find_map(own)) else {
    let Some((lines, body)) = text[at..].split_once("\n\n") else {
    let started = std::time::Instant::now();
    let third = |k: usize| differ[k][4] != differ[k][2] && differ[k][4] != differ[k][3];
    let ts = c.globals.terms();
    let types = printed_types(&base, stack);
    let types = printed_types(&base, stack);
    let workers: Vec<_> = (0..jobs.clamp(1, files.len()))
    let write = Some(antt_elab::names::written as NameWriter);
    levels: String,
    match levels.is_empty() {
    name: String,
    named.last().map(|(_, row)| row)
    passed_over: std::collections::BTreeMap<String, usize>,
    proofs
    shown: &str,
    signature: String,
    Signatures,
    stack: StackBudget,
    tally
    tally
    tally.definitions = signatures.len();
    tally.definitions = types.len();
    tally.differ = differ.len();
    tally.failures.extend(internal::in_checked(shown, &base));
    telescope: std::sync::Arc<[Option<ImplicitBinder>]>,
    tested: usize,
    text: &str,
    texts: usize,
    texts_under(&dir, &mut files);
    Types,
    use antt_terms::syntax::Tm;
    while let Tm::Pi(_, domain, codomain) = ts.get(ty) {
    }
    }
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
    } else {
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
#[derive(Clone, Copy)]
#[derive(Default)]
#[ignore = "six minutes: run it when the rule for leaving an implicit argument out moves"]
#[path = "../../antt-elab/tests/common/internal.rs"]
#[test]
#[test]
#[test]
) -> Tally {
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//!
//!
//!
//!
//!
//!
//!
//! (a private name of another module, a form that is no surface syntax) is counted and passed over. So that this cannot come to
//! (The kernel's Π has no implicit binders, so a type printed by this rule has none. Where the definition's telescope begins with implicit
//! **A signature.** `antt type` prints a definition's declared type with its signature's braces, `(n : ℕ) → {m : ℕ} → …` (`Checked::type_of`).
//! ```
//! ```text
//! arguments determine it. This is the test of those rules. The declared type of every admitted definition of a text is printed
//! both prints share, such as a wrong name in `{x = t}`: a print that does not read back with every implicit argument written either
//! definition's row.
//! failed its check, which is the second with the operators kept of which nothing is left out.
//! For a reader of the surface language antt leaves an implicit argument or a level group out of a printed term where printed
//! found again, and found to be what it was. A third print is held to the same where it differs from both: the one for a term that
//! hold nothing, each tree has a floor under how many of its checks put the rule to the test.
//! its telescope bound and handed on, so that nothing is left to be found again and the pasted type must be the definition's own. Wherever the same
//! names, but for a prime on one that would hide another. It does not reach a field's projection function `R.f`, which is no
//! Over `lib`, the accept fixtures and two of the ports: some 12,700 checks that put the rule to the test, in under a minute. The third
//! port, seplogic, takes six minutes for 2,700 more, and is the ignored test. ANTT_ORACLE_JOBS (default 8) is how many texts are at
//! positions the body is `λ v0 v1. <the name> {A = v0} {B = v1}`.)
//! rb·r7 = <the name>
//! rb·r7 {ℓ} : <the type as printed>
//! the check with every implicit argument written is admitted, the rule's must be.** So what the rule leaves out of a declared type is
//! The kernel admits such a check only if the pasted text elaborates to a type that is convertible with the declared one. **Wherever
//! The second test pastes that text as the signature of a definition whose body is the definition itself, with every position of
//! twice: by the rules, and with every implicit argument and level written. Each print is pasted at the end of the text as the
//! type of a check whose body is the definition's name:
//! type with every binder explicit reads back, the signature must, and must give the new definition the same implicit positions under the same
//! What antt prints reads back to the term that was printed.
//! What it does not reach: a term over the variables of a context (a goal, a hypothesis, the terms of a message), and a fault that
//! work at a time.
/// `{inside}`, with a space between a brace and a `-` or a `!`: `{-` opens a comment and `{!` a probe, `-}` and `!}` close
/// A definition with an implicit position, and what is pasted for it.
/// Every text under `root` (given from antt's directory). `in_a_library`: each is checked as the module of its library that it
/// How many signatures of each tree must at least be put to the test.
/// is, its imports through a cache; otherwise by itself.
/// Of each admitted definition of the text, and of each axiom: a term that is the definition and fits its type as printed, its level parameters as a
/// One text, which `check` elaborates.
/// One text, which `check` elaborates: the signatures of its admitted definitions that have an implicit position.
/// signature writes them, and its declared type by the rule, with every implicit argument written, and so with whole operators kept.
/// test.
/// The level parameters of a signature, as they are given to a name: antt does not infer a level that has a bound.
/// The prints are for a place outside every section, and a file with the line `mod M {ℓ} where` has no such place. So that line becomes a block round the declarations.
/// The row of the checked text's own `name`. An imported module may have a private item of the same name: its rows come first.
/// The trees, each with whether its texts are modules of a library, and how many of its checks must at least put the rule to the
/// them, and a level or a parameter may be named `-ℓ` or `A!` (antt-elab's own `names::braces`, which is not public).
/// What is done with one text: its name for a message, the text, the thread's stack, and how a text is elaborated.
/// Which of the leading Πs of a definition's declared type bind a proof `[φ]`, counted from 0.
/// Which of the two tests runs over a tree.
];
const SIGNATURES: [usize; 4] = [1_280, 700, 1_150, 620];
const TREES: [(&str, bool, usize); 4] = [
enum Pasted {
fn braces(inside: &str) -> String {
fn given(levels: &str) -> String {
fn one_text(shown: &str, text: &str, stack: StackBudget, check: &dyn Fn(&str) -> Checked) -> Tally {
fn own_row<'c>(c: &'c Checked, name: &str) -> Option<&'c antt_elab::elab::Global> {
fn printed_types(c: &Checked, stack: StackBudget) -> Vec<[String; 5]> {
fn proof_positions(c: &Checked, item: KernelRef) -> Vec<usize> {
fn run(root: &str, in_a_library: bool, pasted: Pasted) -> Tally {
fn signatures_of_one_text(
fn texts_under(dir: &Path, out: &mut Vec<PathBuf>) {
fn the_printed_signatures_of_lib_the_accept_fixtures_and_two_ports_read_back() {
fn the_printed_types_of_lib_the_accept_fixtures_and_two_ports_read_back() {
fn the_printed_types_of_seplogic_read_back() {
fn with_its_module_line_as_a_block(text: String) -> String {
impl Tally {
mod internal;
struct Signature {
struct Tally {
type OneText = fn(&str, &str, StackBudget, &dyn Fn(&str) -> Checked) -> Tally;
use antt_elab::ast::ImplicitBinder;
use antt_elab::elab::KernelRef;
use antt_elab::session::{Cache, CheckOptions, Checked, Status, check_file_with, check_path};
use antt_terms::StackBudget;
use antt_text::copy::Copier;
use antt_text::show::{NameWriter, Syntax, layout_as};
use std::path::{Path, PathBuf};
use std::sync::Arc;
use std::sync::atomic::{AtomicUsize, Ordering};
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
