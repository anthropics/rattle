
























                            run(job, &root, each, k < probed, stack)
                        "EACH {shown}: the text: not read: it could not be read"
                        .extend(spelled.map(|name| format!("{place}: {name}")));
                        .overlooked
                        antt_terms::with_large_stack(move |stack| {
                        Err(_) => counted[k].panicked.push(what),
                        matches!(descent::search::search(&group, &calls), Found::WayRound(_));
                        Ok(tally) => counted[k].add(tally),
                        return;
                        tally.refuted.push(format!("{shown}: {first}{what}: {way}"))
                        })
                    "library {} of {}",
                    ));
                    .expect("a library of files"),
                    .expect("nat is offered"),
                    .select("nat")
                    .src()
                    0
                    2
                    Found::Nothing(in_part) => tally.searched_in_part += usize::from(in_part),
                    Found::WayRound(way) => {
                    let (root, what) = (trees[k].clone(), job.shown());
                    let done = std::panic::catch_unwind(std::panic::AssertUnwindSafe(move || {
                    let mut counted = counted.lock().unwrap();
                    let seen =
                    let Some((k, job)) = queue.lock().unwrap().pop_front() else {
                    let spelled = spelled_in_its_bodies(module, f);
                    loops_seen += usize::from(seen);
                    match done {
                    owner: module.text.toks.span(f.owner),
                    path: path.map(Path::to_path_buf),
                    place,
                    project.file.display()
                    project.libraries[*k].name,
                    return;
                    still.push(format!("{shown}: {first}{what}"));
                    tally
                    tally.each.push(format!(
                    tally.no_calls += 1;
                    Verdict::Descends => "descends".to_string(),
                    Verdict::Loops(way) => format!("LOOPS: {way}"),
                    Verdict::NoCalls => "no recursive call".to_string(),
                    Verdict::Undecided(why) => format!("undecided ({})", why.words()),
                    way,
                    || !verdicts.values().all(fine)
                    || !verdicts.values().any(|v| *v == Verdict::Descends)
                    }
                    }
                    }));
                    };
                ", the call in line {} with {}",
                ";" => k + 1 == toks.len() || !matches!(spelled(k + 1), "=" | ":"),
                "\n      mutants, {}: {loops} loop, {undecided} undecided, {descends} still descend",
                "\n      searched for a counterexample: {} (in part: {}), found: {}; of the mutants that loop it sees {}",
                "\n      undecided {n}: {} (e.g. {example})",
                "EACH {shown}: the rest of the text: not read: {why}"
                "{" => false,
                "{shown}: {name}: a call that the walk did not come by"
                "{shown}: {} descend, at least {floor} expected",
                &mut files,
                )
                *undecided.entry(*why).or_insert(0) += n;
                ..CheckOptions::on(stack)
                .each
                .push(format!("EACH {shown}: {name}: not read: {why}"));
                .unwrap_or_else(|e| panic!("{}: {e}", path.display()));
                // (by the name that a session knows it by, its library's first: who may name what goes by that name)
                // (how often the search sees the loop too says how much its silence is worth)
                _ => true,
                continue;
                counts.descends
                format!(
                group.line_of(&module.functions, mutant.call),
                if !probed
                if each {
                Job::File(_) => queue.push_back((k, job)),
                Job::Library(..) => queue.push_front((k, job)),
                jobs.push(Job::Library(project.clone(), k));
                kind.words()
                let (module, _) = reader.text(&name, src, &mut *resolve);
                let _ = reader.module(&name, &mut resolve);
                let fine = |v: &Verdict| matches!(v, Verdict::Descends | Verdict::NoCalls);
                let name = project.name_of(&m);
                let path = project.path_of(&m).expect("a library of files");
                let red = format!("{}: {}", candidate.place, candidate.way);
                let refused = format!("{} ({})", candidate.place, other.name());
                let said = match &verdict {
                let spelled = spelled(*k);
                loop {
                match descent::search::search(&group, calls) {
                mutant.kind.words()
                natives: antt_terms::native::NativeRegistry::new(antt_native::ALL)
                project.libraries[library]
                refused_elsewhere.extend(counts.refused_by_antt_too.iter().cloned());
                refused_in_reject = counts.refused_by_antt_too.len();
                roots.push(src);
                self.loops_seen
                self.refuted.len(),
                self.searched,
                self.searched_in_part,
                spelled == whole || spelled == part
                std::fs::read_to_string(path).unwrap_or_else(|e| panic!("{}: {e}", path.display()));
                tally.each.push(format!("EACH {place}: {said}"));
                tally.red.push(red);
                tally.refused_by_antt_too.push(refused);
                tally.searched += 1;
                tally.stopped.push(format!("{shown}: could not be read"));
                text(&reader, &path, reader.modules.get(&name));
                text(&reader, &path, Some(&module));
                Verdict::Descends => tally.descends += 1,
                Verdict::Descends | Verdict::NoCalls => {
                Verdict::Loops(_) => {
                Verdict::Loops(way) => tally.loops.push(Candidate {
                Verdict::NoCalls => {
                Verdict::Undecided(_) => 1,
                Verdict::Undecided(why) => tally.undecided.entry(why).or_insert((0, place)).0 += 1,
                why.words()
                {
                }
                }
                }
                }
                }
                }
                }
                }),
                };
            "counterexamples": self.refuted.len(),
            "declarations_not_read": self.unscoped.len(),
            "descends": self.descends,
            "DESCENT {tree}: {} function(s) by clauses: {} without a recursive call, {} descend, {undecided} undecided, {} RED ({} more that antt refuses too); not read: {} text(s), {} declaration(s)",
            "EACH {what}: the text: not read: it is no module of a library, and antt checks none of it"
            "looping_mutants_the_search_sees": self.loops_seen,
            "mutants_loop_undecided_descend": mutants,
            "no_calls": self.no_calls,
            "probed": probed,
            "read": self.read,
            "red": self.red.len(),
            "refused_by_antt_too": self.refused_by_antt_too.len(),
            "searched": self.searched,
            "searched_in_part": self.searched_in_part,
            "texts_not_read": self.stopped.len(),
            "undecided": undecided,
            (0..3).for_each(|k| mine[k] += counts[k]);
            ));
            ));
            ));
            ));
            ));
            ),
            );
            );
            .collect()
            .collect(),
            .collect();
            .collect();
            .display()
            .display()
            .filter(|entry| !listed.contains(&name_of(entry)))
            .filter(|k| match spelled(k - 1) {
            .filter(|t| !t.is_empty())
            .filter_map(|v| v.first())
            .find(|k| {
            .into_iter()
            .iter()
            .map(PathBuf::from)
            .map(|(kind, counts)| (format!("{kind:?}"), counts.to_vec().into()))
            .map(|(why, (n, _))| (format!("{why:?}"), (*n).into()))
            .map(|k| spelled(k).to_string())
            .map_or(entry, |(name, _)| name)
            .split_once(" (")
            .strip_prefix(&repo)
            .strip_prefix(root)
            .take_while(|k| toks[*k].span.end <= body.end)
            .to_string()
            .to_string();
            .to_string();
            .unwrap_or(path)
            .unwrap_or(tree)
            // (a text that is no module of a library, as one of port/cubical/overrides is: antt checks none of it)
            // (in `{x = e}`, `record { …; x = e }` and `record { …; x : A }` the `x` names an argument
            // place or a field, and nothing in scope; a body is never the text's first token)
            eprintln!("DESCENT still descends: {place}");
            false => "\n      NOT searched for a counterexample, no mutants: a directory named in ANTT_DESCENT_TREES or ANTT_DESCENT_EACH".to_string(),
            for (why, (n, _)) in &counts.undecided {
            for m in modules {
            if each {
            if let Ok((name, mut resolve)) = session::resolver_for(&path, stack) {
            if src.starts_with(canon(tree)) && !roots.contains(&src) {
            if tree.ends_with("fixtures/surface/reject") {
            if verdicts[&caller] != Verdict::Descends {
            Job::File(path) => path.display().to_string(),
            Job::Library(project, k) => {
            jobs.push(Job::File(file));
            let caller = group.caller_of(mutant.call);
            let calls = group.calls_with(&mutant);
            let f = f.of(&module.functions);
            let k = match then[&caller] {
            let mine = self.mutants.entry(kind).or_default();
            let mine = self.undecided.entry(why).or_insert((0, example.clone()));
            let modules: Vec<ModuleRef> = files.iter().filter_map(own).collect();
            let mut files = Vec::new();
            let mut resolve = ProjectModules::new(project.clone(), library);
            let name = f.of(&module.functions).spelled();
            let opts = CheckOptions {
            let own = |p: &PathBuf| project.module_of(p).filter(|m| m.library == library);
            let place = format!("{shown}: {}", f.spelled());
            let report = reports.iter().find(|d| within(d.span, candidate.owner));
            let reports = session::check_path(path, &src, opts).decls;
            let src =
            let src = canon(library.src().expect("a library of files"));
            let src = std::fs::read_to_string(&path)
            let stack = antt_terms::StackBudget::UNLIMITED;
            let then = group.decide(&module.functions, &calls);
            let what = format!(
            lines.push_str(&format!(
            lines.push_str(&format!(
            lines.push_str(&format!("\n      not read, e.g. {first}"));
            match job {
            match verdict {
            mine.0 += n;
            mine.1 = example.min(std::mem::take(&mut mine.1));
            mutants.entry(mutant.kind).or_default()[k] += 1;
            None => {
            None | Some(Some(Status::Admitted)) => {
            not_read.extend(counts.unscoped.iter().cloned());
            out.push(p)
            read_of_the_repository += counts.read;
            report.map(|d| d.status)
            scope.spawn(|| {
            search(&then, &calls, &what);
            self.descends,
            self.no_calls,
            self.read,
            self.red.len(),
            self.refused_by_antt_too.len(),
            self.stopped.len(),
            self.unscoped.len(),
            Some(module) => read_text(&mut tally, reader, &shown, Some(path), module, each, probed),
            Some(None) => tally.no_report.push(candidate.place),
            Some(Some(other)) => {
            tally
            tally.each.push(format!(
            tally.overlooked.push(format!(
            tally.read += 1;
            texts_not_read.extend(counts.stopped.iter().cloned());
            too_few.push(format!(
            true => format!(
            walk(
            walk(&p, out)
            |verdicts: &BTreeMap<FunctionId, Verdict>, calls: &[descent::Call], what: &str| {
            }
            }
            }
            }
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
            };
            };
            };
        "a call given the calling clause's own patterns, wherever it made something smaller, should nearly always loop: {loops} loop, {undecided} are undecided, {descends} still descend"
        "a fault of this test's reading (descent.rs), not of antt: in these functions a recursive call seems to stand that its walk did not come by: {:#?}",
        "a fault of this test's reading (descent.rs), not of antt: it says that these descend, and the search among small values (descent/search.rs) finds arguments that lead by calls back to themselves: {:#?}",
        "a fault of this test, not of antt: it asked antt about these functions, in which the reading finds a loop, and found no report of their declarations in the answer (see ask_antt): {:#?}",
        "a text and a name stand twice among the declarations that are not read, so NOT_READ cannot tell the two apart: {not_read:#?}"
        "antt admits {} function(s) whose recursive calls, as written, this reading cannot justify: each line names a way round through the clauses on which nothing gets smaller. Either may be at fault: the clause compiler, for admitting a text that does not determine a function, or this reading (descent.rs), for missing a descent that is there. To see the verdict on a small program, put it in a directory and run this test with ANTT_DESCENT_EACH=<that directory>.\n{:#?}",
        "bench",
        "fixtures/surface/accept",
        "fixtures/surface/reject",
        "lib",
        "NOT_READ is to stay in byte order with no entry twice, so that two changes to it merge as they should"
        "the declarations of the repository's trees that this reading does not read have changed. What is not read is not tested. Not read and not in NOT_READ, with the reason: {not_listed:#?}\nIn NOT_READ and now read, or gone: {not_found:#?}\nIf it is right that the first are not read, add them to NOT_READ in this file, each as its text and its name without the reason; take the second out of it"
        "the functions in which this reading finds a loop and which antt does not admit either have changed. Outside the reject fixtures there should be none, since those trees are admitted whole: {refused_elsewhere:#?}\nIn the reject fixtures {refused_in_reject} were found and {REFUSED_TOO} expected: if that is right, correct REFUSED_TOO in this file"
        "the functions of the repository's trees that this reading cannot decide have changed (found, then expected; the lines \"undecided\" above name one of each kind, and ANTT_DESCENT_EACH=<directory> lists them). If the new one is rightly undecided, correct UNDECIDED in this file"
        "the search among small values sees only {} of the {all_loops} mutants that loop: its finding nothing where the reading says \"descends\" is worth little",
        "these jobs panicked (the panic's own message is above), so nothing of them was read: {:#?}",
        "this reading could not read these texts of the repository's trees at all. What is not read is not tested: {texts_not_read:#?}"
        "this reading has lost sight of functions that it used to read: {read_of_the_repository} read in the repository's trees, at least {READ_AT_LEAST} expected; {too_few:#?}\nIf they are gone from the trees, correct READ_AT_LEAST and DESCEND_AT_LEAST in this file"
        (0..3).for_each(|k| mine[k] += counts[k]);
        (first..toks.len())
        ));
        );
        .collect();
        .expect("the repository has port/")
        .filter(|p| p.file_name().is_some_and(|n| n == PROJECT_FILE))
        .filter(|p| p.is_dir() && !p.ends_with("mathlib"))
        .flatten()
        .iter()
        .map(|e| e.path())
        // (by its folder: under Bazel the file itself can be a link to another tree)
        // (the counts above are of the ports that a copy has)
        // (the example is the least, so that it does not depend on which job ended first)
        // where all of a group descends, no small arguments may lead back to themselves
        2 * total.loops_seen > all_loops,
        assert!(tree.is_dir(), "{} is no directory", tree.display());
        counts.each.iter().for_each(|line| eprintln!("{line}"));
        counts.each.sort();
        entry
        eprintln!("      (the search and the mutants are of the repository's trees alone)");
        eprintln!("DESCENT loops, and antt does not admit it either: {place}");
        eprintln!("DESCENT overlooked? {place}");
        eprintln!("DESCENT: ANTT_DESCENT_EACH is set, so the repository's own trees were NOT read");
        eprintln!("{}", counts.lines(&shown, k < probed));
        for (f, verdict) in verdicts {
        for (k, library) in project.libraries.iter().enumerate() {
        for (kind, [loops, undecided, descends]) in &self.mutants {
        for (kind, counts) in other.mutants {
        for (why, (n, example)) in &self.undecided {
        for (why, (n, example)) in other.undecided {
        for _ in 0..workers {
        for f in &group.overlooked {
        for first in [&self.stopped, &self.unscoped]
        for job in jobs(tree) {
        for mutant in probed.then(|| group.mutants()).into_iter().flatten() {
        for place in &total.still_descend {
        found, UNDECIDED,
        found.len(),
        handed_over = true;
        if each {
        if each {
        if k < of_the_repository {
        if k < of_the_repository {
        if let Some((_, floor)) = floor.filter(|(_, floor)| counts.descends < *floor) {
        if p.is_dir() {
        if surface && !roots.iter().any(|r| folder.starts_with(r)) {
        Job::File(path) => {
        Job::Library(project, library) => {
        json.insert(shown, counts.json(k < probed));
        let body = f.home.ast.span(clause.body);
        let first = group.functions[0].of(&module.functions).spelled();
        let first = toks.partition_point(|t| t.span.start < body.start);
        let floor = DESCEND_AT_LEAST.iter().find(|(t, _)| *t == shown);
        let folder = canon(file.parent().expect("a file has a folder"));
        let ix = |k: usize| antt_elab::token::TokIx(k as u32);
        let mine = tally.mutants.entry(kind).or_default();
        let mut lines = format!(
        let mut search =
        let mutants: serde_json::Map<String, serde_json::Value> = (self.mutants.iter())
        let name = file.file_name().and_then(|n| n.to_str()).unwrap_or("");
        let project = Project::read(file).unwrap_or_else(|e| panic!("{e}"));
        let shown = path
        let shown = tree
        let spelled = |k: usize| module.text.spelled(ix(k));
        let status = candidate.path.as_ref().map(|path| {
        let surface = name.ends_with(".antt") && !name.ends_with(".core.antt");
        let undecided: serde_json::Map<String, serde_json::Value> = (self.undecided.iter())
        let undecided: usize = self.undecided.values().map(|(n, _)| n).sum();
        let verdicts = group.decide(&module.functions, &group.calls);
        lines
        lines.push_str(&match probed {
        list.split(':')
        listed.difference(&found).collect(),
        loops > undecided + descends && 50 * descends < loops,
        match module {
        match self {
        match status {
        not_listed.is_empty() && not_found.is_empty(),
        not_read
        not_read.len(),
        NOT_READ.windows(2).all(|pair| pair[0] < pair[1]),
        read_of_the_repository >= READ_AT_LEAST && too_few.is_empty(),
        refused_elsewhere.is_empty() && refused_in_reject == REFUSED_TOO,
        return;
        return;
        search(&verdicts, &group.calls, "");
        self.descends += other.descends;
        self.each.extend(other.each);
        self.loops.extend(other.loops);
        self.loops_seen += other.loops_seen;
        self.no_calls += other.no_calls;
        self.no_report.extend(other.no_report);
        self.overlooked.extend(other.overlooked);
        self.panicked.extend(other.panicked);
        self.read += other.read;
        self.red.extend(other.red);
        self.refused_by_antt_too.extend(other.refused_by_antt_too);
        self.refuted.extend(other.refuted);
        self.searched += other.searched;
        self.searched_in_part += other.searched_in_part;
        self.still_descend.extend(other.still_descend);
        self.stopped.extend(other.stopped);
        self.unscoped.extend(other.unscoped);
        serde_json::json!({
        tally.each.push(format!(
        tally.stopped.push(format!("{shown}: {why}"));
        tally.unscoped.push(format!("{shown}: {name} ({why})"));
        texts_not_read.is_empty(),
        total.add(counts);
        total.loops_seen
        total.no_report
        total.no_report.is_empty(),
        total.overlooked
        total.overlooked.is_empty(),
        total.panicked
        total.panicked.is_empty(),
        total.red
        total.red.is_empty(),
        total.red.len(),
        total.refuted
        total.refuted.is_empty(),
        trees.clone_from(alone);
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
        } else {
        })
        });
        });
    "axioms/AnAxiomInAMutualBlock.antt: f",
    "axioms/AnAxiomInAMutualBlock.antt: g",
    "axioms/AnAxiomTakesNoClauses.antt: f",
    "clauses/HelperNamedLikeAFunctionOfItsMutualBlock.antt: sF",
    "clauses/HelperNamedLikeAFunctionOfItsMutualBlock.antt: sT",
    "clauses/NumeralInPattern.antt: f",
    "clauses/SignatureNameNotInScope.antt: keep",
    "clauses/WhereHelperOfAnotherMember.antt: ge",
    "clauses/WhereHelperOfAnotherMember.antt: gf",
    "clauses/WhereLaterHelperNotInScope.antt: f",
    "clauses/WhereOuterNotInScope.antt: loop",
    "core/ANamePartAfterALambdaIsItsBodys.antt: wrong",
    "core/APartBesideAPatternAbbrevOrATakenName.antt: above_a_declaration",
    "core/APartBesideAPatternAbbrevOrATakenName.antt: above_an_open",
    "core/APartBesideAPatternAbbrevOrATakenName.antt: in_a_case",
    "core/APartBesideAPatternAbbrevOrATakenName.antt: in_a_clause",
    "core/APartBesideAPatternAbbrevOrATakenName.antt: own",
    "core/APartBesideAPatternAbbrevOrATakenName.antt: signed",
    "core/APreludeNameAboveTheFilesOwn.antt: bad",
    "core/ASigmaBindersOperatorHasNoFixityInItsBody.antt: bad",
    "core/AWordThatIsADefinitionAndAPartOfAnOperator.antt: bad",
    "core/AWordThatIsAVariableAndAPartOfALaterOperator.antt: bad",
    "core/AxiomNotImported.antt: em",
    "core/DoNeedsTheNameItStandsFor.antt: wrong",
    "core/DoNestedActionNeedsTheNameItStandsFor.antt: wrong",
    "core/DoNestedActionOutsideADo.antt: wrong",
    "core/DoNestedActionUnderABinder.antt: wrong",
    "core/DoSemicolonEndsALambda.antt: wrong",
    "core/EscapedPartOfAnOperatorBound.antt: bad",
    "core/NameWithAPartThatIsNoName.antt: and◌elim◌left",
    "core/NotInScope.antt: oops",
    "core/SimpSetInAMutualBlock.antt: even",
    "core/SimpSetInAMutualBlock.antt: odd",
    "core/SimpSetInAMutualBlock.antt: S",
    "core/UnderscoresInADeclarationMakeNoOperator.antt: _+_",
    "core/UnderscoresInAPrefixUseNameNoOperator.antt: bad",
    "core/UnderscoresInASectionNameNoOperator.antt: bad",
    "cubical/DeadComponentNamesNothingInScope.antt: dead",
    "opaque/ABlockThatUnfoldsItsOwnMember.antt: fE",
    "opaque/ABlockThatUnfoldsItsOwnMember.antt: fO",
    "opaque/ABundleIsNoTerm.antt: x",
    "opaque/AMarkOnAMemberOfAMutualBlock.antt: bE",
    "opaque/AMarkOnAMemberOfAMutualBlock.antt: bO",
    "opaque/AMarkOnAMutualBlockOfData.antt: P",
    "opaque/AMarkOnAMutualBlockOfData.antt: Q",
    "opaque/AnUnfoldableAbbreviationBlockWithNoLine.antt: gE",
    "opaque/AnUnfoldableAbbreviationBlockWithNoLine.antt: gO",
    "opaque/AnUnfoldingLineUnderAMembersSignature.antt: dE",
    "opaque/AnUnfoldingLineUnderAMembersSignature.antt: dO",
    "opaque/APublicBundleShowsWhatItOpens.antt: k",
    "opaque/UnfoldOfANameThatIsTakenHere.antt: above_an_open",
    "opaque/UnfoldOfANameThatIsTakenHere.antt: in_its_block",
    "opaque/UnfoldOfANameThatIsTakenHere.antt: in_its_clause",
    "opaque/UnfoldOfANameThatIsTakenHere.antt: in_its_signature",
    "records/AnnotatedPatternNamesItsOwnPart.antt: f",
    "records/AnOpenedFieldBringsNames.antt: by_the_rings_fixities",
    "records/AWordThatIsALabelAndAPartOfAnOperator.antt: bad",
    "records/ElimOnTt.antt: el",
    "records/FieldNamedLikeModuleParameter.antt: Magma",
    "records/LabelTwiceInARecordType.antt: a",
    "records/OpenClash.antt: ◌∙◌",
    "records/OpenHidesNothing.antt: M",
    "records/RecordPatternHoldsAConstructor.antt: f",
    "records/RecordPatternNamesAFieldTwice.antt: f",
    "signatures/ModuleParameterRebound.antt: thrice",
    ("bench", 43),
    ("fixtures/surface/accept", 405),
    ("lib", 770),
    ("port/collections", 16),
    ("port/cubical", 155),
    ("port/seplogic", 28),
    (Why::Blank, 11),
    (Why::Conversion, 13),
    (Why::FieldsLeftOut, 1),
    (Why::ImplicitLeftOut, 36),
    (Why::ImplicitNotToldApart, 1),
    (Why::NamesAHypothesis, 2),
    (Why::OtherTerm, 6),
    (Why::PathConstructor, 16),
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    .collect();
    .iter()
    .map(|t| repo.join(t))
    // (an entry is "<text>: <name> (<why>)": the pin holds the text and the name, and not the scope checker's words)
    // (fixtures in which only typing the call decides what it leaves out)
    // (guards against a blunt test, set well below the figures)
    // (whole texts, with why; declarations, with why)
    // what is held by equality below, of the repository's own trees
    /// ([`descent::Group::overlooked`], [`spelled_in_its_bodies`])
    /// `probed`: as for [`read_text`].
    /// checker refused: nothing of them is read
    /// counterexample among small values ([`descent::search`]), in how many of those the search left
    /// functions in which a recursive call seems to have been passed over
    /// How sharp the reading is on this tree's own code: of every function that descends, each
    /// mutant ([`descent::Group::mutants`]) was read: per kind, how many then loop, are undecided,
    /// of `loops`, those that antt admits
    /// Of the groups of functions and the mutants that descend: how many were searched for a
    /// of the mutants that loop, those in which the search finds a way round as well
    /// per reason: how many, and the first one's place
    /// something out, and the counterexamples.
    /// still descend.
    /// texts that the parser or the scope checker stopped on, and declarations that the scope
    /// the mutants that still descend
    /// under `ANTT_DESCENT_EACH`: the verdict on each function, a line each
    /// where the name of the declaration stands under which antt reports the function
    /// … and those of whose declaration it gave no report: the test fails
    /// … those that it does not, each with what it says of the declaration instead
    ]
    ask_antt(&mut tally, stack);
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
    assert_eq!(
    assert_eq!(
    counted.into_inner().unwrap()
    each: bool,
    each: bool,
    entries.sort();
    eprintln!("DESCENT took {:.1?}", started.elapsed());
    eprintln!("DESCENT-JSON {}", serde_json::Value::Object(json));
    eprintln!("{}", total.lines("TOTAL", probed > 0));
    f.clauses.iter().find_map(|clause| {
    File(PathBuf),
    fn add(&mut self, other: Tally) {
    fn json(&self, probed: bool) -> serde_json::Value {
    fn lines(&self, tree: &str, probed: bool) -> String {
    fn shown(&self) -> String {
    for (k, (tree, mut counts)) in trees.iter().zip(counted).enumerate() {
    for (k, tree) in trees.iter().enumerate() {
    for (kind, counts) in mutants {
    for (name, _, why) in &module.unscoped {
    for candidate in std::mem::take(&mut tally.loops) {
    for file in files
    for file in files {
    for group in groups(&reader.prog, &module.functions) {
    for p in entries {
    for place in &total.overlooked {
    for place in &total.refused_by_antt_too {
    if (1..trees.len()).contains(&probed) {
    if each && !handed_over {
    if each {
    if let Some(alone) = &each {
    if let Some(why) = &module.stopped {
    if std::env::var_os("ANTT_DESCENT_LIST").is_some() {
    jobs
    json.insert("TOTAL".to_string(), total.json(probed > 0));
    let (mut files, mut jobs, mut roots) = (Vec::new(), Vec::new(), Vec::<PathBuf>::new());
    let (mut loops_seen, mut still) = (0, Vec::new());
    let (mut refused_in_reject, mut refused_elsewhere, mut too_few) = (0, Vec::new(), Vec::new());
    let (mut texts_not_read, mut not_read): (Vec<String>, Vec<String>) = Default::default();
    let (mut total, mut json) = (Tally::default(), serde_json::Map::new());
    let (not_listed, not_found): (Vec<_>, Vec<_>) = (
    let (what, mut handed_over) = (job.shown(), false);
    let [loops, undecided, descends] = total.mutants[&MutantKind::OwnPatterns];
    let all_loops: usize = total.mutants.values().map(|counts| counts[0]).sum();
    let canon = |p: &Path| std::fs::canonicalize(p).unwrap_or_else(|_| p.to_path_buf());
    let counted = work(&trees, queue, each, probed);
    let counted: Mutex<Vec<Tally>> = Mutex::new(trees.iter().map(|_| Tally::default()).collect());
    let each = each.is_some();
    let each = std::env::var("ANTT_DESCENT_EACH").ok().map(named);
    let found: BTreeSet<String> = not_read.iter().map(|entry| name_of(entry)).collect();
    let found: Vec<(Why, usize)> = undecided.into_iter().collect();
    let listed: BTreeSet<String> = NOT_READ.iter().map(|name| name.to_string()).collect();
    let mut entries: Vec<PathBuf> = entries.flatten().map(|e| e.path()).collect();
    let mut mutants: BTreeMap<MutantKind, [usize; 3]> = BTreeMap::new();
    let mut ports: Vec<PathBuf> = std::fs::read_dir(repo.join("port"))
    let mut queue: VecDeque<(usize, Job)> = VecDeque::new();
    let mut read_of_the_repository = 0;
    let mut reader = Reader::new();
    let mut tally = Tally::default();
    let mut trees: Vec<PathBuf> = [
    let mut undecided = BTreeMap::new();
    let name_of = |entry: &'_ str| {
    let named = |list: String| -> Vec<PathBuf> {
    let of_the_repository = trees.len();
    let Ok(entries) = std::fs::read_dir(dir) else {
    let part = antt_text::atoms::atoms(whole).next().unwrap_or(whole);
    let probed = if each { 0 } else { of_the_repository };
    let queue = Mutex::new(queue);
    let repo = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    let started = std::time::Instant::now();
    let toks = &module.text.toks.toks;
    let whole = f.spelled();
    let within = |outer: Span, at: Span| outer.start <= at.start && at.end <= outer.end;
    let workers = std::thread::available_parallelism().map_or(4, |n| n.get().min(16));
    Library(Project, usize),
    match job {
    module: &Module,
    not_read.sort();
    path: Option<&Path>,
    ports.sort();
    probed: bool,
    probed: usize,
    pub descends: usize,
    pub each: Vec<String>,
    pub loops: Vec<Candidate>,
    pub loops_seen: usize,
    pub mutants: BTreeMap<MutantKind, [usize; 3]>,
    pub no_calls: usize,
    pub no_report: Vec<String>,
    pub overlooked: Vec<String>,
    pub owner: Span,
    pub panicked: Vec<String>,
    pub path: Option<PathBuf>,
    pub place: String,
    pub read: usize,
    pub red: Vec<String>,
    pub refused_by_antt_too: Vec<String>,
    pub refuted: Vec<String>,
    pub searched: usize,
    pub searched_in_part: usize,
    pub still_descend: Vec<String>,
    pub stopped: Vec<String>,
    pub undecided: BTreeMap<Why, (usize, String)>,
    pub unscoped: Vec<String>,
    pub way: String,
    queue: VecDeque<(usize, Job)>,
    reader: &Reader,
    shown: &str,
    std::thread::scope(|scope| {
    tally
    tally.loops_seen += loops_seen;
    tally.still_descend.extend(still);
    tally: &mut Tally,
    texts(job, |reader, path, module| {
    trees.extend(ports);
    trees.extend(std::env::var("ANTT_DESCENT_TREES").map_or(Vec::new(), named));
    trees: &[PathBuf],
    walk(tree, &mut files);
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
    })
    });
    });
    };
    };
    };
#[allow(dead_code)]
#[allow(dead_code)]
#[derive(Default)]
#[path = "../coverage_second_reading/decide.rs"]
#[path = "../coverage_second_reading/read.rs"]
#[test]
) -> Vec<Tally> {
) {
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//!
//!
//!
//!
//!
//!
//!
//!
//!
//!
//!   `_` after a `[φ]`, nothing is laid against anything ([`descent::Slot`]).
//!   a call at `x` that keeps the arguments before it (at an indexed data type one of those may be the
//!   A name may stand for constructors of several data types, and which is meant is not always read, in a
//!   after k of those. Where the written signature does not settle that (two such implicits), and at a
//!   all variables, applied to what the clause takes: it is replaced by its body (up to eight such, one inside
//!   another).
//!   any verdict on it is sound. Read as written, a call in it that does not descend makes the function RED
//!   applied, and the pattern is a constructor of it that is no path constructor, each index of the
//!   argument stands at `D … v …`, where `v` is what stands at `n`, and has the type `D … t …`. So the two types are convertible, which
//!   argument's stands in the written signature, a field's in its constructor's declaration, a
//!   arguments (nothing is unfolded). And the term written there visibly has the type `D … t …`: it is a constructor that is no path
//!   at the second is at most as large as, or smaller than, the value at the first: the same
//!   both sides show it. A size goes by the fields that count, so BELOW, ALIKE and "the pattern's own
//!   component's in the `×` type; its variables stand for the patterns at the earlier places, and a data
//!   composition's the successor of that of its cap's and tubes', and a formal coercion's the successor
//!   constructor to be another, or a value to hold itself or be smaller than itself, no value matches, and
//!   constructor" below hold whichever is meant.
//!   constructor's declared result equals the index that the declared type has there. These are the
//!   constructor, on all its explicit fields, whose declared result is that; or a function of the same text, on all its explicit arguments,
//!   declaration stands in, which each use from outside gives anew), EACH OCCURRENCE A HIDDEN VALUE OF ITS
//!   declaration. A function's size is the least upper bound of its values' sizes, a formal
//!   else has size 0. Sizes are ordinals, since a data type's values are well-founded trees.
//!   every field that counts; a part, reached through fields that count, of any of these. The patterns
//!   expression that has a scrutinee; or, in a `where` block, from the clause around it.
//!   for each such variable. So is anything else that stands in a side (a definition applied, a numeral, a
//!   form or in a call's term. Such a name is read only if all of them have as many explicit fields, of which
//!   if antt admits it.)
//!   in descent.rs); of an implicit field that counts and that only some of them have, nothing is said unless
//!   index, and the call counts as not read) and says nothing of those after. A `λ {x}.` at the head
//!   it and is matched as it is: it has that term's size. Anything
//!   it, as a pattern's are. ALIKE: of two values found equal to forms of one constructor, the first is at
//!   itself that equals its own square has an arc < from some place to the same place.
//!   meant are the caller's as refined.
//!   most as large as the second if it is so at every field that counts. Where the equations ask a
//!   name: by the data type declared there), or a tuple. An argument or field for which no pattern is
//!   nothing is made of any of them: the point is read as it is written. (No value enters such a point, so
//!   Nothing is taken from the equations of another point, not even of the point called; from an `elim`
//!   of a body stands for the pattern `{x}`.
//!   of its cases is a point with one more pattern, and a hypothesis that a case names, `c (x → h)`, is
//!   of that of what it coerces. A native literal abbreviates a closed constructor term, is convertible with
//!   of the caller to a place of the point called, marked ≤ or <, where the text shows that the value
//!   one. Places are the variables of the graphs. Which argument a pattern or a call's argument
//!   only if the kernel types the term that it makes of the call, however antt came by the blank argument. In that term the written
//!   other argument that the call writes at a data type applied, `D … n …`, with the blank argument's bare name `n` among `D`'s explicit
//!   OWN. Nothing is evaluated but a declared type that is a definition of one clause whose patterns are
//!   parameter of a `mod _` block, a variable of the clause around a `where` block): one hidden value
//!   place, a constructor that is no path constructor on all its explicit fields (which of several of one
//!   point's *index equations* ([`descent::indices`]). A side of one is read as far as it is visibly a
//!   read with its fields or arguments set to the terms that are written. Then the call's argument at `n` is `t`, if all of `t` is read ([`descent::Walk::left_out`]). WHY: antt admits a function
//!   stands at is read as antt reads it: the k-th written without braces, or the implicit of that name
//!   that *count*: the fields whose type is, or is a function type ending in, a data type of `c`'s own
//!   the call's arguments stands against another in the point's patterns. It has an arc from a place
//!   the cases of an `elim` expression; such a field applied; the pattern's own constructor with ≤ at
//!   the injectivity of such constructors and of tuples. EQUAL: places found equal hold one value. BELOW:
//!   the same count, and an implicit field that two of them have counts in both or in neither (`fields_of`
//!   there leaves out; and, inside a data declaration, a parameter of the `mod _` block that the
//!   two applications of one data type are only argument by argument. So `v` and `t` are convertible, and have one size.
//!   type's parameters for what the type around gives them. Where the declared type is visibly a data type
//!   variable; a variable bound beneath the place through fields that count, by the patterns or by
//!   where a value is found equal to a constructor form, the form's fields that count are smaller than
//!   whose written signature ends so; or a variable that a pattern of the point binds, whose argument or field is declared so; each
//!   written is a *hidden* value. So is a variable that the function's signature takes from outside (a
//!   λ, a variable applied, a type, a path constructor, a dimension, an implicit field that a constructor
//! ([`descent::search`]): for every group of functions that descends, mutants too, small arguments are
//! (`data D : Pred`, where `Pred` abbreviates `ℕ → Type 0`: ExpectedType; a parameter that a constructor's
//! (the result type, and the type of an explicit argument that the call does not write).
//! - *An implicit argument that a call leaves out,* or an argument for which it writes `_`, is read off the written types, where they show it. The function called declares some
//! - A *place* of a point is a position in its patterns: an argument, or a field or component beneath
//! - A *point* is a clause. A clause whose whole body is `elim [ … ]` matches the next argument, so each
//! - A match on an indexed data type makes things equal. Every place has a *declared type*: an
//! - For each call and each point of the function called there is a *graph*, unless a constructor in
//! - The *size* of a value `c v̄` is the successor of the least upper bound of the sizes of those `vᵢ`
//! - The graphs are closed under composition. The calls descend if every composite from a point to
//! - The point's patterns are *refined* by what follows from its equations by symmetry, transitivity, and
//! `coverage_second_reading` reads, and if the recursive calls descend, which is the clause compiler's
//! `D p̄ j̄`, where `j̄` are the declared indices at `v̄`. So the two types are judgmentally equal (through the
//! `read.rs` and the declarations of `decide.rs` are `coverage_second_reading`'s: antt's parser and scope
//! a face that is false all terms are equal, and there is nothing to determine.) A chain of calls that starts at well-typed
//! a literal needs only a size that obeys the laws used here, and its term's does.) The reading leaned on that before in one way: a variable of the
//! A second reading of descent. antt compiles a function's clauses to eliminators, so whatever it
//! a variable of the clause around a `where` block; the point has more than 128 values (places, hidden values, the
//! admits is total, and each written clause is checked to hold of it. Neither shows that
//! again without them, when it must loop. Mutants: in every function that descends, each call's arguments are
//! altered ([`descent::Group::mutants`]) and the function read again; the counts are printed. A search
//! and scoped source and the data declarations, with code that shares nothing with the compiler. It
//! antt itself is asked only about the functions that would be RED.
//! antt works such a one out by type checking the call.
//! are for the repository's own trees. On a directory named in the environment the reading alone is run: on
//! arguments stays at such: a clause's body is elaborated at the signature, in the clause's context, and
//! as read, and stands for any value at all: a variable bound by a λ, an argument left out, the open
//! besides, the clauses say nothing and the eliminator decides, so
//! call was passed over ([`descent::Group::overlooked`], [`spelled_in_its_bodies`]). The mutants and the search
//! caller's patterns is written in a call, the point called meets what it evaluates to, and "the same
//! checker driven by names alone, and the table of data declarations. `descent.rs` decides.
//! clauses have nothing to determine at others.)
//! constructor at an end of its dimension is none, it computes to its face, so a clause for it is
//! constructor is meant; an equation is passed over, because it sets a form against one whose constructor is not
//! definitions unfolded, without which the pattern would not be well typed), and since `D` is a type
//! descent of ordinals. So "is reached by calls from" is the order wanted. Nothing rests on which fields are
//! directory named in the environment variable `ANTT_DESCENT_TREES` (colon-separated). To ask about
//! do not count only lets more arcs be marked ≤. Whole arguments as variables, or functions as
//! each function on a line that begins `EACH`, and such a line for whatever it does not read. With `ANTT_DESCENT_LIST` set, the mutants of the repository's
//! enter a point whose pattern at some place is the constructor `c`. The value there is `c v̄`. Its type is
//! entered at other dimensions only. For the same reason a path constructor applied in a call is never
//! field gives anew: NotASignature); that it refuses every such declaration is not shown here.
//! files of one's own: `ANTT_DESCENT_EACH=dir:dir` reads those directories ALONE and prints the verdict on
//! former, so are `ī` and `j̄`. Judgmental equality is an equivalence. Two equal constructor forms have equal fields,
//! forms and tuples in the sides; those found equal counted once), when it is also read as it is written;
//! found equal are the same, so composition and the test are as they were, and an arc < from a place to one
//! found equal to it comes with an arc < from that one to itself: the equations of the point called are not needed.
//! function of a `where` block, a variable of the clause that the block belongs to. (Such a function
//! height and no count, so a rotation of a tree is not justified.
//! holds for more than one function. They determine it if they cover, which
//! holds judgmentally of the values at every entry, and a hidden value, which stands for some value, only
//! hole of a section, a hypothesis's name; and so do an argument that is a function, applied, and, in a
//! HOW THE TEST IS TESTED. strikes.rs and red_team.rs: small programs that must be found to loop, beside
//! If it now passes, the failure rested on a call of which antt, which evaluates, may know more, and
//! if type checking may still decide it. That is: the written type of an argument that the call writes, or the type of the call itself, names it
//! indexed data type" and "its parameters" above are read off the text so. Of a declaration that is
//! is caught by nothing but the two looks for a call passed over.
//! is still not the kernel's word: the two readings would have to fail alike.
//! it is made from a point whose index equations are not read whole: a side holds a term that is not read, or
//! joins, only the typing above. BELOW and ALIKE then hold by the definition of size. The rows of a graph at places
//! left-hand side, for all values of the clause's variables at which that side is well typed. (The
//! loses equations. Lastly, VALUES THAT ARE JUDGMENTALLY EQUAL HAVE ONE SIZE: a size is read off a value's weak head
//! no arc is read off a numeral. It is no pattern, is not read in a call, and is a hidden value in an equation. So
//! normal form and then off its fields', a literal's off the constructor form that a match takes it for. (ARGUED:
//! One argument left out is NOT read: an implicit one that the written types do not show as above and that the clause entered matches on,
//! one file the search had not ended after twelve minutes. So there a wrong "descends"
//! otherwise this reading may say "descends" where nothing does. antt refused the two that were tried
//! path constructor applied, …). Leaving a call out only takes graphs away. So if the test still fails,
//! point exists, because values that match do not clash, and each of its arcs holds of the sizes at
//! point only with values of which the point's index equations can hold, which it decides by code of its own.) Two looks from another side that no
//! points, justify less than antt admits: strikes.rs has the programs.
//! program termination", POPL 2001) with finer program points and variables than the paper's.
//! programs that must not; made_equal.rs: the same for the index equations, each program that descends read
//! read as a constructor. Of formal compositions, and of the formal coercions that an indexed data type has
//! read, a path constructor's form or a tuple, or sets tuples of unequal length against each other.
//! refuses: undecided. At a higher inductive type a value is a weak head normal form: a path
//! said to count, or on the order in which the compiler splits; leaving out the fields that
//! sees neither that clause's function nor those declared with it, so its recursion is all its own.)
//! telescope of its declaration, and that its parameters are the same in every constructor's result: "an
//! that it is well typed is the type checker's word and the kernel's, not the clause compiler's. Let a step
//! the calls that were not read whole (an argument holds a definition applied, a numeral, a blank, a
//! the clauses DETERMINE the function: of `f zero = zero`, `f (suc n) = f (suc (suc n))` every clause
//! the declared type at the values of the earlier places, `D p̄ ī`. By inversion of typing it is also
//! the declared type is not read where a constructor of an indexed data type is matched, or it is not read which
//! the function is counted UNDECIDED under the reason, never guessed. A call is left out in the same way if
//! the line that begins `DESCENT-JSON`.
//! THE PROPERTY. There is a well-founded order on argument vectors in which every recursive call
//! THE READING is size-change termination (Lee, Jones and Ben-Amram, "The size-change principle for
//! THE REFINEMENT RESTS ON TYPES, and nothing else here does. (Types in a context that is consistent: under
//! the test above gives a thread of arcs through the steps with infinitely many marked <: an infinite
//! The trees: the repository's `lib`, `bench`, `port/*`, `fixtures/surface/{accept,reject}`, and every
//! the two steps. By the paper's theorem on the closure (Ramsey's theorem, applied to the composites)
//! the way round that it found is made of calls read whole, and the function is RED if antt admits it.
//! There antt may know of more that is equal. What the text leaves open counts
//! trees that still descend are listed. Every count is printed per tree in words, and once more as JSON on
//! tried for a way by calls back to themselves; one found fails the test. (Its values are untyped: it enters a
//! undecided, and so is what a match makes equal only up to evaluation. Calls in a signature. A hypothesis named in a clause's pattern, `(x → h)`, which antt
//! unless one may compute, as only a path constructor's may. Equal tuples have equal components. So whatever is derived
//! values that match its patterns, and makes a call that enters the next; the graph of that call and
//! variable" is marked ≤. It leans on it newly for two places of ONE point, which no evaluation
//! what descent gives there is uniqueness up to a path. And it justifies less than ends: a size is a
//! WHAT IT DOES NOT SEE. Conversion: an argument kept or made smaller only up to evaluation is
//! WHAT IT SAYS. GREEN: the calls descend. Where the test on the graphs fails it is made again without
//! WHAT IT TAKES FROM antt's CHECK OF DATA DECLARATIONS. That a data type's indices all stand in the written
//! WHY IT IS SOUND. Suppose calls could follow one another for ever. Each step enters a point with
//! word alone (`crates/antt-matches/src/rec.rs`). This test reads descent a second time, from the parsed
//! written in a clause, of the function or of one declared with it, is smaller than the clause's
///
/// (docs/elaborator/s2-lexing-layout-mixfix.md §2.1): `«a-b»` in a body of `a-b◌c` is that part, and `a-b_c`, one atom, has no parts.
/// A check from another side that the walk overlooks no call: the tokens of the bodies of `f`, in
/// A function in which the reading finds a way round with nothing smaller: RED if antt admits it.
/// A list and not a count: two changes that each raise one number merge without a conflict into a number that is wrong.
/// A piece of work for one thread.
/// A reason that no function has is left out.
/// Ask antt about the functions in which the reading found a loop: one that it admits is RED. (A text
/// At least so many functions are read in the repository's trees, and at least so many descend in each tree listed: set
/// Do the jobs of `queue`, each with the index of its tree, at most 16 at a time: what was counted, per
/// Every file below `dir`, sorted.
/// fixtures that the scope checker refuses (each member of a `mutual` block counts).
/// found. An operator is known by its first name part, or by its whole name. An escaped token is read as any other
/// How many functions of the reject fixtures loop by this reading and are not admitted by antt either.
/// How many functions of the repository's own trees are undecided, by reason, in the order of [`Why`].
/// In the other trees of the repository, which other gates hold admitted whole, there is to be none.
/// is left unread as a whole. (A fragment that is no module of a library, as a port's overrides are, is not handed to this
/// just under the figures, so that no part of a tree drops out of sight unseen.
/// on its own.
/// Read every function of one text. `probed`: the reading is itself tested on it, by the search and the mutants.
/// Read the texts of one job, handing each to `text` with its path; `None` for one that cannot be read.
/// reading: antt checks none.) The declarations: those of the reject
/// that comes from no file is not asked about and counts as admitted.)
/// The declarations of the repository's own trees that are not read, each as its text and its name, in byte order. No text
/// The jobs of one tree: each library whose sources lie below `tree`, whole; every other surface file
/// tree. A job that panics is named in its tree's `panicked`. Only the first `probed` trees get the search and the mutants (see [`read_text`]).
/// What was read in one tree.
/// which it found none, are searched for the spelling of `f`'s own name, which comes back if it is
];
];
];
const DESCEND_AT_LEAST: &[(&str, usize)] = &[
const NOT_READ: &[&str] = &[
const READ_AT_LEAST: usize = 27_400;
const REFUSED_TOO: usize = 20;
const UNDECIDED: &[(Why, usize)] = &[
fn ask_antt(tally: &mut Tally, stack: antt_terms::StackBudget) {
fn every_admitted_function_descends_as_written() {
fn jobs(tree: &Path) -> Vec<Job> {
fn run(job: Job, root: &Path, each: bool, probed: bool, stack: antt_terms::StackBudget) -> Tally {
fn spelled_in_its_bodies(module: &Module, f: &read::Function) -> Option<String> {
fn texts(job: Job, mut text: impl FnMut(&Reader, &Path, Option<&Module>)) {
impl Job {
impl Tally {
mod decide;
mod descent;
mod made_equal;
mod read;
mod red_team;
mod strikes;
pub enum Job {
pub fn read_text(
pub fn walk(dir: &Path, out: &mut Vec<PathBuf>) {
pub fn work(
pub struct Candidate {
pub struct Tally {
use antt_elab::project::{ModuleRef, PROJECT_FILE, Project};
use antt_elab::session::{self, CheckOptions, ProjectModules, Status};
use antt_elab::span::Span;
use descent::search::Found;
use descent::{FunctionId, MutantKind, Verdict, Why, groups};
use read::{Module, Reader};
use std::collections::{BTreeMap, BTreeSet, VecDeque};
use std::path::{Path, PathBuf};
use std::sync::Mutex;
}
}
}
}
}
}
}
}
}
}
}
}
}
}
