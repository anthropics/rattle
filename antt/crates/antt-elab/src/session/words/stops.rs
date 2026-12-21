














































                            ", and the steps may have gone there"
                            ": the first two calls of one definition whose arguments it did not find equal and whose comparison a second run did not finish in {given} steps ({advice})"
                            "; by then antt was running again a comparison that it had put off, about the text at ",
                            crate::message::Place::range(src, &lines, at),
                        ", in a comparison that it had put off and was running again, about the text at ",
                        ": write it if it is what you mean, or in a proof try `search L`, with the lemma that you call as `L`. That term is a guess from a trial run, which passes over holes and may have guessed other blanks too. Another term may fit, so antt does not choose."
                        "{} in them was still open: write it first, and antt can compare their arguments; if other arguments differ, the mistake may be there",
                        "{} in them were still open: write them first, and antt can compare their arguments; if other arguments differ, the mistake may be there",
                        &again,
                        )
                        ]
                        _ => None,
                        antt_text::show::Node::Meta(m) => Some(*m),
                        crate::m![
                        crate::message::Place::range(src, &lines, at)
                        format!(
                        format!(", and had gone on to compute {the_two}"),
                        let lines = tk.lines();
                        named.join(", ")
                        named[0]
                    !own.print().contains('?') && !expected.print().contains('?')
                    "quoted" => (always, format!("<`{a}` and `{b}`>").into()),
                    &a,
                    &b,
                    (expected, own, (again, Vec::new()))
                    ),
                    ),
                    .calls
                    .collect();
                    .each_ref()
                    .filter_map(|node| match node {
                    .flat_map(|call| call.nodes())
                    .map(crate::message::antt_syntax::term);
                    0 => "calls with different arguments can still be equal: if these two should be, a lemma can say so without computing them; if they should not, the mistake may be there".to_string(),
                    1 => format!(
                    ]
                    ]
                    _ => (always, named.into()),
                    _ => format!(
                    computed: computed.clone(),
                    crate::m![
                    crate::m![
                    crate::message::antt_syntax::term(first.with_every_implicit_written().plain())
                    false => ". This is a guess too",
                    false => format!("`{term}` fits {what}{why}"),
                    let again = again.map_or_else(Parts::default, |at| {
                    let lines = tk.lines();
                    own.print() != expected.print() || again.is_some()
                    stated,
                    true => format!("`({term})` fits {what}{why}"),
                    true => {
                    |the_two| format!("<{the_two}>").into()
                    || a.clone(),
                    || in_a_where_block.is_some_and(|refused| refused == *at || what == "`_`")
                    || self.unsolved.iter().any(|open| decided_at(open, *at)))
                    }
                    })
                    });
                " — about that question: ABOUT — it stopped while comparing two types"
                " — it stopped while comparing two types",
                " — of its 1000 steps, 33% went to comparisons (unification), 33% to the signature, 33% to elaborating terms ("
                "`, and that text's own type is `",
                "ABOUT".to_string()
                "elaborated (w) (it was elaborating the text at 1:3–1:6); antt is at fault"
                "in its elaboration (it was elaborating the text at 1:3–1:6; it stopped while deciding WHAT): "
                "lib.Bits.bit_or {}",
                "WHAT".to_string()
                "x".repeat(bytes - "lib.Bits.bit_or ".len())
                "{always} {before}"
                && (refused_for_a_blank
                && let Some(term) = terms.iter().find(agreed)
                &actual,
                &expected,
                &self.types
                (always, quoted.clone().into()),
                (false, named.clone().into()),
                ),
                ..built
                ..part
                ..side
                .collect();
                .ends_with(" — it stopped while deciding WHAT; about that question: ABOUT"),
                .ends_with("which is where a computation that blows up shows")
                .filter(|(own, expected, _)| {
                .filter(|(own, expected, again)| {
                .map(|(always, way)| match way {
                // (A blank was not found different: it was open, and a lemma is no remedy for that. All that are open in the two calls are
                // named: nothing here tells which of them matters.)
                actual: Part::Words("A".into()),
                at: sink.at.get().map(|at| found::stretch(src, &lines, at)),
                calls,
                compared,
                compared: f.compared.clone(),
                Compared::ways(
                Compared::ways(&a, &b, in_full, |the_two| {
                computed
                cut_short: cut_short(f.steps),
                cut_short: cut_short(f.steps),
                data["what"],
                deciding: asked.clone(),
                expected
                expected: Part::Words("E".into()),
                face: crate::matter::ShownTerm::of(&f.face),
                false => "each as it stood when the comparison began",
                format!("`, {when}, definitions not unfolded"),
                format!("{began}{calls}{types}"),
                format!("{stop} {differ}the type expected of that text is `"),
                goals: sink.goals_met(),
                json!({ "not_yet_data": "what-an-internal-check-said" })
                legend: Default::default(),
                let [a, b] = failed
                let advice = match named.len() {
                let again = failed.again.map_or_else(Parts::default, |at| {
                let blanks: std::collections::BTreeSet<u32> = (failed.calls.iter())
                let computed = ShownTerm::Term(copy.clone().in_the_place_of(it).into());
                let first = failed.calls[0].clone();
                let given = failed.given;
                let in_full = move || {
                let named: Vec<String> = blanks.iter().map(|m| format!("`?{m}`")).collect();
                let unnamed = names.not_in_scope_in(&stated.part(), &|_| None, &|_| None);
                let why = match told.is_empty() {
                let words = match term.contains(' ') {
                limit,
                None => (expected, actual, legend.into_parts()),
                only_long: true,
                phases: found::spent_on(sink.phases.get(), steps),
                say(always, before),
                Some((own, expected, again)) => {
                Some(crate::elab::Deciding::Tactic(std::rc::Rc::new(Asked)));
                steps,
                steps,
                terms.push(ShownComputed {
                told.push(Note::new(*at, NoteKind::WhichRunIsTold, words));
                true => "each with what the comparison had solved before it stopped",
                unfolded_first = Some(failed.calls.map(|t| crate::message::Part::Term(t.into())));
                unnamed.is_empty().then_some(())?;
                whose
                }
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
            !stopped["at"]["from"].is_null() && stopped["at"]["to"].is_null(),
            " — in an elaboration, this count also includes the entries of a long context: all of them, `let`s included, are gone over for each thing that antt leaves to be filled in beneath them (a `_`, an omitted implicit argument, a hole), for each `where` function, and in some rarer places"
            " — of its 1000 steps, 61% went to confirming the compiled clauses, 36% to compiling the clauses, 1% to elaborating terms, 1% to putting solutions in place (zonking) (antt's JSON report has the figures, under `steps.phases`): that is work on this declaration's clauses: a match that is genuinely large, or a computation in an index of a type it matches on"
            "95% went to comparisons (unification), 3% to elaborating terms, 2% to the signature (antt's JSON report has the figures, under `steps.phases`): the cost is in comparing two terms or types, which is where a computation that blows up shows"
            "antt met a limit after it had written this refusal, while it looked for more to say of the declaration. What it would have added, the normal forms of the declaration's goals and its other notes are left out; a larger limit gives them. The limit: {}",
            "in its elaboration: {}",
            "two calls of `{definition}` that are too long to quote here (antt's JSON report lists them under `unfolded_first`, each cut at {} bytes)",
            "{parts:?}"
            "{said}"
            "{said}"
            "{stopped}"
            "{}",
            (1_224, 1_224, vec![(false, "quoted"), (false, "named")]),
            (1_225, 20, vec![(false, "named")]),
            (20, 1_225, vec![(false, "named")]),
            (300, 300, vec![(true, "quoted")]),
            (300, 301, vec![(false, "quoted"), (false, "named")]),
            (Compared { calls, types }, places, Some((expected, actual)))
            (e.message.finding())
            (e.words().into_owned(), data.get("at").cloned())
            (false, room(&named) + 1, ""),
            (false, room(&named), &*named),
            (false, room(&quoted) + 1, &*named),
            (false, room(&quoted), &*quoted),
            (limit, met.into()),
            (part.quoted_whole()).is_some_and(|whole| *whole.print() == *side.quoted)
            (ShownTerm::Term(it) | ShownTerm::Clipped(it, _), Some((_, copy))) => {
            (true, room(&named) + 1, &*quoted),
            )
            )
            ) && said.contains(
            ),
            ),
            );
            );
            );
            *sink.comparison.shown.borrow_mut() = Some(crate::elab::ShownComparison {
            *sink.question.borrow_mut() =
            *sink.question.borrow_mut() = other;
            ..bare(steps)
            ..job.clone()
            .and_then(|toks| layout::layout_term(text, toks))
            .and_then(|toks| parse::parse_term(text, &toks, 0, stack).map(|_| ()))
            .chain([(false, named)])
            .cloned()
            .collect()
            .collect()
            .collect();
            .expect("it begins so")
            .filter(|e| e.is_of_a_blank_in_a_where_block())
            .filter(|word| word.starts_with('?'))
            .find(|(always, said)| *always || crate::report::keeps_its_end(&words(said)))
            .finding();
            .flatten()
            .into()
            .into(),
            .into(),
            .into_iter()
            .is_ok()
            .iter()
            .map(found::spelled);
            .map(met_before_the_stop)
            .map(str::to_string))
            .map(|(always, calls)| (*always, with(calls)))
            .map(|e| e.span);
            .map(|part| crate::message::antt_syntax::parts(std::slice::from_ref(part)))
            .map_or_else(|| with(&Parts::default()), |(_, said)| said)
            .message
            .on_the_line
            .to_string()
            // (a refused declaration's obligations are not reported)
            // (a text that is read twice leaves two: told once, by a term that both hold)
            // (keys, which keep nothing alive: `rekey`)
            // comparison was not finished. The data has both. Said before the two types,
            // its end ([`Compared::after`]).
            // no legend, and the place of a comparison that was put off and being run again is told.
            // Two calls of one definition that the comparison went on to compute because it did not find their arguments equal, and whose
            // Types that held blanks are shown with what was solved by the stop. If nothing in them is open any more they need
            // which can be long: so the sentence quotes two long calls, or names their definition, only where the message keeps
            1000,
            ]
            ];
            ];
            _ => (refusal, notes),
            _ => stated,
            actual,
            antt_syntax::parts(said.as_slice())
            antt_terms::ErrorKind::ResourceLimit,
            antt_terms::store::ResourceLimitExceeded {
            antt_text::words::in_words(&figures)
            antt_text::words::in_words(&met).to_string(),
            assert_eq!(
            assert_eq!(
            assert_eq!(
            assert_eq!(data["code"], "elaboration-stopped-on-an-internal-check");
            assert_eq!(e.kind, crate::elab::error::ElabErrorKind::Internal);
            assert_eq!(e.span, Span::new(0, 1));
            assert_eq!(nothing["stopped"].get(field), Some(&json!(null)), "{field}");
            at.is_some_and(|at| 0 < at && at + 1 < parts.len()),
            at: None,
            auxiliary,
            auxiliary,
            auxiliary: Vec::new(),
            boundary: Vec::new(),
            boundary_mismatch::Finding::PrintingTheTwoValuesMetALimit {
            Built {
            by_shape: None,
            bytes: 0,
            bytes: 0,
            bytes: 0,
            cofibration: None,
            compared: None,
            computed: None,
            context: Vec::new(),
            counted: false,
            crate::m![
            crate::report::SHOWN_CAP
            crate::scope::Toks::new("abcdefgh\n", &Default::default()),
            crate::span::Span::new(0, 1),
            cut -= 1;
            decides: Vec::new(),
            deciding: None,
            e.message
            e.words()
            Err(e) => (&self.goals[..], &[][..], Some(e)),
            expected,
            f.at,
            f.at,
            filled,
            filled,
            filled: Vec::new(),
            fn about(&self) -> String {
            fn what(&self) -> String {
            format!(
            free.insert(name);
            goal: Some(crate::report::Shown::text(side.quoted.clone())),
            goals,
            goals,
            goals: Vec::new(),
            id: String::new(),
            if first
            info,
            info,
            info: Vec::new(),
            json!({ "doing": question, "about": question })
            json!({ "not_yet_data": "the-comparison-that-a-limit-stopped" })
            left_blank: false,
            legend,
            let (a, b) = (call(a), call(b));
            let (expected, actual, (whose, places)) = match by_then {
            let agreed = |term: &&String| of_the_blank().all(|fit| fit.3.contains(term));
            let built = limit_built((e, met), span, sink, tk, steps);
            let built = super::bug_built::<()>("w", Span::new(0, 1), &sink, text);
            let by_then = by_then
            let by_then = sink.comparison.by_then.borrow_mut().take();
            let calls = failed.map_or_else(Vec::new, |failed| {
            let calls = vec![
            let data = data_of(&e);
            let differ = crate::report::where_they_differ("types", sides.0, sides.1);
            let e = built.result.expect_err("a refusal");
            let expected: Vec<(bool, Parts)> = (ways.into_iter())
            let failed = sink.comparison.failed.borrow_mut().take();
            let first = !fits[..k].iter().any(|fit| (&fit.0, &fit.1) == (at, what));
            let none = Default::default();
            let of_the_blank = || fits.iter().filter(|fit| (&fit.0, &fit.1) == (at, what));
            let part = met.figures();
            let prints = (expected.print(), actual.print());
            let said = Compared { calls, types }.after(&"x".repeat(before).into());
            let sides = (("expected", &*prints.0), ("that text's own", &*prints.1));
            let sink = super::GiveupSink::default();
            let sink = super::GiveupSink::default();
            let stop = if differ.is_empty() { ':' } else { ';' };
            let text = crate::scope::Toks::new("abcdefgh\n", &none);
            let types = crate::m![
            let types = types.into();
            let when = match sides_as_solved {
            limit: 1000,
            limit: 1000,
            limit: 1000,
            line: line.collect(),
            met,
            met: figures.into(),
            met: figures.into(),
            met_before_a_stop: false,
            metas,
            metas,
            metas: (0, 0),
            metavariables_shown(&n.words(), &mut shown);
            name: None,
            nf_jobs,
            nf_jobs,
            nf_jobs: Vec::new(),
            None
            normal_note: None,
            notes,
            notes,
            notes,
            Ok(_) => (&self.goals[..], &self.unsolved[..], None),
            open.span == at || open.decided_by.iter().any(|edit| edit.at == at)
            opened: Vec::new(),
            opened_left_out: 0,
            parts: Default::default(),
            phases: super::found::spent_on(PhaseSteps(by_phase), steps),
            phases: Vec::new(),
            probe: None,
            projections: None,
            records: Vec::new(),
            refused(&sink)
            resource,
            resource: Resource::Steps,
            resource: Resource::Toil,
            result,
            result,
            result: Err(told.cut_short(CutShort::ByALimit)),
            return Parts::default();
            return vec![(true, quoted)];
            said([100, 0, 900, 0, 0, 0])
            said([333, 333, 334, 0, 0, 0]).starts_with(
            said([4, 10, 6, 360, 610, 10]),
            said.contains(
            said.starts_with(
            said_after_the_limit(Resource::Toil, 1000, bare(1000)),
            shows: Vec::new(),
            side: Some(crate::elab::NfSide {
            sides_as_solved = by_then.is_some();
            sink,
            sink.at.set(at);
            sink.at.set(at);
            Some(first) if refusal.blames_the_text() => (*first, Vec::new()),
            span: side.at,
            spans,
            spans: _,
            spans: Default::default(),
            spec: Ok(job.spec.clone().ok().or_else(|| side.over.clone())?),
            stated_from: Vec::new(),
            stated_lines: None,
            std::mem::take(&mut self.notes),
            std::mem::take(&mut self.waiting),
            steps,
            steps,
            steps: 1000,
            steps: 1000,
            stopped: Box::new(bare(1000)),
            stopped: Box::new(crate::matter::at_a_limit::WhereATaskStopped {
            stopped: Box::new(stopped),
            stopped["compared"],
            stopped["deciding"],
            type_mismatch::Finding::PrintingTheTwoTypesMetALimit {
            unfolded_lines: None,
            unfolding: Vec::new(),
            unreachable: None,
            unsolved,
            unsolved,
            unsolved: Vec::new(),
            uses: Vec::new(),
            waiting: _,
            waiting: _,
            waiting: Vec::new(),
            waiting: Vec::new(),
            {
            |by_phase: [u64; 6]| said_after_the_limit(Resource::Steps, 1000, of(by_phase, 1000));
            |said: &Parts| crate::message::antt_syntax::parts(crate::m![before, said].as_slice());
            }
            }
            }
            }
            }
            }
            }
            }
            }),
            }),
            });
            });
            };
            };
        != 2
        "an internal check of antt's failed while the normal form shown for the hole at {} was computed ({what}); that goal is shown without its normal form; please report this with the file",
        #[derive(Debug)]
        && !first.message.advises_an_unfolding_line()
        && (parses(text) || !parses(plain))
        && let Some(first) = errors.first_mut()
        &antt_terms::eval::Ev<'_, 'v>,
        &mut antt_terms::value::Store<'v>,
        &mut self,
        (blanks(&side.quoted).into_sorted()).all(|blank| still.contains(&blank))
        (compared, related, sides.unzip())
        (Compared::default(), Vec::new(), (None, None))
        (first.message).adding(|| Some(told.clone()), |it| told.apply(it));
        (goal.normal, g.computed, g.by_shape, g.unfolded_lines) = (None, None, None, None);
        (self.calls.iter())
        (Some((limit, steps)), crate::elab::error::Limit::Steps) => {
        (whole.then_some((false, quoted)).into_iter())
        (words
        )),
        )),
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
        *sink.question.borrow_mut() = Some(crate::elab::FailedTypes { at, steps: 7 }.into());
        *spans = std::mem::take(spans).rekeyed(moved);
        .collect()
        .collect()
        .count()
        .downcast_ref::<String>()
        .filter(|job| is_a_side(job) == Some(true))
        .iter()
        .limited_by(Some(met.limit()))
        .map(String::as_str)
        .map(|side| crate::message::antt_syntax::part(&side.term.part()).into_owned());
        .map(|side| Goal {
        .or_else(|| payload.downcast_ref::<&str>().copied())
        .unwrap_or("a panic with no message");
        .with_related(related)
        .with_sides_as_data(expected, actual)
        .with_sides_as_solved(sides_as_solved)
        .with_the_calls_unfolded_first(unfolded_first);
        // (a host's ticket is one place, with no end)
        // (a part of a blank is reported where it was made, and decided where the blank stands)
        // (A refusal that blames the text gives way to what the task had asked for in vain, as one that a task returns does.
        // (a task that kept no phases; shares that do not add up to the steps)
        // (at the limit on toil, what the elaborator counts beside the kernel's list comes first)
        // (beside a refusal in a `where` block: the written blanks, and the blank that the refusal names)
        // (in full, each call prints as its definition's name and then a space: `an_attempt_failed` keeps only a definition applied
        // (nine tenths exactly, and just under; the two kinds of work on the clauses count together)
        // (One that waits for a metavariable is no verdict yet: a check around it might have been put off, and passed later.)
        // (shares are rounded down)
        // (such a refusal lists no open blanks)
        // (the comparison speaks of "that text": with no place kept it is neither said nor held)
        // The notes speak of the refusal that was written, so they go with it.)
        // to arguments, and no name holds a space)
        ] {
        ] {
        _ => met,
        _ => None,
        a: &str,
        about: found::of_what_a_task_was_deciding(q.about()),
        assert!(
        assert!(
        assert!(
        assert!(
        assert!(
        assert!(
        assert!(
        assert!(data_of(&e)["stopped"]["compared"].is_null());
        assert!(e.words().contains("had failed within 7 steps"), "{e:?}");
        assert!(said([0, 0, 0, 1000, 0, 0]).ends_with("in an index of a type it matches on"));
        assert!(said([100, 0, 0, 450, 450, 0]).ends_with("in an index of a type it matches on"));
        assert!(said([100, 500, 400, 0, 0, 0]).ends_with("`steps.phases`)"));
        assert!(said([101, 0, 899, 0, 0, 0]).ends_with("`steps.phases`)"));
        assert!(said([20, 30, 950, 0, 0, 0]).ends_with(
        assert!(said.contains("elaborated (w); antt is at fault"), "{said}");
        assert_eq!(
        assert_eq!(
        assert_eq!(
        assert_eq!(
        assert_eq!(at, Some(json!(null)));
        assert_eq!(at, Some(json!({ "from": 2, "to": 5 })));
        assert_eq!(Compared::default().after(&"x".into()), Parts::default());
        assert_eq!(data_of(&e)["cut_short"]["failed_within"], 7);
        assert_eq!(e.span, at);
        assert_eq!(said([0; 6]), "");
        assert_eq!(said([1, 1, 1, 1, 1, 1]), "");
        assert_eq!(said_after_the_limit(Resource::Steps, 0, of([0; 6], 0)), "");
        assert_eq!(stopped["at"], json!({ "from": 2, "to": 5 }));
        at: at.map(Box::new),
        auxiliary.each_handle(f);
        auxiliary.rekey(moved);
        auxiliary: Vec::new(),
        auxiliary: Vec::new(),
        b: &str,
        bool,
        Built {
        built.result.expect_err("a refusal")
        compared,
        crate::matter::at_a_limit::WhereATaskStopped {
        crate::matter::kernel_rejected::Finding::ElaborationMetALimit {
        crate::message::antt_syntax::parts(crate::m![hole].as_slice())
        crate::report::internal_note(said),
        crate::report::matter_json(&mut o, &e.message, &|at| serde_json::json!(at.start));
        dedup_goals(self.goals.take())
        doing: found::of_what_a_task_was_deciding(q.doing()),
        filled.each_handle(f);
        filled.rekey(moved);
        filled: Vec::new(),
        filled: Vec::new(),
        for (a, b, ways) in [
        for (always, before, calls) in [
        for (k, (at, what, _, terms)) in fits.iter().enumerate() {
        for field in ["at", "deciding", "compared"] {
        for n in &notes {
        g.normal_note = Some(MET_BEFORE_THE_STOP.into());
        goals.each_handle(f);
        goals.rekey(moved);
        goals: Vec::new(),
        goals: Vec::new(),
        if a.len() + b.len() <= crate::report::CALLS_WORTH_SHOWING {
        if cannot(l) && (!names.written[l as usize] || has_a_line()) {
        if self.types.is_empty() {
        impl crate::tactic::Doing for Asked {
        in_full: impl Fn() -> String,
        info.each_handle(f);
        info.rekey(moved);
        info: Vec::new(),
        info: Vec::new(),
        let (compared, is) = side.as_data.clone()?;
        let (first, second) = w.noted();
        let (quoted, named, types) = (", QUOTED".repeat(100), ", NAMED".to_string(), ": TYPES");
        let (said, at) = stopped(None);
        let (said, at) = stopped(Some(Span::new(2, 5)));
        let (told, notes) = match sink.not_admitted.take() {
        let (waiting, notes) = (
        let at = crate::span::Span::new(2, 5);
        let at = parts.iter().position(|part| *part == limit);
        let began = " — it stopped while comparing two types";
        let begins = format!(
        let built = super::limit_built::<()>(
        let Built {
        let Built {
        let call = |bytes: usize| {
        let decided_at = |open: &crate::report::Obligation, at| {
        let definition = in_full.split_once(' ').map_or(&*in_full, |(d, _)| d);
        let e = left(None);
        let e = left(Some(Span::new(2, 5)));
        let e = refused(&sink);
        let e = super::ElabError::of(crate::span::Span::new(0, 0), finding);
        let figures = ResourceLimitExceeded {
        let figures = ResourceLimitExceeded {
        let finding = crate::matter::kernel_rejected::Finding::ElaborationMetALimit {
        let finding = crate::matter::kernel_rejected::Finding::ElaborationMetALimit {
        let has_a_line = || context.iter().any(|line| line.name == name);
        let in_a_where_block = (self.result.as_ref().err())
        let in_full = in_full();
        let left = |at: Option<Span>| {
        let limit = antt_text::words::in_words(&figures).to_string();
        let line = written.chain(help.added.iter().map(found::asked_for));
        let met = ResourceLimitExceeded {
        let more = crate::report::waiting_more_text(1 + mine.count());
        let mut cut = BUG_SENTENCE_CAP;
        let mut limit = super::Refusal::new(
        let mut o = serde_json::json!({});
        let mut shown = crate::hash::Set::default();
        let mut told = Vec::new();
        let name = &*names.names[l as usize];
        let named = "<two calls of `lib.Bits.bit_or` that are too long to quote here (antt's JSON report lists them under `unfolded_first`, each cut at 4096 bytes)>";
        let named = say(format!(
        let note = format!(
        let note = Note::new(refusal.span, NoteKind::WhichRunIsTold, note);
        let nothing = data_of(&refused(&super::GiveupSink::default()));
        let of = |by_phase: [u64; 6], steps: u64| crate::matter::at_a_limit::WhereATaskStopped {
        let parts: Vec<String> = (e.message.found().iter())
        let question = json!({ "not_yet_data": "what-a-task-was-deciding" });
        let quoted = say(format!("`{a}` and `{b}`"));
        let quotes = |part: &&crate::message::Part| {
        let refused_for_a_blank = (self.result.as_ref()).is_err_and(|e| e.undetermined().is_some());
        let room = |calls: &str| SHOWN_CAP - began.len() - calls.len() - types.len();
        let said =
        let said = e.message.finding();
        let said = super::ElabError::of(crate::span::Span::new(0, 0), finding)
        let say = |always: bool, before: usize| {
        let side = job.side.clone()?;
        let sink = super::GiveupSink::default();
        let stated = ShownTerm::of(message.found().iter().find(quotes)?);
        let stopped = data_of(&e)["stopped"].take();
        let stopped = data_of(&left(Span::ticket(0)))["stopped"].take();
        let stopped = |at: Option<Span>| {
        let term = match (&stated, computed.iter().find(|(of, _)| of.is == side.is)) {
        let told = crate::matter::Added::TheLineOfATrialThatPassed {
        let told = match &self.result {
        let whole = crate::report::is_quoted_whole(a) && crate::report::is_quoted_whole(b);
        let with = |calls: &Parts| {
        let words =
        let words = text.split(|c: char| c.is_whitespace() || "(){}⦃⦄,.".contains(c));
        let written = help
        limit.limit = Some(met.resource);
        line.push('…');
        line.truncate(cut);
        metas.each_handle(f);
        metas.rekey(moved);
        metas: (0, 0),
        metas: (0, 0),
        metavariables_shown_within(&goals, &mut shown);
        metavariables_shown_within(&refusal, &mut shown);
        metavariables_shown_within(&unsolved, &mut shown);
        moved: &dyn Fn(antt_terms::syntax::TmId) -> Option<antt_terms::syntax::TmId>,
        nf_jobs.each_handle(f);
        nf_jobs.rekey(moved);
        nf_jobs: Vec::new(),
        nf_jobs: Vec::new(),
        None => (Compared::default(), Vec::new(), None),
        NoteKind::Internal,
        notes,
        notes.each_handle(f);
        notes.extend(notes_on_what_is_shown(waiting, &shown));
        notes.rekey(moved);
        notes: Vec::new(),
        o["matter"].take()
        one,
        other => {
        other,
        out.extend(second);
        out.push(first);
        out.push(Note::new(w.at, NoteKind::WaitingTerm, more));
        resource: Resource,
        result.each_handle(f);
        result.rekey(moved);
        result: Err(ElabError::of(span, finding)),
        result: Err(refusal),
        return (others, Vec::new());
        return Default::default();
        return Err(payload);
        return None;
        return refused(ElabError::of(at, finding), Vec::new());
        return refused(refusal, vec![note]);
        return true;
        said.strip_prefix(&begins)
        say: impl Fn(String) -> Parts,
        self.notes = with_what_is_shown(notes, &waiting, told);
        self.notes.splice(..0, told);
        sink.question.borrow_mut().take();
        so_far.push(part);
        Some((compared, Side { is, term }))
        Some(crate::elab::NfJob {
        Some(crate::elab::ShownComparison {
        Some(Deciding::Finished(_)) => None,
        Some(Deciding::Finished(refusal)) if refusal.undetermined().is_none() => Some(*refusal),
        Some(Deciding::Printing(f)) => Some((
        Some(Deciding::PrintingTypes(f)) => Some((
        span,
        spans: Default::default(),
        spans: Default::default(),
        steps: u64,
        stopped: crate::matter::at_a_limit::WhereATaskStopped,
        struct Asked;
        TaskStopped::Bug(what) => bug_built(&what, span, sink, tk),
        TaskStopped::Limit(e, met) => {
        terms,
        token::lex_stretch_for_spans(text, Span::new(0, text.len()), &[], token::Guests::NONE)
        unsolved.each_handle(f);
        unsolved.rekey(moved);
        unsolved: Vec::new(),
        unsolved: Vec::new(),
        use crate::message::Part;
        use crate::span::Span;
        use crate::span::Span;
        use serde_json::json;
        use serde_json::json;
        waiting: Vec::new(),
        waiting: Vec::new(),
        what: found::said_by_an_internal_check(what),
        while !line.is_char_boundary(cut) {
        |failed_within| Box::new(crate::matter::clauses::PrintingMetALimit { failed_within, met });
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        } = self;
        } = self;
        })
        })
        }) => {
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
    (built.notes).push(Note::new(
    (e, met): (Refusal, crate::elab::error::LimitMet),
    (goals, unsolved, refusal): (&[Goal], &[crate::elab::meta::Unsolved], Option<&ElabError>),
    (jobs.collect(), both.collect())
    (marks(text).iter().zip(marks(plain))).all(|(now, then)| *now <= then)
    (sides.iter())
    ) -> Built<T>,
    ) -> String {
    ) -> Vec<(bool, Parts)> {
    ) {
    ));
    );
    // (a comparison is made inside a term, so there is a position whenever there is one). Said
    // (a note is a string: it has the place as antt writes it)
    // (a refusal that was finished, while one more sentence was being sought for it or the rest of a record value was read, is given as it
    // (a run that had a part of the limit tells of the limit that the run before it met)
    // (an `assert_eq!`'s text has several lines and may print a whole term)
    // (how the comparison is told goes by the length of all that stands before it: `Compared::after`)
    // (the comparison, its two types and its legend speak of "that text", the place: when no
    // (two quotes that were cut to one text: which is whose cannot be told)
    // `expected`, `actual` and `related`, what is made of the declaration's goals after the task, what a caller would have added; and in a block of functions the
    // A refusal whose kind and place were known, and whose words were being made when the limit was met, stands. What the limit
    // last: the two types can be long, and what to do about the refusal should not stand behind them
    // position was kept they are not said, and the error carries none of them as data either)
    // report's `signature` says "rejected", as under the limit's own refusal).
    // stood; what went with the task is said in a note)
    // takes from it: the two types or values, and all that is said or listed with them (the solver's reason, the legend, the report's
    // the comparison it stopped in, if the core has told of one
    // what the task was deciding when it stopped, if anything (`Elab::deciding`)
    ///
    /// ([`crate::report::abridged`]), and the two types and their legend stand there. So of the ways to tell of the two calls the
    /// ([`crate::report::metavariables_shown_within`]). So no term is walked, and the work is linear
    /// (in `Phase::ALL`'s order: signature, terms, unification, clauses, confirmation, zonking)
    /// [`crate::report::CALLS_WORTH_SHOWING`] bytes together they are quoted, whatever else the message holds. Two longer ones are
    /// `true` is taken whatever the length; with none, the two types are said alone.
    /// A mismatch whose two types were being made ready to print (`elab::FailedTypes`) stands at its own place, with the steps noted there and not the task's.
    /// A note at each open blank, with a term that serves each of its readings in a run that guessed. These notes come first.
    /// A task that a check of antt's own stopped: the place that was kept is held and said. (The long sentence whole: `matter/tests.rs`.)
    /// again (which can bring in a number: a blank that the first print showed may since have
    /// been solved by a term that mentions such a metavariable) and the branches' goals have been
    /// before any other error are ([`Elaborating::reject`]). Each stands as it did when its hole was met, and says so. What is
    /// called when every string of those has been made: after a goal's type has been printed
    /// declaration's goals, error, obligations or other notes SHOW ([`notes_on_what_is_shown`]). To be
    /// first is taken that is marked `true` or with which the message keeps its end; if there is none, nothing is said of them.
    /// full, operators prefix, so that its definition's name comes first.
    /// in a report that has been made already.
    /// Keep, of the notes that say what a metavariable stands for, those whose `?N` this
    /// made of a goal after its task is not there: the normal form, the computed form, the display by shape.
    /// merged; and before the goals get their ids, `f/?2`.
    /// Nothing is added to a limit's message after it is made.
    /// Of the ways to tell of the two calls the first is taken with which the message is at most [`SHOWN_CAP`] bytes long; one marked
    /// or named, neither at any price; where a quoted span would lose its middle, over 1,224 bytes, they are named alone. The name is
    /// quoted if each is shown whole as a quoted span, or else their definition is named. `in_full` is the first call printed in
    /// the call's first word, whole.
    /// The error's data as the report writes them, with each place as its first byte.
    /// The goals of the holes that the task had met when it stopped, taken out of the sink: to be shown beside the refusal, as those found
    /// The limit's own sentence is a part of the message by itself, with words of the finding's on both sides of it.
    /// The place, the question and the comparison that a task left go each into its own field and to its own place in the sentence; a field is null where the task left nothing for it.
    /// The refusal that `limit_built` makes of what a task left in `sink`, which stopped at a limit of 1000 steps.
    /// The ways of telling of two calls that print as `a` and `b`; `say` makes the sentence around what names the two. Up to
    /// The words that end a message beginning with `before`. Every surface cuts a long message at its end
    /// Two calls of up to 600 bytes together have one way, which is said whatever else the message holds. Two longer ones are quoted
    /// What is shown is read off the strings themselves
    /// What the refusal says after "in its elaboration: " and the limit's own sentence.
    antt_terms::syntax::TmId,
    body
    both: &[crate::elab::NfSide],
    Built {
    Built {
    built: &mut Built<T>,
    computed: &[(&crate::elab::NfSide, antt_text::show::Term)],
    context: &[crate::report::Entry],
    crate::elab::BodiesRead,
    crate::elab::derived::free_levels_once_shown(ts, seen, t, depth, &cannot, &mut |l| {
    determined
    dyn Fn(&crate::elab::Place, &[antt_terms::syntax::Name], antt_terms::syntax::TmId) -> T + 'a;
    errors: &mut [ElabError],
    f
    F: for<'v> Fn(
    false
    fn a_mismatch_that_a_limit_cut_short_keeps_what_was_noted_of_it() {
    fn a_task_that_an_internal_check_stopped_has_its_place() {
    fn after(self, before: &Parts) -> Parts {
    fn bare(steps: u64) -> crate::matter::at_a_limit::WhereATaskStopped {
    fn data_of(e: &super::ElabError) -> serde_json::Value {
    fn each_handle(&mut self, f: &mut dyn FnMut(&mut antt_terms::syntax::TmId)) {
    fn goals_met(&self) -> Vec<Goal> {
    fn refused(sink: &super::GiveupSink) -> super::ElabError {
    fn rekey(
    fn said_after_the_limit(
    fn the_fullest_way_that_leaves_the_message_its_end_is_taken() {
    fn the_limits_own_sentence_is_a_part_by_itself() {
    fn the_shares_are_listed_largest_first_and_one_kind_of_work_is_named() {
    fn two_short_calls_are_quoted_at_any_price_and_two_long_ones_at_none() {
    fn ways(
    fn what_a_task_left_goes_into_its_own_field() {
    for part in ElabError::of(span, finding(None)).message.found() {
    for w in mine.by_ref().take(WAITING_NOTES) {
    free
    g
    g.met_before_a_stop = true;
    help: &crate::report::UnfoldingHelp,
    hole: Span,
    if !sides().any(|job| job.side.as_ref().is_some_and(is_long)) {
    if !waiting.is_empty() {
    if jobs
    if let (Admitted | HolesLeft, Some(_), false) = (&help.outcome, &help.line, help.as_declared)
    if let Some((finding, at)) = known {
    if let Some(goal) = &mut g.goal {
    if let Some(refusal) = finished {
    if let Some(w) = mine.next() {
    if line.len() > BUG_SENTENCE_CAP {
    if one.quoted == other.quoted {
    if payload.is::<antt_terms::store::ResourceLimitExceeded>() {
    jobs: &mut Vec<crate::elab::NfJob>,
    let ((compared, one), (_, other)) = (shown(one)?, shown(other)?);
    let (compared, related, (expected, actual)) = if sink.at.get().is_none() {
    let (compared, related, sides) = match sink.comparison.shown.borrow_mut().take() {
    let (depth, mut free) = (names.names.len() as u32, std::collections::BTreeSet::new());
    let (src, lines) = (tk.src(), tk.lines());
    let (src, lines) = (tk.src(), tk.lines());
    let [one, other] = both else { return None };
    let [x, y] = [&one, &other]
    let alone = |job: &crate::elab::NfJob| {
    let asked = (sink.question.borrow_mut().take()).map(|q| crate::matter::at_a_limit::Question {
    let at = (sink.at.get()).map(|at| found::stretch(src, &lines, at));
    let blanks = |text: &str| -> Set<String> {
    let both = sides().filter_map(|job| job.side.clone());
    let cannot = |l: u32| names.unwritable.get(l as usize) == Some(&true);
    let compared = compared.after(&crate::m![so_far, &*unfolded]);
    let compared = crate::m![unfolded, compared];
    let cut_short =
    let finding = crate::matter::internal::Finding::ElaborationStoppedOnAnInternalCheck {
    let finding = |compared: Option<crate::matter::NotYet>| {
    let finished = match noted {
    let hole = crate::message::Place::new(src, &lines, hole);
    let is_a_side = |job: &crate::elab::NfJob| job.side.as_ref().map(|side| !side.only_long);
    let jobs = sides().filter_map(alone).chain(others);
    let keeps_its_blanks = |side: &crate::elab::NfSide| {
    let known: Option<(Matter, Span)> = match &*sink.question.borrow() {
    let lines = tk.lines();
    let marks = |text: &str| ["‹", "…", "@", "(not shown"].map(|mark| text.matches(mark).count());
    let met = match (sink.whole_limit.get(), met.limit()) {
    let mut line = what.split_whitespace().collect::<Vec<_>>().join(" ");
    let mut mine = waiting.iter().filter(|w| shown.contains(&w.n));
    let mut out: Vec<Note> = Vec::new();
    let mut shown = |side: &crate::elab::NfSide| {
    let mut sides_as_solved = false;
    let mut so_far = Parts::default();
    let mut terms = Vec::new();
    let mut unfolded_first = None;
    let noted = sink.question.borrow_mut().take();
    let notes = Vec::new();
    let others: Vec<_> = (jobs.extract_if(.., |job| is_a_side(job) == Some(false))).collect();
    let parses = |text: &str| {
    let refusal = ElabError::of(span, finding(told))
    let refused = |refusal: ElabError, notes: Vec<Note>| {
    let said = format!(
    let seen = &mut Default::default();
    let serves = x != y && compared != Compared::Sides && both.iter().all(keeps_its_blanks);
    let sides = || jobs.iter().filter(|job| job.side.is_some());
    let src = tk.src();
    let still = blanks(&format!("{x} {y}"));
    let told = found::said_at_a_limit(Outstanding::TheComparisonThatALimitStopped, compared);
    let unfolded = sink.unfolded.take();
    let what = payload
    match stopped {
    message: &crate::message::Message,
    mut notes: Vec<Note>,
    name,
    names: &'n crate::elab::ContextNames,
    names: &crate::elab::ContextNames,
    notes
    Ok(line)
    out
    payload: Box<dyn std::any::Any + Send>,
    plain: &str,
    plain: &str,
    pub(in crate::session) fn keeps_the_notes_of_what_it_shows(&mut self) {
    pub(in crate::session) fn say_what_would_fit(&mut self, fits: &[crate::elab::meta::Fit]) {
    serves.then_some(Added::LongSidesAreShownComputed {
    short.len() < plain.len() && bound_text_is_no_worse(short, plain, stack)
    short: &str,
    shown: &crate::hash::Set<u32>,
    side.quoted.len() > crate::report::UNLIKE_CAP
    sink: &GiveupSink,
    sink: &GiveupSink,
    sink: &GiveupSink,
    skeleton,
    span: Span,
    span: Span,
    span: Span,
    span: Span,
    stack: antt_terms::StackBudget,
    stack: antt_terms::StackBudget,
    steps: u64,
    steps: u64,
    stopped: TaskStopped,
    t: antt_terms::syntax::TmId,
    text: &str,
    tk: Toks<'_>,
    tk: Toks<'_>,
    tk: Toks<'_>,
    tk: Toks<'_>,
    ts: &antt_terms::syntax::Terms,
    ty,
    use antt_terms::store::{Resource, ResourceLimitExceeded};
    use crate::elab::Deciding;
    use crate::elab::PhaseSteps;
    use crate::matter::Outstanding;
    use crate::matter::{Added, Compared, ShownComputed, ShownTerm, Side};
    use crate::matter::{Matter, boundary_mismatch, type_mismatch};
    use crate::message::{Parts, antt_syntax};
    use crate::report::HelpOutcome::{Admitted, HolesLeft};
    use crate::report::SHOWN_CAP;
    use crate::report::{metavariables_shown, metavariables_shown_within};
    use super::Compared;
    Vec<antt_text::readback::WrittenCall>,
    waiting: &[crate::report::Waits],
    waiting: &[crate::report::Waits],
    what,
    what: &str,
    what: &str,
    {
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
#[cfg(test)]
#[cfg(test)]
) -> (Vec<crate::elab::NfJob>, Vec<crate::elab::NfSide>) {
) -> bool {
) -> bool {
) -> bool {
) -> Built<T> {
) -> Built<T> {
) -> Built<T> {
) -> Option<crate::matter::Added> {
) -> Result<String, Box<dyn std::any::Any + Send>> {
) -> std::collections::BTreeSet<&'n str> {
) -> Vec<Note> {
) -> Vec<Note> {
) {
);
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! What is said of a task that stopped, at a limit or on a fault.
///   not find the shape.
/// - `text` has no mark that `plain` lacks. The type of a `let` can name an item that cannot be named where the goal stands, or take the text past its cap.
/// - `text` parses, if `plain` does. The printer knows some forms by their shape, and writes the kernel's form, which antt does not read, where it does
/// [`crate::elab::Bound`]), and `plain` the print of the term without the `let`s.
/// [`limit_built`] or [`bug_built`], by how the task stopped. After a stop at a limit the goals of the holes that the task had
/// `g`, with no form computed from it.
/// `notes`, and the notes of `waiting` on what they show, or a report's goals, obligations or refusal ([`notes_on_what_is_shown`]).
/// `steps`: how many the task had taken.
/// A computed form, with the bodies that were read and the calls that stand for parts of it.
/// A declaration whose elaboration task unwound on an internal invariant of antt's: rejected
/// A declaration whose elaboration, or the wording of what it found, met a limit on memory, steps or the stack:
/// A goal for each of `sides`, for [`TaskCx::normal_forms`] to fill.
/// after "normal form not shown: ".
/// each blank that is shown, of each variable that `names` cannot write, and of two sides "as the solver recorded them".
/// elaborator was, as [`limit_built`] does for a resource limit. What was elaborated is gone.
/// first [`WAITING_NOTES`] of them, and one more that counts the rest. After each comes the note at
/// has an entry for EACH term of a task that waits or waited): for those whose `?N` is among `shown`, the
/// How many notes on terms that wait one declaration's report holds; the rest are counted in one
/// How many refusals after a declaration's first have their long terms computed.
/// If the run with `help`'s line was refused no more, the first refusal begins with that line: a reader may see no other. (Not in a host's group, which may stand in no text that one can write into.)
/// jobs, the two sides if they have such jobs.
/// met are reported beside the refusal.
/// more ([`notes_on_what_is_shown`]). (A generated chain of 1,000 such terms with a goal at its end
/// of the finished term would be; what was elaborated so far is gone with the task, but for the goals of the holes that it had met,
/// outside the kernel's own catch).
/// Pins a task closure's signature to the higher-ranked shape `Globals::in_task_with_cost`
/// Prints a term at a place, under the names of its context.
/// readable length, or the payload back when it must be raised again (a resource limit raised
/// refusal that the task had found, and was wording when the limit came, is given in the limit's place.
/// rejected with the kernel's resource-limit kind at the declaration's name, as a kernel rejection
/// shows 2,001 of them.)
/// The jobs that show a refusal of two sides computed, as a goal is: a second job for each side if one is long, and those of the other long terms, which are taken out of `jobs`. With the
/// The most memory that the task may take which computes a closed side of a refusal ([`TaskCx::normal_forms`]).
/// The most of a panic's own text that goes into a declaration's error ([`bug_sentence`]); the
/// The names of the variables that occur free in `t` and that no text at the hole can write. A function that is being defined is none of them: it is written by its name, applied, and has no line in `context`.
/// The normal form shown for one of a declaration's holes stopped on an internal check of antt's. The verdict stands, and a note says so.
/// The notes that say what a metavariable stands for, made of `waiting` (`Elab::note_the_terms_that_wait`
/// the place that it speaks of ([`crate::report::Waits::noted`]).
/// The same of a hole inside a probe's contents, where the run that judged the probe stopped early.
/// The sentence of an unwind that one declaration can answer for, on one line and cut to a
/// The two sides `both` of `message`, those in `computed` shown so. `None`: the message does not quote both, they would read alike, or its other words would no longer be true. Those speak of
/// value) that says so and, when a place was kept, where the
/// wants (a closure bound to a variable first is not inferred as one).
/// What [`Goal::normal_note`] says of a goal that is shown beside a refusal at a resource limit ([`GiveupSink::goals_met`]). It is printed
/// Whether `text` is no worse to paste than `plain`. `text` is the print of a term of a goal's record in which blanks are bound by `let`s (see
/// Whether a clause would cut the side.
/// Whether it does.
/// Whether the print `short` of a type, in which long calls have given way, is shorter than its print `plain` and no worse to paste.
/// which [`stopped_built`] puts in. A
/// whole of it is on stderr, printed by Rust when the panic happened.
/// with an `Internal` error at `span` (a declaration's or a block's first name, an `open`'s
const BUG_SENTENCE_CAP: usize = 600;
const MET_BEFORE_THE_STOP: &str = "antt stopped checking this declaration early: its error and notes say why. This goal is as it stood when antt reached the hole, so a value found later still shows as `?N`";
const WAITING_NOTES: usize = 8;
crate::evacuate::each_field!(AuxReport {
crate::evacuate::each_field!(MemberOut {
fn limit_built<T>(
fn notes_on_what_is_shown(
impl Compared {
impl GiveupSink {
impl<T: crate::evacuate::Handles> crate::evacuate::Handles for Built<T> {
impl<T> Built<T> {
mod compared_tests {
mod where_the_steps_went_tests {
pub(crate) fn bound_text_is_no_worse(
pub(crate) fn bug_sentence(
pub(in crate::session) const CLOSED_SIDE_BYTES: u64 = 512 << 20;
pub(in crate::session) const MET_BEFORE_A_PROBES_STOP: &str = "antt stopped early while it judged the probe around this hole. This goal is as it stood when antt reached the hole, so a value found later still shows as `?N`";
pub(in crate::session) const MOST_LATER_REFUSALS: usize = 16;
pub(in crate::session) fn bug_built<T>(
pub(in crate::session) fn is_long(side: &crate::elab::NfSide) -> bool {
pub(in crate::session) fn lead_with_the_line(
pub(in crate::session) fn long_sides(
pub(in crate::session) fn met_before_the_stop(mut g: Goal) -> Goal {
pub(in crate::session) fn normal_form_broke<T>(
pub(in crate::session) fn out_of_scope_in<'n>(
pub(in crate::session) fn reads_better(
pub(in crate::session) fn stand_ins(sides: &[crate::elab::NfSide]) -> Vec<Goal> {
pub(in crate::session) fn stopped_built<T>(
pub(in crate::session) fn task_fn<T, F>(f: F) -> F
pub(in crate::session) fn with_the_long_sides_computed(
pub(in crate::session) fn with_what_is_shown(
pub(in crate::session) type Computed = (
pub(in crate::session) type PrintAt<'a, T> =
use super::*;
where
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
});
});
