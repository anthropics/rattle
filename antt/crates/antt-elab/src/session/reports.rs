




























































































                        on_the_way[below] = true;
                        way.push((below, 0, own(below)));
                    && !self.depends_on_unadmitted.iter().any(|d| d == n)
                    && !self.has_a_hole()))
                    && self.errors.is_empty()
                    (at.start, at.end)
                    *above = above.or(found);
                    // (a cycle. No text is known to come here: a cycle of imports stops its modules, and what stands above a stopped module stops too. It keeps the loop finite)
                    at: *at,
                    name: name.as_ref().map(|name| name.to_string()),
                    None => {
                    None if on_the_way[below] => {}
                    number,
                    past += 1;
                    past - 1
                    Placed::Nowhere,
                    self.depends_on_unadmitted.push(n.to_string());
                    Some(found_there) => here.2 = found.or(found_there),
                    |(stretch, bytes)| Placed::Written { stretch, bytes },
                    }
                "some declarations installed from the cache, the rest elaborated this run"
                (at(1), "one".to_string()),
                (at(2), "two".to_string()),
                (at(3), "three".to_string())
                (holes.binary_search_by_key(&(g.span.start, g.span.end), |(at, _)| {
                (with_all_below[k], on_the_way[k]) = (Some(found), false);
                )
                *note = Note::new(note.at, kind, words);
                *spelled = note.spelled();
                .all(|e| e.kind == ElabErrorKind::DependsOnUnadmitted)
                .collect();
                .errors
                .filter(|(_, (at, _))| *at != g.span)
                .filter_map(|number| Some((number, holes.get(number as usize)?)))
                .iter()
                .map(|(number, (at, name))| crate::report::ShownHole {
                .map_or(Placed::Nowhere, |handle| Placed::Host(*handle)),
                .unwrap_or_else(|_| {
                0
                Blame::Antt => u.antt = true,
                Blame::Nobody | Blame::Others => {}
                Blame::Run => u = d.errors.iter().fold(u, Unadmitted::for_want_of),
                Blame::User => u.user = true,
                branch + 1
                Came::StoppedBeforeAnyDeclaration
                continue;
                crate::plugin::in_a_stretch(&stated.stretches, at).map_or(
                declarations,
                declarations,
                false => format!("{}/?{n}", self.name),
                if let Some((.., above)) = way.last_mut() {
                if let Some(n) = e.name.as_deref()
                it.at.end
                it.at.start,
                it.declaration,
                it.in_an_abstract_body,
                it.tactic,
                items,
                items,
                memory_limit: true, ..
                no_module: true, ..
                None => {}
                notes,
                notes,
                Some(&below) => match with_all_below[below] {
                step_limit: true, ..
                true => format!("{}/?{n}.{branch}", self.name),
                u.or(m.unadmitted())
                Verdict::AcceptedWithAxioms
                Verdict::AcceptedWithHoles
                Verdict::RejectedElaboratorBug
                way.pop();
                {
                || (self.status == Status::Rejected
                }
                }
                })
                })
                }))
                },
            && !self.errors.is_empty()
            && !self.errors.is_empty()
            && !self.has_a_hole()
            && !self.has_a_hole()
            && (self.status == Status::Skipped
            && self
            && self.errors.iter().all(ElabError::at_a_limit)
            && self.errors.iter().all(|e| a_bug(e) || e.at_a_limit())
            && self.errors.iter().any(a_bug)
            && self.obligations.is_empty()
            && self.obligations.is_empty()
            (crate::span::Placed::Nowhere, _) => Placed::Nowhere,
            (crate::span::Placed::Ticket(k), _) => (self.handles.get(k as usize))
            (crate::span::Placed::Written, None) => Placed::Text(at.start..at.end),
            (crate::span::Placed::Written, Some(stated)) => {
            (self.elaboration_peak_charged_bytes).max(run.elaboration_peak_charged_bytes);
            (self.kernel_peak_charged_bytes).max(run.kernel_peak_charged_bytes);
            (Verdict::Accepted, Verdict::Accepted) => Verdict::Accepted,
            (Verdict::AcceptedWithAxioms, _) | (_, Verdict::AcceptedWithAxioms) => {
            (Verdict::AcceptedWithHoles, _) | (_, Verdict::AcceptedWithHoles) => {
            (Verdict::BodyNotHanded, _) | (_, Verdict::BodyNotHanded) => Verdict::BodyNotHanded,
            (Verdict::MemoryLimit, _) | (_, Verdict::MemoryLimit) => Verdict::MemoryLimit,
            (Verdict::NoModule, _) | (_, Verdict::NoModule) => Verdict::NoModule,
            (Verdict::OutOfMemory, _) | (_, Verdict::OutOfMemory) => Verdict::OutOfMemory,
            (Verdict::OutOfStack, _) | (_, Verdict::OutOfStack) => Verdict::OutOfStack,
            (Verdict::RejectedElaboratorBug, _) | (_, Verdict::RejectedElaboratorBug) => {
            (Verdict::RejectedUser, _) | (_, Verdict::RejectedUser) => Verdict::RejectedUser,
            (Verdict::StepLimit, _) | (_, Verdict::StepLimit) => Verdict::StepLimit,
            ..merged
            ..Took::default()
            .all(|d| d.status == Status::Admitted && d.depends_on_axioms.is_empty())
            .cloned()
            .collect()
            .collect()
            .collect();
            .filter(|n| !of_a_goal(n))
            .filter(|n| !of_a_term(n) || shows(n))
            .fold(Unadmitted::of(decls).with_stop(stopped), |u, m| {
            .iter()
            .lacking(&self.not_accepted)
            .map(Note::spelled)
            .map(|g| {
            .map_or_else(|| text.to_string().into(), Words::from)
            .rejected()
            // printed them and whenever: some are printed after the declaration's task is over.)
            // Which other holes its texts show. A number below the number of holes is a hole's, and no other metavariable's. (They are read off the printed texts, whatever
            [
            [NoteKind::Tactic, NoteKind::UnfoldingHelp]
            ]
            ])
            _ => Came::of_elaborated(&self.decls, &self.group_records),
            _ => m.verdict(),
            _ => None,
            _ => Verdict::RejectedUser,
            _ if self.stopped.is_some() && self.decls.is_empty() => {
            antt: self.antt || other.antt,
            asked_for: true,
            assumed: false,
            at: Span { start, end },
            auxiliary: Vec::new(),
            Blame::Antt
            Blame::Nobody
            Blame::Others
            Blame::Run
            Blame::User
            block_use: None,
            branch = if k > 0 && numbers[k - 1] == n {
            Came::Elaborated
            Came::Elaborated => "elaborated",
            Came::Elaborated => ELABORATED_THIS_RUN,
            Came::Installed
            Came::Installed => "every declaration installed from the cache, not re-elaborated",
            Came::Installed => "installed",
            Came::Loaded => "loaded from the cache",
            Came::Loaded => "loaded",
            Came::PartlyInstalled
            Came::PartlyInstalled => "partly-installed",
            Came::PartlyInstalled => {
            Came::StoppedBeforeAnyDeclaration => "stopped-before-any-declaration",
            Came::StoppedBeforeAnyDeclaration => STOPPED_BEFORE_ANY_DECLARATION,
            caught: Vec::new(),
            checked_file: CheckedFile::NotFound,
            checked_file_at: None,
            counters: DeclCounters::default(),
            d.notes,
            declaration,
            declarations: holed.clone().count(),
            decls: Vec::new(),
            depends_on_axioms: Vec::new(),
            depends_on_holes: Vec::new(),
            depends_on_refused: Vec::new(),
            depends_on_unadmitted: Vec::new(),
            elaboration_peak_bytes: 1,
            elaboration_peak_bytes: 10,
            elaboration_peak_bytes: 10,
            elaboration_peak_charged_bytes: 3,
            elaboration_peak_charged_bytes: 30,
            elaboration_peak_charged_bytes: 30,
            end: start + 1,
            errors: Vec::new(),
            false => self.and(Verdict::AcceptedWithAxioms),
            false => self.and(Verdict::RejectedUser),
            false => Vec::new(),
            file: FileId(0),
            file_written: false,
            for e in &self.errors {
            g.id = match branch > 0 || numbers.get(k + 1) == Some(&n) {
            g.shows = (g.metavariables_shown().into_sorted())
            g.shows.clear();
            goals: holed.map(|d| d.goals.len()).sum(),
            goals: Vec::new(),
            group_records: Vec::new(),
            handles: Vec::new(),
            header_warnings: Vec::new(),
            here.1 += 1;
            if note.kind == kind {
            in_an_abstract_body,
            its => v.and(its),
            kernel_peak_bytes: 2,
            kernel_peak_bytes: 20,
            kernel_peak_bytes: 20,
            kernel_peak_bytes: 21,
            kernel_peak_charged_bytes: 4,
            kernel_peak_charged_bytes: 40,
            kernel_peak_charged_bytes: 40,
            kind,
            left.iter().map(|n| n.kind).collect::<Vec<_>>(),
            let here = way.last_mut().expect("it was just read");
            let n = numbers[k];
            let Some(led_to) = modules[k].walked.get(done) else {
            library: None,
            limit_felt: None,
            match at.get(&*led_to.module) {
            match d.blame() {
            memory: DeclMemory::default(),
            memory: self.memory || other.memory,
            memory_limit: self.memory_limit || other.memory_limit,
            metavariables_shown(&n.words(), &mut shown);
            ModuleOrigin::Artifact {
            ModuleOrigin::Artifact { .. } | ModuleOrigin::ArtifactInPart { .. } => Came::Loaded,
            ModuleOrigin::SourceCached | ModuleOrigin::SourceCachedInPart
            name,
            name,
            no_body: self.no_body || other.no_body,
            no_module: self.no_module || other.no_module,
            None => self.user = true,
            None => {}
            not_accepted: Vec::new(),
            Note::new(at(2), NoteKind::UnfoldingHelp, "two"),
            Note::new(at(3), NoteKind::ImplicitBinders, "three"),
            noted: Vec::new(),
            notes: Vec::new(),
            obligations: Vec::new(),
            on_the_way[waiting] = true;
            origin: ModuleOrigin::Source,
            over_a_file_in_part: false,
            path: None,
            peak: 21,
            peak_charged: 39,
            plugin: None,
            record: RecordUse::NotAsked,
            rests_on: Vec::new(),
            return folded;
            return KernelRef::Unadmitted;
            return self.noted.clone();
            reused: false,
            self,
            self,
            self.note(note);
            self.status = Status::Skipped;
            Self::AS_WRITTEN,
            Self::BUILT,
            Self::OF_A_CALL,
            Self::THE_BODY,
            Self::THE_TWIN,
            serde_json::json!([
            signature: crate::report::Signature::Rejected,
            Some(_) => self.user = true,
            Some(e) if e.at_a_limit() => self = self.for_want_of(e),
            Some(e) if e.blames_antt() => self.antt = true,
            Some(e) if e.kind == ElabErrorKind::NoModule => self.no_module = true,
            Some(found) if m.only_waiting() => found.rejected(),
            Some(Limit::Arena | Limit::Memory) => self.memory = true,
            Some(Limit::Body) => self.no_body = true,
            Some(Limit::Bytes | Limit::Rows | Limit::Ids) => self.memory_limit = true,
            Some(Limit::Stack) => self.stack = true,
            Some(Limit::Steps | Limit::Toil) => self.step_limit = true,
            span,
            spent: None,
            src: Default::default(),
            stack: self.stack || other.stack,
            start,
            status,
            Status::Admitted => "admitted",
            Status::Axiom => "axiom",
            Status::HasHoles => "has-holes",
            Status::Rejected => "rejected",
            Status::Skipped => "skipped",
            Status::Unsolved => "unsolved",
            step_limit: self.step_limit || other.step_limit,
            steps: DeclSteps::default(),
            stopped: None,
            tactic,
            tactic_calls: None,
            true => accepted.lacks(axioms_rested_on([&*self])),
            true => self,
            true => self,
            Unadmitted {
            Unadmitted {
            Unadmitted {
            Unadmitted { antt: true, .. } => Verdict::RejectedElaboratorBug,
            Unadmitted { memory: true, .. } => Verdict::OutOfMemory,
            Unadmitted { no_body: true, .. } => Verdict::BodyNotHanded,
            Unadmitted { stack: true, .. } => Verdict::OutOfStack,
            Unadmitted { user: true, .. } => Verdict::RejectedUser,
            Unadmitted::of(decls).rejected()
            Unadmitted::of(decls).with_stop(stopped).rejected()
            unfolding_help: None,
            unused: Vec::new(),
            user: self.user || other.user,
            Verdict::Accepted
            Verdict::Accepted => "accepted",
            Verdict::Accepted | Verdict::AcceptedWithAxioms | Verdict::AcceptedWithHoles
            Verdict::AcceptedWithAxioms
            Verdict::AcceptedWithAxioms => "accepted:with-axioms",
            Verdict::AcceptedWithAxioms if !m.asked_for => v,
            Verdict::AcceptedWithHoles
            Verdict::AcceptedWithHoles => "accepted:with-holes",
            Verdict::BodyNotHanded => "body-not-handed",
            Verdict::MemoryLimit => "memory-limit",
            Verdict::NoModule => "no-module",
            Verdict::OutOfMemory => "out-of-memory",
            Verdict::OutOfStack => "out-of-stack",
            Verdict::RejectedElaboratorBug => "rejected:elaborator-bug",
            Verdict::RejectedUser => "rejected:user",
            Verdict::StepLimit => "step-limit",
            walked: Vec::new(),
            way.push((waiting, 0, own(waiting)));
            | ModuleOrigin::ArtifactInPart {
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            } => Some((*items, *declarations, notes)),
            } => Verdict::MemoryLimit,
            } => Verdict::NoModule,
            } => Verdict::StepLimit,
            } else {
            })
            })
            };
            };
            };
        "(not printed: it is what the declaration's own text elaborates to)";
        "the declaration's body, taking only the `mod _` parameters that it uses";
        "what follows the `in` of an `unfold … in`, closed over what it depends on";
        (fixed.into_iter().find(|it| *it == text))
        (self.noted.iter())
        (self.noted_without_goals().iter())
        )
        )
        );
        );
        .collect()
        .collect();
        .map(|(k, m)| (m.name.as_str(), k))
        .map(|(m, found)| match found {
        // (a hole that is reported once for each branch of a disjunction has a goal for each: `f/?2.0`, `f/?2.1`)
        // (added to what the runs that judged its probes took, if it has any: [`Elaborating::judge_the_probes`])
        // (the note that counts the rest has no number: it goes with the goals)
        // A goal's number is its hole's: the hole's rank by its place among the holes of the group's text, by which the hole is shown in a term too. So it
        // hangs neither on the order in which the elaborator reached the holes nor on which of them it reached. What is listed as a goal and is no hole of the text has a number past those.
        // the note of one kind is worded anew where it stands, and the others stay
        // without the goals: by the kind, whatever the words
        ]);
        ];
        a.kref
        assert_eq!(
        assert_eq!(
        assert_eq!((d.notes.len(), &d.notes), (3, &spelled(&d)));
        assert_eq!(d.noted[1].kind, NoteKind::UnfoldingHelp);
        assert_eq!(d.notes, spelled(&d));
        assert_eq!(d.notes[1], (at(2), "two, said otherwise".to_string()));
        assert_eq!(d.notes_without_goals(), left);
        assert_eq!(m, merged);
        assert_eq!(m, with_the_kernels);
        bytes: std::ops::Range<u32>,
        d.note(Note::new(at(1), NoteKind::Tactic, "one"));
        d.note_each([
        d.says_instead(NoteKind::UnfoldingHelp, "two, said otherwise");
        declarations: usize,
        declarations: usize,
        DeclReport {
        decls: &[DeclReport],
        for (k, g) in self.goals.iter_mut().enumerate() {
        for (note, spelled) in self.noted.iter_mut().zip(&mut self.notes) {
        for d in decls {
        for n in self.noted.iter().filter(|n| !of_a_term(n)) {
        for note in notes {
        HoleCounts {
        HoleCounts::of(&self.decls)
        if !any_installed(groups) {
        if !self.noted.iter().any(|n| of_a_term(n) || of_a_goal(n)) {
        if folded.builds() {
        if self.passes() {
        if self.status == Status::Rejected
        if stopped.is_some() {
        if with_all_below[waiting].is_none() {
        items: usize,
        items: usize,
        kind: crate::report::DeclKind,
        largest.elaboration = largest.elaboration.max(run.largest_task.elaboration);
        largest.kernel = largest.kernel.max(run.largest_task.kernel);
        let a_bug = ElabError::blames_antt;
        let at = |start| Span {
        let at_a_limit = own.memory || own.stack || own.memory_limit || own.step_limit;
        let call = |(declaration, tactic, in_an_abstract_body, start, end)| TacticCall {
        let fixed = [
        let folded = modules.iter().fold(own, |v, m| match m.verdict() {
        let from_the_file = || self.name.strip_prefix(file?)?.strip_prefix('.');
        let holed = decls.iter().filter(|d| d.status == Status::HasHoles);
        let kind = crate::report::DeclKind::Definition;
        let largest = &mut self.largest_task;
        let left = d.noted_without_goals();
        let left: Vec<_> = left.iter().map(Note::spelled).collect();
        let merged = DeclMemory {
        let mut branch = 0;
        let mut d = DeclReport::new("f".into(), kind, at(0), Status::Rejected);
        let mut m = DeclMemory {
        let mut past = holes.len();
        let mut shown = crate::hash::Set::default();
        let mut u = Unadmitted::default();
        let mut why = Unadmitted::of(&self.decls).with_stop(self.stopped.as_ref());
        let numbers: Vec<usize> = (self.goals.iter())
        let of_a_goal = |n: &Note| n.kind == NoteKind::ImplicitBinders;
        let of_a_term = |n: &Note| matches!(n.kind, NoteKind::WaitingTerm | NoteKind::WaitedFor);
        let of_its_own = own.user || own.antt || at_a_limit || !self.not_accepted.is_empty();
        let own = Unadmitted::of(&self.decls);
        let own = Verdict::of(decls, stopped);
        let reused = decls.iter().filter(|d| d.reused).count();
        let row = |it: &'_ TacticCall| {
        let rows: Vec<(String, String, bool, u32, u32)> = serde_json::from_str(line).ok()?;
        let shows = |n: &Note| waiting_note(&n.words()).is_some_and(|k| shown.contains(&k));
        let Some(a) = assumed else {
        let spelled = |d: &DeclReport| d.noted.iter().map(Note::spelled).collect::<Vec<_>>();
        let stated = self.plugin.as_ref().and_then(|s| s.built.as_ref());
        let with_the_kernels = DeclMemory {
        m.and_that_of(DeclMemory {
        m.and_the_kernels(&Took {
        m.origin.taken_from_its_file().is_some() || any_installed(&m.group_records)
        match (at.placed(), stated) {
        match (self, other) {
        match axioms.is_empty() {
        match e.limit {
        match not_accepted.is_empty() {
        match self {
        match self {
        match self {
        match self {
        match self {
        match self {
        match self.origin {
        match stopped {
        matches!(
        matches!(
        matches!(self, Status::Rejected | Status::Skipped)
        matches!(self, Verdict::RejectedUser | Verdict::RejectedElaboratorBug)
        matches!(self.status, Status::HasHoles | Status::Unsolved)
        metavariables_shown_within(&self.errors, &mut shown);
        metavariables_shown_within(&self.obligations, &mut shown);
        ModuleReport {
        modules
        modules: &[ModuleReport],
        name: String,
        notes: Vec<crate::artifact::NotedDecl>,
        notes: Vec<crate::artifact::NotedDecl>,
        self
        self
        self
        self.all_admitted() && self.rests_on.is_empty()
        self.assumed && (self.status == Status::Rejected || !self.obligations.is_empty())
        self.assumed && self.status != Status::Axiom
        self.assumed && self.status == Status::HasHoles && self.obligations.is_empty()
        self.assumed = a.kref != KernelRef::Unadmitted;
        self.came().sentence()
        self.counters.kernel_micros += a.micros;
        self.elab_micros += run.elab_micros;
        self.elaboration += run.elaboration;
        self.elaboration_peak_bytes = self.elaboration_peak_bytes.max(run.elaboration_peak_bytes);
        self.elaboration_peak_charged_bytes =
        self.generated += run.generated;
        self.goals.iter().any(|g| !g.met_before_a_stop)
        self.goals.sort_by_key(|g| (g.span.start, g.span.end));
        self.kernel += run.kernel;
        self.kernel_micros += run.kernel_micros;
        self.kernel_peak_bytes = self.kernel_peak_bytes.max(run.kernel_peak_bytes);
        self.kernel_peak_bytes = self.kernel_peak_bytes.max(took.peak);
        self.kernel_peak_charged_bytes =
        self.kernel_peak_charged_bytes = self.kernel_peak_charged_bytes.max(took.peak_charged);
        self.memory.and_the_kernels(&a.took);
        self.not_accepted = match self.asked_for {
        self.noted.push(note);
        self.notes.push(note.spelled());
        self.obligations.is_empty()
        self.phases += run.phases;
        self.status == Status::Admitted || (self.assumed && !self.stands_in_refused())
        self.status == Status::Rejected
        self.status == Status::Rejected
        self.steps.kernel = self.steps.kernel.saturating_add(a.took.steps);
        self.steps.largest_task.kernel = self.steps.largest_task.kernel.max(a.took.largest);
        self.steps.toil.kernel = self.steps.toil.kernel.max(a.took.toil);
        self.stopped.is_none() && !self.verdict().builds() && !of_its_own
        self.stopped.is_none() && self.decls.iter().all(|d| d.status == Status::Admitted)
        self.taken_from_its_file().is_none()
        self.toil.elaboration = self.toil.elaboration.max(run.toil.elaboration);
        self.toil.kernel = self.toil.kernel.max(run.toil.kernel);
        self.verdict_were_its_axioms_accepted()
        serde_json::Value::from_iter(all.iter().map(row)).to_string()
        Some(rows.into_iter().map(call).collect())
        span: Span,
        status: Status,
        stopped: Option<&ElabError>,
        stretch: crate::span::Handle,
        u
        Unadmitted {
        use crate::report::{metavariables_shown, metavariables_shown_within, waiting_note};
        Verdict::of(&self.decls, self.stopped.as_ref()).resting_on(&self.rests_on)
        while let Some(&(k, done, found)) = way.last() {
        why
        why.user |= !self.not_accepted.is_empty();
        written == self.name || from_the_file() == Some(written)
        {
        {
        || (allow_holes && crate::incr::reuse::stands_by_its_signature(d))
        || crate::incr::reuse::is_an_axiom(d)
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        } else if (decls.iter())
        } else if (decls.iter()).all(|d| matches!(d.status, Status::Admitted | Status::Axiom)) {
        } else if decls.iter().all(DeclReport::passes) {
        } else if reused == decls.len() {
        } else if self.antt_bug() {
        } else if self.collateral() {
        } else if self.not_checked() {
        } else {
        } else {
        } else {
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
    #[default]
    #[default]
    #[test]
    #[test]
    (modules.iter().zip(with_all_below))
    ) -> DeclReport {
    ) -> Verdict {
    // (a list, not a recursion: a chain of modules may be longer than the stack. Of each module on the way down: how many of those that it led to are done, and what is found so far)
    // why a module and all below it are not all admitted. It is worked out once for each module that a waiting one reaches
    ///
    ///
    ///
    ///
    /// ([`Cache::records_path_of`]) and the record of what was judged ([`Cache::judged_path`]) are other files, which a call
    /// ([`CheckOptions::axioms`]), sorted. With any, its verdict is [`Verdict::RejectedUser`]. Worked out anew in every run; no file keeps it.
    /// ([`CheckOptions::axioms`]).
    /// ([`CheckOptions::for_a_report`]); no definition by clauses or by a term, or a member of a `mutual` block; nothing to tell (under no parameter, and its signature carries
    /// ([`crate::incr::reuse::is_plainly_skipped`]). It is no file of an admitted module: nobody is to hand it on as one.
    /// ([`crate::names::NameTable::place`]). A module that is taken from its checked file has those that it had when it was filled.
    /// ([`crate::plugin::Stretch`]), counted from the stretch's first byte.
    /// ([`crate::report::CaughtDuring::ReadingBackWhatTheCacheWrote`]), and each panic of the printer's ([`print_modules`])
    /// ([`DeclReport::antt_bug`]), or one stopped a file or module ([`ElabError::blames_antt`]), and every
    /// ([`DeclReport::has_a_hole`]): antt has not read the rest.
    /// ([`DeclReport::not_checked`]). What stands after a stop, and what imports a stopped module, was not judged.
    /// ([`DeclReport::stands_in_refused`])
    /// ([`ElabErrorKind::NoModule`]). It says nothing of the text.
    /// ([`entry::GuestScope::uses`]) names a module, so that module IS listed, whether or not the term names anything of it. Those places are in the
    /// ([`ModuleReport::asked_for`]) do not count here: they count through what rests on them. Which class it is in, if it does
    /// ([`Note::spelled`]). Whoever adds a note adds it to both ([`DeclReport::note`])
    /// ([`Verdict`], spec §5.7) is folded from these.
    /// (`antt report`'s `holes`).
    /// (`Status::Skipped`)
    /// (A module with a hole of its own is never left so, nor one that has an item which may rest on a hole. Such a module, taken from the cache, has a row for each definition, data type and record
    /// (A rejected or skipped one mostly has nothing in the kernel, and an empty list.) By declared
    /// (it refuses nothing). A module that is taken from its checked file has the list
    /// (spec §5.7): its body is not given to the kernel; `DeclReport::obligations` says which and why
    /// [`crate::elab::Shared::assumed`] lacks), in the order of their numbers in the unfolding order ([`numbered`]: lower modules first, and a module's in the order of its text); where
    /// [`crate::plugin::BuiltImport::at`], [`crate::plugin::BuiltUse::at`])
    /// [`crate::scope::ScopeErrorKind::NotChecked`]). It has no undetermined implicit. A goal on a skipped declaration is of a hole
    /// [`DeclReport::note`] for each of `notes`, in their order.
    /// [`DeclReport::noted_without_goals`], each as its place and its words.
    /// [`DeclReport::number_the_goals`].)
    /// [`LibraryChecked::count_by_use`] said so. Then its axioms count for the check's verdict only where what was asked for rests on them.
    /// [`ModuleReport::origin_name`], as data.
    /// [`ModuleReport::placed`] reads them.
    /// [`ModuleReport::verdict`], had the check accepted every axiom.
    /// [`RestedOn`]. An axiom does not list itself. For a declaration that is admitted an empty list means that it rests on no axiom. The
    /// [`Status::Admitted`], so it has no axiom and no hole, and it rests on no axiom. For "does it build", ask `verdict().builds()`.
    /// [`Unadmitted::of`] with what stopped the module or file, if anything did.
    /// `--memory-limit`, a table's rows, a list's ids. It says nothing of the text but that checking it takes more.
    /// `accepted:with-axioms`: every declaration is admitted or is an axiom, and at least one is an axiom or rests on one. What is
    /// `AcceptedWithAxioms`, each as worse than the next.
    /// `body-not-handed`: nothing is rejected, and something had to unfold a definition whose body no lower step of the build carried. It says nothing of the text.
    /// `checked_file`): the session does not hold its items, and what is said here is what the head of its file says.
    /// `decls` has a row for each of those declarations, as the run that elaborated the module had it.
    /// `decls` has no admitted declaration's report: they were admitted by the kernel, not elaborated
    /// `DependsOnUnadmitted`; `DeclReport::depends_on_unadmitted` names them)
    /// `elaboration` split by what it was spent on ([`crate::elab::Phase`])
    /// `file`, by its path from there, which begins with a child of `file`. It goes by the spellings alone: a path through a name that another line
    /// `Internal` and the kernel's own. (`ClauseNotConfirmed`, of a clause or of an `elim` expression, is not one: correct
    /// `memory-limit`: nothing is rejected, and something could not be checked within what one task may hold:
    /// `no-module`: the file is no module of a library, and nothing of it was checked
    /// `None` does not say that no limit was felt. It is `None` where no file was to be written (no cache, or a module that is printed or that a host fills), where the module stopped or a declaration
    /// `out-of-memory`: nothing is rejected, and something could not be checked because the run had
    /// `out-of-stack`: the same, where only the checking thread's stack was too small.
    /// `rejected:elaborator-bug`: some declaration was rejected by a bug in antt
    /// `rejected:user`: a rejection where something not admitted may be the user's to fix, or an axiom is not accepted
    /// `RejectedElaboratorBug`, and then `OutOfMemory`, `OutOfStack`, `MemoryLimit`, `StepLimit`, `BodyNotHanded`, `AcceptedWithHoles`,
    /// `step-limit`: the same, where only the steps that one task may take were wanting (`--step-limit`; toil with them).
    /// A file was found and not used. The string says why, in the words that `ANTT_CACHE_DEBUG`
    /// a limit stopped the run ([`Goal::met_before_a_stop`]) does not count. It is shown to help the author, and blame is given as if it were not
    /// a limit was met, and antt could not tell ([`DeclReport::not_checked`])
    /// A module that is taken from its checked file has the list that it had when it was elaborated: the file keeps it. So has one that stands as
    /// A report with nothing in it yet but its identity and status.
    /// A report with nothing in it yet but the module's name: of a module that was elaborated from source, with no cache in use, and
    /// A word for a program: `antt report DIR`'s `came`.
    /// abstract definitions too. An axiom that the module declares is here only if one of its items mentions it. The list
    /// Adds a note: to `noted`, and spelled to `notes`.
    /// admitted holds relative to the axioms ([`axioms_rested_on`] lists them)
    /// afterward, and a literal that names every field stops compiling when the report gets a new one.
    /// already. The exception is a checked file in part ([`ModuleOrigin::SourceCachedInPart`]): a module with a refusal is made again, and its file is left alone where it would
    /// an `axiom`: its type is checked, and the kernel holds it as a definition with no body. It is not proved, and nothing is
    /// an axiom (`status` is `axiom`); or, under `--allow-holes`, it has holes (`status` stays `has-holes`), or it was refused
    /// And each time that the cache's writer could not read back what it had written for a declaration or for the module
    /// and stand in by their signatures (`--allow-holes`; none otherwise); what the artifact kept
    /// artifact of a module it imports could not, so it has no import hash to record. (Whether its declarations were admitted is told by its rows, not by this.)
    /// As [`ModuleOrigin::Artifact`], from the checked file of a module that was NOT ADMITTED WHOLE ([`ModuleOrigin::SourceCachedInPart`]): each declaration of it that was not admitted was
    /// as a file.
    /// author wrote ([`crate::plugin::Stretch`]): [`ModuleReport::placed`] says such a range in the plug-in's terms.
    /// be put in the cache directory (the directory and the operating system's error), or the
    /// begins in none of a built module's stretches; one that runs on past its stretch's end is cut there.
    /// body and its auxiliary definitions; its signature, if it is itself so admitted), or that
    /// brings is not known for the module's.
    /// checked. True for every other, also for one some of whose groups were installed from their
    /// checks of antt's own that failed, whatever became of the declarations ([`crate::report::Caught`]). Of what this run
    /// come out the same. The call put there: the checked file of a module that it made from source ([`ModuleOrigin::SourceCached`], or in part); or the copy, brought up
    /// declaration is all signature)
    /// declaration reached; or, for any other module, what [`origin_of_elaborated`] says of it.
    /// declaration that is unadmitted for another reason of its own only met a limit
    /// declaration. Or it has no hole and was not checked, for an error reported elsewhere (rejected with a note and no error of its own:
    /// Declarations that are admitted, that stand in by their signatures, or that were left
    /// declares nothing. For whoever makes a report by hand, as a host's tests do: every field is public and can be set
    /// dependency's module, here because it was imported; or any module, in a session for a whole project
    /// did), elaborated this run or installed from a record: its key and reads (crate::incr; no
    /// does: what the step limit is held against
    /// elaborated from source and its artifact written
    /// Elaborated from source and NOT ADMITTED WHOLE, and a checked file written all the same, which holds what was admitted and states what was not. The file is for
    /// elaborated from source, and a checked file was made for the module, whole or in part, but could not
    /// elaborated from source, and no artifact could be written (why): "source-only"
    /// elaborated from source, and nothing written: no cache is in use, or the module was filled to be printed ([`print_modules`])
    /// elaborated the module printed them ([`crate::artifact::NotedDecl`]).
    /// elaborated, but an omitted implicit argument, level argument or `_` was left undetermined
    /// elaborated, but it has holes: not given to the kernel
    /// elaborated. None for a module that a plug-in fills.
    /// elaborated: a module that was loaded from its checked file has none, nor has a group that was installed from its record.
    /// elaborator knows, not by a name's reading.
    /// error of a kind that only a bug in antt produces: the elaborator's
    /// error that no text produces, only a bug ([`ElabError::blames_antt`]); and a stop because the file is no module of a
    /// escapes the text writes, with the place of the first name that led to it. There are two kinds ([`crate::scope::Led`]): a module that a
    /// every axiom that stands UNDER this one, found and named as `depends_on_holes` is, with or without the flag, in the order of
    /// every call stands in the body of a definition that is marked neither `abbrev` nor `unfoldable`
    /// every declaration was elaborated this run
    /// every declaration was installed from the cache's records instead
    /// Every module that the reading of its text's names led to, sorted by name, each by its own whole name, whatever aliases, re-exports or
    /// every panic that was caught while the module's declarations were elaborated in this run, and gone on from, in order:
    /// explain what is not there. So would the note on a goal's implicit binders (`report::implicit_binders_note`).
    /// False for a module loaded whole from its artifact, none of whose items this run's kernel
    /// file imports; `antt check DIR`): all of them, but for a note on what a metavariable stands
    /// file may be whole, and the module accepted. It is for a host that hands checked files on: such a file was made over something that another run may make otherwise.
    /// for, and the one at what it waits for, where only the goals show that metavariable. It would
    /// found valid, and the module loaded from it or left unopened ([`ModuleOrigin::Artifact`]); how it was found valid
    /// from the cache (crate::incr::reuse), its kernel items, if it has any, admitted on TRUST, not checked by the
    /// from, and is `RejectedUser` here, whatever it waits on: [`verdicts_among`] gives it the class of that.
    /// gets that class). A stop in any of them makes it `RejectedUser`, with three exceptions: a stop at a limit; a stop on an
    /// Gives each goal its id, `<name>/?<k>`. `holes`: the holes of the text of the declaration's top-level group ([`crate::scope::Scoped::holes`]). The goals stand in the order of
    /// how far its signature got on its own (a definition's declared type; a data or record
    /// How many of its declarations have holes, and how many goals those leave
    /// how this module entered the session: elaborated from its source (with, when a cache is
    /// in a module that is a text: these bytes of [`ModuleReport::src`]
    /// In a module that its plug-in builds: these bytes of the stretch that the plug-in gave under this handle
    /// In the answer of a check that started over ([`LibraryChecked::first_attempt`]) it speaks of both attempts, and what the first put there may have been removed; in the
    /// into it (`Prim.x`, `use Prim.{x}`). The module itself is not. Nor
    /// is a module that is reached only by a value's type: in `v.f` and `record { f = … }` the field is found by the record that the
    /// is admitted, or stands by its signature, an empty list means that no hole stands under it.
    /// is among the stated imports: of no other module does the term's scope check know the file. What a plug-in looks up for itself is
    /// is the same whether the module was elaborated, loaded, left unopened or stands as judged. [`axioms_rested_on`] reads it.
    /// it carries says only that a limit was met ([`ElabError::at_a_limit`]).
    /// it has an error, hole or undetermined implicit of its own that may be the user's to fix
    /// it is admitted, or stands in by its signature under `--allow-holes`: nothing to blame
    /// it stopped (a refused cache file, a parse error) before any declaration of it was reached
    /// it was admitted by its signature alone, as a definition with no body, and its users are checked against that. It is
    /// it was left unadmitted only because of others: skipped for mentioning a declaration that
    /// it was rejected by an error that a bug in antt produces, and beside that only at a limit ([`DeclReport::antt_bug`])
    /// its name ([`ModuleText::name`])
    /// its stated mark, the report may lack the text, and [`ModuleReport::placed`] then cannot say these places in the plug-in's terms.) A module that stopped
    /// Its text: a written place in `decls` or `stopped` is a range of it. Of a module that its plug-in builds, antt's own buffer of what the
    /// its whole name, however the text spells it
    /// judged, but for one that a plug-in fills and that has no [`crate::plugin::Stretch`] with text in it, which then has none. (Where a filled module stands by
    /// kernel that took them in (antt_terms::trust); report and step counts are those of the run
    /// left to fill in
    /// library. A stop at a `use` line is of the first or the second sort where such a stop ended the module that the line
    /// loaded from its artifact: this many kernel items, admitted on trust with no kernel check of
    /// logs: a diagnostic, not a text for a user. The module was elaborated from source, or stopped
    /// mark could be written, it took the failed file away.) `false`: what lies at that place, if anything, lay there before
    /// mark, for a module that could have no checked file or in place of a file that failed to load. (Where not even the
    /// may write whatever this says. (A call that ends in a panic gives no report, and may have left a mark.)
    /// metavariables left unsolved at the declaration's end (spec §5.7), each an obligation
    /// module, for a plug-in's, and for one that a plug-in fills.
    /// name led into (a `use` line names it, or a path goes through it or ends in it), and a module that only declares an item that was
    /// name, prefixed by the module's name for one of another module (and for one that
    /// named, where another module passes the item on. Built-in modules and plug-ins' modules are among them, `Prim` only where a name leads
    /// names by a path or looked at was not admitted whole ([`ModuleOrigin::SourceCachedInPart`], [`ModuleOrigin::ArtifactInPart`]), or has a file of which this is true. The module's own
    /// names, and so is the stop of what a lower step of the build wrote, for want of an import ([`for_want_of_an_import`]).
    /// no place in particular: the module as a whole
    /// none could be read, or none was looked for (no [`CheckOptions::cache`], or the module stands stopped)
    /// not build, is read over all of them together (so a file skipped only for a module's antt bug
    /// not checked to the end because it mentions a declaration that was not admitted, or needs what is derived from one (its only errors are
    /// not heard of, nor are the import lines given to [`entry::Entry::open`], but for those that a leaf given with a term names.
    /// nothing of the text. Another run may accept it: on a larger machine, with a larger arena, or
    /// nothing); not elaborated to its end in this run, as one that is refused or was installed from the cache
    /// obligations only).
    /// Of a file or module that was not loaded whole from its artifact, and came to some declaration.
    /// Of a module that a host built: the host's own handle for each ticket that the module's table gave out, by the ticket's number
    /// Of a module that a plug-in fills: its stated imports, and what the terms read by [`entry::Entry::term`] led to. A leaf that is given with such a term
    /// Of a module that has a checked file in this run, taken or written: whether that file RESTS ON A FILE IN PART, at any remove. That is: some module that it imports,
    /// Of a module that the check was asked for: the axioms that it declares or rests on and that the check does not accept
    /// Of a module that was taken from its checked file, loaded or left unopened, whole or in part: the kernel items, the declarations admitted and the notes that the file states.
    /// of a refused function whose refusal waited on abstract definitions: what came of running it again with those
    /// of it under which a hole stands, beside the rows of its own holes and axioms. Where such a module stands as judged, those rows and their lists are what the run that made its line gave: the line keeps them. So in a run under the flag, no row of a cached module's declaration means that no hole stands under it; there is one limit, for a host.)
    /// of its own and theirs, whichever library a module is of. The axioms of a module that the check was not asked for
    /// of the others' reports is `notes`: those that have notes, with them, as the run that
    /// on, whether an artifact was written for it) or LOADED from its checked artifact — then
    /// one of [`CheckOptions::cache_below`]. `None` where no file could be read. It is where the file was READ. What
    /// over a cache, since to load takes less room than to elaborate.
    /// part-way has what was read until then, and one whose text was never scope-checked has none.
    /// per declaration group that passed scope checking (up to where the module stopped, if it
    /// plainly skipped, for resting on what was not admitted, and still rests on that; or neither the module nor anything that it reaches has changed, and its refusals were kept.
    /// programs of a few known shapes are refused with it, matches §12.) Any other error on it says only that a limit was met.
    /// reads without [`CheckOptions::session_wanted`]); empty for a loaded module and when no cache directory is in use
    /// Record what admission by its signature alone made of this (holed) declaration, if it ran: the
    /// records on trust: each such declaration says [`DeclReport::reused`].
    /// Rejected or skipped: the declaration has errors.
    /// remarks that are not errors (a clause that does not hold by conversion, …), each as its place and its words: `noted`, spelled
    /// reports that are kept of the first attempt, of that attempt alone. It speaks of that one file: the one at the module's second place, its record pack
    /// row of an axiom of a module that is taken from the cache has the list that its checked file keeps
    /// Sets [`ModuleReport::not_accepted`], once the rest of the report is made.
    /// Settle what is derived from the rest: a declaration whose only errors say it mentions
    /// signature, so the list says nothing of its clauses ([`DeclReport::clauses_unconfirmed`]).
    /// signatures: `antt check`'s exit status 0.
    /// So also for a module that was left UNOPENED ([`crate::artifact::Validity::Unopened`], in the report's
    /// solutions, lifted `where` functions and compiled cases; later types and messages name
    /// some were installed, and the rest elaborated this run
    /// something they mention rests on, at any remove and in any module. For a declaration that
    /// something unadmitted is `Skipped`, naming those; the goals are put in the order of their places. (Their ids are given when the top-level group's admission ends:
    /// spelling covers; also at a path of the text, on a `use` line or in a declaration, that ends at such a member through another module's table. It refuses nothing. A module that is taken from its checked file has the list that it had when it was
    /// terms' own texts, which may not be `src`. In such a term an item that is passed on has its declaring module listed only if that module
    /// that elaborated it
    /// that it had when it was elaborated. None for a module in whose text the scope checker refused something, for one that has a child
    /// that was met before its elaboration ended. It is shown to help the author and does not count, as at a limit
    /// the artifact was written. `decls` holds only the reports of its declarations that have holes
    /// The axioms that the module's kernel items rest on, sorted: those that they mention, at any remove and in any module, through the bodies of
    /// the call, unless another process has written there.
    /// The class of what is not accepted: none, if the file was not checked at all; the user's if anything may be
    /// the definitions admitted ahead of this declaration (spec §5.9): its shared implicit
    /// The leaves of its header's `use` lines that nothing uses, by their places in `src`: what a warning is made of
    /// the library it belongs to when that is not the session's own ([`ModuleText::library`]): a
    /// The limit that the module's check came close to, if that is why this run wrote no checked file for it ([`crate::artifact::NotWritten::FeltTheLimit`]). A file from a run under other limits may lie there.
    /// The list speaks of what the KERNEL holds, not of the text: of a declaration that itself has a hole the kernel holds at most the
    /// the module was taken from its checked artifact, loaded or left unopened, and nothing of it was elaborated
    /// the most that ONE task took, of those that `elaboration` adds up and of those that `kernel`
    /// the most toil that ONE task reported, of the same tasks: what the limit on toil is held against
    /// The note of the kind `kind`, or each if there are several, says `words` from now on.
    /// The notes for a surface that leaves this declaration's GOALS out (a module that the checked
    /// the run wrote for the module, if anything, it wrote in the cache's own directory.
    /// the same remarks as data, each with its kind
    /// The sentence that `antt report` prints as "origin".
    /// the tactic's name in the first call that stands elsewhere, or else in the first call
    /// the unadmitted declarations it mentions, when that is why it was not checked
    /// the user's to fix; else antt's if a bug in antt is a cause; else which limit was met: the run's memory, its stack,
    /// The value of a checked file's `tactics` line.
    /// The verdict of a file with declarations `decls` whose imports reached `modules`: the worst
    /// The worse of the two verdicts; `NoModule` counts as the worst, `RejectedUser` as worse than
    /// their places ([`DeclReport::settled`]).
    /// them folded, so the report carries what each stands for
    /// them this run (`antt_terms::trust`). The module had admitted this many surface declarations when
    /// there: by the limit, at which antt could not tell.
    /// they only wait on other modules' declarations ([`DeclReport::collateral`]).
    /// this declaration was not elaborated this run: its group's earlier result was INSTALLED
    /// this one. That is, one that the kernel's items for this declaration mention (its type and
    /// This verdict, of something that declares or rests on `not_accepted`, axioms that the check does not accept.
    /// This verdict, of something whose kernel items rest on `axioms`.
    /// those of `depends_on_holes` that have no body because it was refused ([`DeclReport::stands_in_refused`])
    /// those tie, in the order the kernel admitted them. The row of an axiom of a module that is left unopened at its turn has an empty list.
    /// to date, of a checked file whose `--@ reaches` line was out of date, wherever that file was read; or a source-only
    /// too little memory: the term arena's or the machine's ([`DeclReport::not_checked`]). It says
    /// True exactly where [`ModuleReport::verdict`] is [`Verdict::Accepted`]: nothing stopped the module, every declaration is
    /// Two runs of one declaration, and the kernel's tasks of it, are merged figure by figure: the larger of each.
    /// type check's cost, `assumed`, or the refusal; the kernel object to enter its name with.
    /// unadmitted only because of others ([`DeclReport::collateral`]) count for neither side.
    /// Under [`CheckOptions::lists_tactics`]: the tactics that its declarations call, by declaration and then by place. `None`: not known (spec §7.1b says when).
    /// under `--allow-holes`: every declaration with holes that was admitted by its signature alone and stands UNDER
    /// unfolded (spec §4.14, "What a refusal asked for")
    /// was not admitted (under `allow_holes` one with a hole counts as admitted), and where only an import has no file.
    /// was not admitted, or not checked, for an error reported elsewhere ([`DeclReport::collateral`])
    /// were compiled to is then never held against them (that status is
    /// What `antt report` prints as the module's "origin": loaded from its checked artifact (as
    /// What `at`, a place in this report, is a place of. A ticket that the module's table did not give out is nowhere. So is a range that
    /// what a task may hold, the steps that it may take, the first of these that was.
    /// What its header is warned of, beside `unused`, in the order of the places: today, the names of a module that a member of an item of the module's
    /// what its plug-in said of it, if a plug-in supplied it ([`ModuleText::plugin`])
    /// what reads the module, so that it can have a checked file of its own; and for the module itself in a later run, if every declaration that was not admitted was plainly skipped
    /// what the elaboration's evaluation did most; `None` in the cases that s7 §7.1 lists
    /// what the host built there: its own handle ([`crate::names::NameTable::place`]; for a line that is stated with a built module,
    /// what the session did about a record for this declaration's group
    /// what this run made of the module's checked artifact in the cache directory
    /// Whatever way a report's notes come or change, the strings are the notes spelled, in the same order.
    /// Where the file lies that `checked_file` speaks of: at the module's place in the cache's own directory, at its second place there, or in
    /// where there is nothing to check, as for `f = ?`. False for a rejected declaration, holes or none: it is refused already.
    /// Whether a `use` line of the checked file, the module `file` ([`Checked::module`]), that writes `written` names this module: by its whole name, or, if it lies below
    /// Whether a hole is among this declaration's own reasons for not being admitted: it reports a goal. The goal of a hole that had been met when
    /// Whether antt left unchecked what it compiled for this declaration: its status is `has-holes` or `unsolved`. What its clauses
    /// Whether it has holes and no undetermined implicit, and stands in by its signature (`--allow-holes`). An axiom, which also has no body, does not.
    /// Whether it has no body and is no axiom.
    /// Whether it was refused, or left with an unsolved blank, and stands in by its signature (`--allow-holes`). It keeps its status, its errors and its obligations.
    /// Whether nothing is held against it: it was admitted, or is an axiom, or has holes that the run allows.
    /// Whether nothing stopped the module and every declaration is [`Status::Admitted`].
    /// Whether the check was asked for this module. `false`: it is here because something that was asked for imports it, or
    /// Whether the module was elaborated from source and a checked file written for it, of the whole or in part.
    /// Whether the tree checked — in full, over axioms, or with holed declarations standing in by their
    /// Whether this call wrote at the module's place in the cache's own directory ([`Cache::path_of`]). With one exception it counts as writing also where the very bytes lay there
    /// Whether this declaration was left unadmitted only because of others. Either it was skipped, for resting on an unadmitted
    /// Whether this declaration was rejected, has no hole (`DeclReport::has_a_hole`) or undetermined implicit, and carries an
    /// Whether this declaration was rejected, has no hole (`DeclReport::has_a_hole`) or undetermined implicit, and every error
    /// Whether this module is rejected although no declaration of it has a reason of its own:
    /// which parameters of the `module _` blocks around it a definition uses. `None`: not asked for
    /// whichever run wrote it left it); stopped (a refused cache file, a parse error) with no
    /// Who is to blame that this declaration was not admitted. A file's or module's rejected class
    /// Why the module does not build, as far as it has a reason of its own.
    /// why). So a clause beside the hole can be one that antt refuses once the hole is filled, whatever it is filled with. True also
    /// with an error. A source-only marker, which an earlier run wrote in the file's place, counts
    /// With the limit that `e`, an error at a limit, says was met.
    /// With the time that another run of the same declaration took.
    /// With what another run of the same declaration held: the larger peak of each kind.
    /// With what another run of the same declaration took: the sums grow, and the largest task is the larger of the two.
    /// With what kernel tasks of the declaration held.
    /// §7.1's spelling (`unsolved` is this build's name for a declaration withheld for
    /// §7.1's spelling.
    /// §7.1's verdict of this module on its own (its imports' are their reports'). A module that only waits ([`ModuleReport::only_waiting`]) has no reason of its own to take a class
    Accepted,
    AcceptedWithAxioms,
    AcceptedWithHoles,
    Admitted,
    Antt,
    Artifact {
    ArtifactInPart {
    Axiom,
    BodyNotHanded,
    built_in.iter().chain(names).map(String::as_str)
    built_in: &'m [String],
    Came::of_elaborated(decls, groups).sentence()
    d.status == Status::Admitted
    decls: &[DeclReport],
    Elaborated,
    fn collateral(&self) -> bool {
    fn each_figure_is_the_largest_that_was_seen() {
    fn for_want_of(mut self, e: &ElabError) -> Unadmitted {
    fn has_a_hole(&self) -> bool {
    fn or(self, other: Unadmitted) -> Unadmitted {
    fn passes(&self) -> bool {
    fn rejected(self) -> Verdict {
    fn the_strings_are_the_notes_spelled() {
    fn unadmitted(&self) -> Unadmitted {
    fn with_stop(mut self, stopped: Option<&ElabError>) -> Unadmitted {
    for waiting in (0..modules.len()).filter(|&k| modules[k].only_waiting()) {
    groups.iter().any(|g| g.installed)
    groups: &[crate::incr::GroupRecord],
    HasHoles,
    Held(crate::artifact::Validity),
    Host(crate::span::Handle),
    Installed,
    let at: crate::hash::Map<&str, usize> = (modules.iter().enumerate())
    let mut on_the_way = vec![false; modules.len()];
    let mut way: Vec<(usize, usize, Unadmitted)> = Vec::new();
    let mut with_all_below: Vec<Option<Unadmitted>> = vec![None; modules.len()];
    let names = modules.iter().filter(taken).map(|m| &m.name);
    let own = |k: usize| modules[k].unadmitted();
    let taken = |m: &&ModuleReport| {
    Loaded,
    MemoryLimit,
    modules: &'m [ModuleReport],
    Nobody,
    NoModule,
    NotFound,
    Nowhere,
    Others,
    OutOfMemory,
    OutOfStack,
    PartlyInstalled,
    PassedOver(String),
    pub asked_for: bool,
    pub assumed: bool,
    pub at: Span,
    pub auxiliary: Vec<AuxReport>,
    pub block_use: Option<Box<crate::elab::modules::BlockUse>>,
    pub body: Words,
    pub caught: Vec<crate::report::Caught>,
    pub checked_file: CheckedFile,
    pub checked_file_at: Option<std::path::PathBuf>,
    pub counters: DeclCounters,
    pub declaration: String,
    pub declarations: usize,
    pub decls: Vec<DeclReport>,
    pub depends_on_axioms: Vec<String>,
    pub depends_on_holes: Vec<String>,
    pub depends_on_refused: Vec<String>,
    pub depends_on_unadmitted: Vec<String>,
    pub elab_micros: u64,
    pub elaboration: Option<u64>,
    pub elaboration: u64,
    pub elaboration: u64,
    pub elaboration_peak_bytes: u64,
    pub elaboration_peak_charged_bytes: u64,
    pub errors: Vec<ElabError>,
    pub file: FileId,
    pub file_written: bool,
    pub fn accepted(&self) -> bool {
    pub fn all_admitted(&self) -> bool {
    pub fn and(self, other: Verdict) -> Verdict {
    pub fn antt_bug(&self) -> bool {
    pub fn blame(&self) -> Blame {
    pub fn builds(self) -> bool {
    pub fn came(&self) -> Came {
    pub fn clauses_unconfirmed(&self) -> bool {
    pub fn hole_counts(&self) -> HoleCounts {
    pub fn is_rejected(self) -> bool {
    pub fn is_rejected(self) -> bool {
    pub fn kernel_checked(&self) -> bool {
    pub fn name(self) -> &'static str {
    pub fn name(self) -> &'static str {
    pub fn new(
    pub fn new(name: String) -> ModuleReport {
    pub fn not_checked(&self) -> bool {
    pub fn note(&mut self, note: Note) {
    pub fn note_each(&mut self, notes: impl IntoIterator<Item = Note>) {
    pub fn noted_without_goals(&self) -> Vec<Note> {
    pub fn notes_without_goals(&self) -> Vec<(Span, String)> {
    pub fn of(decls: &[DeclReport]) -> HoleCounts {
    pub fn of(decls: &[DeclReport], stopped: Option<&ElabError>) -> Verdict {
    pub fn of_elaborated(decls: &[DeclReport], groups: &[crate::incr::GroupRecord]) -> Came {
    pub fn of_file(
    pub fn only_waiting(&self) -> bool {
    pub fn origin_name(&self) -> &'static str {
    pub fn placed(&self, at: Span) -> Placed {
    pub fn sentence(self) -> &'static str {
    pub fn stands_in_refused(&self) -> bool {
    pub fn stands_in_with_holes(&self) -> bool {
    pub fn taken_from_its_file(&self) -> Option<(usize, usize, &[crate::artifact::NotedDecl])> {
    pub fn verdict(&self) -> Verdict {
    pub fn verdict_were_its_axioms_accepted(&self) -> Verdict {
    pub fn word(self) -> &'static str {
    pub fn wrote_its_file(&self) -> bool {
    pub generated: u64,
    pub goals: usize,
    pub goals: Vec<Goal>,
    pub group_records: Vec<crate::incr::GroupRecord>,
    pub handles: Vec<crate::span::Handle>,
    pub header_warnings: Vec<crate::scope::HeaderWarning>,
    pub in_an_abstract_body: bool,
    pub kernel: Option<u64>,
    pub kernel: u64,
    pub kernel: u64,
    pub kernel_micros: u64,
    pub kernel_peak_bytes: u64,
    pub kernel_peak_charged_bytes: u64,
    pub kind: crate::report::DeclKind,
    pub largest_task: LargestTask,
    pub library: Option<String>,
    pub limit_felt: Option<crate::elab::error::Limit>,
    pub memory: DeclMemory,
    pub metas_created: u32,
    pub metas_solved: u32,
    pub name: std::sync::Arc<str>,
    pub name: String,
    pub name: String,
    pub not_accepted: Vec<RestedOn>,
    pub noted: Vec<Note>,
    pub notes: Vec<(Span, String)>,
    pub obligations: Vec<crate::report::Obligation>,
    pub origin: ModuleOrigin,
    pub over_a_file_in_part: bool,
    pub path: Option<std::path::PathBuf>,
    pub phases: crate::elab::PhaseSteps,
    pub plugin: Option<crate::plugin::Supplied>,
    pub record: RecordUse,
    pub rests_on: Vec<RestedOn>,
    pub reused: bool,
    pub signature: crate::report::Signature,
    pub span: Span,
    pub spent: Option<Box<crate::elab::Spent>>,
    pub src: std::sync::Arc<str>,
    pub status: Status,
    pub steps: DeclSteps,
    pub stopped: Option<ElabError>,
    pub tactic: String,
    pub tactic_calls: Option<Vec<TacticCall>>,
    pub toil: Toil,
    pub ty: Words,
    pub unfolding_help: Option<Box<crate::report::UnfoldingHelp>>,
    pub unused: Vec<Span>,
    pub walked: Vec<crate::scope::Walked>,
    pub what: Words,
    pub(crate) fn is_imported_as(&self, file: Option<&str>, written: &str) -> bool {
    pub(crate) fn line(all: &[TacticCall]) -> String {
    pub(crate) fn read(line: &str) -> Option<Vec<TacticCall>> {
    pub(crate) fn settled(mut self) -> DeclReport {
    pub(crate) fn stands_in(&self) -> bool {
    pub(crate) fn words(text: &str) -> Words {
    pub(super) const AFTER_IN: &str = "(not printed: it is what the text after `in` elaborates to)";
    pub(super) const AS_WRITTEN: &str =
    pub(super) const BUILT: &str = "(not printed: a front end built this declaration)";
    pub(super) const OF_A_CALL: &str = "(not printed: a tactic's term; `antt print` shows it)";
    pub(super) const THE_BODY: &str = "the declaration's body, which it equals where it unfolds";
    pub(super) const THE_FORM: &str =
    pub(super) const THE_FORMS_CONSTANT: &str = "the constant that an `unfold … in` stands for";
    pub(super) const THE_TWIN: &str =
    pub(super) fn and_that_of(&mut self, run: DeclMemory) {
    pub(super) fn and_the_kernels(&mut self, took: &Took) {
    pub(super) fn and_the_time_of(&mut self, run: DeclCounters) {
    pub(super) fn and_those_of(&mut self, run: DeclSteps) {
    pub(super) fn hold_to(&mut self, accepted: &AcceptedAxioms) {
    pub(super) fn lacking(self, not_accepted: &[RestedOn]) -> Verdict {
    pub(super) fn number_the_goals(&mut self, holes: &crate::elab::meta::HolesOfTheText) {
    pub(super) fn of(decls: &[DeclReport]) -> Unadmitted {
    pub(super) fn resting_on(self, axioms: &[RestedOn]) -> Verdict {
    pub(super) fn says_instead(&mut self, kind: NoteKind, words: &str) {
    pub(super) fn take_assumed(&mut self, assumed: Option<Assumed>) -> KernelRef {
    Rejected,
    RejectedElaboratorBug,
    RejectedUser,
    Run,
    Skipped,
    Source,
    SourceCached,
    SourceCachedInPart,
    SourceOnly(String),
    SourceUnwritten(String),
    StepLimit,
    StoppedBeforeAnyDeclaration,
    Text(std::ops::Range<u32>),
    Unsolved,
    use crate::span::Span;
    use super::{DeclMemory, Took};
    use super::{DeclReport, Note, NoteKind, Status};
    User,
    Written {
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    },
    },
    },
    };
#[cfg(test)]
#[cfg(test)]
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[derive(Clone, Copy, PartialEq, Eq, Debug, Default)]
#[derive(Clone, Debug)]
#[derive(Clone, Debug)]
#[derive(Clone, Debug)]
#[derive(Clone, Debug, PartialEq, Eq)]
#[derive(Clone, Debug, PartialEq, Eq)]
#[derive(Clone, Debug, PartialEq, Eq, Default)]
#[derive(Clone, Debug, PartialEq, Eq, Default)]
) -> &'static str {
) -> impl Iterator<Item = &'m str> {
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! What a check says of each declaration and module, and the verdict that follows.
///
/// (`TaskCost::peak_store_bytes`). Like steps they are counted, not timed: the same on every
/// [`CheckOptions::for_a_report`] those of the checked file are printed (a body refers to the others by name, so a shared solution prints as small as it was found).
/// [`DeclSteps::largest_task`].
/// [`DeclSteps::toil`]: rows of the work that steps do not count (`TaskCost::toil`; §7.1 `steps.toil`). Counted, not
/// [`ModuleReport::checked_file`].
/// [`ModuleReport::origin`].
/// `built_in`, then those of `modules` whose elaboration the session took from the cache directory: it loaded the
/// A module the session read besides the file it was asked about: which file, and how it fared.
/// A module's (or file's) verdict, §7.1: every declaration admitted, over no axiom; every declaration admitted or an axiom, at least one
/// A printed line, or one of a few fixed sentences, which are not copied for each report.
/// A tactic that a declaration calls, once or more often, as the scope check resolved it (spec §7.1b).
/// A type or body too deep to print reads [`antt_text::session::TOO_DEEP`].
/// and on a function's written clauses. A function with probes is run
/// And the most that the memory limits were held against (`TaskCost::peak_charged_bytes`): the rows, and with them the memos, the
/// and those after it are missing.
/// any declaration of it was reached.
/// being an axiom or resting on one; every declaration admitted, an axiom,
/// constructors, or the record and its fields) is admitted and usable: only the named companion
/// count on every machine and run): elaborating it is one task, the kernel's check of the
/// Counts a declaration's elaboration kept beside its steps (§7.1 `counters`, summed over the
/// declaration `Rejected` with a `ResourceLimit` error naming it, although the type (its
/// declaration with holes is not given to the kernel; a scope error elaborates nothing). `kernel` also holds
/// declaration, a hole that was not admitted, a stop), in one of §5.7's two rejected classes.
/// Declarations with holes and the goals they leave (`antt report`'s `holes`).
/// definitions generated from a data declaration (§6.7) or a record declaration (its projection
/// elaboration and the kernel's admission took in all the runs that [`DeclSteps`] counts — machine-dependent, unlike the steps.
/// elaboration's peak and the largest peak among the kernel's checks of its items and of its written clauses
/// every declaration elaborated this run, every one installed from the cache's records instead, or
/// file): metavariables created (holes apart) and solved by the run that is reported, and the wall-clock microseconds that
/// for every other kind of declaration). A generated definition refused at the limit makes the
/// function, a compiled case or a call's term): its kernel name, what it is, and its type and body. These two are empty, or say why they are not printed; under
/// functions `R.f`, §4.9) are admissions of their own, each a task under the limit; `generated` is
/// How a declaration ended (spec §7.1 "status").
/// How the declarations of a file or a module came into a run: what `antt report` says in a sentence as its "origin", as data.
/// its signature. A module gets a file only if all its declarations are such.
/// language server's analysis reads a type back per identifier for hover inside the elaboration
/// least one of the last; anything else (a rejection, an undetermined implicit, a skipped
/// limit refused each.
/// machine for one build and one set of limits. Generated definitions' checks are not included.
/// module from its checked artifact, or installed a declaration group of it from its records.
/// modules below it together. Those are the modules that the reading of its names led to ([`ModuleReport::walked`]), and the modules below these. So it is a limit's or a bug's only where
/// nothing below may be the user's to fix. A module below that is not among `modules` counts for nothing, nor one that `walked` does not list: what a plug-in looks up for itself, say.
/// once more for each (spec §4.7), and both sums hold those runs too, so `kernel` need not be zero beside a hole. The
/// One declaration's outcome: what the report is made of (§7.1 `Decl`).
/// One definition admitted ahead of a declaration (a shared implicit solution, a lifted `where`
/// or — under `--allow-holes` — admitted by its signature with holes in its body, at
/// records, what conversion has parked and what a caller says that it holds.
/// result another, and the step limit applies to each (`largest_task`). Zero where that task never ran (a
/// some of each ([`Came::of_elaborated`], in its sentence).
/// task, so its `elaboration` figure for a declaration is somewhat above `antt check`'s.
/// that only waits ([`ModuleReport::only_waiting`]). That one has the verdict that it would have as the file that was asked about ([`Verdict::of_file`]): its class is read over the
/// The
/// The "origin" `antt report` gives a file or module that was not loaded whole from its artifact:
/// The "origin" of a file or module every declaration of which was elaborated this run.
/// The "origin" of a file or module that stopped (a refused cache file, a parse error) before
/// The kernel steps a declaration took (`antt_terms::store::Limits::max_steps`; the same
/// The most row bytes held for a declaration (§7.1 `memory`): its
/// the tasks in which the kernel answers the questions that the declaration stated, one task for each: questions on text that was read and dropped,
/// The verdict of each of `modules`, which are the modules of one session, in their order. It is the module's own ([`ModuleReport::verdict`]), but for a module
/// their sum, for data with the small task that reads the declaration's field levels first (zero
/// timed, as steps are. `None` where no task of that kind reported its toil: none ran, or a limit other than the toil
/// What a place in a module's report is a place of ([`ModuleReport::placed`]).
/// Whether a module's checked file can hold this declaration: it is admitted; or it is an axiom; or, under `--allow-holes`, it stands in by
/// Whether the session installed any of these groups from a record instead of elaborating it.
/// Who is to blame that one declaration was not admitted ([`DeclReport::blame`]).
impl AuxReport {
impl Came {
impl DeclCounters {
impl DeclMemory {
impl DeclReport {
impl DeclReport {
impl DeclSteps {
impl HoleCounts {
impl ModuleOrigin {
impl ModuleReport {
impl Status {
impl TacticCall {
impl Unadmitted {
impl Verdict {
mod decl_memory_tests {
mod notes_in_two_forms_tests {
pub const ELABORATED_THIS_RUN: &str = "elaborated this run";
pub const STOPPED_BEFORE_ANY_DECLARATION: &str = "stopped before any declaration";
pub enum Blame {
pub enum Came {
pub enum CheckedFile {
pub enum ModuleOrigin {
pub enum Placed {
pub enum Status {
pub enum Verdict {
pub fn origin_of_elaborated(
pub fn verdicts_among(modules: &[ModuleReport]) -> Vec<Verdict> {
pub struct AuxReport {
pub struct DeclCounters {
pub struct DeclMemory {
pub struct DeclReport {
pub struct DeclSteps {
pub struct HoleCounts {
pub struct LargestTask {
pub struct ModuleReport {
pub struct TacticCall {
pub struct Toil {
pub(super) fn any_installed(groups: &[crate::incr::GroupRecord]) -> bool {
pub(super) fn is_filed(d: &DeclReport, allow_holes: bool) -> bool {
pub(super) fn modules_from_cache<'m>(
pub(super) type Words = std::borrow::Cow<'static, str>;
use super::*;
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
