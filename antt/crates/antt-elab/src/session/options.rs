





















































































                        if *it == module =>
                        return;
                    Event::Begun { .. } | Event::StartsOver => {}
                    Event::Begun { module: it } | Event::Done { module: it, .. }
                    Event::Done { to_come, .. } => *to_come = to_come.saturating_sub(1),
                    todo.extend(&it.deps);
                    why: found::said_of_the_native_extensions(&why),
                    {
                    }
                "\"{}\" in the project file",
                "antt: memory is short, so some of the {} jobs wait at times: {} MiB are left to take. Under `ulimit -v` or `ulimit -d` each job's stack counts as 1 GiB",
                (it.src().is_some() || plugins.lack(&it.name)).then_some(())?;
                ..self.clone()
                // (a plug-in states its imports by module name, so `deps` may not bound what its library reaches)
                AcceptedAxioms::Only([&names[..], &project.axioms[..]].concat())
                axioms: self.axioms.over(project),
                crate::matter::scope::Finding::NativeExtensionsOfTheProjectRefused {
                crate::project::NATIVE_EXTENSIONS
                hears(event);
                if met.insert(it.name.clone()) {
                library: m.library.as_deref(),
                match &mut event {
                module: &m.name,
                natives,
                None => work(share),
                origin: &m.origin,
                self.jobs(),
                self.left() >> 20
                Some(thread) => (thread.join()).unwrap_or_else(|it| std::panic::resume_unwind(it)),
                Span { start: 0, end: 0 },
                to_come,
                verdict: m.verdict(),
                }
                }
                },
            "names {name:?}, and there is no native extension of that name; the available ones are {}",
            "names {name:?}, and this program has no native extension built in, so it cannot check this project"
            "names {name:?}, which requires {requires:?}; name it too"
            && !std::thread::panicking()
            && (then == 0 || when.compare_exchange(then, now, SeqCst, SeqCst).is_ok())
            (AcceptedAxioms::TheProjectsAnd(names), Some(project)) => {
            )),
            ));
            ),
            ..self.clone()
            .collect()
            .collect();
            .flat_map(|(share, begun)| match begun.flatten() {
            .map(|(n, share)| (n > 0).then(|| thread().spawn_scoped(s, || work(share)).ok()))
            // (a host can give an entry any name, so the name doesn't show what it can reach)
            _ => None,
            _ => self.clone(),
            all.by_ref().take(each),
            allow_holes: false,
            axioms: Default::default(),
            began: std::time::Instant::now(),
            by_statement: true,
            cache: None,
            cache_below: Vec::new(),
            carried,
            carried.join("long"),
            carry: None,
            computed_types: false,
            crate::report::say(format_args!(
            Err(why) => Err(ElabError::of(
            folds: None,
            for_a_report: false,
            free_since: (0..jobs).map(|_| AtomicU64::new(0)).collect(),
            heads: None,
            hears(event);
            held_back: Default::default(),
            host: "--allow-native-ext".to_string(),
            host: "by the program that runs antt".to_string(),
            implicits_shown: false,
            interfaces: Default::default(),
            item_encoder: Default::default(),
            keeps_files: |_| true,
            keeps_records: |_, _| true,
            kernel: None,
            known.join(", ")
            last_left: Default::default(),
            left.store((self.left)().unwrap_or(u64::MAX), SeqCst);
            left: Box::new(left),
            lend: false,
            let (project, own) = project.filter(|_| entry != Some(""))?;
            let its = project.library(first_name(name));
            let mut met = std::collections::BTreeSet::new();
            let mut todo = Vec::from_iter(its.into_iter().chain(own));
            let own = own.filter(|_| in_hand(name) || its.is_none());
            limits,
            lists_tactics: |_| false,
            natives: Default::default(),
            no_advice: false,
            normal_form_of: None,
            Ok(natives) => Ok(CheckOptions {
            Option<&str>,
            Option<(&crate::project::Project, Option<usize>)>,
            parts_of_the_goal: Vec::new(),
            passes: Vec::new(),
            places: None,
            PLANTED.set(self.0.take());
            progress,
            progress: None,
            Progress::to(move |mut event| {
            project: format!(
            project: format!("by the project's \"{}\"", crate::project::NATIVE_EXTENSIONS),
            record_info: false,
            records,
            records.join("long"),
            return folder.join(format!("{name}{ending}"));
            return Some(drawn);
            Road::Named(module, _) => Some(module),
            second,
            second.join("long"),
            self.a_job_is_held_back();
            self.a_job_is_held_back();
            self.dir.clone(),
            self.dir.join("long"),
            self.over(project.map(|it| it.0));
            self.tell(Event::Done {
            self.wanted.store(self.now(), SeqCst);
            session_wanted: true,
            shows_goals: |_, _| true,
            Some(met)
            std::panic::resume_unwind(panic);
            types_within: None,
            wanted: AtomicU64::new(0),
            when.fetch_max(now, SeqCst);
            while let Some(it) = todo.pop().map(|it| &project.libraries[it]) {
            whole_types: None,
            }
            }
            })
            })
            }),
            });
        !self.record_info || self.types_within.is_some()
        #[cfg(test)]
        &self,
        &self,
        (1..=most).rev().find(room).unwrap_or(0)
        (opts.places.clone()).filter(|it| side_by_side && it.jobs() > 1)
        (project, entry): (
        (self.places(opts)).or_else(|| Some(std::sync::Arc::new(Threads::new(jobs?, || None)) as _))
        (shares.iter().zip(begun))
        )));
        )),
        )),
        )),
        ),
        .collect::<Vec<_>>()
        .filter(|(names, _)| !names.is_empty())
        .into_iter()
        .join("; ")
        .map(|(names, by)| format!("{}: {by}", names.join(", ")))
        // (each thread may have a body in hand)
        // (not met: each name was found just above)
        // (one thread asks, and the others go by the last answer; until there is a first answer, every thread asks)
        // (the first share is this thread's, and so is one for which no thread can be had)
        // (with nobody to tell, no verdict is worked out)
        /// How many more modules the attempt expects to tell of. It is an estimate, which can rise or fall: a path in a text can lead to more, and a root that needs no look is counted only at the end.
        [
        ]
        AcceptedAxioms::TheProjectsAnd(Vec::new())
        at.covers(self.tokens).then_some(rank)
        axioms
        axioms.retain(|axiom| !names.contains(&axiom.whole_name()));
        CheckOptions {
        CheckOptions {
        CheckOptions::under(limits)
        E::EmptyName { spec: name } | E::Unknown { name, .. } => unknown(&name),
        E::MissingRequirement { name, requires } => bad(format!(
        E::NamedTwice { name } => bad(format!("names {name:?} twice")),
        Enablers {
        Enablers {
        ending: &str,
        f.write_str("Progress")
        false
        fn drop(&mut self) {
        folder.join("long").join(format!("{digest}{ending}"))
        folder: std::path::PathBuf,
        for (m, to_come) in (reports.iter().zip(to_come)).filter(|_| self.progress.is_some()) {
        if !room && walks < self.jobs() {
        if before < 5000 && before + more >= 5000 {
        if let Some(drawn) = walks::drawn_for_all_tests().filter(|_| side_by_side) {
        if let Some(Err(panic)) = ended.into_iter().find(Result::is_err)
        if let Some(Progress(hears)) = &self.progress {
        if name.len() <= Self::LONGEST_NAME_SPELLED {
        if place.is_none() {
        if short {
        if then + Threads::A_WHILE <= now
        known => bad(format!(
        known if known.is_empty() => bad(format!(
        left.load(SeqCst)
        let ([last, in_all], now) = (&self.held_back, self.now());
        let ([when, left], now) = (&self.last_left, self.now());
        let (AcceptedAxioms::TheProjectsAnd(mut names) | AcceptedAxioms::Only(mut names)) =
        let (AcceptedAxioms::TheProjectsAnd(names) | AcceptedAxioms::Only(names)) = self;
        let (records, carried) = (self.dir.join("records"), self.dir.join(below::CARRIED));
        let alone = matches!(self, Road::Named(_, it) if opts.record_info || it.wanted.is_some());
        let before = in_all.fetch_add(more, SeqCst);
        let begun: Vec<_> = (shares.iter().enumerate())
        let below = crate::scope::ModuleExports::seen_whole_from;
        let by_need = matches!(self, Road::Named(..) | Road::Printing { .. });
        let digest = crate::artifact::sha256(name.as_bytes());
        let digest = digest.strip_prefix("sha256:").unwrap_or(&digest);
        let editors = (opts.cache.as_ref()).filter(|_| alone);
        let ended = Vec::from_iter(self.0.drain(..).map(|it| it.join()));
        let free = |it: &AtomicU64| it.try_update(SeqCst, SeqCst, if_free).is_ok();
        let idle = |it: &AtomicU64| it.load(SeqCst) + Threads::A_WHILE <= now;
        let if_free = |now: u64| (now < Threads::TAKEN).then_some(Threads::TAKEN);
        let in_hand = |name: &str| entry.is_some_and(|it| below(it, name));
        let is_built_in = |it: (&str, &str)| is_builtin_module(it.0);
        let jobs = antt_text::Pool::new(jobs).helpers().max(1);
        let jobs = editors.map(|it| it.threads + 1).filter(|&jobs| jobs > 1);
        let limits = antt_terms::store::Limits::on(stack);
        let long = i64::from(at.end) - i64::from(at.start);
        let module = module.to_string();
        let more = now.saturating_sub(last.swap(now, SeqCst)).min(1000);
        let now = self.now();
        let place = self.free_since.iter().position(free);
        let progress = self.progress.clone().map(|Progress(hears)| {
        let rank = if self.chosen.covers(at) { -long } else { long };
        let reached = |name: &str| {
        let room = self.left() / (walks as u64 + 1) >= Threads::A_WALK;
        let room = |n: &usize| self.have_room_beside(*n);
        let second = self.dir.join(WITHOUT_HOLES);
        let share = std::mem::take(&mut *share.lock().expect("held only here"));
        let short = self.left() < Threads::A_BODY;
        let side_by_side = matches!(self, Road::Alone | Road::Named(..)) && !opts.record_info;
        let then = when.load(SeqCst);
        let thread = || std::thread::Builder::new().stack_size(antt_terms::STACK_BYTES);
        let to_come = (more..more + reports.len()).rev();
        let walks = (self.left() / Threads::A_WALK).saturating_sub(1);
        library: Option<&'r str>,
        match (self, project) {
        match natives_of(self.natives, project) {
        match self {
        module: &'r str,
        name: &str,
        names.dedup_by(|a, b| (first_name(a), in_hand(a)) == (first_name(b), in_hand(b)));
        names.iter().partition(|n| host.contains(n));
        names.retain(|it| in_hand(it) || !it.rsplit_once('.').is_some_and(is_built_in));
        None
        opts.session_wanted || opts.record_info && !by_need
        origin: &'r ModuleOrigin,
        place
        plugins: &crate::plugin::Plugins,
        Progress(std::sync::Arc::new(hears))
        project: Option<&crate::project::Project>,
        return Err(unknown(name));
        return Ok(host);
        room
        self.began.elapsed().as_millis() as u64 + Threads::A_WHILE
        self.carry.as_ref().is_some_and(|own| own.interface)
        self.dir.join(crate::judged::FILE)
        self.dir.join(crate::judged::Of::WithHoles.file())
        self.free_since.iter().any(idle) && !self.one_is_wanted()
        self.free_since.len()
        self.free_since[place].store(self.now(), SeqCst);
        self.left() >= Threads::A_WALK
        self.lend && self.jobs() >= 4 && self.left() / (self.jobs() as u64 + 1) >= Threads::A_BODY
        self.places_to_read(opts).map_or(0, |it| it.jobs() - 1)
        Self::file_in(self.dir.clone(), name, ".oantt")
        Self::file_in(self.dir.join("records"), name, ".decls.oantt")
        Self::file_in(self.dir.join(WITHOUT_HOLES), name, ".oantt")
        share.into_iter().map(&work).collect()
        shares.push(std::sync::Mutex::new(Vec::from_iter(
        short || self.now() < self.wanted.load(SeqCst) + Threads::A_WHILE
        std::time::Duration::from_millis(30)
        TestFault()
        TestFault(PLANTED.with_borrow(Clone::clone))
        Threads {
        Threads { lend: true, ..self }
        to_come: usize,
        true
        true
        use antt_text::show::first_name;
        Vec::from_iter(names.iter().map(|it| (it.clone(), reached(it))))
        verdict: Verdict,
        walks.min(most as u64) as usize
        write!(f, "{} place(s)", self.jobs())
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
        });
        };
    #[cfg(not(test))]
    #[cfg(test)]
    ) -> Result<CheckOptions, ElabError> {
    ) -> std::path::PathBuf {
    ) -> Vec<(String, crate::interface::Reached)> {
    // (each name by itself first: the registry's own reader takes a comma inside one for two names)
    // (each of the two sets has what its extensions require, so their union has)
    ///
    ///
    ///
    ///
    ///
    /// "accepted with holes". Off: a declaration with a hole is not given to the kernel and its
    /// ([`crate::artifact::Validity::StandsAsJudged`]) or stopped, and that nothing visited reaches, which have no turn. The modules that are told (after [`Event::StartsOver`], if that comes) are those of [`LibraryChecked::modules`] and
    /// ([`crate::elab::error::Related::PartOfTheGoal`]). Under `record_info` a hole's goal holds them too. Empty, the default, and in antt's own front end: nothing is told.
    /// ([`ModuleReport::not_accepted`]). Nothing is elaborated, checked or saved otherwise for it.
    /// ([`natives_of`]). The default is the empty set of the empty registry: no flag, and no
    /// (`antt_terms::with_large_stack` hands it over; under `StackBudget::UNLIMITED` no stack is
    /// (An editor's session, and one that gathers or prints, goes on one thread.)
    /// (crate::artifact, NAMES), so a check finds what another wrote wherever
    /// (In a folder of their own: beside the checked files, the pack of a module `X` would be the
    /// (Those that run are counted as if they had not grown yet.)
    /// [`CheckOptions::under`] the default limits on the thread whose budget `stack` is.
    /// [`crate::report::DATA_CAP`] bytes a type and these bounds — for `antt tokens`, whose reader is a program
    /// [`DeclReport::record`] says that no record was asked for. A host that says no of every module, even of one with a file, is taken to throw the directory away: the check begins no record of what was judged there, so a later check visits every module.
    /// [`entry::Finished::imported`] and [`entry::Finished::opened_for_nothing`]. So that a module was told is no sign that it bears on any verdict. A root that could not be loaded is told after all the others that were visited; and where no
    /// [`Event::Done`] follows when the module's turn is over, which can be minutes later.
    /// [`LibraryChecked::opened_for_nothing`] together; of [`Checked::modules`] and [`Checked::opened_for_nothing`]; or of
    /// [`Places::lend_to_bodies`], while memory is left for it. A check then ends sooner, and may hold more at its peak.
    /// `--allow-native-ext …`:
    /// `.decls.oantt`, and at most 48 more (`.tmp.`, a process id of at most 10 digits, a dot, a
    /// `<dir>/long/<digest>.oantt` ([`Cache::file_in`]). It goes by the module's name alone
    /// `<dir>/records/<library>.<module>.decls.oantt`, or `<dir>/records/long/<digest>.decls.oantt`.
    /// `<folder>/<name><ending>`; for a name of over [`Cache::LONGEST_NAME_SPELLED`] bytes,
    /// `<folder>/long/<the name's sha256, 64 hex digits><ending>`, so that no length of name makes a
    /// `antt check --allow-holes` (`docs/elaborator/s5-metavariables.md`
    /// `chosen` without the blanks and parentheses at its ends
    /// `entry`: as for [`prelude::prelude_over`].
    /// `hears` is told.
    /// `module`, `library` and `origin` are the fields [`ModuleReport::name`], [`ModuleReport::library`] and [`ModuleReport::origin`] of its
    /// `None` (the default): nobody.
    /// A batch check under `limits`: nothing recorded for an editor, no holes allowed, no native
    /// a found file is goes by the module and the library that it names inside, never by where it
    /// A job stands idle for want of memory. After some five seconds of that it is said, once.
    /// A module's checked file is looked for at its place in the cache's own directory, and then
    /// a part, and none of one that was written over parts), the marker that takes a bad one's place (and from then on hides the
    /// A session over a project enables beside these what the project's file names, out of this set's registry
    /// A text's definition that was refused for its body stands in the same way, and stays refused.
    /// abstract definitions unfold too, as in `antt nf`
    /// admitted, is replaced by a refusal (of a `mutual` block: on the member named)
    /// after that, outside its task
    /// After this many milliseconds a free place counts as idle, a failed `take` is forgotten, and memory is looked at again.
    /// again. One that lies below is taken without it, but is visited in every run.
    /// An own module ([`CheckOptions::carry`]) gets a file all the same, and so does one that may lie in a directory below; what is written of those that look at it may serve no later check.
    /// and `antt info`; off (the default) for `antt check`, whose `Checked` then has them empty
    /// and bodies of the auxiliary definitions ([`AuxReport`]). Off by default. It costs time and no step, and nothing of it goes into the cache
    /// and no read of it is recorded, as a bug in the elaborator might
    /// answers that it ran out of stack
    /// arguments exchanged
    /// as [`FaultAt::ALook`], and only the first time that it is come to under one [`with_planted_fault`]: so a run that follows goes through
    /// as [`FaultAt::Body`], and only in a trial run of the unfolding help
    /// as [`FaultAt::Body`], of a data declaration
    /// as [`FaultAt::Body`], of a record declaration
    /// as [`FaultAt::Signature`], of an `open` (named as the group is: its first opened name)
    /// as a kernel definition with no body (`Globals::add_assumed_definition`: a rigid head that
    /// asked to. It is told only of a module that is checked from source: not of one that is
    /// at the group's first look at a row
    /// before the group's tree is made for the core
    /// body ended with holes (and no undetermined implicit) is admitted by that signature alone,
    /// changes at most the key of each group's record (`key_prefix`). Below a hole, a later group
    /// check, installed from its record or elaborated and recorded. `None`, the default, and in a print: all types, and no records.
    /// checked file of a module `X.decls`.)
    /// checked file, the refreshed copy of one whose `--@ reaches` line is out of date (of a lower step's file: none in a check that holds
    /// definition, a data type, a record type or a universe stands there, within [`crate::elab::HEAD_STEPS`] ([`ElabError::head_of`]). So two terms that convert without unfolding such a definition do not
    /// definitions are loaded that are asked for (`crate::by_need`): so the session holds a part of it.
    /// Directories of checked files that this check READS WHERE THEY LIE AND NEVER WRITES, beneath `cache`.
    /// elaborates and binds each enabled extension's module ([`NATIVE_MODULE_PREFIX`]).
    /// encoder, unless a test substitutes a wrong one
    /// end, which is the order of the reports in a check on one thread that does not go by the record of what was judged; and then, in the order of their reports, for the roots that stand as judged
    /// Every folder in which a cached file can lie, and so a temporary that an interrupted write left.
    /// exceptions listed there. `None` (the default): on the thread that calls.
    /// extension and no axiom but the project file's, no cache.
    /// extension to be had, so that a project whose file names one is refused.
    /// extra threads (0: none): when not 0, a module's record pack is saved on a thread of its own
    /// file below), and every record pack. A pack is looked for here only under `allow_holes`, where the cache's own directory has no
    /// file name that the file system refuses. The two forms lie in two
    /// folder `carried` of the cache's own directory, a PART of each other module under a plug-in's root that they mention ([`crate::carried`]),
    /// folders, and a module's name holds no `/`, so neither can be taken for the other. Whose file
    /// For a host that chooses a hint by what heads a type. Says of a definition, by its whole name, whether the host knows it. The terms that a refusal shows are unfolded at their heads until such a
    /// For a host whose generated items take many parameters. Says of an item, by its whole name, whether what is passed on to it is shown as one mark, `f ‹g..› x`, in goals,
    /// For a host whose proofs go step by step through a type of its own: the arguments that it wants. Of the terms around a refusal that were checked against a type with a wanted argument, the
    /// For a step of a build: which modules are the step's OWN. With a `cache`, the check writes, into the
    /// For how many of `most` more threads there is memory.
    /// for parts and interfaces, which are taken whoever checked them.
    /// For tests: the modules' jobs are done on the thread that checks, one by one, in an order that this number draws. And a walk's functions share no nodes.
    /// forgiven what goes by the whole of that module, if it lies in a step's output: an archive, or a directory with the folder `carried`. All that the check writes goes to the cache's own directory: a module's
    /// form"): when `Some`, a module of the graph — a file check's import, a library check's own
    /// from these. Empty: as before there were any.
    /// gather what `antt report FILE` alone shows of the file's declarations: which parameters of its `module _` blocks each definition uses ([`DeclReport::block_use`]), and the types
    /// gather what the editor reads and a batch check does not: the elaborated type at every name
    /// Given a module's whole name and whether the check was asked for it: whether the caller shows the goals of its holes. Yes for all by default, and always for the one file that a file check is of. Where not, goals
    /// had met a limit when it was checked again
    /// handed the outputs of earlier steps to read and has one place to write. Without `cache` nothing is read
    /// have two heads. The keys of records do not hold the function, so it must not change while one build runs on one cache. `None`, the default, and in antt's own front end: nothing is told.
    /// how kernel items are encoded for the cache (`crate::artifact::ItemEncoder`): antt-text's
    /// How long a module's walk runs before it asks for help.
    /// How many there are.
    /// How many threads the check may use beside its own.
    /// How much memory one more walk, and one more helper, may come to hold in a long proof.
    /// How well the term at `at` fits: the less, the better. `None`: not at all.
    /// If the caller will read them, every module that can be loaded is. Over parts that is what was carried, and [`Self::by_statement`] still leaves bodies in their files.
    /// In a run that meets no hole and no refusal, in its own groups or in a module it imports, the option
    /// in each of these that may hold the module ([`Below::may_hold`]), in order. The first file that is met is the
    /// in the small task before it, which computes the hole's computed form
    /// in the small task that computes the normal form shown for one of the declaration's holes
    /// innermost counts: the refusal holds those arguments of its type, or, where one is headed by an item or a constructor of which arguments are wanted too, those
    /// inside the core
    /// is a record pack's temporary (`crate::atomic_write`): this many bytes, the 12 of
    /// It comes at most once for a module in an attempt, also where the module's turn begins again because its text names, by a path, a
    /// It is told, and gives nothing back: the check says, counts and writes the same with it and without.
    /// items rest on, if its step stated one, in place of its reads of a part's rows and items; and one that was written over a part is
    /// its `table` afterward. If not, a module whose cached file holds when it is judged apart from the session is left UNOPENED unless
    /// kernel items admitted on trust: `crate::artifact`, TRUST) whenever one is valid for its current source and imports, and every
    /// kernel's check of it another: the stack budget of the thread the check runs on
    /// lies: a checked file and a pack that name another module are declined.
    /// likewise the checked file that is made of a module, which is named in the declaration's place
    /// likewise the file of records that is saved for a module, or for the file that is checked, which is named in the declaration's place
    /// loaded from its checked file or left unopened, nor of one that is stopped before its names are read (its text does not parse,
    /// may be only counted ([`crate::report::Goal::counted`]), which spares most of what a hole costs. A check that shows them elaborates such declarations again, but takes a file from below as it is.
    /// memory budget
    /// Milliseconds since they were made, and a while more.
    /// module elaborated from source with all declarations admitted has its artifact (re)written;
    /// module or dependency — is loaded from its artifact there (its elaboration skipped, its
    /// module that has not had its turn: it is told when that is settled. For a module that a plug-in fills it comes before the plug-in is
    /// module that its names asked for, and the names that spell that module's whole path, so that it disagrees with the real one
    /// module's checked file was written, the file is in the cache by now.
    /// module's; but in a check that holds a part, a module for which a lower step states a hash is read from these alone, if one of
    /// never unfolds), so that everything after it is elaborated and checked against it instead
    /// not a panic by itself, and of every module, whatever declaration is named: the scope check that elaborates nothing calls unused the
    /// not a panic by itself, and of every module, whatever declaration is named: the scope check that elaborates nothing forgets the last
    /// not a panic by itself: the audit of the calls that are shown is handed each call of the declaration's normal forms with its first two
    /// not a panic by itself: the core stopped before it had told anything of its run
    /// not a panic, and of every module, whatever declaration is named: wherever a module has been fetched for a path of the text, the scope check that elaborates nothing forgets
    /// not a panic, and of the whole file, whatever declaration is named: no eliminator is shown as a call
    /// not a panic: a limit is met there
    /// not a panic: the core says that its check of the terms that it filled in has broken
    /// not a panic: the incremental key's walk over this group, named by its first declared name,
    /// not a panic: the install of the group's record, its items loaded, ends as if one of them
    /// not a panic: the kernel's verdict on this function's own definition, its auxiliaries
    /// not a panic: the lines that the report shows of this auxiliary definition are
    /// not a panic: the record that is made of this group counts as not read back, as if the cache's writer and reader disagreed
    /// not a panic: this group of the checked file, named by its first declared name, reaches the
    /// not a panic: while this group is elaborated, the table row of the name `unread` is looked at
    /// number of at most 32 hex digits).
    /// occurrence ([`Checked::info`], a read-back and a print per identifier), the written
    /// of [`FirstAttempt::modules`]; a check of one file does not hand that back. It can come more than once in a call.
    /// Of a module, by its whole name and by whether the check met a file for it, here or below, valid or not (a source-only mark too): whether the check keeps records for incremental reuse, and reads those that it finds (`crate::records`). By them a later check over `cache` installs
    /// Of a module, by its whole name: whether its report is to list the calls of tactics ([`ModuleReport::tactic_calls`]). No for all by default. A checked file without the list is made
    /// of a refusal's terms. Verdicts, kinds and places are the same. The file's records are neither read nor written. Off by default.
    /// of being skipped. Its own status stays `has-holes`; the file's verdict is at best
    /// of each place: since when it is free, or [`Threads::TAKEN`]
    /// Of the one file that a file check is of, no checked file is looked for: there the second argument is `true`.
    /// or hands it back ([`Own::hands_back`]), and [`LibraryChecked::carried`] says of which modules. Such a check opens its own modules, and of
    /// others, and a host carries it in and out likewise. (Such a run also READS the other record, here and in each directory of [`CheckOptions::cache_below`]; and a run without the flag reads this one.)
    /// otherwise.
    /// out with the checked files. With the file gone, a check visits every module that it is asked for.
    /// overflowing; the step limit, so one that would not come back is refused within seconds; the
    /// paths. Off by default.
    /// printed on a budget that leaves them 1 MiB of stack (the definition by its kernel name)
    /// probed), so a declaration that recurses deeper is refused with `ResourceLimit` instead of
    /// reading or writing (the default).
    /// refusals and notes ([`antt_text::copy::Copier::folding_what_is_passed_on`]). Asked of a variable's name, which has no dot, it says whether `g.a.b` counts as `g.a` does. Such a print does not read back: that is the host's choice, and it owes its
    /// report, and `verdict` is [`ModuleReport::verdict`]: the module's on its own, whatever became of what it imports. (One exception: of a
    /// resolution table, and the retained tokens and syntax tree — on for the language server
    /// root that was not loaded, [`check_project`] fills the library in afterward, and here it is `None`.) If `origin` says that the
    /// say). One that is visited and stops at a `use` line has begun.
    /// scope checker might leave it; the entry's own checks then refuse it
    /// session can be had for the roots (the project's file names a native extension that the host has not), each root is told, as stopped.
    /// session carries the set from the start (`Globals::with_natives`) as part of its identity, and
    /// session's entry with a mention of a global moved past the session's rows, as a bug in the
    /// signatures of the file, the prelude and the imports that its names lead into ([`Checked::signatures`]), the
    /// systems that we run on allow file names of at most 255 bytes, and the longest name made here
    /// Tells whoever listens ([`CheckOptions::progress`]).
    /// Tells whoever listens that the turns of these modules are over, in their order ([`Event::Done`]). `more`: how many are expected after them.
    /// that looks at the holed definition or a user of it, or shares a name with one, can fare
    /// The accepted axioms, but for those of a built-in module that don't lie under `entry`, each with the libraries that its statement can reach. Of adjacent axioms of one library, only the first stays, unless just one of them lies under `entry`.
    /// The axioms that the check accepts. What it was asked for is refused where it declares or rests on another
    /// The check starts over ([`LibraryChecked::first_attempt`]): every module is told again. What was told before is
    /// The declarations of `module` begin to be checked from source: each group is elaborated, or installed from the cache's records.
    /// the directory (created on first write)
    /// The fault that the test has planted on this thread, if it has ([`with_planted_fault`]).
    /// The kernel that decides. `None` (the default): the judge, whose word alone [`kernel::is_clean`] takes. The cache serves a check with what was made under the same name, but
    /// the last name that it read as a path, so that an edge comes and goes and the module's readings do not settle
    /// the limits every kernel task of the check opens with (antt-terms `store::Limits`;
    /// The longest module name, in bytes, that is written out in a cached file's name. The file
    /// the native extensions enabled for this check, selected by the host from its registry. The
    /// The number of a place that was free and is now taken.
    /// the one file a file check is OF is always elaborated. `None`: no
    /// the others what it needs. A step that hands on statements alone calls no module its own, and shows what it checks. `None`: nothing is written.
    /// the proofs inside the term are computed too, as under `antt nf --proofs`
    /// The refusals, probes and open blanks of the one file that a file check is of get no words that cost further work: no trial runs, no computed sides, nor what a host asks
    /// the run elaborates or asks something after it. Under `record_info` all is opened (over parts, what a module that is checked reaches), except in an editor's analysis of one text over a cache and in a print; under `allow_holes`, every module whose file states a hole or that reaches one. Of a module that such a run opens after all, the
    /// The same for work that only reads files ahead. An editor's session over a cache has that one's threads for it, and so has one that prints for a name.
    /// the same, at a limit, and the core says so
    /// The terms that are shown of the one file that a file check is of, or of a module that is printed, write their implicit and instance arguments, their levels and the types of their
    /// The turn of `module` is over. It comes once for each module in an attempt, a module after those that it imports: for the modules that the attempt visits as their turns
    /// the two found the module's source.
    /// the unchanged groups of an edited module. Yes for all by default. A host can say no where it throws the directory away, or where an edit leaves few groups as they were. Verdicts, steps, checked files and parts stay the same;
    /// the value store's budget) — elaborating a declaration is one task, the
    /// the whole name of the item or constructor
    /// The words of the command `antt`: `"native-extensions" in the project file`, `--allow-native-ext`.
    /// them has a file. It is judged, and then trusted, as a file of the cache's own directory is, by the same code, but for
    /// these alone, whatever the project file names
    /// These options for a session over `project`: its native extensions enabled beside these ([`natives_of`]), and its axioms accepted.
    /// These options, with a listener from which `module`'s events are hidden, and `module` left out of `to_come`.
    /// these that may hold `Prim`, is no archive, and has `records/built-in`, which a check with nothing below writes. For a step of a build, which is
    /// Those of `axioms` that are not named. (Asked of what [`AcceptedAxioms::over`] gave.)
    /// Those that the project file names ([`crate::project::Project::axioms`]), and these. The default, with none of these.
    /// Under a limit on address space or data there are no more `jobs` than have room for their stacks ([`antt_text::Pool::new`]). `left`: how many bytes the process may still take, if that is known (`antt_meter::left`).
    /// usable one of the module. Except under `record_info`, the built-in modules are loaded from the first of
    /// users a way to the long form. A refusal's term holds the whole call as data. `None`, the default, and in antt's own front end: nothing is folded.
    /// users are skipped (`DependsOnUnadmitted`).
    /// very leaves of the header's `use` lines that it has used, so that it disagrees with the real one
    /// What a session over `project` accepts.
    /// what is said after the names of the extensions of the host's own set
    /// what is said after the names of the extensions that the project names
    /// what parts bring ([`crate::carried`]): in a check that holds a part it is held to a hash of all that its
    /// What the libraries that plug-ins make pass on ([`crate::passes`]). They are searched only for an item that no module which the text reaches passes on.
    /// when a job last stood idle for want of memory, and about how long jobs have done so in all
    /// when one was last wanted in vain
    /// when that was last asked, and what it said
    /// where a part of that name is read from its bytes
    /// Where a run without `--allow-holes` keeps its file of the module `name` while the file at [`Cache::path_of`] is one that only runs under the flag can take.
    /// Where checked-module artifacts live (`crate::artifact`; docs/packaging.md §4 "first
    /// Where modules are walked side by side ([`CheckOptions::places`]), several can have begun at one time, ahead of their turns.
    /// Where the checked file of the module `name` lies: `<dir>/<library>.<module>.oantt`, or
    /// where the group first puts an item
    /// Where the record of what runs under `--allow-holes` have judged lies: `<dir>/judged-with-holes`. It is to such runs what [`Cache::judged_path`] is to the
    /// Where the record of what was judged lies (docs/packaging.md §4.3a): `<dir>/judged`. A host that gives each run a directory of its own carries this file in and
    /// Where the record pack of the module `name` lies (`crate::records`):
    /// where the row of a name `breaks` is looked at
    /// where what the run found is put into words
    /// where what the run found is told, and only if types are recorded for the editor
    /// Whether [`Places::take`] has lately found none free, or memory is short.
    /// Whether groups may be installed from records, and leave records.
    /// Whether one has been free for a while, and memory is not short.
    /// Whether the bodies of a module for which all wait may go before other modules' jobs, though no place is idle.
    /// Whether the caller of [`check_modules`], [`check_library`], [`check_path`] or their kin will read [`LibraryChecked::globals`] or
    /// Whether the check loads all that it can.
    /// Whether the module of that name gets a checked file and records. Say no only of one at which no file below looks: such a file could not be held to it, and would be refused.
    /// whether the project's interfaces are taken, and the outputs of steps in `cache_below` as interfaces
    /// Whether there is memory for one more walk through a module beside `_walks` others.
    /// Whether there is memory to read files before they are needed.
    /// Whether, of an abstract definition that is loaded so, the body is left in its file until a group can unfold it. On by default.
    /// while a host's group is printed, after its admission ([`crate::print`])
    /// while the items of the group's record are loaded in place of elaborating it
    /// while the next module is checked ([`PackSaver`]), and texts are read ahead on this thread and up to seven more
    /// Whom the check tells, while it runs, what has become of each module that it has come to ([`Progress`], [`Event`]).
    /// With `record_info`, in a print: the types at names also in their computed forms ([`crate::print::Typed::here_computed`]). Each costs a small task.
    /// With `record_info`: a term of the text whose normal form is put among [`Checked::info`] ([`crate::ide::Surface::normal_form`]).
    /// with `record_info`: print each of those types whole, and not up to the display's cap, within
    /// With `record_info`: types are recorded only for what lies inside this stretch of the text, each with its computed form. A group that does not touch it goes as in a
    /// With two or more, modules and bodies are checked side by side on threads (docs/parallelism.md). What is said and written is what one thread says and writes, but for the
    /// Words that name no flag and no file: `by the project's "native-extensions"`, `by the program that runs antt`.
    /// §5.7): a definition whose SIGNATURE elaborated hole-free and meta-free but whose
    [(by_project, &by.project), (by_host, &by.host)]
    ALimitAt(antt_tree::looks::Door, antt_values::Limit),
    all.extend(named.names().into_iter().filter(|n| !host.contains(n)));
    all: Vec<A>,
    ALook,
    At(antt_tree::looks::Door),
    AuxiliaryLines,
    AWrongCallShown,
    began: std::time::Instant,
    Begun { module: &'r str },
    Body,
    by: &Enablers,
    ComputedForm,
    const A_BODY: u64 = 1 << 30;
    const A_WALK: u64 = 256 << 20;
    const A_WHILE: u64 = 20;
    const TAKEN: u64 = u64::MAX / 2;
    Data,
    Decoding,
    Done {
    Door,
    FileNotReadBack,
    FIRED.set(false);
    fn a_job_is_held_back(&self) {
    fn alone_for(&self) -> std::time::Duration {
    fn default() -> AcceptedAxioms {
    fn default() -> TestFault {
    fn default() -> TestFault {
    fn draws(&self) -> Option<u64> {
    fn drop(&mut self) {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
    fn give_back(&self, place: usize) {
    fn give_back(&self, place: usize);
    fn have_room_beside(&self, _walks: usize) -> bool {
    fn have_room_beside(&self, walks: usize) -> bool {
    fn have_room_to_fetch(&self) -> bool {
    fn have_room_to_fetch(&self) -> bool {
    fn jobs(&self) -> usize {
    fn jobs(&self) -> usize;
    fn left(&self) -> u64 {
    fn lend_to_bodies(&self) -> bool {
    fn lend_to_bodies(&self) -> bool {
    fn now(&self) -> u64 {
    fn one_is_idle(&self) -> bool {
    fn one_is_idle(&self) -> bool;
    fn one_is_wanted(&self) -> bool {
    fn one_is_wanted(&self) -> bool;
    fn over(&self, project: Option<&crate::project::Project>) -> AcceptedAxioms {
    fn room_for(&self, most: usize) -> usize {
    fn room_for(&self, most: usize) -> usize {
    fn take(&self) -> Option<usize> {
    fn take(&self) -> Option<usize>;
    free_since: Vec<AtomicU64>,
    FromTheEnd(usize),
    FromTheStart(usize),
    held_back: [AtomicU64; 2],
    helpers: usize,
    Holding,
    host: antt_terms::native::NativeSet,
    host: antt_terms::native::NativeSet,
    if let Some(name) = (project.native_extensions.iter()).find(|n| registry.get(n).is_none()) {
    impl Drop for Restore {
    Install,
    InstallLimit,
    KeyOutOfStack,
    last_left: [AtomicU64; 2],
    left: Box<dyn Fn() -> Option<u64> + Send + Sync>,
    lend: bool,
    let (by_host, by_project): (Vec<&str>, Vec<&str>) =
    let (project, root) = resolve.project()?;
    let (registry, key) = (host.registry(), crate::project::NATIVE_EXTENSIONS);
    let _restore = Restore(PLANTED.replace(Some(fault)));
    let bad = |what: String| format!("{}: \"{key}\" {what}", project.file.display());
    let built = (text.plugin.as_ref()).and_then(|it| it.built.as_deref());
    let each = all.len().div_ceil(helpers.min(7) + 1).max(8);
    let in_words = |e: E| match e {
    let mut all = all.into_iter().peekable();
    let mut all = host.names();
    let mut shares = Vec::new();
    let named = (registry.select(&project.native_extensions.join(","))).map_err(in_words)?;
    let said = built.map_or(0, |it| it.work.min(u32::MAX as usize));
    let Some(project) = project.filter(|p| !p.native_extensions.is_empty()) else {
    let text = &graph.mods[k].text;
    let unknown = |name: &str| match registry.names() {
    let work = |share: &std::sync::Mutex<Vec<A>>| -> Vec<B> {
    Lowering,
    names: &[&'static str],
    NamesAloneForget,
    NamesAloneMiscall,
    NamesAloneWavers,
    NoCallShown,
    NormalForm,
    Once,
    Only(Vec<String>),
    Open,
    PackNotReadBack,
    Printing,
    project: Option<&crate::project::Project>,
    pub abstract_definitions: bool,
    pub allow_holes: bool,
    pub axioms: AcceptedAxioms,
    pub by_statement: bool,
    pub cache: Option<Cache>,
    pub cache_below: Vec<Below>,
    pub carry: Option<Own>,
    pub chosen: Span,
    pub computed_types: bool,
    pub const LONGEST_NAME_SPELLED: usize = 128;
    pub dir: std::path::PathBuf,
    pub fn folders(&self) -> [std::path::PathBuf; 8] {
    pub fn judged_path(&self) -> std::path::PathBuf {
    pub fn judged_with_holes_path(&self) -> std::path::PathBuf {
    pub fn lending(self) -> Threads {
    pub fn new(jobs: usize, left: impl Fn() -> Option<u64> + Send + Sync + 'static) -> Threads {
    pub fn of_a_host() -> Enablers {
    pub fn of_antt() -> Enablers {
    pub fn on(stack: antt_terms::StackBudget) -> CheckOptions {
    pub fn path_of(&self, name: &str) -> std::path::PathBuf {
    pub fn records_path_of(&self, name: &str) -> std::path::PathBuf {
    pub fn to(hears: impl Fn(Event<'_>) + Send + Sync + 'static) -> Progress {
    pub fn under(limits: antt_terms::store::Limits) -> CheckOptions {
    pub folds: Option<fn(&str) -> bool>,
    pub for_a_report: bool,
    pub heads: Option<fn(&str) -> bool>,
    pub host: String,
    pub how: Computing,
    pub implicits_shown: bool,
    pub interfaces: crate::interface::Taken,
    pub item_encoder: crate::artifact::ItemEncoder,
    pub keeps_files: fn(&str) -> bool,
    pub keeps_records: fn(&str, bool) -> bool,
    pub kernel: Option<kernel::Given>,
    pub limits: antt_terms::store::Limits,
    pub lists_tactics: fn(&str) -> bool,
    pub natives: antt_terms::native::NativeSet,
    pub no_advice: bool,
    pub normal_form_of: Option<TermAsked>,
    pub of: String,
    pub parts_of_the_goal: Vec<WantedArgument>,
    pub passes: Vec<crate::passes::Table>,
    pub place: ArgumentPlace,
    pub places: Option<std::sync::Arc<dyn Places>>,
    pub progress: Option<Progress>,
    pub project: String,
    pub proofs: bool,
    pub record_info: bool,
    pub session_wanted: bool,
    pub shows_goals: fn(&str, bool) -> bool,
    pub threads: usize,
    pub tokens: Span,
    pub types_within: Option<Span>,
    pub whole_types: Option<crate::report::WholeTypes>,
    pub(crate) at: FaultAt,
    pub(crate) declaration: String,
    pub(crate) fn rank(&self, at: Span) -> Option<i64> {
    pub(crate) fn second_place_of(&self, name: &str) -> std::path::PathBuf {
    pub(super) fn file_in(
    pub(super) fn has_records(&self) -> bool {
    pub(super) fn helpers(self, opts: &CheckOptions) -> usize {
    pub(super) fn lacks(&self, mut axioms: Vec<RestedOn>) -> Vec<RestedOn> {
    pub(super) fn named(self) -> Option<&'c str> {
    pub(super) fn opens_all(self, opts: &CheckOptions) -> bool {
    pub(super) fn over(
    pub(super) fn places(self, opts: &CheckOptions) -> Option<std::sync::Arc<dyn Places>> {
    pub(super) fn places_to_read(self, opts: &CheckOptions) -> Option<std::sync::Arc<dyn Places>> {
    pub(super) fn tell(&self, event: Event<'_>) {
    pub(super) fn tell_of(&self, reports: &[ModuleReport], more: usize) {
    pub(super) fn telling_nothing_of(&self, module: &str) -> CheckOptions {
    pub(super) fn with_their_reach(
    pub(super) fn writes_an_interface(&self) -> bool {
    Record,
    Recording,
    RecordNotReadBack,
    registry.select(&all.join(",")).map_err(in_words)
    run()
    Signature,
    Some(&project.libraries[root?].name)
    SpoiledGroup,
    stale[k].then(|| 2000 + text.src.len() + said)
    StartsOver,
    std::thread::scope(|s| {
    struct Restore(Option<Fault>);
    Telling,
    TellingAtALimit,
    TheProjectsAnd(Vec<String>),
    Trial,
    UnrecordedRead,
    use antt_terms::native::NativeSelectError as E;
    wanted: AtomicU64,
    while all.peek().is_some() {
    Worded,
    Wording,
    work: impl Fn(A) -> B + Sync,
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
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
    },
    };
    };
    };
    };
#[cfg(test)]
#[cfg(test)]
#[cfg_attr(not(test), allow(dead_code))]
#[derive(Clone)]
#[derive(Clone)]
#[derive(Clone, Copy, Debug)]
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[derive(Clone, Debug)]
#[derive(Clone, Debug)]
#[derive(Clone, Debug, PartialEq, Eq)]
#[derive(Clone, Debug, PartialEq, Eq)]
#[derive(Clone, Debug, PartialEq, Eq)]
#[derive(Clone, Debug, PartialEq, Eq)]
#[derive(Default)]
) -> Result<antt_terms::native::NativeSet, String> {
) -> String {
) -> Vec<B> {
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! The options of a check, its cache directory, its listeners and its places for threads.
///
///
///
///
///
///
///
/// ([`crate::plugin::BuiltModule::work`]), cut down so that no chain's sum overflows.
/// ([`Modules::project`]), so that no host can forget to. A host asks it too where it wants the refusal before
/// [`check_project`] and their kin, [`print_modules`], and, of the modules that are imported, a check of one file and
/// [`CheckOptions::normal_form_of`]. The term is the largest in `chosen` that holds `tokens`, or else the smallest that holds them.
/// [`DeclReport::reused`]. One session over a directory that is new and empty finds nothing there
/// [`entry::Entry::open`]. Of the file that a check of one file is of, nothing is told: the
/// [`Places`] that go by the clock and by the memory that is left.
/// `--allow-native-ext`) and those that the project file names ([`crate::project::Project::native_extensions`]).
/// `check_file_with_fault` take one, and [`with_planted_fault`] gives one to the roads that take none; they and this
/// `run`, with `fault` given to every session that is begun on this thread meanwhile and is handed no fault of its own: so
/// `work` of each of `all`, in their order, on this thread and on some of `helpers` more, which have ended when it returns. (At most 8 threads, with 8 things each at least: the work is short.)
/// A check takes the modules one after another, each after those that it imports: that is a module's TURN. In it the module is loaded
/// A CHECK THAT GIVES NO ANSWER. A check can end with no reports after it has told of modules: it unwinds (a limit that is met while no
/// A module's two hashes ([`SoFar::table_hash`]): of its `pub` rows, and of its whole table.
/// A row of [`CheckOptions::parts_of_the_goal`]: an argument of an item or a constructor.
/// also to those of the roads that take none, which are the editor's, the fillings', a host's entry and the built-ins.
/// anything is checked, or the set to print.
/// call's answer is its report.
/// check had written to the cache by then are whole. What other threads have begun is waited for.
/// declaration is being checked, a bug, the listener's own panic), or its second attempt is refused its session ([`SessionRefused`]). What was told
/// declaration's elaboration panics at the named place. `check_with_fault` and
/// Every function of this crate that opens a session asks this itself of the project that its resolver gives
/// For this crate's tests of what the session does when antt's own invariant breaks: the named
/// from its checked file, left unopened over that file, checked from source, or stopped, and at its end the module's report is made.
/// happens. Every function of this crate that takes [`CheckOptions`] and comes to modules tells: [`check_modules`], [`check_library`],
/// hashes that this session holds for the modules looked at, or else export sets as recorded and every recorded
/// host's registry and is named once, and what a named extension requires is named too. `Err` says in words what
/// How far a normal form is computed. The default: as far as a check computes at the term's place, but for the proofs inside the term.
/// How many threads may work at once, and whether one is free ([`CheckOptions::places`]). [`Threads`] are those of the `antt` binary.
/// In what words a reader is told who enabled a native extension ([`enabled_by`]). The command `antt` has a flag for it and reads the
/// is wrong with it. So a host that has no extensions built in refuses a project that names one, and does not ignore the key.
/// no step and no declaration's time is counted while it runs. It is in no key of the cache. So verdicts, reports, steps and
/// Nothing is promised of a call from inside it that opens a session of this crate's. It must be `Send` and `Sync` so that the
/// options stay so, and not because another thread calls it.
/// project from a file. A program that embeds antt may have neither: it gives words of its own, or takes those that name neither.
/// read of other modules unchanged. So are the items of a declaration group installed from the
/// record pack of a module ELABORATED this run: the checked file, or an import or project module
/// rule: digest intact, this build's kernel id, the current source's hash, and lines naming the content
/// session says what it took so: `Globals::trust_report`, [`ModuleOrigin::Artifact`],
/// struct exist only in the crate's own test build: no flag, no environment variable.
/// that the artifact records, with no kernel check. Valid is docs/packaging.md §4.3a "Loading"'s
/// That thread waits until it returns. Modules that are being walked on other threads ([`CheckOptions::places`]) go on meanwhile.
/// The artifact cache a check reads and writes ([`CheckOptions::cache`]).
/// the cache's files are the same with it and without.
/// The file's list is held to the flag's rules by itself: every name is an extension of the
/// The folder of [`Cache::second_place_of`].
/// The module name that [`check_file`] and [`check_file_with`] give the text that they check.
/// The name of the session's own library, if it has one.
/// The native extensions of a check of `project`: those that the host enabled (`host`: for `antt`, the flag
/// The places in a declaration's elaboration where a test's `Fault` can be put.
/// then stands for nothing.
/// those of [`Enablers::of_antt`]: `list: "native-extensions" in the project file; nat: --allow-native-ext`.
/// Threads that are joined when this is dropped, which raises a helper's panic unless this thread unwinds. A handle that is dropped detaches its thread, which is avoided here.
/// to take.
/// What a caller of [`check_file_with`] wants beyond the verdicts.
/// What a check tells while it runs ([`Progress`]). After the last [`Event::StartsOver`], all but `to_come` is final: it is what the check's answer says too.
/// What carries a test's `Fault` to the session: nothing at all outside the crate's test build.
/// What elaborating the module `k` weighs in [`to_come::ToCome`], if it is `stale`: a constant, its text's length, and what its plug-in says
/// WHAT IS THE CALLER'S OWN AFFAIR. A panic in it is not caught: it unwinds out of the check, to the caller. The files that the
/// WHAT IT CANNOT DO. It is handed shared references and gives nothing back. It is called while its thread checks no declaration, so
/// WHAT IT HOLDS IS TRUSTED (`crate::artifact`, TRUST; docs/packaging.md
/// Where an argument stands among those that are given, counted from 0. Implicit ones count; of a constructor, its fields alone.
/// WHERE IT IS CALLED. On the thread that called the check, and so never twice at once, with however many jobs the check runs.
/// Which axioms a check accepts, by their whole names ([`RestedOn::whole_name`]).
/// Which of the enabled extensions `names` the project enabled, and which the host did (`host`: its own set), in `by`'s words. In
/// Whom a check tells of its progress ([`CheckOptions::progress`]): a function of the caller's, which is handed each [`Event`] as it
/// whose artifact was not valid. What a module elaborated from source ELABORATES is checked. The
/// §4.3a). The kernel items of a module loaded from a VALID artifact are admitted on the verdicts
const WITHOUT_HOLES: &str = "without-holes";
impl AcceptedAxioms {
impl Cache {
impl CheckOptions {
impl Default for AcceptedAxioms {
impl Default for TestFault {
impl Drop for Helpers<'_> {
impl Enablers {
impl Places for Threads {
impl Progress {
impl std::fmt::Debug for dyn Places {
impl std::fmt::Debug for Progress {
impl TermAsked {
impl Threads {
impl<'c> Road<'c> {
pub const TEXT_MODULE: &str = "scratch.T";
pub enum AcceptedAxioms {
pub enum ArgumentPlace {
pub enum Event<'r> {
pub fn enabled_by(
pub fn natives_of(
pub struct Cache {
pub struct CheckOptions {
pub struct Computing {
pub struct Enablers {
pub struct Progress(std::sync::Arc<dyn Fn(Event<'_>) + Send + Sync>);
pub struct TermAsked {
pub struct Threads {
pub struct WantedArgument {
pub trait Places: Send + Sync {
pub(crate) enum FaultAt {
pub(crate) fn with_planted_fault<R>(fault: Fault, run: impl FnOnce() -> R) -> R {
pub(crate) struct Fault {
pub(crate) struct Helpers<'s>(pub Vec<std::thread::ScopedJoinHandle<'s, ()>>);
pub(crate) struct TestFault(#[cfg(test)] pub(super) Option<Fault>);
pub(super) fn own_library<'r>(resolve: &'r Resolve<'_>) -> Option<&'r str> {
pub(super) fn side_by_side<A: Send, B: Send>(
pub(super) fn work_of(graph: &DepGraph, stale: &[bool], k: usize) -> Option<usize> {
pub(super) type ViewHashes = [std::cell::OnceCell<String>; 2];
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
