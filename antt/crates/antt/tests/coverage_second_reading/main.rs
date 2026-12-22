



























                                e.kind.name(),
                                e.message.finding().chars().take(200).collect(),
                            "no other clause takes the case over: an empty argument excuses it"
                            ),
                            *tree.struck_undecided.entry(why).or_default() += 1;
                            clause: f.clauses[k].span,
                            counted.lock().unwrap()[k].add(tree);
                            counted.lock().unwrap()[k].panicked.push(what);
                            function: module.text.toks.span(f.name),
                            more
                            None => (report.status.name().to_string(), String::new()),
                            owner: module.text.toks.span(f.owner),
                            place: format!("{place}, clause {}: {how}", k + 1),
                            return;
                            Some(e) => (
                            Vec::new()
                        "{}: left out, antt reports MissingCases, and the second reading finds the rest covering",
                        (0, _) => "the clause reached no case in the first place",
                        (_, false) => "another clause takes the case over",
                        (_, true) => {
                        .push(format!("{} (antt then: {said}: {words})", spare.place));
                        _ => spares.push(Spare {
                        antt_terms::with_large_stack(move |stack| run(job, &root, each, stack))
                        continue;
                        continue;
                        Err(_) => {
                        if next.is_none() && queue.1 == 0 {
                        let mut queue = queue.lock().unwrap();
                        let next = queue.0.pop_front();
                        match report.errors.iter().find(missing).or(report.errors.first()) {
                        next
                        Ok((tree, more)) => {
                        others.all(|(_, c)| leaves(&struck.reached, c) == leaves(&reached, c));
                        path,
                        queue.1 += usize::from(next.is_some());
                        Some(Verdict::Missing(_)) => tree.struck_missing += 1,
                        Some(Verdict::Undecided(why)) => {
                        spare.place
                        spares: vec![spare],
                        src,
                        std::thread::sleep(std::time::Duration::from_millis(20));
                        tree.struck_covered_with_antt.push(spare.place);
                        |all: &[TmRef], c: &Clause| all.iter().filter(|b| **b == c.body).count();
                        }
                        }
                        }
                        }
                        }
                        }
                        }),
                    "",
                    "library {} of {}",
                    &checked.decls,
                    &m.decls,
                    &m.name,
                    &reader,
                    &reader,
                    ));
                    ..*s
                    .any(|s| s.clause.start as usize <= at && at < s.clause.end as usize);
                    .iter()
                    // (it may only be waiting on another function struck in the same text)
                    // why the rest may still cover: by the leaves that each clause reaches
                    _ => text.extend(std::iter::repeat_n(' ', c.len_utf8())),
                    _ if !out || c == '\n' => text.push(c),
                    checked.stopped.is_some(),
                    let (path, src) = (path.clone(), src.clone());
                    let (root, what) = (trees[k].clone(), job.shown());
                    let done = std::panic::catch_unwind(std::panic::AssertUnwindSafe(move || {
                    let how = match (leaves(&reached, &f.clauses[k]), same) {
                    let leaves =
                    let more = match done {
                    let mut others = f.clauses.iter().enumerate().filter(|(i, _)| *i != k);
                    let mut queue = queue.lock().unwrap();
                    let next = {
                    let same =
                    let Some((k, job)) = next else {
                    let struck = f.readings(&reader.prog, &fixed, Some(k));
                    m.path.as_deref(),
                    m.stopped.is_some(),
                    match struck.clauses.map(|r| r.verdict) {
                    module,
                    module: Option<&Module>,
                    more.push(Job::Without {
                    name: &str,
                    None => ("no report of it".to_string(), String::new()),
                    path: Option<&Path>,
                    place: String::new(),
                    project.file.display()
                    project.libraries[*k].name,
                    queue.0.extend(more.into_iter().map(|job| (k, job)));
                    queue.1 -= 1;
                    reports: &[DeclReport]| {
                    Some(&module),
                    Some(&path),
                    Some(report) => {
                    Some(report) if report.status == Status::Admitted => {
                    stopped: bool,
                    tree.clauses.red.push(format!(
                    tree.stopped.push(format!("{shown}: {why}"));
                    tree.struck_covered
                    }
                    }
                    }
                    }));
                    });
                    };
                    };
                    };
                    };
                "\n      undecided {n}: {} (e.g. {example})",
                "elims_outside_functions_with_clauses": self.elims_elsewhere,
                "found_missing": self.struck_missing,
                "functions_without_a_report": self.unreported.len(),
                "groups_only_the_reading_could_not_scope": self.unscoped.len(),
                "still_covered_and_antt_admits": self.struck_covered_with_antt.len(),
                "still_covered_otherwise": self.struck_covered.len(),
                "texts_antt_stopped_on": self.antt_stopped,
                "texts_only_the_reading_stopped_on": self.stopped.len(),
                "undecided": undecided,
                "{place}, the elim in line {}",
                "{place}: antt admits it, and the second reading finds nothing for: {row}"
                "{place}: antt reports MissingCases, and the second reading finds every case covered"
                && g.name != f.name
                && within(f.extent(), g.extent())
                && within(g.extent(), e.span)
                )
                );
                );
                .extend(each.then(|| both(&place, &reading, report, antt)));
                .extend(each.then(|| both(&place, &reading, report, of_clauses)));
                .into_iter()
                .map(|s| format!("{} (antt not asked)", s.place)),
                .unwrap_or_else(|e| panic!("{}: {e}", path.display()));
                .unwrap_or_else(|e| panic!("{}: {e}", project.file.display()));
                _ => queue.push_back((k, job)),
                before.lines().count().max(1)
                caught.extend(internal::in_checked(&shown(&path), &checked));
                for k in 0..f.clauses.len() {
                format!(
                if let (Some(why), false) = (&module.stopped, stopped) {
                if together {
                Job::Library(..) => queue.push_front((k, job)),
                jobs.push(Job::Library(project.clone(), k));
                let (module, _) = reader.text(&name, src, &mut *resolve);
                let (said, words) = match reports.iter().find(|d| within(d.span, spare.owner)) {
                let _ = reader.module(&m.name, &mut resolve);
                let checked = session::check_path(&path, &src, opts);
                let missing = |e: &&ElabError| e.kind == ElabErrorKind::MissingCases;
                let module = reader.modules.get(&m.name);
                let out = spares
                let spares = compare_text(&mut tree, reader, &shown, module, reports, each);
                loop {
                match c {
                more.extend(ask_antt(path, &module.text.src, spares, &mut tree));
                roots.push(src);
                round.push(Spare {
                self.agreed_covered += 1;
                self.agreed_missing += 1;
                self.by_patterns += agreed;
                self.by_patterns += agreed;
                self.undecided.entry(why).or_insert((0, place.to_string())).0 += 1;
                text(
                text(
                why.words()
                }
                }
                }
                }
                }
                } else if said == ElabErrorKind::MissingCases.name() {
                } else {
                });
                };
            ""
            ", some column's data type read off its patterns"
            "a_clause_left_out": {
            "agreed_covered": self.agreed_covered,
            "agreed_missing": self.agreed_missing,
            "by_patterns": self.by_patterns,
            "COVERAGE {tree}: {}\n  and {}\n  not read: {} text(s) antt stopped on, {} text(s) only this reading stopped on, {} group(s) only it could not read, {} function(s) without a report, {} elim expression(s) outside functions with clauses\n  a clause left out: {} time(s) found missing, {} undecided, {} still covered and antt admits it so too, {} still covered otherwise",
            "EACH {place}: the reading: {read}{by}; antt: {}{first}; {compared}",
            "elims": self.elims.json(),
            "functions": self.clauses.json(),
            "not_compared": self.not_compared,
            "not_read": {
            "only_variables": self.only_variables,
            "read": self.read,
            "red": self.red.len(),
            "undecided": undecided,
            "{shown}: {told} such error(s), {placed} laid to something"
            "{} {what}: {} agreed covered ({} with variables only), {} agreed missing (in {} of the agreed some column's data type was read off its patterns), {} not compared, {undecided} undecided, {} RED",
            (_, Verdict::Undecided(why)) => {
            (Antt::Admits, Verdict::Covered) => {
            (Antt::Admits, Verdict::Missing(row)) => self.red.push(format!(
            (Antt::MissingCases, Verdict::Covered) => self.red.push(format!(
            (Antt::MissingCases, Verdict::Missing(_)) => {
            (Antt::Otherwise, _) => self.not_compared += 1,
            (None, false) => tree.stopped.push(format!("{shown}: could not be read")),
            (None, true) => {}
            (Some(module), _) => {
            )),
            )),
            ));
            );
            *self.struck_undecided.entry(why).or_default() += n;
            .collect()
            .collect();
            .collect();
            .display()
            .expect("nat is offered"),
            .extend(other.struck_covered_with_antt);
            .filter(|t| !t.is_empty())
            .filter_map(|v| v.first())
            .into_iter()
            .map(PathBuf::from)
            .map(|(why, (n, _))| (format!("{why:?}"), (*n).into()))
            .map(|(why, n)| (format!("{why:?}"), (*n).into()))
            .select("nat")
            .strip_prefix(&repo)
            .to_string();
            .unwrap_or(tree)
            // (a text that is no module of a library, as one of port/cubical/overrides is: antt checks none of it, so
            // (blanked, not cut, so that everything else stays where antt's reports place it)
            // there is nothing to hold a reading against)
            // would the reading have noticed? each clause left out in turn
            Antt::Admits => "compared as admitted",
            Antt::MissingCases => "compared as MissingCases",
            Antt::Otherwise => "not compared (antt refused the declaration, but not over this)",
            caught.extend(internal::in_modules(checked.own_modules()));
            compared += counts.clauses.compared();
            continue;
            continue;
            eprintln!("COVERAGE still covered, and admitted by antt, without {place}");
            first
            for (at, c) in src.char_indices() {
            for m in checked.own_modules() {
            for spare in spares {
            format!(", first error {}", e.kind.name())
            g.owner == f.owner
            if agreed && !f.only_variables() && f.clauses.len() > 1 {
            if first {
            if let Ok((name, mut resolve)) = session::resolver_for(&path, stack) {
            if src.starts_with(canon(tree)) && !roots.contains(&src) {
            Job::File(path) => path.display().to_string(),
            Job::Library(project, k) => {
            Job::Without { path, .. } => format!("{} less some clauses", path.display()),
            jobs.push(Job::File(file));
            let agreed = of_clauses == Antt::Admits && matches!(reading.verdict, Verdict::Covered);
            let before = &module.text.src[..f.home.ast.span(node).start as usize];
            let checked = session::check_library(&project, library, opts)
            let first = !round.iter().any(|r: &Spare| r.function == s.function);
            let mut resolve = ProjectModules::new(project, library);
            let mut text = String::with_capacity(src.len());
            let place = format!(
            let reports = session::check_path(&path, &text, opts).decls;
            let src = canon(library.src().expect("a library of files"));
            let src = std::fs::read_to_string(&path)
            let stack = antt_terms::StackBudget::UNLIMITED;
            let together = spares.len() > 1;
            line.push_str(&format!(
            lines.push_str(&format!("\n      e.g. {first}"));
            lines.push_str(&format!("\n      then undecided {n}: {}", why.words()));
            match job {
            None => clauses = Antt::MissingCases,
            out.push(p)
            path: path.to_path_buf(),
            report.status.name()
            scope.spawn(|| {
            self.agreed_covered,
            self.agreed_missing,
            self.antt_stopped,
            self.by_patterns,
            self.clauses.line("function(s) by clauses"),
            self.elims.line("elim expression(s)"),
            self.elims_elsewhere,
            self.not_compared,
            self.only_variables,
            self.read,
            self.red.len(),
            self.stopped.len(),
            self.struck_covered.len(),
            self.struck_covered_with_antt.len(),
            self.struck_missing,
            self.struck_undecided.values().sum::<usize>(),
            self.undecided.entry(why).or_insert((0, example)).0 += n;
            self.unreported.len(),
            self.unscoped.len(),
            Some(k) => elims[k] = Antt::MissingCases,
            spares
            spares: first,
            src: src.to_string(),
            tree.clauses.compare(&place, of_clauses, reading);
            tree.clauses.only_variables += usize::from(agreed && f.only_variables());
            tree.each
            tree.each
            tree.elims.compare(&place, antt, reading);
            tree.unreported.push(place);
            tree.unscoped.push(format!("{shown}: {name} ({why})"));
            Verdict::Covered => "covered".to_string(),
            Verdict::Missing(row) => format!("MISSING {row}"),
            Verdict::Undecided(why) => format!("undecided ({})", why.words()),
            walk(&p, out)
            }
            }
            }
            }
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
            },
            },
        "a fault of this test, not of antt: in these texts it could not tell which function or elim expression some MissingCases error of antt's is about, so that error went uncompared (see antt_says): {:#?}",
        "bench",
        "fixtures/surface/accept",
        "fixtures/surface/reject",
        "lib",
        "no function by clauses was read: the test refuses to pass vacuously"
        "only {compared} functions with a constructor or tuple pattern, of the repository's own trees, were compared with antt's verdict: this reading has lost sight of the rest (the lines \"not read\", \"not compared\" and \"undecided\" above say where)"
        "the two readings of coverage differ in {} place(s). Either may be at fault: the clause compiler, or this test's reading (decide.rs). To see both verdicts on a small program, put it in a directory and run this test with ANTT_COVER_EACH=<that directory>.\n{red:#?}",
        "these jobs panicked (the panic's own message is above), so nothing of them was compared, or antt reported a fault of its own: {:#?}",
        )
        ));
        );
        );
        );
        ..CheckOptions::on(stack)
        .collect();
        .count();
        .errors
        .expect("the repository has port/")
        .filter(|d| !module.unscoped.iter().any(|it| within(d.span, it.1)))
        .filter(|e| e.kind == ElabErrorKind::MissingCases)
        .filter(|p| p.file_name().is_some_and(|n| n == PROJECT_FILE))
        .filter(|p| p.is_dir())
        .flat_map(|d| d.errors.iter().filter(missing))
        .flatten()
        .iter()
        .iter()
        .iter()
        .map(|e| e.path())
        // (by its folder: under Bazel the file itself can be a link to another tree)
        assert!(tree.is_dir(), "{} is no directory", tree.display());
        each || compared >= 2_000,
        each.iter().for_each(|line| eprintln!("{line}"));
        each.sort();
        eprintln!("COVERAGE still covered without {place}");
        eprintln!("{}", counts.lines(&shown));
        for ((node, reading), antt) in readings.elims.into_iter().zip(of_elims) {
        for (k, library) in project.libraries.iter().enumerate() {
        for (why, (n, example)) in &self.undecided {
        for (why, (n, example)) in other.undecided {
        for (why, n) in &self.struck_undecided {
        for (why, n) in other.struck_undecided {
        for _ in 0..workers {
        for first in [&self.stopped, &self.unscoped, &self.unreported]
        for job in jobs(tree) {
        for place in &total.struck_covered_with_antt {
        format!(
        if !within(f.extent(), e.span) || all.iter().any(deeper) {
        if k < of_the_repository {
        if let Some(reading) = readings.clauses {
        if p.is_dir() {
        if report_at(*at).is_none_or(|d| d.status == Status::Admitted) {
        if surface && !roots.iter().any(|r| folder.starts_with(r)) {
        Job::File(path) => {
        Job::Library(project, library) => {
        Job::Without { path, src, spares } => {
        jobs.push(Job::Without {
        json.insert(shown, counts.json());
        let (first, later) = spares.into_iter().partition(|s: &Spare| {
        let (of_clauses, of_elims, here) = antt_says(f, &module.functions, &nodes, report);
        let agreed = usize::from(reading.by_patterns);
        let by = if reading.by_patterns {
        let compared = match antt {
        let deeper = |g: &Function| {
        let first = report.errors.first().map_or(String::new(), |e| {
        let folder = canon(file.parent().expect("a file has a folder"));
        let holding = (0..nodes.len()).filter(|&k| within(span(&nodes[k]), e.span));
        let mut each = counts.each.clone();
        let mut line = format!(
        let mut lines = format!(
        let mut round: Vec<Spare> = Vec::new();
        let name = file.file_name().and_then(|n| n.to_str()).unwrap_or("");
        let nodes: Vec<TmRef> = readings.elims.iter().map(|(node, _)| *node).collect();
        let place = format!("{shown}: {}", f.spelled());
        let project = Project::read(file).unwrap_or_else(|e| panic!("{e}"));
        let reached = readings.reached;
        let read = match &reading.verdict {
        let shown = path.map_or_else(|| name.to_string(), shown);
        let shown = tree
        let Some(report) = report_at(module.text.toks.span(f.owner)) else {
        let surface = name.ends_with(".antt") && !name.ends_with(".core.antt");
        let undecided: serde_json::Map<String, serde_json::Value> = (self.struck_undecided.iter())
        let undecided: serde_json::Map<String, serde_json::Value> = (self.undecided.iter())
        let undecided: usize = self.undecided.values().map(|(n, _)| n).sum();
        line
        lines
        list.split(':')
        match (antt, reading.verdict) {
        match (module, stopped) {
        match holding.min_by_key(|&k| span(&nodes[k]).end - span(&nodes[k]).start) {
        match self {
        natives: antt_terms::native::NativeRegistry::new(antt_native::ALL)
        path: PathBuf,
        placed += 1;
        placed += here;
        red.is_empty(),
        red.len()
        return (Antt::Admits, vec![Antt::Admits; nodes.len()], 0);
        return Vec::new();
        return;
        self.agreed_covered += other.agreed_covered;
        self.agreed_covered - self.only_variables + self.agreed_missing + self.red.len()
        self.agreed_missing += other.agreed_missing;
        self.antt_stopped += other.antt_stopped;
        self.by_patterns += other.by_patterns;
        self.clauses.add(other.clauses);
        self.each.extend(other.each);
        self.elims.add(other.elims);
        self.elims_elsewhere += other.elims_elsewhere;
        self.not_compared += other.not_compared;
        self.only_variables += other.only_variables;
        self.panicked.extend(other.panicked);
        self.read += 1;
        self.read += other.read;
        self.red.extend(other.red);
        self.stopped.extend(other.stopped);
        self.struck_covered.extend(other.struck_covered);
        self.struck_covered_with_antt
        self.struck_missing += other.struck_missing;
        self.unplaced.extend(other.unplaced);
        self.unreported.extend(other.unreported);
        self.unscoped.extend(other.unscoped);
        serde_json::json!({
        serde_json::json!({
        spares = later;
        spares: Vec<Spare>,
        src: String,
        total.add(counts);
        total.clauses.read > 0,
        total.panicked
        total.panicked.is_empty(),
        total.unplaced
        total.unplaced.is_empty(),
        tree.antt_stopped += usize::from(stopped);
        tree.panicked.extend(caught);
        tree.struck_covered.extend(
        tree.unplaced.push(format!(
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
        } else {
        } else {
        })
        })
        });
        });
        });
        };
        };
        };
        };
        };
    (clauses, elims, placed)
    (tree, more)
    );
    );
    );
    );
    );
    .collect();
    .iter()
    .map(|t| repo.join(t))
    // (a guard against reading next to nothing, set far below what the trees hold)
    // (only the repository's own texts: a tree from `ANTT_COVER_TREES` may be ill typed)
    // (with the `nat` extension on, for the texts that import its module: the others meet nothing of it)
    // (with the count of jobs being done, each of which may add to the queue)
    // a group that antt refused too (a scope error is a scope error) is no gap of this reading's
    // every count once more, on one line, for whoever keeps the figures from run to run
    // faults of antt's own in its reports
    // one text: antt's reports of it against this reading of it
    // the libraries first (the longest jobs), then the files; at most 16 at a time
    /// `elim` expressions outside functions with clauses (in data and record declarations, say),
    /// `MissingCases`, reported at these very clauses or cases
    /// an empty argument, or another clause overlaps it).
    /// and the rest read again (antt is not asked): how often the reading then finds a case
    /// antt did not admit the declaration, for a reason other than this coverage: not compared
    /// are, and are counted in `agreed_covered` too
    /// Compare the two verdicts on one function's clauses or one `elim`'s cases.
    /// constructors that the patterns name
    /// functions for whose declaration antt gave no report
    /// functions in which no pattern is a constructor or a tuple: they cover whatever the types
    /// How many got a verdict from both, those apart whose patterns are all variables.
    /// How sharp the reading is on this tree's own code. Of every function agreed covered that has
    /// jobs that panicked, antt's session or this reading, and faults of antt's own that its reports show: the test fails
    /// missing, cannot decide, or still finds the clauses covering (the case left out is excused by
    /// of the agreed, those where some column's type was unread and its sort was taken from the
    /// only it could not read although antt admitted them: nothing of them is read
    /// per reason: how many, and the first one's place
    /// reported before the stop is compared, the rest is nobody's
    /// texts in which a `MissingCases` of antt's could not be laid to any function: it would go
    /// texts that antt itself stopped on (a parse error, an import it cannot resolve): what it
    /// texts that only THIS reading's parse or scope pass stopped on, and declaration groups that
    /// The declaration was not admitted for another reason: another error, a hole, a declaration it
    /// two clauses or more and some constructor or tuple pattern, each clause was left out in turn
    /// uncompared, so the test fails
    /// under `ANTT_COVER_EACH`: both verdicts on each function and each `elim` expression, a line each
    /// waits on, a `MissingCases` reported elsewhere in it.
    /// What does antt make of the text `src` of the file `path` without the clauses `spares`?
    /// where the name of the declaration stands under which antt reports the function
    /// which this reading does not read
    /// … and of those, the ones that antt, asked about the text without that clause, admits too
    /// … and the rest, each with what antt said instead (a `MissingCases` there is RED)
    ]
    Admits,
    all: &[Function],
    antt_stopped: usize,
    assert!(
    assert!(
    assert!(
    assert!(
    assert!(
    clause: Span,
    clauses: Tally,
    counted.into_inner().unwrap()
    each: bool,
    each: Vec<String>,
    elims: Tally,
    elims_elsewhere: usize,
    entries.sort();
    eprintln!("COVERAGE took {:.0?}", started.elapsed());
    eprintln!("COVERAGE-JSON {}", serde_json::Value::Object(json));
    eprintln!("{}", total.lines("TOTAL"));
    f: &Function,
    File(PathBuf),
    fn add(&mut self, other: Tally) {
    fn add(&mut self, other: Tree) {
    fn compared(&self) -> usize {
    fn json(&self) -> serde_json::Value {
    fn json(&self) -> serde_json::Value {
    fn line(&self, what: &str) -> String {
    fn lines(&self, tree: &str) -> String {
    fn shown(&self) -> String {
    for (f, (readings, fixed)) in module.functions.iter().zip(module.readings(&reader.prog)) {
    for (k, (tree, counts)) in trees.iter().zip(counted).enumerate() {
    for (k, tree) in trees.iter().enumerate() {
    for (name, at, why) in &module.unscoped {
    for e in report
    for file in files
    for file in files {
    for p in entries {
    for place in &total.struck_covered {
    function: Span,
    if let Some(alone) = &each {
    if report.status == Status::Admitted {
    if root.starts_with(Path::new(env!("CARGO_MANIFEST_DIR")).join("../..")) {
    if std::env::var_os("ANTT_COVER_LIST").is_some() {
    if told != placed {
    jobs
    jobs
    json.insert("seconds".to_string(), started.elapsed().as_secs().into());
    json.insert("TOTAL".to_string(), total.json());
    let (mut clauses, mut elims) = (Antt::Otherwise, vec![Antt::Otherwise; nodes.len()]);
    let (mut files, mut jobs, mut roots) = (Vec::new(), Vec::new(), Vec::<PathBuf>::new());
    let (mut spares, mut placed): (Vec<Spare>, usize) = (Vec::new(), 0);
    let (mut total, mut compared, mut json) = (Tree::default(), 0, serde_json::Map::new());
    let (mut tree, mut more) = (Tree::default(), Vec::new());
    let both = |place: &str, reading: &Reading, report: &DeclReport, antt: Antt| {
    let canon = |p: &Path| std::fs::canonicalize(p).unwrap_or_else(|_| p.to_path_buf());
    let counted = work(&trees, queue, each);
    let counted: Mutex<Vec<Tree>> = Mutex::new(trees.iter().map(|_| Tree::default()).collect());
    let each = each.is_some();
    let each = std::env::var("ANTT_COVER_EACH").ok().map(named);
    let missing = |e: &&ElabError| e.kind == ElabErrorKind::MissingCases;
    let mut caught: Vec<String> = Vec::new();
    let mut entries: Vec<PathBuf> = entries.flatten().map(|e| e.path()).collect();
    let mut jobs = Vec::new();
    let mut placed = 0;
    let mut ports: Vec<PathBuf> = std::fs::read_dir(repo.join("port"))
    let mut queue: VecDeque<(usize, Job)> = VecDeque::new();
    let mut reader = Reader::new();
    let mut text = |reader: &Reader,
    let mut trees: Vec<PathBuf> = [
    let named = |list: String| -> Vec<PathBuf> {
    let of_the_repository = trees.len();
    let Ok(entries) = std::fs::read_dir(dir) else {
    let opts = CheckOptions {
    let queue = Mutex::new((queue, 0usize));
    let red: Vec<&String> = total.clauses.red.iter().chain(&total.elims.red).collect();
    let repo = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    let report_at = |at: Span| reports.iter().find(|d| within(d.span, at));
    let shown = |p: &Path| p.strip_prefix(root).unwrap_or(p).display().to_string();
    let Some(path) = path else {
    let span = |n: &TmRef| f.home.ast.span(*n);
    let started = std::time::Instant::now();
    let told = reports
    let workers = std::thread::available_parallelism().map_or(4, |n| n.get().min(16));
    Library(Project, usize),
    match job {
    MissingCases,
    module: &Module,
    nodes: &[TmRef],
    Otherwise,
    outer.start <= at.start && at.end <= outer.end
    owner: Span,
    panicked: Vec<String>,
    place: String,
    ports.sort();
    pub agreed_covered: usize,
    pub agreed_missing: usize,
    pub by_patterns: usize,
    pub fn compare(&mut self, place: &str, antt: Antt, reading: Reading) {
    pub not_compared: usize,
    pub only_variables: usize,
    pub read: usize,
    pub red: Vec<String>,
    pub undecided: BTreeMap<Why, (usize, String)>,
    reader: &Reader,
    report: &DeclReport,
    reports: &[DeclReport],
    shown: &str,
    spares
    std::thread::scope(|scope| {
    stopped: Vec<String>,
    struck_covered: Vec<String>,
    struck_covered_with_antt: Vec<String>,
    struck_missing: usize,
    struck_undecided: BTreeMap<Why, usize>,
    tree.elims_elsewhere += module.elims_elsewhere;
    tree: &mut Tree,
    trees.extend(ports);
    trees.extend(std::env::var("ANTT_COVER_TREES").map_or(Vec::new(), named));
    unplaced: Vec<String>,
    unreported: Vec<String>,
    unscoped: Vec<String>,
    walk(tree, &mut files);
    while !spares.is_empty() {
    Without {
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
    });
    },
    };
    };
    };
    };
    };
    };
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[derive(Default)]
#[derive(Default)]
#[path = "../../../antt-elab/tests/common/internal.rs"]
#[test]
) -> (Antt, Vec<Antt>, usize) {
) -> Vec<Spare> {
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//!
//!
//!
//!
//!
//! (`crates/antt-matches`), and compares the two verdicts on every function by clauses, and
//! `ANTT_COVER_LIST` set, every clause that can be left out is listed by name. To ask about files of
//! `read.rs` gets the patterns and declarations out of a text, `decide.rs` decides, `strikes.rs` shows
//! A second reading of coverage. antt compiles a function's clauses to eliminators; the kernel types
//! alone. This test reads coverage a
//! and each `elim` expression, both verdicts on a line that begins `EACH`.
//! and once more as JSON on the last line, which begins `COVERAGE-JSON`.
//! antt is asked what it makes of the text without that clause, and `MissingCases` there is RED too.
//! directory named in the environment variable `ANTT_COVER_TREES` (colon-separated). With
//! function, and if it compares next to nothing. Every other count is printed only, per tree in words
//! How sharp it is on a tree's own code is measured in the same run: of every function on which the
//! missing in, or antt reports `MissingCases` where this reading finds every case covered. Where this
//! of the compiler's would go unseen), and how often the rest still covers; about each of the last,
//! on small programs that the test bites.
//! on the cases of every `elim` expression, of the trees it is given. It is still not the kernel's
//! one's own: `ANTT_COVER_EACH=dir:dir` reads those directories ALONE and prints, for each function
//! reading cannot decide it counts the function under the reason and never guesses.
//! RED, and the test fails naming file and function: antt admits what this reading finds a case
//! say how often the reading then finds the case missing, how often it cannot decide (there a slip
//! second time, from the parsed and scoped source, with code that shares nothing with the compiler
//! the result, but that the clauses are ALL the cases is the word of the compiler of matches
//! The test fails on RED, on a job that panics, on a `MissingCases` of antt's that it cannot lay to a
//! The trees: the repository's `lib`, `bench`, `port/*`, `fixtures/surface/{accept,reject}`, and every
//! two agree, each clause is left out in turn and the rest read again. The figures printed per tree
//! word: the two readings would have to fail alike.
/// 16 at a time: what was counted, per tree. A job that panics is named in its tree's `panicked`.
/// A clause that the reading does not miss when it is left out.
/// A piece of work that takes one session of antt's.
/// back: the clauses that the reading does not miss when they are left out.
/// Do one job: what it counted, and the jobs that follow from it.
/// Do the jobs of `queue`, each with the index of its tree, and those that follow from them, at most
/// Every file below `dir`, sorted.
/// Everything counted in one tree.
/// innermost `elim` expression it is reported inside; inside none, to the innermost function whose
/// its clauses, then of the `elim` expressions `nodes`. A `MissingCases` error belongs to the
/// on its own.
/// Read every function of one text and compare with antt's reports of the same text. What comes
/// text it is reported inside. Last, how many such errors were found to belong to `f`.
/// The comparisons made in one tree, over functions by clauses or over `elim` expressions.
/// The jobs of one tree: each library whose sources lie below `tree`, whole; every other surface file
/// The jobs that ask antt about `spares`: one clause of each function at a time, all the functions of
/// the text together.
/// What antt said of each thing read of `f`, from the report of the declaration `f` belongs to: of
/// What antt said of one function's clauses, or of one `elim` expression's cases.
enum Job {
fn antt_says(
fn ask_antt(path: Option<&Path>, src: &str, mut spares: Vec<Spare>, tree: &mut Tree) -> Vec<Job> {
fn compare_text(
fn jobs(tree: &Path) -> Vec<Job> {
fn run(job: Job, root: &Path, each: bool, stack: antt_terms::StackBudget) -> (Tree, Vec<Job>) {
fn the_two_readings_of_coverage_agree() {
fn walk(dir: &Path, out: &mut Vec<PathBuf>) {
fn within(outer: Span, at: Span) -> bool {
fn work(trees: &[PathBuf], queue: VecDeque<(usize, Job)>, each: bool) -> Vec<Tree> {
impl Job {
impl Tally {
impl Tree {
mod decide;
mod internal;
mod read;
mod strikes;
pub enum Antt {
pub struct Tally {
struct Spare {
struct Tree {
use antt_elab::ast::TmRef;
use antt_elab::elab::error::{ElabError, ElabErrorKind};
use antt_elab::project::{PROJECT_FILE, Project};
use antt_elab::scope::Clause;
use antt_elab::session::{self, CheckOptions, DeclReport, ProjectModules, Status};
use antt_elab::span::Span;
use decide::{Reading, Verdict, Why};
use read::{Function, Module, Reader};
use std::collections::{BTreeMap, VecDeque};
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
}
}
}
