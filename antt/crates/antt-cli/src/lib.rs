



























































































































































































































                                    ..options_under(limits(stack, step_limit, memory_limit, asked))
                                    allow_holes,
                                    axioms,
                                    cache,
                                    interfaces,
                                    natives,
                                "`--declared` goes with `antt report DIR` alone, because the report of a FILE already lists its declarations",
                                "`-j` goes with `antt report DIR` alone: a FILE and the modules that it imports are elaborated one after the other",
                                "antt: the kernel holds nothing named `{name}`, and not every declaration of {file} was admitted: `antt check` says which and why"
                                "{} — what `{}` admitted may rest on them",
                                &pf,
                                (&Jobs(jobs_or_default(jobs)), declared),
                                assumed_clause(standing_in(&m.decls), mc.holes),
                                CheckOptions {
                                Err(not_written) => not_written,
                                names.iter().map(|n| antt_text::names::stated(n)).collect();
                                Ok(()) => ExitCode::SUCCESS,
                                only,
                                project.libraries[lib].name
                                },
                            " of {}",
                            ": it is a type or a constructor, or names definitions to unfold. `antt print {file} {name}` prints its declaration, and `antt info {file}:LINE:COL` the type of what is written there"
                            "antt: no definition named `{stated}` in {file}"
                            "{file}: note: not every declaration was admitted, so this print leaves some out; `antt check` says which and why"
                            "{file}: note: this print is for a place outside the named blocks. Inside one, a name that it declares hides the file's: `antt info {file}:LINE:COL` shows a type as it is written there."
                            "{file}: note: this print is for another file, or a place outside every `mod` block. Under the `mod … where` line or blocks around `{}`, leave out their parameters, at the front and as arguments of the items declared there, and write a constructor at other parameters by its whole path, or it may be refused or mean another term.",
                            "{file}: {name}: checked, but its normal form cannot be printed with its sharing: {why}"
                            "{file}: {}: its normal form is over 1 MiB long, counting what a print leaves out, so only a beginning is printed, which the kernel has not confirmed and the whole print may spell otherwise. {way_out}",
                            "{file}: {}: printed as {} definition(s); as a graph the value has {} node(s)",
                            "{mfile}: (library `{dep}`, reached through `{}`'s dependencies) has {} in {} declaration(s){rests}; `antt check --allow-holes {mfile}` shows them",
                            "{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}",
                            (&file, &src, &held),
                            (checked.normal_form_up_to(name, most)).map(|it| (it, Left::Nothing))
                            (reached, own)
                            )
                            )
                            ));
                            ..options_under(limits(stack, step_limit, memory_limit, asked))
                            .collect();
                            .filter(|c| c.rows > 0)
                            .iter()
                            .map(|c| format!("{}={}", c.table, c.bytes()))
                            .store_census
                            allow_holes,
                            antt_elab::names::shown(&name)
                            antt_elab::names::shown(&name)
                            antt_elab::names::shown(&name),
                            antt_elab::report::own_row_json(row, &span)).collect::<Vec<_>>(),
                            antt_text::Item::Data(_) => "data",
                            antt_text::Item::Def(_) => "def",
                            antt_text::Item::Record(_) => "record",
                            antt_text::names::stated(&t.name),
                            antt_text::names::stated(module)
                            axioms,
                            cache,
                            census.join(",")
                            checked.normal_form_keeping_proofs(name, (LONG_NORMAL_FORM, whole))
                            Err(e) => checked_but_not_printed(&file, &e),
                            exit_status(verdict)
                            false =>
                            false => |_, _| false,
                            format!(
                            found.push((path, Ok(false)))
                            goals_word(mc.goals),
                            if dep { &mut reached } else { &mut own }.push(m);
                            interfaces,
                            json!({"definition": definition, "times": times})).collect::<Vec<_>>(),
                            json!({"tactic": it.tactic, "span": span(it.at), "steps": it.steps, "gave_the_term": it.gave_the_term})).collect::<Vec<_>>(),
                            json!({"what": what, "span": span(*at), "steps": steps})).collect::<Vec<_>>(),
                            kind,
                            let names: Vec<_> =
                            mc.holes,
                            names.join(",")
                            natives,
                            natives,
                            no_advice,
                            no_cache,
                            Ok(text) => match written_out(&text) {
                            project.libraries[lib].name,
                            report_project(
                            s.definitions,
                            s.nodes
                            say(format_args!(
                            Some(offset),
                            stack,
                            stated(&t.bodies),
                            stated(&t.interfaces),
                            step_limit,
                            String::new()
                            t.bodies.len(),
                            t.interfaces.len(),
                            t.micros,
                            t.peak_store_bytes,
                            t.steps,
                            true =>
                            true => |_, asked_for| asked_for,
                            },
                         (Σ check {:.1} ms, ×{:.2} of wall; critical path {:.1} ms); peak RSS {} MB",
                        ", and nothing that it uses has changed; its cached file was not opened, so its {items} kernel item(s) were not checked again"
                        "--   {:<12} {} {}…{}",
                        ": loaded from the cache, its elaboration taken from it; {items} kernel item(s) admitted on trust, not checked again"
                        "antt: no admitted definition named `{name}` in {file}{why}"
                        "antt: the run ended on the panic printed above. That is a bug in antt, not a mistake in your source. Please report the panic's lines, and the file that was being checked, to {REPORT_BUGS_TO}"
                        "antt: {}",
                        "definition": antt_elab::report::definition_name(&checked, c.definition),
                        "elaboration": most(&|d| d.steps.largest_task.elaboration),
                        "has declarations skipped because of other modules".to_string()
                        "has errors".to_string()
                        "kernel": most(&|d| d.steps.largest_task.kernel),
                        "mentions": c.mentions, "unused_parameters": c.unused,
                        "name\tkind\tmicros\tsteps\tinterface_reads\tbody_reads\tinterfaces\tbodies\tpeak_store_bytes\tstore_census"
                        "own_work": s.own_work.iter().map(|row|
                        "solved_late": s.solved_late.iter().map(|(what, at, steps)|
                        "tactic_calls": s.tactic_calls.iter().map(|it|
                        "task_steps": s.of,
                        "unfolded": s.unfolded.iter().map(|(definition, times)|
                        "usage: antt report {REPORT_TAKES} (`antt report --help` says what each flag does)"
                        "{file}: imports not rewritten, because the rewritten file would not read the same; if it is not formatted, run `antt fmt` on it first"
                        "{file}: note: proofs are not computed, so their calls are left as written; `--proofs` computes them{more}"
                        "{file}: {:.1} ms wall — prepared in {:.1} ms; checked in {:.1} ms by {} thread(s) ({} of {} helpers started) \
                        "{file}: {} item(s), {} µs of admission in total{}",
                        "{file}: {}, {} definition(s), {} data declaration(s), {} record declaration(s){}",
                        "{}: (library `{dep}`, reached through `{}`'s dependencies) not admitted in full",
                        && (e.limit).is_none_or(|it| it == antt_terms::store::Resource::Body)
                        &file,
                        &r.hash.to_hex()[..12],
                        (owner.as_deref()).map_or(String::new(), |module| format!(
                        )
                        ))
                        ));
                        ));
                        ));
                        ));
                        ));
                        ));
                        ));
                        ));
                        ));
                        ),
                        ..options_under(limits(stack, step_limit, memory_limit, asked))
                        .collect();
                        .collect::<Vec<_>>()
                        .collect::<Vec<_>>(),
                        .count(),
                        .filter(|(j, _)| keep(*j))
                        .filter(|i| !own.contains(i))
                        .filter(|m| session.cached_with_natives.contains(&m.name))
                        .fold(Default::default(), |(mut reached, mut own), (dep, m)| {
                        .join()
                        .map(|(_, name)| name.as_str())
                        .map(|(p, n)| (p.name().to_string(), json!(n))).collect::<serde_json::Map<_, _>>(),
                        .map(|(p, why)| json!({"file": path(p), "why": why}))
                        .map(|m| (of_a_dependency(m, name).is_some(), &m.name[..]))
                        .to_string(),
                        .unwrap_or_else(|p| std::panic::resume_unwind(p))
                        // (a name in a row is written by its pieces: it cannot end the row or a field)
                        // (its last line ends the text, and the print below adds the line's end)
                        // (the whole file, in the file's order; it rests on nothing but itself, so `--standalone` adds nothing)
                        0 => format!(". {advice}"),
                        0 => j["not_checked"] = "no-module".into(),
                        0 => nothing_named(&name, &file, &advice),
                        _ => "",
                        _ => "; not every declaration there was admitted: `antt check` says which and why".into(),
                        _ => j["sums"] = sums.json(),
                        _ => {
                        _ if held => format!(
                        all: &every_name,
                        allow_holes,
                        amiss.own.insert(m.name.as_str());
                        antt_terms::ErrorKind::UnknownDefinition,
                        antt_text::names::stated(&r.name),
                        arena,
                        at_a_limit += 1;
                        axioms,
                        c.available - 1,
                        c.checking.as_secs_f64() / c.wall.as_secs_f64().max(1e-9),
                        c.started,
                        c.threads,
                        cache: cache_opt(no_cache, jobs),
                        CheckOptions {
                        continue;
                        counted = Some(format!(
                        Err(not_printed) => not_printed,
                        exit_status(verdict)
                        ExitCode::from(2)
                        ExitCode::from(COULD_NOT_TELL)
                        ExitCode::SUCCESS
                        false => amiss.of_dependencies.insert(m.name.as_str()),
                        false => Counts::of(&decls),
                        false => {
                        false => {}
                        false if path.extension().is_some_and(|e| e == "oantt") => {
                        filled.map_or(serde_json::Value::Null, |a| fillings_json(&a, &src));
                        fillings(
                        format!("met a limit ({})", verdict.name())
                        if all_accepted { "ok" } else { "refused" },
                        in_error += 1;
                        interfaces,
                        j["refusal"] = json!(words);
                        Left::ProofsInATextNotChecked if text.len() <= most => ". This print has not passed a check in this file, so it may not read back",
                        let advice = "Write the name whole, as a print does: `lib.M.x`";
                        let beginning = antt_elab::message::antt_syntax::clipped(&s, 4096);
                        let census: Vec<String> = t
                        let kind = match t.item {
                        let name = antt_elab::names::shown(&name);
                        let rests = if holed_dep {
                        let stated = |names: &[String]| -> String {
                        limits_part(session.globals())
                        limits_part(session.globals())
                        match declared {
                        mfile(),
                        ms(c.checking),
                        ms(c.critical_path),
                        ms(c.wall),
                        ms(st.preparing),
                        ms(wall.elapsed()),
                        natives,
                        ok = false;
                        Ok(()) => ExitCode::SUCCESS,
                        Ok(s.text.trim_end().to_string())
                        on_trust: &on_trust,
                        out.line(format_args!(
                        out.line(format_args!("{beginning}"));
                        out.line(format_args!("{s}"));
                        out.text(format_args!("{}", fillings_text(&a, &file, &src)));
                        outcome.admitted.len(),
                        outcome.datas.len(),
                        outcome.records.len(),
                        peak_rss_mb()
                        placeholder: false,
                        project.libraries[lib].name
                        r.kind.word(),
                        return ExitCode::from(1);
                        return ExitCode::from(COULD_NOT_TELL);
                        return match session.print_all(stack) {
                        return nothing_named(&antt_text::names::stated(name), &file, advice);
                        return on_kernel_stack_holding(move |stack, _| {
                        s.waiting += 1;
                        say(format_args!(
                        say(format_args!(
                        say(format_args!(
                        say(format_args!(
                        say(format_args!(
                        say(format_args!(
                        say(format_args!(
                        say(format_args!("not printed [NotShared]"));
                        say(format_args!("{counted}"));
                        say(format_args!("{file}: note: {line}"));
                        say(format_args!("{note}"));
                        say_what_the_fillings_caught(&file, &a);
                        session.timings().len(),
                        shows_goals: match goals {
                        String::new(),
                        these: &of_this.iter().map(|m| &m.name[..]).collect(),
                        total += t.micros;
                        total,
                        true => amiss.of_dependencies_at_a_limit.insert(m.name.as_str()),
                        true => folders.push(path),
                        true => print_decls(&mfile, &m.src, &decls, stopped, Goals::Counted, out),
                        true => {
                        waiting += 1;
                        way_out = "Computing all of it stopped at a limit. Try `--whole` with a higher `--step-limit` or `--memory-limit`";
                        why,
                        |n: &&str| registry.get(n).is_some_and(|e| e.1.requires().contains(it));
                        }
                        }
                        }
                        }
                        }
                        } else {
                        });
                        });
                        },
                        },
                        };
                        };
                        };
                        };
                     `--arena-nodes N` to size the arena yourself",
                     for a session's term arena (a quarter of it holds {} term nodes; even a \
                     small library takes hundreds of thousands). Raise the limit, or pass \
                    !d.errors.is_empty() && r.status == Status::Rejected && r.errors.is_empty()
                    ""
                    "-- reads of other modules' items ({}):",
                    "--allow-axioms" => Some("l.M.a"),
                    "--allow-native-ext" => Some("nat"),
                    "--check" | "--stdout" | "--turn-imports" | "--stdio" | "--process-memory" => {
                    "--memory-limit" => Some("16GiB"),
                    "--recheck-links" => Some("records"),
                    "--step-limit" | "--arena-nodes" | "--type-limit" => Some("1000000"),
                    "-j" => Some("2"),
                    "antt lsp: unexpected arguments {rest:?} (usage: antt lsp [--stdio])"
                    "antt: `check --timings` is not available for a project"
                    "antt: no answer for `{name}`, because its module was stopped"
                    "antt: the process's address-space limit ({} MiB, ulimit -v) leaves no room \
                    "antt: what this command prints could not be written to standard output: {e}"
                    "antt: {file}: cannot say what antt filled in: {why}"
                    "antt: {FLAG}: {name:?} requires {requires:?}; name it too ({})",
                    "antt: {}",
                    "cluster "
                    "elab_micros": d.counters.elab_micros,
                    "elaboration": d.steps.elaboration, "kernel": d.steps.kernel, "generated": d.steps.generated,
                    "elaboration": sum(&|d| d.steps.elaboration),
                    "elaboration_peak_bytes": d.memory.elaboration_peak_bytes,
                    "elaboration_peak_charged_bytes": d.memory.elaboration_peak_charged_bytes,
                    "generated": sum(&|d| d.steps.generated),
                    "If another file declares it, ask there. At the end of this file: {}",
                    "item": &*a.item,
                    "kernel": sum(&|d| d.steps.kernel),
                    "kernel_micros": d.counters.kernel_micros,
                    "kernel_peak_bytes": d.memory.kernel_peak_bytes,
                    "kernel_peak_charged_bytes": d.memory.kernel_peak_charged_bytes,
                    "largest_task": {
                    "largest_task": {"elaboration": d.steps.largest_task.elaboration, "kernel": d.steps.largest_task.kernel},
                    "literals": names(&a.literals),
                    "metas_created": d.counters.metas_created,
                    "metas_solved": d.counters.metas_solved,
                    "operations": names(&a.operations),
                    "phases": antt_elab::elab::Phase::ALL.iter().zip(d.steps.phases.0)
                    "signature_carries": u.carried.iter().map(|c| json!({
                    "spent": d.spent.as_ref().map(|s| json!({
                    "taken": u.parameters,
                    "toil": {"elaboration": d.steps.toil.elaboration, "kernel": d.steps.toil.kernel, "allowed": toil_limit},
                    "unused": pick(&|j| !u.used[j]),
                    "used_by_the_body_alone": pick(&|j| u.used[j] && !u.by_signature[j]),
                    "{mfile}: module `{}` ({imported}) {what}",
                    "{mfile}: {declarations} declaration(s) admitted{rejected}{holes}{unsolved}{usable}{axioms}{outside} (unchanged since it was last checked{how})"
                    "{waiting} with no error of their own, only declarations skipped because of other modules"
                    "{} (on {})",
                    "{}: goal {hole} in `{}`",
                    "{}: {what} has no text ({}): {}\n",
                    && (file.ends_with(".antt") || std::path::Path::new(&file).is_file())
                    && let Err(e) = hold.during(|| replace(path, &formatted))
                    && none.is_empty()
                    &*m.name,
                    &*m.src,
                    &computing(&antt_elab::names::shown(name)),
                    &Jobs(jobs_or_default(jobs)),
                    &pf,
                    (checked.session).count_by_use(&project.libraries[lib].name);
                    (i.refused.is_none() && antt_elab::ide::is_surface(&file)).then(|| {
                    (of_this.iter())
                    (u.parameters.iter().enumerate())
                    )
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
                    ),
                    ),
                    .and_then(|c| p.strip_prefix(c).ok())
                    .any(|l| e.message.finding().contains(l));
                    .as_deref()
                    .collect(),
                    .collect::<Vec<_>>()
                    .display()
                    .filter(|d| d.assumed && d.status != antt_elab::session::Status::Axiom)
                    .filter(|m| of_a_dependency(m, &project.libraries[*lib].name).is_none())
                    .find_map(|c| antt_elab::project::unreadable_name(c.as_os_str()))
                    .into();
                    .is_none()
                    .iter()
                    .map(move |d| format!("{}.{}", m.name, d.name))
                    .map(|(key, items)| (Some(key), items))
                    .map(|m| &m.name[..]),
                    .map(|r| antt_elab::report::related_json(r, span))
                    .map_or("?".to_string(), |n| format!("?{n}"));
                    .name
                    .or_else(|| payload.downcast_ref::<&str>().copied());
                    .to_string()
                    .unwrap_or(p)
                    // (`fmt` and `lsp` read their own arguments, and `run` takes the last for every command)
                    // (a name in a comment line is written by its pieces: it cannot end the line)
                    // (a name that was refused, or that the check did not come to, is not there for that reason: the status is the check's)
                    // (one that met a limit or a bug in antt, or only waits on other modules' declarations,
                    // (one that only waits on other modules' declarations has their class)
                    // (the count is the file's word: a forged one must not overflow the sum)
                    // (These two commands print for a place outside all blocks. `--shared` prints only a closed
                    // (what it waits on has a line of its own. Whether it has errors is not known: a declaration is read no further
                    // `elaboration` by what it was spent on
                    // already names which limit it met)
                    // and the workload measurements read. micros = wall clock of the kernel call;
                    // check's kernel steps, the one
                    // cost column that is the same on every machine and run. Ten tab-separated
                    // docs/elaborator/s7 §7.1 lists
                    // does not clear `ok`: `verdict` has their class)
                    // everything it mentions is admitted ("by K thread(s)": how many took part;
                    // fields per row.
                    // helpers are started only for work that pays for them). "Σ check" is the admission total above; the critical path bounds
                    // its first sort's name) — the edges of the dependency graph bench/workload/
                    // many arguments ride along in this type, and in whatever is solved from an instance of it
                    // measures; then the peak row bytes of the check's value store (sampled) and
                    // one line per admitted item, in file order, tab-separated: what bench/ notes
                    // order; the last two fields may be empty; a data declaration appears under
                    // sequential; checking runs on this thread and the pool's, each item once
                    // store's tables in declaration order, empty tables omitted. steps = the
                    // task says; and, as "allowed", the limit that each task is held to (an error's "limit"
                    // than the first name that was not admitted)
                    // the definitions that its signature names and that take parameters of their own blocks which they do not use: so
                    // the load in time (docs/parallelism.md, stage two): preparing the file is
                    // the most that ONE task took, of those that `elaboration` and `kernel` add up:
                    // the most toil (work that steps do not count) that ONE of those tasks took, null where no
                    // the two counts, then the names behind them (comma-separated, first-read
                    // value, which a block's parameters cannot reach.)
                    // what more threads could buy.
                    // what the elaboration's evaluation did most: null in the cases that
                    // what the step limit is held against
                    // which tables held them: `table=bytes` pairs at that peak, comma-separated, the
                    0 => String::new(),
                    _ => ExitCode::from(1),
                    _ => ExitCode::SUCCESS,
                    _ => None,
                    _ => refused = true,
                    _ => {
                    _ if m.only_waiting() => {
                    all.join(",")
                    amiss.own_at_a_limit.insert(m.name.as_str());
                    antt_elab::error::SyntaxErrorKind::ResourceLimit => at_a_limit = true,
                    antt_elab::names::shown(&d.name)
                    antt_elab::names::shown(&m.name)
                    antt_elab::session::SessionRefused::Arena(antt_elab::session::ArenaRefused {
                    antt_elab::session::Verdict::OutOfMemory
                    antt_text::words::for_the_command(limit)
                    any_refused = true;
                    arena: cap,
                    at(f.ask),
                    at(g.span),
                    CheckOptions {
                    continue;
                    continue;
                    continue;
                    counted = (!computed).then(|| format!(
                    doc["root"] = root.into();
                    e.kind == antt_terms::ErrorKind::ResourceLimit
                    Err(code) => return code,
                    Err(e) => checked_but_not_printed(&format!("{file}: {stated}"), &e),
                    Err(e) if e.kind == antt_terms::ErrorKind::UnknownDefinition => {
                    Err(exit) => return exit,
                    Err(not_printed) => not_printed,
                    Err(NotShared::Kernel(e)) => Err(e),
                    Err(NotShared::Refused(why)) => {
                    Err(NotShared::Unknown) => Err(antt_text::refusal::Refusal::new(
                    ExitCode::from(2)
                    ExitCode::SUCCESS
                    false => format!(
                    false => String::new(),
                    fit.nodes
                    flagged,
                    for t in session.timings() {
                    format!(", {}", holes_part(mc.holes, Some(mc.goals), &m.decls))
                    holed.push((mfile.clone(), m.name.clone(), mc.goals, mc.holes, assumed));
                    if !its.builds() {
                    if !shared && checked.is_of_a_named_block(&name) {
                    if !shared && checked.takes_the_parameters_of_blocks(&name) {
                    if asked.is_empty() {
                    if cmd == "nf" && !shared && s.len() > most {
                    if let Left::AtALimit { .. } = left {
                    if let Some(a) = filled {
                    if let Some(counted) = counted {
                    if let Some(line) = antt_elab::report::line_on_a_forms_constant(&s) {
                    if let Some(note) = rests_on(&file, &checked, (Some(&name), true)) {
                    if let Some(words) = why.refusal() {
                    if m.only_waiting() {
                    if mc.goals > 0 {
                    j["files_that_are_no_modules"] = (part.unusable.iter())
                    j["fillings"] =
                    j["message"] = json!(why.why());
                    j["not_checked"] = "not-listed".into();
                    j["own_modules"] = own.into();
                    j["reached_modules"] = reached.into();
                    j["reason"] = json!(why.kind());
                    j["rooted"] = c.rooted.into();
                    j["through"] = through.as_str().into();
                    j["why"] = (*why).into();
                    let (decls, stopped) = (reports_of(m), m.stopped.as_ref());
                    let (reached, own): (Vec<&str>, Vec<&str>) = (of_this.iter())
                    let all_accepted = not_accepted(session.globals(), &axioms_named).is_empty();
                    let asked = antt_text::session::items_named(g, name);
                    let asked = Asked::For(asked);
                    let by = antt_elab::session::normal_form_of_a_core_definition;
                    let c = &st.checking;
                    let computed = matches!(left, Left::Nothing | Left::AtALimit { proofs: false });
                    let g = session.globals();
                    let held = !checked.items_written(&name).is_empty();
                    let mc = match told.insert(&m.name) {
                    let mfile = mfile();
                    let more = match left {
                    let ms = |d: std::time::Duration| d.as_secs_f64() * 1e3;
                    let mut j = i.json();
                    let mut total: u128 = 0;
                    let name = antt_elab::names::shown(&name);
                    let name = antt_elab::names::shown(&name);
                    let name = antt_elab::names::shown(name);
                    let refused = its == Verdict::RejectedUser;
                    let requires =
                    let Some(name) = &name else {
                    let st = session.stats();
                    let why = match exit_number(verdict) {
                    limit >> 20,
                    m.decls.iter().map(of).fold(0, u64::saturating_add)
                    m.decls.iter().map(of).max().unwrap_or(0)
                    match is_a_folder {
                    match met_a_limit(its) {
                    match sums.modules {
                    more.into_iter()
                    n => format!(", {n} rejected"),
                    named.contains(it) || named.iter().any(requires)
                    names_missed(&mut m.decls, &mut m.stopped),
                    native.as_ref(),
                    None => "imported".to_string(),
                    None => Asked::All(checked.own_items()),
                    None if exit_number(verdict) != 0 => {
                    of_this,
                    ok &= !refused || m.only_waiting();
                    ok = false;
                    Ok(()) => exit,
                    Ok(it) => it,
                    Ok(None) => {}
                    Ok(s) => {
                    Ok(s) => {
                    Ok(Some((pf, only))) => {
                    only,
                    out,
                    out.line(format_args!(
                    out.line(format_args!(
                    out.line(format_args!(
                    out.line(format_args!("{file}"));
                    out.line(format_args!("{s}"));
                    out.line(format_args!("{}", keys_sorted(j)));
                    out.text(format_args!("{shows}"));
                    out.text(format_args!("{}", i.render()));
                    part,
                    passed_over.extend(left);
                    placeholder: false,
                    progress::shown(&computing(&stated), |_| session.normal_form(&name, by))
                    reads.len()
                    refused = true;
                    refused = true;
                    report(
                    ResourceLimit | Kernel(antt_terms::ErrorKind::ResourceLimit) => {
                    return a_core_files_axioms(&file, session.globals(), &axioms_named);
                    return a_core_files_axioms(&file, session.globals(), &axioms_named);
                    return checked_but_not_printed(&format!("{file}: {name}"), &e);
                    return code;
                    return ExitCode::from(2);
                    return ExitCode::from(CALLED_INCORRECTLY);
                    return match exit_number(verdict) {
                    return match print_held(&file, (g, &|_| None), asked, standalone, stack) {
                    s.antt_bugs += 1;
                    s.failed += 1;
                    s.failed += 1;
                    s.failed += 1;
                    s.failed_deps += 1;
                    s.holed += usize::from(counts.holes > 0);
                    s.stopped_at_a_limit += usize::from(m.stopped.is_some());
                    s.stopped_early += usize::from(m.stopped.is_some());
                    s.trusted_items = s.trusted_items.saturating_add(items)
                    s.unopened += 1;
                    s.unopened_items = s.unopened_items.saturating_add(items);
                    say(format_args!(
                    say(format_args!(
                    say(format_args!(
                    say(format_args!(
                    say(format_args!(
                    say(format_args!(
                    say(format_args!(
                    say(format_args!(
                    say(format_args!("antt: cannot write {file}: {e}"));
                    say(format_args!("antt: {why}"));
                    say(format_args!("antt: {}: {}", file.display(), refused.why));
                    say(format_args!("{line}"));
                    say(format_args!("{line}"));
                    say(format_args!("{note}"));
                    session.type_of(&name, stack)
                    share
                    shown(&d.depends_on_refused[0])
                    shown(&d.name),
                    Some(&Among {
                    Some(lib) => format!("imported, of the dependency `{lib}`"),
                    Some(name) => Asked::For(checked.items_written(name)),
                    String::new()
                    sums,
                    text
                    text += &(keys_sorted(refused.line(file)).to_string() + "\n");
                    text += &listing;
                    true => "; to see the goals: `--goals`, or `antt check --allow-holes` on a module's file"
                    true => format!(
                    unread = true;
                    why,
                    why.kind(),
                    why.message
                    why.why()
                    | antt_elab::session::Verdict::BodyNotHanded => {
                    | antt_elab::session::Verdict::MemoryLimit
                    | antt_elab::session::Verdict::OutOfStack
                    | antt_elab::session::Verdict::StepLimit
                    |_| match proofs {
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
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
                    })),
                    })).collect::<Vec<_>>(),
                    }),
                    });
                    });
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
                 default is {} where no address-space limit applies)",
                 next argument: `{FLAG} 16GiB` (the default is {default})"
                " — what to try: docs/slow-checks.md in antt's source tree"
                ""
                ""
                ", links not rechecked: what is accepted here holds only if they are of one build"
                ", with {n} module(s) of its dependencies ({})",
                "-- reads of other modules' items: not recorded"
                "--allow-native-ext EXT,…"
                "--shared",
                "--step-limit N",
                "-j N",
                "; stopped before the end of the file"
                "`antt {cmd}` has no line"
                "`{flag}` has no line"
                "antt: --arena-nodes takes a number of term nodes between {lo} and {hi} (the \
                "antt: `--timings` is for core-format (.core.antt) files; for a surface file run `antt report {file}` — its JSON gives each declaration's `steps` (machine-independent) and `counters.elab_micros`/`kernel_micros` (wall clock)"
                "antt: `antt fmt` takes `--check` or `--stdout`, not both, and neither twice"
                "antt: `antt print` of a cached file (.oantt) lists the whole file, and takes no NAME and no `--standalone`. To print one declaration, give its source file"
                "antt: `antt {cmd}` takes {takes}, and {} arguments were given: {}{more}",
                "antt: cache: antt cannot tell which build it is: {}. So it runs without the cache: nothing is read from it or written to it, and nothing is taken on trust. Verdicts are unaffected.",
                "antt: removed {swept} stale temporary file(s) left in the cache by earlier interrupted checks; no action needed"
                "antt: the {what} could not be written to standard output: {e}"
                "antt: {file}: cannot list this record pack: {e}"
                "antt: {file}: not a checked-module artifact this build can read ({e})"
                "antt: {FLAG} takes a positive whole number with its unit, MiB or GiB, as the \
                "antt: {shown}: there is no {PROJECT_FILE} in this folder or in a folder above it, and the nearest one in or above the working directory, if there is one, has no library whose `src` holds this folder"
                "ANTT_CACHE_DIR {what}, so it is ignored; no cache directory — the cache is off"
                "ANTT_CACHE_DIR {what}, so it is ignored; using {} (set it to an absolute path, or pass --no-cache to turn the cache off)",
                "ask_at": pos(f.ask),
                "assumed": d.assumed,
                "assumed": d.assumed,
                "auxiliary": d.auxiliary.iter().map(antt_elab::report::aux_json).collect::<Vec<_>>(),
                "beside them {}",
                "clauses_unconfirmed": d.clauses_unconfirmed(),
                "clauses_unconfirmed": d.clauses_unconfirmed(),
                "counters": {
                "depends_on": kernel_view.as_ref().map_or_else(Vec::new, |v| v.depends_on.clone()),
                "depends_on_holes": d.depends_on_holes,
                "depends_on_unadmitted": d.depends_on_unadmitted,
                "depends_on_unadmitted": d.depends_on_unadmitted,
                "errors": errors_json(&d.errors, &span),
                "errors": errors_json(&d.errors, &span),
                "files_that_are_no_modules": [],
                "goal_count": d.goals.len(),
                "goals": d.goals.iter().map(|g| goal_json(g, &span)).collect::<Vec<_>>(),
                "implicit-binders",
                "internal",
                "kernel": antt_elab::report::kernel_json(kernel_view.as_ref()),
                "kernel_checked": d.status == antt_elab::session::Status::Admitted && !d.reused,
                "kind": blank_name(f.blank),
                "kind": d.kind.name(),
                "kind": d.kind.name(),
                "kind": e.kind.name(),
                "kind": w.kind(),
                "large-solution",
                "loaded": deps_loaded,
                "memory": {
                "message": antt_elab::report::header_warning_text(w),
                "modules": of_deps,
                "name": d.name,
                "name": d.name,
                "name": name,
                "no synopsis names `{flag}`"
                "not_admitted_in_full": failed_deps,
                "not_checked": null,
                "notes": notes_json(&d.noted, &span, Kinds::Named),
                "notes": notes_json(&d.noted_without_goals(), &span, kinds),
                "obligations": obligations_json(&d.obligations, &span),
                "obligations": obligations_json(&d.obligations, &span),
                "one",
                "own_modules": [],
                "print" => (!standalone).then_some(Wanted::Terms),
                "probe-not-judged",
                "reached_modules": [],
                "reused": d.reused,
                "signature": d.signature.name(),
                "solved-late",
                "span": [f.at.start, f.at.end],
                "span": span(d.span),
                "span": span(d.span),
                "span": span(e.span),
                "span": span(w.at()),
                "src": path(src_of(project, *lib)),
                "status": d.status.name(),
                "status": d.status.name(),
                "steps": {
                "summary": antt_elab::report::summary(&e.words()),
                "sums": null,
                "tactic-chose-data"
                "tactic-read-by-others",
                "the first at lines",
                "the usage text has no `antt {cmd}`"
                "them all",
                "this build has none".to_string()
                "type" => Some(Wanted::Type),
                "usage: antt print --json [-j N] FILE.oantt…|FILE.iantt…|DIR… (`antt print --help` says what each flag does)"
                "variable-like-a-constructor",
                "waited-for",
                "waiting-term",
                "with_holes": holed_deps,
                "{file}: no `_`, and no omitted implicit argument in a declaration whose elaboration ended"
                "{file}: not formatted: `antt fmt` lays out surface files (`.antt`), not core files (`.core.antt`)"
                "{file}: note: {n} module(s) that its `mod` lines declare were not checked: `antt check` on the file's folder checks them"
                "{holed_deps} with holes this library rests on: --allow-holes"
                "{in_modules} module(s) in part ({installed} declaration group(s))"
                "{loaded} unchanged, loaded from the cache (elaboration taken from it)"
                "{mfile}: module `{}` (imported) has {} in {decls} declaration(s){}; `antt check --allow-holes {mfile}` shows them",
                "{mfile}: module `{}` (imported) has {} in {decls} declaration(s){}; `antt check --allow-holes {mfile}` shows them",
                "{mfile}: {a} declaration(s) admitted, {r} rejected, {}{}{}{}{}{stopped}{reused_part}",
                "{n} at a limit, of these {}",
                "{own} of {groups} declaration group(s) of this file"
                "{} of {} imported module(s) whole{items}",
                "{}",
                "{}: library `{}`: no module under {}",
                "{}: warning: \"{}\" lists {name:?}, and none of this project's own libraries declares or rests on an axiom of that name: take it off the list",
                && ["stopped at the step limit", "outgrew the memory limit"]
                && let Some(why) = (p.components())
                &antt_elab::names::shown(&stands_in.name),
                &at(note.at).to_string(),
                &declaration,
                &e.words(),
                &format!("{flags}{guide}"),
                &format!("{}: {}: ", at(e.span), e.kind.name()),
                &many[..many.len().min(3)],
                &mut j,
                (
                (by_need.take_if(|it| checked.has_missed() || it.as_ref().is_err_and(no_body)))
                (flags.iter()).find(|flag| !["--check", "--stdout"].contains(&flag.as_str()));
                (m.decls.iter())
                (of_this.iter())
                )
                )
                )
                )
                )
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
                ),
                );
                );
                ..it
                ..options_under(limits(stack, step_limit, memory_limit, asked))
                ..options_under(limits(stack, step_limit, memory_limit, asked))
                .all(|cmd| COMMANDS.iter().any(|(name, _)| name == cmd))
                .and_then(|kb| kb.parse::<u64>().ok())
                .and_then(|l| l.split_whitespace().nth(1))
                .chain(checked.axioms_under(name))
                .chain(v.auxiliaries.iter().map(|a| a.0.as_str()))
                .chain(v.sorts.iter().map(String::as_str))
                .collect()
                .collect()
                .collect();
                .collect();
                .collect::<std::io::Result<Vec<_>>>()
                .count();
                .filter(|_| refusals_are_shown);
                .filter(|d| d.stands_in_with_holes())
                .filter(|r| !r.name.is_empty() && r.span.start <= note.at.start)
                .filter(|r| {
                .find(|(n, _)| *n == k)
                .find(|l| l.starts_with("VmHWM:"))
                .flat_map(|share| {
                .into_iter()
                .iter()
                .iter()
                .iter()
                .iter_mut()
                .map(|(_, v)| OsString::from(v))
                .map(|(again, why)| (again, verdict, why))
                .map(|(module, c)| caught_line(file, module, c)),
                .map(|share| threads.spawn(move || share.iter().map(line_of).collect::<Vec<_>>()))
                .map_err(refused)
                .max_by_key(|r| r.span.start)
                .modules
                .or_else(|| size.strip_suffix("GiB").map(|n| (n, 1u64 << 30)))?;
                .session
                .take_while(|&lib| !is_present[lib])
                .unwrap_or(d);
                // "could not look" is not "looked and found problems": said on stderr too, and
                // (`verdict` has its class)
                // (a body that has not come unwinds as a limit)
                // (a cluster of rows alone has a key that says so)
                // (a core file has no blanks; a file that was not analyzed is not asked again)
                // (a core file stops at its first error: a limit there is all that is known of it)
                // (a differential testing script reads the file and the count out of this sentence, in both forms)
                // (a library's modules are found under its `src/`; a file there that is none is in `unusable`)
                // (a path that does not end in `.antt` and is no file: `report` says why it cannot be read)
                // (admitted by its signature alone: an axiom, or under --allow-holes one with holes, which the text counts, or with its body refused)
                // (an unformatted file is rewritten in place, not formatted)
                // (as a text writes them)
                // (docs/elaborator/s5-metavariables.md §5.9), lifted `where` functions and compiled
                // (docs/packaging.md "Record packs"): its kernel items were admitted on trust; its
                // (in a line of a report a name is written by its pieces: it cannot end the line)
                // (listed after the summary: [`print_axioms`])
                // (of a module that was not admitted whole)
                // (of one declaration the print is the answer, as `nf`'s and `type`'s is; of the file, a part of the answer may be missing)
                // (one that is refused has its reason above its "has errors" line)
                // (the count is the file's word: a forged one must not overflow the sum)
                // (the notes first, as below)
                // (the verdicts of which [`out_of_room_line`] says that nothing was found wrong)
                // (under the hold: the process is not ended for its memory half-way through)
                // (what was not admitted in it counts as in the run that elaborated it)
                // (What was skipped in it counts as in the run that elaborated it, and so does its verdict, below.)
                // (without those that explain nothing but the goals, which are only counted here)
                // --allow-holes one with holes; and, for any declaration, the ones so admitted
                // `antt report DIR`: what `antt check DIR` checks, in the same way
                // `…_charged_bytes`: the most that those tasks' memory limits were held against: the rows, and
                // a dependency's module: shown only when something in it failed, so that an
                // a number, where the file's own declarations have the list `"goals"`: its length
                // admitted item that these mention directly (docs/elaborator/s7 §7.1a says what a
                // admitted on the declaration's behalf; and the kernel names of every other
                // and the largest peak among the kernel's checks of its items (generated
                // cases, which later types and messages name; `report::aux_json` cuts long texts
                // declaration and the kernel's check of it, one task each (with the second, for a
                // declaration the definitions generated from it (§6.7), one task per definition,
                // definitions' checks apart); counted like steps, so the same on every machine for
                // from a record, and for one that is not admitted
                // function by clauses, the tasks in which the kernel judges its written clauses), and for a data
                // held against them
                // import reported as "has errors" can be followed to the cause
                // in that module's own report (a rejected declaration's leftover holes included,
                // it): its own content hashes, with those of the definitions
                // its holes are counted here, whether or not it has errors
                // its own exit status
                // its status is has-holes or unsolved, so what its clauses and `elim` expressions were compiled to was not
                // kernel steps: elaborating the
                // metavariables created (holes apart) and solved while elaborating it, and the
                // name in it can be and what a consumer may rely on)
                // not elaborated this run but INSTALLED from the cache's per-declaration records
                // one build and one set of limits, and the recording run's for a reused declaration.
                // steps below are the recording run's, its micros this run's install time
                // summed; the step limit applies per task — where the check's effort went, in a
                // that stand under what the kernel holds of it, at any remove: those with holes (the axioms: `depends_on_axioms`, below)
                // the `_` or the application: byte offsets into the file, half-open
                // the definitions admitted ahead of this declaration: its shared implicit solutions
                // the KERNEL's view of this declaration (null where the kernel holds nothing for
                // the most row bytes those tasks' value stores held: the elaboration task's peak,
                // this declaration was admitted by its signature alone, with no body: an axiom, or under
                // unit that is the same on every run
                // vary between runs)
                // wall-clock microseconds of its elaboration and kernel admission (these two
                // where to ask for this one without the rest of the file's
                // whether THIS run's kernel checked it and admitted it: false for one installed
                // which the module's `"holes"` does not count)
                // with them the memos, the records, what conversion has parked and what a caller says that it holds
                0 => String::new(),
                _ => (!shared).then_some(Wanted::Value),
                _ => say(format_args!("{}", has_holes(mc.goals, mc.holes, assumed))),
                _ if d.kind == antt_elab::report::DeclKind::None => outside += 1,
                admitted: a,
                allow_holes,
                amiss.over_axioms.insert(m.name.as_str());
                antt_elab::artifact::build_unidentified_because().unwrap_or("?")
                antt_elab::names::shown(&m.name),
                antt_elab::names::shown(name),
                antt_elab::project::AXIOMS
                antt_elab::session::SessionRefused::Arena(antt_elab::session::ArenaRefused {
                antt_elab::session::Verdict::AcceptedWithHoles => {
                antt_lsp::info::info_of_a_stretch(&front_ends, &file, &src, stretch, &line_cols)
                antt_terms::syntax::ArenaCapacity::LARGE.nodes
                assert!(!line.ends_with(": "), "{cmd}: {line}");
                assert!(line.len() <= 200, "{cmd}: {} bytes: {line}", line.len());
                assert_eq!(taken, is_named, "antt {cmd} {flag}");
                assumed_clause(*assumed, *decls),
                assumed_clause(assumed, decls),
                axioms,
                axioms,
                axioms_part(&m.decls),
                began,
                behind.extend(names.iter().map(|c| (*c, format!("{of}.{}", text(*c)))));
                by_need = of.map(|name| value(checked, name));
                c.loaded, c.imports
                cache: cache_opt(no_cache, jobs),
                cache: cache_opt(no_cache, jobs),
                caught
                caught["module"] = json!(module);
                check_project(
                checked,
                checked.type_of(&name, stack)
                COMMANDS.iter().any(|(name, _)| *name == cmd),
                continue;
                continue;
                continue;
                continue;
                continue;
                continue;
                continue;
                cwd.as_ref()
                d.noted.retain(a_fault);
                declaration["block_parameters"] = json!({
                declaration["depends_on_axioms"] = d.depends_on_axioms.clone().into();
                declaration["depends_on_refused"] = d.depends_on_refused.clone().into();
                declaration["unfolding_help"] = antt_elab::report::unfolding_help_json(help);
                doc["antt"] = antt_json();
                doc["file"] = file.display().to_string().into();
                e,
                e.actual().as_deref(),
                e.expected().as_deref(),
                elaborates as before; nothing is promised of only some of them):\n";
                Err(code) => return code,
                Err(e) => return refused(e),
                Err(e) => return refused(e.to_string()),
                Err(e) => {
                Err(e) if e.kind == antt_terms::ErrorKind::UnknownDefinition => None,
                Err(why) => {
                Err(why) => {
                ExitCode::from(2)
                ExitCode::from(2)
                ExitCode::from(2)
                ExitCode::from(2)
                ExitCode::from(2)
                ExitCode::from(2)
                ExitCode::from(COULD_NOT_TELL)
                false => ExitCode::from(CALLED_INCORRECTLY),
                false => format!(" {}", names.join(", ")),
                false => out.text(format_args!("{}", i.render())),
                false => {
                fit
                FLAGS.iter().any(|(name, _)| name == flag),
                for (is_a_folder, path) in entries {
                for antt_elab::artifact::OwnedRead { read: r, owner } in &reads {
                for line in caught_lines(&rel(pf), &session.all_caught()) {
                format!(
                format!(
                format!("{e} elaborated and {l} loaded from the cache (elaboration taken from it)")
                format!("{failed} with errors")
                format!("{failed} with errors, of these {}", of_these.join(" and "))
                format!("{flag} {}", argument.trim_end_matches(']'))
                format!("{n} declarations are"),
                format: antt_elab::artifact::stated_format(bytes),
                format: None,
                found.push((folder, Err(Refused::unread(why))));
                from_artifact += 1;
                goals += d.goals.len();
                goals: g,
                goals_word(*goals),
                goals_word(goals),
                holes: h,
                holes_part(h, Some(g), &m.decls),
                i.refused.as_ref().map_or(ExitCode::SUCCESS, could_not_look)
                if !bare.is_empty() && erased(d, g) {
                if !builds {
                if !its.builds() {
                if !matches!(m.origin, ModuleOrigin::ArtifactInPart { .. }) {
                if !message.is_some_and(|m| m.starts_with("failed printing to")) {
                if !shows.is_empty() {
                if (jobs.is_some() || declared)
                if cmd == "check" && timings {
                if cmd == "check" {
                if cmd == "print" {
                if formatted != src
                if formatted != src {
                if holed_dep || !builds {
                if json {
                if let (Asked::For(none), Some(name)) = (&asked, &name)
                if let Err(code) = natives_over(std::path::Path::new(&file), natives) {
                if let Some(line) = out_of_room {
                if let Some(note) = rests_on(&file, &checked, (name.as_deref(), false)) {
                if let Some(root) = root {
                if let Some(through) = &c.through {
                if many.len() > 3 { " …" } else { "" },
                if only != Some(lib) {
                in_the_text.contains(&cmd),
                interfaces,
                interfaces: antt_elab::interface::Taken::Unlinked,
                is_present,
                it.map(|(text, left)| {
                j.as_object_mut().expect("an object").remove("kind");
                j["argument"] = json!(antt_elab::names::shown(&f.binder.name));
                j["head"] = json!(antt_elab::names::shown(&f.of));
                j["kind"] = kind.into();
                j["limit"] = limit.name().into();
                j["module"] = c.module.as_str().into();
                j["names"] = c.names.clone().into();
                j["related"] = (e.related.iter())
                j["sides_as_solved"] = true.into();
                j["spelling"] = c.spelling.as_str().into();
                j["unfolded_first"] = calls.to_vec().into();
                j["warning"] = true.into();
                json!({
                json!({
                keys_sorted(serde_json::json!({"file": file, "fillings": fillings_json(&a, &src)}))
                Kinds::All => Some(n.kind.key()),
                Kinds::Named => n.kind.name(),
                let (at, more) = (at(first), rest.len());
                let (c, by_signature) = (Counts::of(&m.decls), standing_in(&m.decls));
                let (c, by_signature) = (Counts::of(&m.decls), standing_in(&m.decls));
                let (unsolved, outside) = (unsolved_part(mc.unsolved), outside_part(mc.outside));
                let all: Vec<&str> = registry.names().into_iter().filter(wanted).collect();
                let asked = if cmd == "nf" {
                let asked = match &name {
                let axioms = axioms_part(&m.decls);
                let builds = m.verdict_were_its_axioms_accepted().builds();
                let by = (brought.as_deref().ok().filter(|_| is_laid)).map(|it| (it, width));
                let cluster = if key.starts_with("rows of ") {
                let computing = computing(&antt_elab::names::shown(&name));
                let counts = Counts::of(&reports_of(m));
                let exit = match name {
                let file = file.clone();
                let filled =
                let given = [Some(flag), value].into_iter().flatten();
                let held = (&checked.globals, &turns as _);
                let hole = g
                let holed_dep = standing_in(&m.decls) > 0;
                let holes = if mc.holes > 0 {
                let how = match opened(m) {
                let imported = match &m.library {
                let is_laid = matches!(&laid, Ok(Ok(it)) if *it == src);
                let is_named = named.iter().any(|n| n.split(' ').next() == Some(flag));
                let it = by_need.unwrap_or_else(|| value(&checked, &name));
                let limit = limit.expect("only an address-space limit takes the rule below LARGE");
                let mc = print_decls(&mfile, &m.src, &reports_of(m), None, goals(m), out);
                let message = (payload.downcast_ref::<String>().map(String::as_str))
                let module = project.and_then(|it| Some(it.name_of(&it.module_of(path)?)));
                let more = with_what_is_named_after_it(g, item, turns);
                let most = |of: &dyn Fn(&antt_elab::session::DeclReport) -> u64| -> u64 {
                let mut args: Vec<String> = given.map(str::to_string).collect();
                let mut caught = antt_elab::report::caught_json(c);
                let mut shown = g.clone();
                let name = antt_elab::names::shown(name.as_deref().unwrap_or_default());
                let name = name.expect("parsed above");
                let named: Vec<&str> = spec.split(',').map(str::trim).collect();
                let names = Vec::from_iter(leaves.iter().map(|leaf| leaf.text(src)));
                let new = antt_elab::fmt::with_the_new_imports((&src, own), stack, &plugins, by);
                let no_body = |e: &antt_text::refusal::Refusal| {
                let of = name.as_deref().filter(|_| alone == Some(Wanted::Value));
                let of = toks.declared(&m.src, data.name);
                let own = module.as_ref().and_then(|it| it.rsplit('.').next());
                let pick = |keep: &dyn Fn(usize) -> bool| {
                let project = antt_elab::project::Project::locate(path).ok().flatten();
                let refused =
                let rejected = match mc.rejected {
                let said = antt_elab::report::unused_on_a_line_text(&names);
                let said = antt_elab::report::unused_use_text(leaf.text(src));
                let shared = |_| checked.normal_form_shared(&name, &src, stack);
                let shown = d.noted_without_goals().len();
                let shows = antt_elab::report::holes_shown_text(g, |place| at(place).to_string());
                let Some(new) = new.transpose() else {
                let stated = antt_text::names::stated(&name);
                let sum = |of: &dyn Fn(&antt_elab::session::DeclReport) -> u64| -> u64 {
                let taken = take_flags(cmd, &mut args, registry).is_ok() && args.is_empty();
                let text = antt_elab::report::goal_text_after(&shown, before.replace(g));
                let turns = |d| checked.out_of_turn(d);
                let usable = refused_part(&m.decls);
                let value = match flag {
                let wanted = |it: &&str| {
                let what = match verdict {
                let why = &stopped.why;
                let why = format!("cannot list this folder: {e}");
                limits_part(&session.globals),
                many.len(),
                match asked {
                match checked_naming(&file, &src, asked, serves, opts, &jobs) {
                match e.kind {
                match e.kind {
                match goals_not_shown && of_this.iter().all(|m| goals(m) == Goals::Counted) {
                match progress::shown(&computing, shared) {
                match project_named(std::path::Path::new(&file)) {
                n => format!(" ({n} kernel item(s))"),
                name.trim_end() == antt_elab::names::written(antt_text::names::bare(&d.name))
                named.iter().any(|name| name == flag),
                names.join(", ")
                native_part(
                natives,
                natives,
                no_advice,
                no_modules_part(part.unusable.len())
                None => {
                None => {}
                None => {}
                not_there(&here, pf, project, lib);
                note,
                nothing_said(stopped)
                of_deps_notes.join("; ")
                of_these.push(format!(
                of_these.push(format!("{antt_bugs} with only internal errors in antt"));
                of_these.push(stopped_early_part(stopped_early));
                of_this,
                of_this,
                Ok((listing, left)) => {
                Ok(all)
                Ok(chosen) => chosen.core_session(g),
                Ok(clusters) => (clusters.into_iter())
                Ok(keys_sorted(doc).to_string() + "\n")
                Ok(new)
                Ok(s) => Some(s),
                Ok(still) => is_read = still,
                Ok(text) => j["text"] = json!(text),
                on_kernel_stack(move |stack| {
                order,
                out += &format!(
                out,
                out,
                out.line(format_args!(
                out.line(format_args!(
                out.line(format_args!("{at}: warning: nothing in this file uses {more} more name(s) that `use` lines bring in, from here on (`antt report` has each, under `unused_use`)"));
                out.line(format_args!("{}: warning: {said}", at(&leaves[0])));
                out.line(format_args!("{}: warning: {said}", at(leaf)));
                out.text(format_args!("{text}"));
                outside: o,
                outside_part(o)
                own.extend(
                p.display()
                part,
                part,
                print_header_warnings(&mfile, &m.src, &m.header_warnings, out);
                print_native_warnings(&session.table, out);
                print_unused(&mfile, &m.src, &m.unused, false, out);
                progress::shown(
                project,
                project.libraries[lib].name,
                record_pack: false,
                record_pack: true,
                refused = true;
                refused_part(&m.decls),
                rejected: r,
                rel(pf),
                rel(pf),
                rel(src_of(project, lib))
                return check_surface(&file, &src, opts, &jobs, out);
                return Err(ExitCode::from(2));
                return Err(ExitCode::from(COULD_NOT_TELL));
                return exit;
                return ExitCode::from(2);
                return ExitCode::from(2);
                return ExitCode::from(2);
                return ExitCode::from(2);
                return ExitCode::from(2);
                return ExitCode::from(2);
                return ExitCode::from(tally.status);
                return match print_held(&file, held, asked, standalone, stack) {
                return miscalled("fmt", &[(*other).clone()]);
                return None;
                return session_refused(&refused);
                s.admitted = s.admitted.saturating_add(c.admitted);
                s.admitted = s.admitted.saturating_add(declarations);
                s.admitted = s.admitted.saturating_add(declarations);
                s.assumed += by_signature;
                s.assumed += by_signature;
                s.assumed += counts.holes;
                s.deps_loaded += usize::from(loaded(m));
                s.goals_not_shown |= c.holes > 0;
                s.goals_not_shown |= c.holes > 0;
                s.goals_not_shown |= counts.holes > 0;
                s.holed_deps += usize::from(standing_in(&m.decls) > 0);
                s.loaded += 1;
                s.loaded += 1;
                s.of_deps += 1;
                s.rejected += c.rejected + c.holes + c.unsolved - by_signature;
                s.rejected += c.rejected + c.holes + c.unsolved - by_signature;
                s.rejected += counts.rejected;
                say(format_args!(
                say(format_args!(
                say(format_args!(
                say(format_args!(
                say(format_args!(
                say(format_args!(
                say(format_args!(
                say(format_args!(
                say(format_args!(
                say(format_args!(
                say(format_args!("antt lsp: {e}"));
                say(format_args!("antt: cannot read {file}: {e}"));
                say(format_args!("antt: cannot read {file}: {e}"));
                say(format_args!("antt: cannot write the answer: {e}"));
                say(format_args!("antt: no front end reads {file}"));
                say(format_args!("antt: no front end reads {file}"));
                say(format_args!("antt: no front end reads {file}"));
                say(format_args!("antt: the stretch ends before it begins"));
                say(format_args!("antt: {file} has no line {line}"));
                say(format_args!("antt: {FLAG} given twice"));
                say(format_args!("antt: {refused}"));
                say(format_args!("antt: {why}"));
                say(format_args!("antt: {why}: rename it"));
                say(format_args!("rejected [{}]", e.kind.name()));
                say(format_args!("{file}: not formatted: {why}"));
                say(format_args!("{file}:{e}"));
                say(format_args!("{file}:{}", e.render(&src)));
                say(format_args!("{line}"));
                say(format_args!("{}", elaborator_bug_line(&mfile)));
                self.gone = true;
                shown.join(" ")
                shown.saturating_sub(d.noted.len())
                shown.uses.retain(|_| gathered.is_none());
                Some((items, ..)) => {
                Some((items, ..)) if opened(m) => {
                Some(Err(refused)) => {
                Some(Ok(line)) => text += &line,
                Some(s) => {
                Status::Admitted => admitted += 1,
                Status::Axiom => {}
                Status::HasHoles => holes += 1,
                Status::Rejected | Status::Skipped => rejected += 1,
                Status::Unsolved => unsolved += 1,
                std::panic::resume_unwind(payload)
                stopped_early_part(stopped)
                sums,
                sums: s,
                tell_where_its_names_are(file, src, &mut checked, stack);
                text += "\n    ";
                text += &format!("-- {cluster}{}\n", antt_text::names::stated(&key));
                text += line;
                true => " none".to_string(),
                true => out.line(format_args!("{}", keys_sorted(i.json()))),
                true => session_refused(&refused),
                true => {
                trusted_items = usize::saturating_add(trusted_items, items);
                trusted_part(trusted_items, installed),
                Turn::Checked {
                Turn::NotListed(why) => {
                Turn::NotReached => j["not_checked"] = "not-reached".into(),
                Turn::NotThere => j["not_checked"] = "no-source-root".into(),
                unopened_part(unopened, unopened_items),
                unread = true;
                unsolved: u,
                unsolved_part(u),
                use antt_elab::shared::NotShared;
                use antt_text::FrontErrorKind::{Kernel, ResourceLimit};
                Verdict::Accepted | Verdict::AcceptedWithAxioms => {}
                Verdict::AcceptedWithHoles => s.holed += 1,
                Verdict::NoModule => {
                Verdict::OutOfMemory
                Verdict::RejectedElaboratorBug => {
                Verdict::RejectedUser => {
                why,
                why: "`--json` gives a module's checked file, and this is a record pack: `antt print` without the flag lists it".into(),
                why: format!("its part of module {module}: {}", it.why),
                {
                {
                {
                | Verdict::BodyNotHanded => s.at_a_limit += 1,
                | Verdict::MemoryLimit
                | Verdict::OutOfStack
                | Verdict::StepLimit
                || !d.errors.is_empty()
                || !d.noted_without_goals().is_empty()
                || !d.obligations.is_empty()
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                } => {
                } else {
                } else {
                } else {
                } else {
                })
                })
                })
                })
                })
                })
                });
                });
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
                };
                };
                };
                };
             or on memory is the likely cause: ulimit -u, ulimit -d, or a container's limit on \
             processes or memory"
            ""
            "",
            ", …"
            "--arena-nodes N for the arena; a machine with more memory, or a smaller -j",
            "--memory-limit SIZE for memory (no option raises a fixed limit, so do what its line says); or a proof that computes less, or is split",
            "--step-limit N; or a proof that computes less, or is split",
            ". But not as the text stands: antt met a hole in it, and accepts a text with a hole only under --allow-holes"
            "; nothing from the cache ({} imported module(s) elaborated)",
            "; nothing of it was checked"
            "; {decls} unchanged declaration(s) of {in_modules} module(s) elaborated this run installed from their records with their kernel items admitted on trust"
            "; {items} kernel item(s) of the loaded modules admitted on trust, not checked again (--no-cache checks everything)"
            "; {modules} of the unchanged module(s) not opened: this run's kernel saw none of their {items} item(s) (--no-cache checks everything)"
            "; {n} module(s) taken from the cache import an extension's module themselves: the runs that cached them, and those that cached what rests on them, checked with native code enabled"
            "[--check | --stdout] FILE…",
            "[flags] FILE[:LINE:COL[-LINE:COL]]",
            "a text nested less deeply; or, where an earlier run has left its result in the cache, a run that loads it, which takes less stack than elaborating",
            "admitted": admitted,
            "admitted": admitted,
            "admitted": admitted,
            "admitted_by_signature": assumed,
            "admitted_by_signature": standing_in(&m.decls),
            "antt report: {file} is not a surface-language file (core-format files have no report yet)"
            "antt: `--allow-holes` applies to surface-language files and projects, not to a core file"
            "antt: `--no-advice` works on one .antt file, not on a folder"
            "antt: `--shared` applies to surface-language files, not to a core file"
            "antt: `antt {cmd}` takes {takes}, and `{one}` alone was given"
            "antt: `antt {cmd}` takes {takes}, and none was given"
            "antt: `{flag}` is not a flag that `antt {cmd}` takes (or it was given twice)"
            "antt: `{spec}` is none of FILE, FILE:LINE:COL and FILE:LINE:COL-LINE:COL, with each LINE and COL a whole number"
            "antt: an interface is printed as JSON only: `antt print --json {file}`"
            "antt: cache: could not write to the cache directory ({why}). This run's verdicts are unaffected; later runs will repeat the work this run could not save until the directory is writable. Set ANTT_CACHE_DIR to a writable directory, or pass --no-cache to turn the cache off."
            "antt: no interface was written: `antt check --interfaces` {of} says what is not accepted"
            "antt: out of room: this process holds {} MiB of memory, over its limit of {} MiB (--process-memory SIZE; by default nine tenths of the machine's memory, or of the container's). antt stops here, and reports and saves nothing more. This is no verdict on any text: a run with more room, or with a smaller -j N where the command takes one, may go through. If one declaration takes the memory, a --memory-limit SIZE well under this limit, where the command takes one, stops that declaration alone, and the run then names it; but first it checks again each imported module that was cached under a larger one",
            "antt: {file} is not a surface file (`.antt`, not `.core.antt`): it has nothing for antt to fill in"
            "antt: {FLAG} given twice; name every axiom in one list"
            "antt: {FLAG} given twice; name every extension in one list"
            "antt: {FLAG} takes a comma-separated list of axioms, each by its whole name, as in lib.M.f"
            "antt: {FLAG} takes a comma-separated list of extension names ({})",
            "antt: {n} interface(s) taken on trust{terms} (--no-cache is refused here: to check those modules, mount their folder)"
            "antt: {to} looks like a source or project file, so no interface is written over it. Choose a name like `lib.iantt`."
            "arena_nodes": limits.arena_capacity().nodes,
            "at": pos(c.offset),
            "axiom(s), which nothing proves and at which a computation can stop",
            "axioms": axioms_in(&m.decls),
            "delete": c.delete,
            "dependencies": {
            "elab_micros": counters.elab_micros,
            "elab_peak_bytes": checked.decls.iter().map(|d| d.memory.elaboration_peak_bytes).max().unwrap_or(0),
            "elab_peak_charged_bytes": checked.decls.iter().map(|d| d.memory.elaboration_peak_charged_bytes).max().unwrap_or(0),
            "elab_steps": steps.0,
            "errors_outside": c.outside,
            "F.antt:   in `f` of module `L.A` (a-sides-normal-form): kernel invariant violated"
            "F.antt:   in `f` of module `M` (a-sides-normal-form): kernel invariant violated"
            "F.antt:   in `f` of module `M` (its-own-run): kernel invariant violated"
            "F.antt:   in `«in»` of module `M` (its-own-run): kernel invariant violated"
            "files_that_are_no_modules": no_modules,
            "generated_steps": steps.2,
            "insert": c.insert,
            "installed_declarations": installed,
            "installed_in_modules": installed_in,
            "is empty".to_string()
            "kernel item(s) admitted on trust, from the cache",
            "kernel_items_on_trust": trusted_items,
            "kernel_items_unopened": unopened_items,
            "kernel_micros": counters.kernel_micros,
            "kernel_peak_bytes": checked.decls.iter().map(|d| d.memory.kernel_peak_bytes).max().unwrap_or(0),
            "kernel_peak_charged_bytes": checked.decls.iter().map(|d| d.memory.kernel_peak_charged_bytes).max().unwrap_or(0),
            "kernel_steps": steps.1,
            "libraries"
            "libraries": libraries_checked,
            "libraries_unchecked": libraries_unchecked,
            "library"
            "memory_bytes": limits.max_bytes,
            "memory_bytes": limits.max_bytes,
            "metas_created": counters.metas_created,
            "metas_solved": counters.metas_solved,
            "module(s) whose elaboration came from the cache (--no-cache elaborates and checks them afresh)",
            "modules": modules,
            "modules": own_modules,
            "modules_at_a_limit": at_a_limit,
            "modules_at_a_limit": own_at_a_limit.len(),
            "modules_at_a_limit_among_dependencies": of_dependencies_at_a_limit.difference(own_at_a_limit).count(),
            "modules_loaded": loaded,
            "modules_only_waiting": waiting,
            "modules_over_axioms_not_accepted": over_axioms.len(),
            "modules_stopped_early": stopped_early + stopped_at_a_limit,
            "modules_stopped_early": stopped_early + stopped_at_a_limit,
            "modules_unopened": unopened,
            "modules_with_errors": failed,
            "modules_with_errors": own.len(),
            "modules_with_errors_among_dependencies": of_dependencies.difference(own).count(),
            "modules_with_holes": holed,
            "modules_with_only_internal_errors": antt_bugs,
            "native extension(s) enabled (--allow-native-ext, or the project file)",
            "not_admitted": rejected,
            "not_admitted": rejected,
            "offset": c.offset,
            "one FILE, FILE:LINE:COL or FILE:LINE:COL-LINE:COL",
            "one or more FILEs, or exactly one with --stdout",
            "parts_of_very_large_terms": limits.max_steps.saturating_mul(antt_terms::store::TOIL_PER_STEP),
            "parts_of_very_large_terms": limits.max_steps.saturating_mul(antt_terms::store::TOIL_PER_STEP),
            "process_memory_bytes": process_memory().ok().filter(|&most| most != u64::MAX),
            "rejected": c.rejected,
            "steps": limits.max_steps,
            "steps": limits.max_steps,
            "the checking thread's stack, and perhaps what one task may hold or its steps too: each `ResourceLimit:` line says which",
            "the steps that one task may take",
            "the term arena or the machine's memory, and perhaps another limit too: each `ResourceLimit:` line says which",
            "undetermined": c.unsolved,
            "usage: antt COMMAND …, with COMMAND one of {} (`antt help` has every command and flag)",
            "usage: antt info [flags] FILE[:LINE:COL[-LINE:COL]] (`antt info --help` says what each flag does)"
            "what one task may hold or a fixed limit of antt, and perhaps its steps too: each `ResourceLimit:` line says which",
            "with_holes": c.holes,
            "{assumed} of them admitted by their signatures: --allow-holes"
            "{elsewhere} more at a limit among the dependencies"
            "{elsewhere} more with errors among the dependencies"
            "{file}: axiom: {}",
            "{file}: it declares 1 axiom, which nothing proves:"
            "{file}: it declares {n} axioms, which nothing proves:"
            "{file}: note: a native extension is enabled, and `antt check` uses none in a core file: this print may not check by itself"
            "{file}: note: this answer rests on {} (`antt report` has more, under `trust`)",
            "{file}: note: what was asked for is built into the kernel, and every session has it. A core file that declares it is refused, so this print will not check as a file"
            "{file}: note: {} note(s) or warning(s) in {} imported module(s) aren't shown. `antt report {file}` lists them",
            "{file}: {AXIOM_NOT_ACCEPTED}: this check does not accept the axiom `{axiom}`. To accept it, pass `--allow-axioms {axiom}`"
            "{file}: {they} a bare `name = ?` ({at} {}): no goal block (it would hold the signature again, its unfolded form, the section's variables). To see {one}: name the hole, `name = ?h`, or write the binders, `name x y = ?`. `antt report` has {all}",
            "{file}: {} imported modules have holes, {} in {decls} declaration(s){}: {} and {} more; `antt check --allow-holes FILE` on a module's file shows its own",
            "{head}. This process has no address-space limit (ulimit -v), so a limit on threads \
            "{n} of values (--memory-limit; the default is {d})"
            "{of}: axiom: {}",
            "{of}: what was checked declares or rests on 1 axiom, which nothing proves:"
            "{of}: what was checked declares or rests on {n} axioms, which nothing proves:"
            "{} declarations skipped because of other modules",
            "{} over an axiom that is not accepted",
            "{}",
            "{}",
            "{}",
            "{}: for each goal above: {said}",
            "{}: library `{}`{folder}: {modules} module(s){modules_part}, {admitted} declaration(s) admitted{assumed_part}, {rejected} not{deps_part}{}",
            "{}: note: only dependencies outside this folder{whose} declare or rest on {}; {own} do not",
            "{}: note: {} admitted declaration(s) rest on a refused definition, or on one that left something undetermined, and are not proved yet: {}{more}",
            && !m.decls.iter().any(|d| d.reused),
            && (before.trim().strip_suffix('=')).is_some_and(|name| {
            && contents.is_none_or(|e| e.trim_end_matches("!}").trim().is_empty())
            && g.name.is_none()
            && g.probe.is_none()
            && indent(before) == indent(&src[line_start(d.span.start as usize)..])
            && let Err(e) = std::io::stdout().lock().flush()
            && let Err(e) = std::io::stdout().lock().write_fmt(text)
            && m.origin.kernel_checked()
            && serves(&checked)
            && src[end..line_end].trim().is_empty()
            && under.is_none_or(|l| indent(l) <= indent(before))
            &antt_elab::message::antt_syntax::the_commands_flags(&e.message),
            &checked.globals,
            &checked.plugins(),
            &checked.table,
            &format!("{}: {}: ", at(e.span), e.kind.name()),
            &m.src,
            &mfile,
            &reports,
            &trust,
            (0, _) => format!("  {}: insert `{}`\n", at(c.offset), c.insert),
            (0, _) => {}
            (0, l) => format!("{l} loaded from the cache (elaboration taken from it)"),
            (0usize, 0usize, 0usize, 0usize, 0usize, 0usize);
            (_, true) => format!("  {}: delete `{old}`\n", at(c.offset)),
            (e, 0) => format!("{e} elaborated"),
            (e, l) => {
            (entries.map(|entry| entry.and_then(|e| Ok((e.file_type()?.is_dir(), e.path())))))
            (holed.iter()).fold((0, 0, 0), |(g, d, a), h| (g + h.2, d + h.3, a + h.4));
            (missing.iter()).for_each(|&lib| not_there(here, pf, &project, lib));
            (n, 0) => parts.push(format!("{n} at a limit")),
            (n, stopped) => parts.push(format!(
            (None, _) => flag.to_string(),
            (None, Some(argument)) if argument.ends_with(']') && !argument.starts_with('-') => {
            (number(line) && number(col)).then(|| std::path::Path::new(file))
            (Ok(l), Ok(c)) => (c, l, f.to_owned()),
            (part.modules.iter().map(|&at| &session.modules[at])).collect();
            (prefixes.find(|p| all.contains(p))).is_some_and(|module| these.contains(module))
            (session.modules.iter().chain(&session.opened_for_nothing)).flat_map(|m| {
            (session.opened_for_nothing.iter().map(|m| &m.name[..])).collect();
            (shares.into_iter())
            (Some(alone), _) => alone.to_string(),
            )
            )),
            )),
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
            ));
            ));
            ));
            ));
            ));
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
            ..opts
            ..opts.clone()
            .and_then(|()| std::fs::rename(&new, at))
            .and_then(|c| p.strip_prefix(c).ok())
            .and_then(|c| p.strip_prefix(real(c)?).ok().map(|r| r.to_path_buf()));
            .and_then(|header| header.json(bytes));
            .as_ref()
            .chain(rested_on.iter().map(|axiom| axiom.whole_name()))
            .checked
            .collect();
            .collect();
            .collect();
            .collect();
            .collect();
            .collect::<Vec<&str>>()
            .collect::<Vec<_>>()
            .collect::<Vec<_>>()
            .collect::<Vec<_>>(),
            .collect::<Vec<_>>(),
            .concat(),
            .copied()
            .display()
            .expect("a part for each library that was checked");
            .filter(|n| !flagged.contains(n))
            .filter_map(|one| one.strip_prefix("antt ").unwrap_or(one).split(' ').next())
            .find(|(f, _)| *f == name)
            .find(|it| !it.verdict().builds());
            .find(|it| it.0 > 100 && one.len() > 180);
            .flat_map(|line| line.split(" | antt "))
            .holding(antt_elab::session::Held::new(true).into())
            .holding(std::rc::Rc::clone(&held));
            .inspect_err(|_| _ = std::fs::remove_file(&new))
            .into();
            .into();
            .into();
            .iter()
            .iter()
            .iter()
            .map(|(m, verdict)| module_json(m, verdict, &holes, Kinds::Named))
            .map(|(module, c)| {
            .map(|a| {
            .map(|brought| antt_elab::fmt::format_among(&src, stack, &plugins, brought, width));
            .map(|d| {
            .map(|h| antt_elab::names::shown(&h.1))
            .map(|line| line.trim_start_matches("usage:").trim())
            .map(|name| antt_elab::names::shown(&name).to_string())
            .map(|refused| Ok((refused?, out.write_all(b"\n")?, out.flush()?).0));
            .map_err(|e| format!("not a checked-module artifact this build can read ({e})"))
            .map_or("", |(_, what)| what);
            .map_or(1, |n| n.get().min(antt_text::pool::MAX_DEFAULT_THREADS))
            .match_indices(" [")
            .modules
            .next()
            .past_holes()
            .session
            .take(HOLED_SHOWN)
            .take_while(|line| !line.starts_with("antt help"))
            .to_string()
            .unwrap_or(p)
            .with_cache(cache_opt(false, None))
            .with_kernel(kernel);
            .with_kernel(kernel);
            .with_natives(NativeSet::none_of(registry))
            .with_whole_types(type_limit)
            // (a library that is checked by its own folder is held in full, whoever wrote it)
            // (a library that was checked may be another's dependency: its modules are counted once, as its own)
            // (a module loaded from its checked artifact)
            // (a panic that nothing caught, which is a bug in antt, unless a stream could not be written: `print!` and `eprintln!` panic when a write
            // (a scope error outside any declaration group has no name to cite)
            // (a task's step or memory limit, not the machine's; said at the end of the message's first line, since the message can
            // (advice for a reader of the lines: the document has each module's `"holes"`)
            // (an axiom that is not accepted is counted apart, of a module from the cache too; `verdict` has its class)
            // (an internal fault the verdict may not show: findable as data, in an import's notes too)
            // (apart: nothing was found wrong in them)
            // (counted as the report counts them, `HoleCounts`: the goals of declarations whose status
            // (digits only: `parse` alone would take a leading `+`)
            // (modules read again because their source or something they read changed)
            // (none is come to: the run's words end at the one that could not be listed)
            // (null: none)
            // (of a module whose goals are only counted, one that the named file imports or any module
            // (of either sort)
            // (of the modules with errors, those with no error of the user's in them, when any)
            // (s7 §7.2: present only when true)
            // (said at the turn of the first library that has a source root, after those before it that have none)
            // (the libraries before it in the order have been reported)
            // (The refusal of a `mutual` block and the notes on it are all in the report of one member, and a note's place can lie in
            // (what `antt check` labels `warning:`)
            // (worked out where it is printed: a dependency's module that is in order prints nothing, and a library may reach many)
            // `"abridged": true`
            // a line for stderr on what was printed
            // a module loaded from its checked artifact (its source and everything beneath it
            // another member's text. Such a note is labeled by that member. It is the last declaration whose name stands at or
            // be cut short)
            // before the note's place, a report's span being its name. It is taken for a member of the same refused block if it is
            // every module's errors in full, its holes counted on its summary line but under `--goals`: a project's
            // fails. Neither is used in this file ([`Out`], [`say`]); a crate that antt links may use one)
            // goal blocks would run to thousands of lines on a tree of erased proofs, and one
            // has a store of its own)
            // has no legend
            // IS has-holes; a rejected declaration's leftover holes are not counted — its errors are
            // it (spec §4.12; docs/elaborator/s7 §7.1 says when the key is absent, and which way it errs)
            // module's are what `antt check` on its file (or `antt report`) gives
            // of `antt check DIR`, the cause and the count are what matters)
            // of a refused function whose refusal waited on abstract definitions: what came of running it again with
            // of its report: `reports_of`
            // one line per module, as `antt check FILE` ends a file: which modules were checked
            // quoted term too long to be useful is cut in its middle, and the object then says
            // records, its kernel items admitted on trust, nothing of it elaborated; what there is
            // rejected with no error of its own, while this report has one. Every other note keeps this report's name.)
            // said only of a declaration that rests on an axiom: the axioms that stand under what the kernel holds of it, at any remove
            // the largest of the declarations' `memory` figures (a maximum, not a sum: each task
            // the message, and the two types it shows as data (s7 §7.2: each only when shown); a
            // the places the message's legend names, as data (s7 §7.2); absent when the message
            // the protocol: exit without a prior shutdown is exit code 1
            // those unfolded (docs/elaborator/s4-bidirectional-rules.md §4.14); absent otherwise
            // unchanged since the run that wrote the artifact): counted by what it
            // what is shown — though under `Goals::Blocks` they are still printed)
            // which limit raised it, where that is known (s7 §7.2)
            // which parameters of the `module _` blocks around it a definition uses. It takes them all, used or not, and so does every mention of
            0 => format!("{}GiB", bytes >> 30),
            0 => String::new(),
            0 => String::new(),
            0 => {}
            1 => ("1 declaration is".to_string(), "line", "it", "it"),
            [
            [
            [
            ["--check", "--stdout"]
            ["fmt [--check | --stdout] [--turn-imports] FILE…"]
            [] => lsp(registry, kernel),
            [dir, to] => (dir.clone(), to.clone()),
            [f] if f == "--stdio" => lsp(registry, kernel),
            [file] => tokens(file, no_cache, step_limit, type_limit, (natives, kernel)),
            [file] => {
            [spec] => info(spec, json, no_cache, step_limit, (natives, kernel), out),
            ]
            ]
            ]
            _ => format!("  {}: replace `{old}` by `{}`\n", at(c.offset), c.insert),
            _ => format!("{} of `{}`", f.binder.shown(), f.of),
            _ => format!("{}MiB", bytes >> 20),
            _ => return malformed(),
            _ => say(format_args!("antt: {}", antt_text::words::in_words(&e))),
            _ => Vec::new(),
            _ => Written::UntilItFailed(e),
            _ if rest.is_empty() => Some(format!("{takes}, and none was given")),
            _ if standalone => Some("`--standalone` has no meaning with `--json`".to_string()),
            a.caught
            a.ends_with(".oantt") || a.ends_with(".iantt") || std::path::Path::new(a).is_dir()
            admitted,
            admitted,
            admitted,
            all.0 += 1;
            all.1 += s.modules;
            all.2 = all.2.saturating_add(s.admitted);
            all.3 += s.rejected;
            all.assumed.into_iter().collect()
            amiss.libraries_unchecked += 1;
            amiss.libraries_unchecked += 1;
            amiss.no_modules += part.unusable.len();
            amiss.over_axioms.len()
            amiss.stopped_at_a_limit += s.stopped_at_a_limit;
            amiss.stopped_early += s.stopped_early;
            antt_bugs,
            antt_bugs,
            antt_elab::artifact::kernel_build(),
            antt_elab::elab::Blank::Underscore => "`_`".to_string(),
            antt_elab::names::shown(&name)
            antt_elab::report::advice_json(&mut j, &e.message.finding(), e.advice().as_deref());
            antt_elab::report::beneath_json(&mut j, &e.message, &e.related);
            antt_elab::report::matter_json(&mut j, &e.message, span);
            antt_elab::report::message_json(
            antt_elab::report::message_json(&mut j, &n.words(), None, None);
            antt_elab::report::terms_json(&mut j, &e.message);
            antt_elab::session::ModuleOrigin::Artifact { items, .. }
            antt_elab::session::ModuleOrigin::Source => {}
            antt_elab::session::ModuleOrigin::SourceCached
            antt_elab::session::ModuleOrigin::SourceOnly(_) => source_only += 1,
            antt_elab::session::ModuleOrigin::SourceUnwritten(_) => unwritten += 1,
            antt_elab::session::Status::Admitted,
            antt_elab::session::Verdict::Accepted
            antt_lsp::info::info(&front_ends, &file, &src, offset, &line_cols)
            antt_terms::native::NativeSelectError::MissingRequirement { name, requires } => {
            antt_text::names::stated(axiom)
            args.drain(i..i + 2);
            args.drain(i..i + 2);
            args.drain(i..i + 2);
            args.remove(k);
            asked,
            assert!(
            assert!(
            assert!(
            assert!(
            assert!(!synopses.is_empty(), "{cmd}");
            assert!(help.starts_with(&format!("usage: antt {cmd}")), "{help}");
            assert_eq!(j, named);
            assert_eq!(j["kind"], note.kind.key(), "{j}");
            assert_eq!(j["message"], "words", "{j}");
            assert_eq!(kind, note.kind.name(), "{j}");
            assert_eq!(warning, is_one.then(|| true.into()), "{j}");
            assumed,
            assumed,
            assumed_clause(assumed, decls),
            at(first.span),
            at(last.span)
            at_a_limit,
            at_a_limit,
            axioms.len(),
            blocks.extend(*name);
            c.imports
            caught
            caught("f", CaughtDuring::ASidesNormalForm),
            caught("in", CaughtDuring::ItsOwnRun),
            caught,
            caught["module"] = (*module).into();
            changes: Vec::new(),
            checked.elaboration_from_cache().len(),
            checked.group_records.len(),
            CHECKING
            commands.join(", ")
            continue;
            continue;
            continue;
            continue;
            continue;
            continue;
            continue;
            continue;
            counters.elab_micros += d.counters.elab_micros;
            counters.kernel_micros += d.counters.kernel_micros;
            counters.metas_created += d.counters.metas_created;
            counters.metas_solved += d.counters.metas_solved;
            d.blame() == antt_elab::session::Blame::Nobody && !d.noted.iter().all(a_fault)
            d.kind,
            d.name.clone(),
            d.span,
            d.stands_in_refused() && d.status.is_rejected() == rejected
            d.status != Status::Admitted
            declaration
            declaration: "f".to_string(),
            declaration: declaration.to_string(),
            deps_loaded,
            deps_loaded,
            during,
            during: CaughtDuring::ItsOwnRun,
            e,
            elaborations: 3,
            env!("CARGO_PKG_VERSION"),
            env(&[("ANTT_CACHE_DIR", "rel/dir"), ("XDG_CACHE_HOME", "/x")]),
            Err(code) => return code,
            Err(code) => return code,
            Err(e) => return refused(e.to_string()),
            Err(e) => {
            Err(e) => {
            Err(e) => {
            Err(e) => {
            Err(e) => {
            Err(e) if e.kind() == std::io::ErrorKind::BrokenPipe => {
            Err(ExitCode::from(2))
            Err(ExitCode::from(2))
            Err(ExitCode::from(2))
            Err(ExitCode::from(2))
            Err(ExitCode::from(2))
            Err(match missing.is_empty() {
            Err(Refused {
            Err(session_refused(&refused))
            Err(why) => Err(Refused {
            Err(why) => {
            Err(why) => {
            Err(why) => {
            ExitCode::from(2)
            ExitCode::from(2)
            ExitCode::from(CALLED_INCORRECTLY)
            ExitCode::from(COULD_NOT_TELL)
            ExitCode::SUCCESS
            failed,
            failed,
            failed_deps,
            failed_deps,
            false => ExitCode::from(COULD_NOT_TELL),
            false => f.read_to_end(&mut bytes),
            false => laid,
            false => {
            false => {
            fillings: Vec::new(),
            fillings_caught_lines("F.antt", &clean),
            fillings_json(&hit, "")["caught"],
            first.join(", ")
            first.join(", "),
            flagged,
            flags_of("fmt [--check | --stdout] FILE…"),
            flags_of("nf [--shared] [--step-limit N] [-j N] [--allow-native-ext EXT,…] FILE NAME"),
            fmt(&args[1..], stack, hold, registry, out)
            FmtMode::Check => {
            FmtMode::Stdout => out.text(format_args!("{formatted}")),
            FmtMode::Write => {
            for (flag, _) in FLAGS {
            for g in &d.goals {
            for item in items {
            for leaf in unused {
            for leaves in by_line.by_ref().take(10) {
            for lib in project.outside_dependencies() {
            for line in help.lines() {
            for line in one.expect("a JSON value serializes").split('\n') {
            format!(
            format!(" (in the first line of `{block}`)"),
            format!(" ({})", parts.join("; "))
            format!(", {assumed} with holes admitted by their signatures (--allow-holes)")
            format!("in the first line of `{block}`: "),
            format!("is a relative path ({v:?})")
            format!("on the file of module {}", it.name)
            format!("the checks of {n} kernel item(s) of this library or of what it reaches")
            format: None,
            from_cache,
            given => miscalled(&cmd, given),
            given => miscalled(&cmd, given),
            given => miscalled(&cmd, given),
            given => return miscalled(&cmd, given),
            given.push((path, Err(Refused::unread(why))));
            given.push((path, Ok(true)));
            goals,
            Goals::Blocks => d.noted.clone(),
            Goals::Counted => d.noted_without_goals(),
            Goals::Counted,
            goals_not_shown,
            goals_not_shown: _,
            goals_word(goals),
            gone: false,
            held >> 20,
            help += &format!("           {rest}\n");
            help += &match names.is_empty() {
            holed,
            holed,
            holed.len() - HOLED_SHOWN,
            holed.len(),
            holed_deps,
            holed_deps,
            holes,
            hook(info);
            if !d.depends_on_axioms.is_empty() {
            if !d.depends_on_refused.is_empty() {
            if !e.related.is_empty() {
            if !m.not_accepted.is_empty() {
            if !number.bytes().all(|b| b.is_ascii_digit()) {
            if advice {
            if antt_bugs > 0 {
            if args.iter().any(is_flag) {
            if cmd == "check" {
            if cmd == "print" {
            if d.status == Status::HasHoles {
            if e.sides_are_as_solved() {
            if f.blank != antt_elab::elab::Blank::Underscore {
            if fit.nodes >= 1 << 20 {
            if kinds == Kinds::All && n.kind.is_a_warning() {
            if let antt_elab::scope::HeaderWarning::Covered(c) = w {
            if let ConDecl::Con { names, .. } = con {
            if let ModuleOrigin::ArtifactInPart { declarations, .. } = m.origin {
            if let Some((items, declarations, _)) = m.origin.taken_from_its_file() {
            if let Some(calls) = e.unfolded_first() {
            if let Some(dep) = of_a_dependency(m, &project.libraries[lib].name) {
            if let Some(exit) = name.as_deref().and_then(unsure) {
            if let Some(first) = rest.first() {
            if let Some(help) = d.unfolding_help.as_deref() {
            if let Some(key) = key {
            if let Some(kind) = kind {
            if let Some(limit) = e.limit {
            if let Some(line) = out_of_room {
            if let Some(other) = other {
            if let Some(u) = d.block_use.as_deref() {
            if named.get("kind").is_none() {
            if names.is_empty() {
            if of_a_dependency(m, &project.libraries[lib].name).is_some() {
            if p.exists()
            if stopped_early > 0 {
            if timings {
            if verdict == antt_elab::session::Verdict::RejectedElaboratorBug {
            if waiting > 0 {
            imported(waiting)
            installed(&checked.group_records),
            installed,
            installed: (installed, installed_in),
            interface(&dir, &to, opts, &Jobs(jobs_or_default(jobs)))
            itself
            j
            j
            j
            j
            j
            j["found"] = "held".into();
            j["found"] = "passed-over".into();
            j["reads_asked"] = (*reads).into();
            j["why"] = why.as_str().into();
            let (checked, verdict, refused) =
            let (file, line) = rest.rsplit_once(':')?;
            let (number, unit) = (size.strip_suffix("MiB").map(|n| (n, 1u64 << 20)))
            let (rest, col) = s.rsplit_once(':')?;
            let (shown, more) = (
            let a_hole_bars_it = !allow_holes && m.decls.iter().any(|d| !d.goals.is_empty());
            let advice = refused.map_or(WHAT_A_NAME_MAY_BE.to_string(), |why| {
            let all = antt_elab::session::trust_but_for_idle_axioms(&checked.globals);
            let all = reports.to_mut().iter_mut().filter(|d| stands(d));
            let alone = match &*cmd {
            let among: antt_text::hashed::Set<_> = items.iter().copied().collect();
            let answer = progress::checking(&file, |_| {
            let asked = (name.as_deref(), alone);
            let asked = if shared {
            let assumed = (m.decls.iter())
            let checked = kept_till_exit(checked);
            let Counts {
            let declaration = antt_elab::names::shown(&d.name);
            let fit = ArenaCapacity::for_address_space(limit);
            let flags = antt_elab::message::antt_syntax::the_commands_flags(&e.message);
            let front_ends = front_ends(&core, &surface);
            let front_ends = front_ends(&core, &surface);
            let guide = if limit {
            let help = help_for(cmd, registry).expect("a command");
            let is_one = note.kind == NoteKind::VariableLikeAConstructor;
            let items = match c.trusted_items {
            let its = m.verdict_were_its_axioms_accepted();
            let itself = checked.globals.def(*d).filter(|it| it.body.is_assumed());
            let itself = itself.map(|it| it.name.clone());
            let jobs = Jobs(jobs_or_default(jobs));
            let kind = j.get("kind").map(|kind| kind.as_str().expect("a string"));
            let kind = match kinds {
            let leaves: Vec<&str> = unused.iter().map(|leaf| leaf.text(src)).collect();
            let left_out = all.map(|d| {
            let limit = e.kind.name() == "ResourceLimit"
            let line = |leaf: &antt_elab::span::Span| lines.line_col(src, leaf.start).0;
            let mfile = mfile();
            let mfile = || m.path.as_ref().map_or_else(|| m.name.clone(), |p| rel(p));
            let missing: Vec<usize> = (order.iter().copied())
            let modules = checked
            let modules = modules.map(|m| {
            let most = if whole { usize::MAX } else { LONG_NORMAL_FORM };
            let mut before: Option<&antt_elab::report::Goal> = None;
            let mut by_line = unused.chunk_by(|a, b| line(a) == line(b));
            let mut by_need = None;
            let mut caught = antt_elab::report::caught_json(c);
            let mut counted = None;
            let mut declaration = json!({
            let mut j = json!({
            let mut j = json!({
            let mut j = serde_json::json!({
            let mut j = serde_json::json!({
            let mut j = serde_json::json!({"span": span(n.at)});
            let mut of_these: Vec<String> = Vec::new();
            let mut own: Vec<ItemRef> = Vec::new();
            let mut prefixes = antt_text::show::may_be_its_module(item);
            let mut way_out = "`--whole` prints all of it";
            let name = &project.libraries[*lib].name;
            let name = name.expect("parsed above");
            let named: Vec<String> = synopses.iter().flat_map(|one| flags_of(one)).collect();
            let names = registry.names();
            let names = synopses.iter().flat_map(|one| flags_of(one));
            let number = |n: &str| !n.is_empty() && n.bytes().all(|b| b.is_ascii_digit());
            let one = serde_json::to_string_pretty(&keys_sorted(json(it)));
            let opts = CheckOptions {
            let opts = CheckOptions {
            let other =
            let out_of_room = out_of_room_line(&mfile, verdict, a_hole_bars_it);
            let refused =
            let rest = by_line.collect::<Vec<_>>().concat();
            let reused_part = reused_part(&m.decls);
            let said = antt_elab::report::unused_uses_text(&leaves, file.trim_start_matches("./"));
            let serves = &mut |checked: &Checked| {
            let shares: Vec<_> = (some.chunks(each))
            let shown = if goals == Goals::Blocks { 12 } else { 3 };
            let shown = match asked {
            let Some(i) = answer else {
            let stands_in = (decls.iter())
            let status = print_records(&file, &bytes, &mut out);
            let stopped = if m.stopped.is_some() {
            let stretch = (offset, until);
            let synopses = synopses(&usage, cmd);
            let synopses = synopses(&usage, cmd);
            let unsure = |name| may_be_misread((&file, &src), (&checked, verdict), name);
            let value = |checked: &Checked, name: &str| {
            let verdict = checked.verdict_were_its_axioms_accepted();
            let verdict = m.verdict_were_its_axioms_accepted();
            let warning = j.as_object_mut().expect("an object").remove("warning");
            let why = "this folder holds no .oantt file".to_string();
            let words = c.words(decls, shown);
            lib,
            limit >> 20
            line(part, Some(&root)).map_err(|it| Refused {
            line["kind"] = "record-pack".into();
            lines[0]
            lines[0].starts_with("F.antt: internal checks of antt's failed 2 times in this run"),
            lines[1],
            lines[1],
            lines[1],
            lines[2],
            loaded,
            loaded,
            m.decls.iter().filter(|d| d.reused).count()
            m.stopped.as_ref(),
            match &f.outcome {
            match antt_text::binary::print_passing_over(&items, stack) {
            match d.status {
            match its {
            match json {
            match line {
            match m.origin.taken_from_its_file() {
            match m.verdict() {
            match met_a_limit(its) {
            match shown {
            match turn {
            match written_out_to_a_reader("print", &text) {
            matches!(Project::locate(src), Ok(Some(over)) if library_at(&over, src).is_some())
            memory_limit,
            mislaid = true;
            mislaid = true;
            modules,
            modules,
            n => (
            n => format!(
            n => format!(", {n} {of}usable by signature{despite} (--allow-holes)"),
            n => say(format_args!(
            n if n <= BARE_NAMED => (format!("{n} declarations are"), "lines", "one", "them all"),
            named,
            named.extend(names.map(|flag| flag.split(' ').next().unwrap_or_default().to_string()));
            named.join(", ")
            names.join(", ")
            None => ("", "this project's own libraries"),
            None => (c.admitted, None),
            None => ExitCode::SUCCESS,
            None => note(&format!(
            None => out.line(format_args!(
            None => p.display().to_string(),
            None => vec![(None, header.kernel_items(&bytes).to_vec())],
            None => {
            None => {
            None => {
            None => {
            not_listed = true;
            noted.extend(Some(left_out.sum::<usize>()).filter(|it| *it > 0));
            noted.iter().sum::<usize>(),
            noted.len(),
            notes.push(n.to_string())
            notes.push(n.to_string())
            notes.push(n.to_string())
            number.parse::<u64>().ok()?.checked_mul(unit)
            of_deps,
            of_deps,
            of_deps_notes.push(format!(
            of_deps_notes.push(format!("{failed_deps} not admitted in full"));
            ok = false;
            Ok(b) => b,
            Ok(entries) => {
            Ok(Err(e)) => {
            Ok(false) => break,
            Ok(false) => ExitCode::from(1),
            Ok(g) => match Chosen::of(kernel, g.limits(), natives) {
            Ok(mut doc) => {
            Ok(named) => named,
            Ok(Ok(formatted)) => formatted,
            Ok(outcome) => {
            Ok(ProjectRun {
            Ok(reads) => reads,
            Ok(s) => s,
            Ok(Some(bytes))
            Ok(Some(n))
            Ok(Some(n))
            Ok(text) => out += &format!("{}: {what} is `{text}`\n", at(f.ask)),
            Ok(true) => ExitCode::SUCCESS,
            Ok(true) => {}
            on.join("; ")
            other => other.map(|other| format!("{takes}: `{other}` is none of these")),
            out,
            out,
            out.ends(status)
            out.line(format_args!(
            out.line(format_args!(
            out.line(format_args!("{}: DependsOnUnadmitted: {words}", at(d.span)));
            out.line(format_args!("{}: warning: {said}", at(first)));
            out.push_str(&format!("; {n} imported module(s) {what}"));
            out.text(format_args!("{block}"));
            out.text(format_args!("{text}"));
            out.text(format_args!("{}", fillings_text(&a, &file, &src)));
            outside,
            own
            pairs
            parts.push(format!(
            parts.push(format!(
            parts.push(format!("{holed} with holes"));
            parts.push(if of_these.is_empty() {
            places: Some(std::sync::Arc::new(places.lending())),
            print_artifact(&file, bytes, out)
            print_header_warnings(&mfile, &m.src, &m.header_warnings, out);
            print_in_lines(
            print_note(
            print_surface(file, src, &checked, flagged, allow_holes, out)
            print_unused(&mfile, &m.src, &m.unused, false, out);
            progress,
            progress::checking(file, |it| check_path_naming(checked, text, name, with(it)))
            project.libraries[lib].name,
            record_pack: false,
            refused = true;
            rejected,
            rejected,
            rejected,
            rel(pf),
            rel(pf),
            rest => {
            resting.len(),
            return Err(ExitCode::from(2));
            return Err(ExitCode::from(CALLED_INCORRECTLY));
            return Err(ExitCode::from(CALLED_INCORRECTLY));
            return ExitCode::from(2);
            return ExitCode::from(2);
            return ExitCode::from(2);
            return ExitCode::from(2);
            return ExitCode::from(2);
            return ExitCode::from(2);
            return ExitCode::from(2);
            return ExitCode::from(2);
            return ExitCode::from(2);
            return ExitCode::from(2);
            return ExitCode::from(2);
            return ExitCode::from(2);
            return ExitCode::from(CALLED_INCORRECTLY);
            return i.refused.as_ref().map_or(ExitCode::SUCCESS, could_not_look);
            return info_of_file(f, json, no_cache, step_limit, natives, out);
            return Ok(());
            return Ok((checked, verdict, why));
            return Ok(bytes.len());
            return printing_on_kernel_stack(out, move |stack, _, out| {
            s.lines()
            s.modules += 1;
            s.push_str(&format!(" (requires {})", e.requires().join(", ")));
            say(format_args!(
            say(format_args!(
            say(format_args!(
            say(format_args!(
            say(format_args!(
            say(format_args!(
            say(format_args!(
            say(format_args!(
            say(format_args!(
            say(format_args!(
            say(format_args!(
            say(format_args!(
            say(format_args!(
            say(format_args!(
            say(format_args!(
            say(format_args!(
            say(format_args!(
            say(format_args!(
            say(format_args!("antt report: cannot read {file}: {e}"));
            say(format_args!("antt: cannot read {file}: {e}"));
            say(format_args!("antt: cannot read {file}: {e}"));
            say(format_args!("antt: cannot read {file}: {e}"));
            say(format_args!("antt: cannot read {file}: {e}"));
            say(format_args!("antt: LINE and COL are 1-based"));
            say(format_args!("antt: the argument {a:?} is not UTF-8"));
            say(format_args!("antt: {e}"));
            say(format_args!("antt: {file}: {why}"));
            say(format_args!("antt: {refused}"));
            say(format_args!("antt: {refused}"));
            say(format_args!("antt: {to}: {e}"));
            say(format_args!("antt: {why}"));
            say(format_args!("antt: {why}"));
            say(format_args!("antt: {wrong}"));
            say(format_args!("antt: {}", kernel_thread_refused(&why)));
            say(format_args!("{why}"));
            say(format_args!("{why}"));
            say(format_args!("{}: {why}", rel(p)));
            say_the_interfaces(&checked.table);
            say_unread_keys_above(file);
            say_what_the_fillings_caught(&file, &a);
            self.failed(e);
            self.failed(e);
            serde_json::json!([entry, entry])
            serde_json::json!({
            serde_json::json!({"file": file, "refused": self.why, "format": self.format});
            session.load_on(&src, &pool, antt_text::Schedule::Fifo)
            Some((items, declarations, _)) => (declarations, Some(items)),
            Some(_) => (" and interfaces", "the texts that were checked"),
            Some(_) => match antt_elab::carried::listed(&header, &bytes) {
            Some(_) => {
            Some(Err::<_, std::io::Error>(e)) => {
            Some(i) => {
            Some(limit) => {
            Some(Ok(None)) => ExitCode::SUCCESS,
            Some(Ok(Some(refusal))) => could_not_look(&refusal),
            Some(p) => note(&format!(
            Some(r) => r.display().to_string(),
            Some(r) if r.as_os_str().is_empty() => ".".to_string(),
            Some(reads) => {
            Some(stopped) => {
            Some(until) if until >= offset => Some(until),
            stack,
            std::io::ErrorKind::BrokenPipe => Written::UntilTheReaderWent,
            std::iter::once(v.name.as_str())
            step_limit,
            steps.0 = steps.0.saturating_add(d.steps.elaboration);
            steps.1 = steps.1.saturating_add(d.steps.kernel);
            steps.2 = steps.2.saturating_add(d.steps.generated);
            stopped: None,
            stopped_at_a_limit,
            stopped_at_a_limit,
            stopped_early,
            stopped_early,
            String::from_utf8_lossy(&bytes[..header.body_start])
            String::from_utf8_lossy(&bytes[..header.body_start])
            String::new()
            String::new()
            synopses(&usage, "fmt"),
            taken.push(format!(
            taken.push(format!(
            taken.push(format!(
            tell_where_names_are(|| Some(project.clone()), stack, modules);
            text += if (n, i) == (0, 0) { "" } else { "," };
            texts.extend((it.join()).unwrap_or_else(|panic| std::panic::resume_unwind(panic)));
            then_the_flags(&mut j, e);
            these, on_trust, ..
            to: std::io::stdout().lock(),
            true
            true => "; the records show them to be of one build",
            true => ExitCode::SUCCESS,
            true => Ok(0),
            true => Value::Null,
            true => {
            trust.native_extensions.len(),
            trust.on_trust.len(),
            trusted_items,
            trusted_items,
            Turn::Checked {
            Turn::Checked {
            Turn::Checked { of_this, .. } => Vec::from_iter(
            Turn::NotListed(why) => {
            Turn::NotReached => continue,
            Turn::NotThere => {
            turns.push((lib, Turn::NotListed(why)));
            turns.push((lib, Turn::NotReached));
            turns.push((lib, Turn::NotThere));
            unopened,
            unopened,
            unopened_items,
            unopened_items,
            unsolved,
            use antt_elab::session::{Checked, Left, Wanted};
            Vec::<String>::new()
            verdict @ (antt_elab::session::Verdict::RejectedUser
            waiting,
            waiting,
            what: "kernel invariant violated".to_string(),
            what: "kernel invariant violated".to_string(),
            why,
            with_what_they_mention(g, &items, &|item| among.contains(&item), turns)
            written => written,
            Written::AllOfIt | Written::UntilTheReaderWent => status,
            Written::UntilItFailed(e) => {
            {
            | antt_elab::session::ModuleOrigin::ArtifactInPart { items, .. } => {
            | antt_elab::session::ModuleOrigin::SourceCachedInPart => cached += 1,
            | antt_elab::session::Verdict::AcceptedWithAxioms
            | antt_elab::session::Verdict::AcceptedWithHoles => {}
            | antt_elab::session::Verdict::BodyNotHanded
            | antt_elab::session::Verdict::MemoryLimit
            | antt_elab::session::Verdict::NoModule) => {
            | antt_elab::session::Verdict::OutOfMemory
            | antt_elab::session::Verdict::OutOfStack
            | antt_elab::session::Verdict::RejectedElaboratorBug
            | antt_elab::session::Verdict::StepLimit
            | Verdict::BodyNotHanded
            | Verdict::MemoryLimit
            | Verdict::OutOfStack
            | Verdict::StepLimit
            |it: &antt_elab::report::Note| it.kind == antt_elab::report::NoteKind::Internal;
            |n| notes.push(n.to_string()),
            |p| {
            || m.name.clone(),
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            } = print_decls(&mfile, &m.src, &m.decls, m.stopped.as_ref(), goals(m), out);
            } => (*part, of_this, sums),
            } else if cmd == "nf" {
            } else if let Some((_, declarations, _)) = m.origin.taken_from_its_file() {
            } else {
            } else {
            } else {
            } else {
            } else {
            } else {
            } else {
            })
            })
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
         --arena-nodes N: room for N term nodes per session (default 536870912, about 27 GiB of address space, used only as needed — or, under an\n\
         --no-cache: antt uses no cache directory: it reads and writes nothing there, and elaborates and checks everything in this run.\n\
         --process-memory SIZE (every command takes it): the most memory that the process may hold, all told (default: nine tenths of the machine's memory, or of the container's). antt looks at least once a second, and every 10 ms near SIZE. Past SIZE it says so in one line and ends at once with exit status 3: no verdict, no report, nothing more saved. SIZE limits the whole run, not any one declaration, so the cache does not record it: a run over the cache holds less, and can pass where --no-cache is stopped. On Linux only\n\
         --step-limit N, --memory-limit SIZE: the most kernel steps one task may take (default 50000000; a number over 10^16 counts as 10^16) and the most memory its values may take (default 8GiB); a task is one item's check, one declaration's elaboration, the check of its written clauses, one call of a tactic, or one normal form (a call runs while the elaboration's values are still held),\n\
         --type-limit BYTES: the most bytes of one hover type that antt tokens gives (4096 or more; without it a type is given whole, up to 16 MiB); it shapes the size of the answer and nothing else.\n\
         -j N: up to N threads at work (default: the CPUs available, at most 8). They share the kernel's check of a core file's items (.core.antt); `antt check DIR` also reads cached files ahead on as many. What is said here of `antt check DIR` holds of `antt report DIR`.\n\
         `--arena-nodes N` sets on the commands that accept it); and {gib} GiB for each further \
         a cached module states the two limits it was checked under, and the room of the term arena (--arena-nodes), and a run uses it when it has that step limit and at least that memory and room (that very memory, if the module's check met it): so the first run under another step limit checks again all that it imports. When one of the two limits is not the default, `antt check` says so on its summary line and `antt report` under \"trust\"; a rejected core file, a file that does not parse or is no module of its library, `nf`, `type` and `print` do not\n\
         a project file enables them for every command on its modules, and for `antt lsp`, by \"native-extensions\": [\"EXT\", …] at its top):",
         a step is a term node evaluated, a definition unfolded, a rule applied, a comparison taken up, a value node read back, or a node or binder that the elaborator takes up or its substitution visits,\n\
         address-space limit, what fits a quarter of it): set it for a project larger than the default leaves room for (the arena-full message tells you when; `antt check DIR` checks all of a project's libraries in one session, or, with DIR a library's source root, that library and what it reaches)\n\
         and a task that goes past either limit is refused with [ResourceLimit] (but a declaration whose fault antt had found, and was putting into words when the limit came, is refused with that fault's kind). Each step of the limit also allows 32 parts of very large terms (arguments on one head, dimensions or faces of one extension type, definitions of one chain in which each unfolds to the next, fields or parameters of one record or data type, levels of one reference, entries of one context beneath which something is left to be filled in) to be copied or read again, work that steps do not count; a task past that is refused the same way, and --step-limit raises both. In an item's check, values past the first 512 MiB count as steps too. SIZE is a whole number with its unit, MiB or GiB: 16GiB, 512MiB. N threads (-j N) can hold N tasks' values at once. The cache stays on under both:\n\
         antt fmt [--check | --stdout] [--turn-imports] FILE… | antt lsp [--stdio] | antt info [--json] [--no-cache] [--step-limit N] [--allow-native-ext EXT,…] FILE[:LINE:COL[-LINE:COL]] | antt tokens [--no-cache] [--step-limit N] [--type-limit BYTES] [--allow-native-ext EXT,…] FILE | antt report [--step-limit N] [--memory-limit SIZE] [--arena-nodes N] [--allow-holes] [--no-advice] [--allow-axioms NAME,…] [--interfaces] [--recheck-links DIR] [--no-cache] [--allow-native-ext EXT,…] FILE.antt | antt report [--step-limit N] [--memory-limit SIZE] [--arena-nodes N] [-j N] [--declared] [--allow-holes] [--allow-axioms NAME,…] [--interfaces] [--recheck-links DIR] [--no-cache] [--allow-native-ext EXT,…] DIR\n       \
         antt help [COMMAND] | antt COMMAND --help | antt --version\n\
         antt interface [--step-limit N] [--memory-limit SIZE] [--arena-nodes N] [-j N] [--allow-axioms NAME,…] [--allow-native-ext EXT,…] DIR FILE\n       \
         antt nf [--shared] [--whole] [--proofs] [--step-limit N] [--memory-limit SIZE] [--arena-nodes N] [-j N] [--interfaces] [--recheck-links DIR] [--no-cache] [--allow-native-ext EXT,…] FILE NAME | antt type [--step-limit N] [--memory-limit SIZE] [--arena-nodes N] [-j N] [--interfaces] [--recheck-links DIR] [--no-cache] [--allow-native-ext EXT,…] FILE NAME\n       \
         anything, a session's term arena as well (at most a quarter of the limit, or the size \
         checked file's own, or a re-elaborated module's). So the INTEGRITY of the cache directory (artifacts and record packs: nobody but antt wrote them) is part of what the verdict rests on; the summary line and `antt report`'s \"trust\" say what was taken so.\n\
         checking thread (`-j N`; antt starts no more of them than fit a quarter of what the limit \
         Except for lsp, a command's flags may stand anywhere among its arguments, each at most once.\n\
         From -j 2 on `antt check DIR` also elaborates up to N modules of the project side by side, on threads; `antt check FILE`, nf, type and print do the same with the modules that FILE's imports reach. Each thread has --memory-limit to itself for a task, and up to as much again for each tactic's call that runs inside it. When some of the N are idle, they check the bodies of a long file's abstract definitions.\n\
         is {} MiB). Raise the limit: antt needs {gib} GiB for this thread, on top of the 1 GiB the \
         leaves beyond its first 2 GiB). In all, a small file is checked, or analyzed by `antt info` \
         memory allocator asks for at start-up; to check \
         module, <library>.<module>.oantt (a module whose name has over 128 bytes: long/<sha256 of its name>.oantt), wherever the module's source lies, so a copy of a project at another path finds what was cached for the first. The directory holds one file a module (and a second, in the folder without-holes, if runs with and without --allow-holes make different files): two trees whose texts of a module differ each redo that module, and what rests on it, after the other has run; give each its own directory. Whoever can write to the directory is taken at their word about what each\n\
         native extensions, for --allow-native-ext EXT,… (comma-separated; an extension's requirements must be named with it;\n\
         or `antt lsp`, from a limit of about 3 GiB (`ulimit -v 3145728`)",
         progress: while check, print, nf, type, info, report or interface runs, a terminal on standard error shows one line with the step's seconds, what antt is doing and any count of modules done. antt erases it before the results. TERM=dumb turns it off.\n\
         recorded there, neither elaborated nor checked by the kernel in this run, and so is any unchanged declaration group installed from the cache's records (the\n\
         source file elaborates to (the kernel items antt builds from its text) and about whether that is well typed (with --no-cache nothing is taken from the directory). So share a directory only among users (or agents) whose results you would accept without checking them yourself.\n\
         stack: {why}"
         the cache directory: $ANTT_CACHE_DIR if it is an absolute path, else $XDG_CACHE_HOME/antt, else ~/.cache/antt. Any number of antt processes may use one directory at the same time: every file that holds results is written\n\
         the cache: an imported (or project) module whose checked artifact in the cache is still valid is admitted on the verdicts\n\
         Verdicts and printed lines do not depend on N, except times, `antt report DIR`'s \"arena\", --timings' last line, the counts of what was opened of the cache, and a run in which the term arena fills (it takes an arena far below the default): that can end with another exit status than at -j 1, at another module and with other lines, and -j N can be refused where -j 1 passes (docs/parallelism.md, \"The exceptions\"). (docs/parallelism.md, \"Known edges\", lists three rarer differences, each met only at a memory or stack limit or where a folder of the cache cannot be written.)\n\
         verdicts: `antt report`'s \"verdict\" is accepted | accepted:with-axioms | accepted:with-holes | rejected:user | rejected:elaborator-bug | out-of-memory | out-of-stack | memory-limit | step-limit | body-not-handed | no-module. accepted:with-axioms means that nothing is refused or has a hole, and that what was checked declares an axiom (`axiom f : T`, a name with a type and no definition, which nothing proves) or rests on one: `antt check` ends with a line for each such axiom, and the report lists them under \"axioms\". Each must be named in the project file's list \"axioms\" or by --allow-axioms, or the verdict is rejected:user. An imported module's axiom that nothing checked rests on does not count; the report has it under \"axioms_reached\". In a check of a whole project, the axioms of a dependency outside the project's folder count only where the project's own libraries rest on them. rejected:elaborator-bug means that, apart from refusals at a limit (below), the only errors were internal errors in antt (error kind Internal) and no other declaration has an error, hole or undetermined implicit of its own: that is a bug in antt, not a mistake in the file, so nothing in the file needs correcting because of it (an edit may still work around the bug until it is fixed); report it to REPORT_BUGS_TO. `antt check` prints a line saying the same. out-of-memory, out-of-stack, memory-limit and step-limit mean that nothing was found wrong, and that some declaration could not be checked within a limit, or needs a module that has no checked file because its check nearly met one: this run's memory (the term arena's or the machine's), the checking thread's stack, what one task may hold (--memory-limit), the steps that one task may take (--step-limit); where several were met, the first of these. They say nothing about the text but that checking it takes more. body-not-handed means that nothing was found wrong, and that a declaration has to unfold a definition whose body an interface file leaves out (--interfaces, --recheck-links). To check that declaration, give antt the library's sources in place of that file. no-module means that the file is no module of a library, so nothing of it was checked; of a project, that a library (exit status 2) or a file (1) was not checked and nothing else is refused. exit status: 0 accepted (also with axioms; with holes, under --allow-holes); 1 refused: rejected:user; 2 called incorrectly: usage, a file that cannot be read, no-module; 3 could not tell: the four limits' verdicts, body-not-handed and rejected:elaborator-bug. About no-module: antt checks a file only under an antt-project.json, in its folder or above, that reaches a library whose src holds it. For a scratch file, put one beside it that holds {\"name\": \"scratch\", \"src\": \".\"}\n\
         what an enabled extension computes is trusted, not checked, and `antt report`'s \"trust\" lists it;\n\
         whole under a temporary name and then renamed into place, and carries checksums, against which whatever a process uses of the file is checked first, so a process never uses a half-written or damaged file (it redoes the work that file would have saved). So parallel checks, agents working side by side, and several containers that mount the one directory can all use it, and nothing needs setting to allow it. They save each other work only if they run the same antt executable or copies of it (antt goes by the build id the linker wrote into the file). Different executables sharing a directory get right results but save nothing: each ignores what the other wrote and replaces it with its own, so each redoes its work after the other has run; give each its own directory with $ANTT_CACHE_DIR. Do not copy the directory to give each process of one executable its own: a copy gains nothing and takes that much more disk. A file in the directory is named after its\n\
        "" => (String::new(), String::new()),
        ", admitted by their signatures (--allow-holes)".to_string()
        "--allow-axioms",
        "--allow-holes",
        "--allow-native-ext",
        "--arena-nodes",
        "--check",
        "--declared",
        "--goals",
        "--interfaces",
        "--memory-limit",
        "--no-advice",
        "--no-cache",
        "--process-memory",
        "--proofs",
        "--recheck-links",
        "--shared",
        "--standalone",
        "--stdio",
        "--stdout",
        "--step-limit",
        "--timings",
        "--turn-imports",
        "--type-limit",
        "--whole",
        "-j",
        "1 hole".to_string()
        "; native code enabled ({}): it answered in {answered}{on_trust}{cached}",
        "a definition whose signature is a type, and which has holes in its body or is refused, is admitted by its signature, so what uses it is still checked; a refused one stays refused",
        "accepted, and means nothing: standard input and output are the only transport",
        "accepts the named axioms, each by its whole name, beside those that the project file lists under \"axioms\"; what declares or rests on another axiom is refused",
        "also computes the proofs in a surface file's normal form, whose calls are otherwise left as written; a computed proof can be very long (`--shared` always computes them)",
        "also lists the names that each module under DIR declares; this parses every text, even a cached one",
        "also prints, first, everything that the printed items mention, directly or indirectly: a core file (.core.antt) that checks by itself, unless it rests on a native extension",
        "antt": antt_json(),
        "antt": antt_json(),
        "antt: out of memory: the system refused this process more memory (the line above says how much). The usual cause is an address-space limit (ulimit -v): raise it and run again. This process stopped here, and reported and saved nothing more. That says nothing about whether your files are correct: antt could not tell (exit status 3).\n",
        "antt: {file} checked, but the kernel holds no definition, data type, constructor or record named `{name}`. {advice}"
        "antt: {shown} is neither a project's folder (it holds no {PROJECT_FILE}) nor the source root of a library, nor a folder below one: give the project's folder ({folder}), for all its libraries{one}"
        "arena": arena_fills(&session.globals),
        "args": {"entries": args, "room": room.runs},
        "assumed": names(&trust.assumed),
        "blanks": a.fillings.iter().map(|f| {
        "cache_write_failure": session.cache_write_failure(),
        "cannot start antt's working thread, which reserves {gib} GiB of address space for its \
        "caught": (a.caught.iter())
        "caught": all_caught_json(&checked.all_caught()),
        "caught": all_caught_json(&session.all_caught()),
        "check" => ("one FILE or DIR", "[flags] FILE|DIR"),
        "check",
        "checks every declaration of FILE, or of the project or library at DIR; prints each one that is not admitted, and FILE's holes with their goals (of DIR it counts them)",
        "checks FILE, then prints its declarations, or NAME alone, as the kernel holds them: core text, nothing unfolded; lists a cached file (.oantt), or gives it or an interface (.iantt) as JSON",
        "checks FILE, then prints NAME's declared type, where `{x : A} →` is an implicit argument: a call gives it as `{x = …}` or leaves it out",
        "checks FILE, then prints NAME's normal form, with proofs left as written; abstract definitions unfold too, so it shows the value, and says nothing of what a proof may unfold",
        "checks the modules at DIR, then writes into FILE what they show, and into FILE.record what it read, checked and wrote; it takes interfaces on trust (docs/tooling.md)",
        "clean": antt_elab::session::kernel::is_clean(trust) && from_cache.is_empty(),
        "counters": {
        "declaration_reports": declaration_reports,
        "declarations": decls,
        "edits": a.changes.iter().map(|c| json!({
        "elaborated_this_run": m.origin_name() == antt_elab::session::ELABORATED_THIS_RUN,
        "elaborated_this_run": origin == antt_elab::session::ELABORATED_THIS_RUN,
        "elaborations": a.elaborations,
        "enables the named native extensions; what one computes is trusted, not checked. `antt help` says what each is. This build has:",
        "exit_status": tally.status,
        "fields": {"entries": fields, "room": room.runs},
        "file": file,
        "file": file,
        "fmt" => (
        "fmt",
        "for a core file (.core.antt): prints each item's admission time and what its check read, as a table, in place of the line of success",
        "for a FILE with many refusals: skips the further runs that add advice; verdicts, kinds and places are the same; all of FILE is elaborated again, since the cache is not used for it",
        "gives as JSON what `antt info` shows at each token that an editor colors",
        "gives the check of a surface file as one JSON document, with each declaration's cost; or the check of the project or library at DIR, with all that `antt check DIR` counts",
        "holes": holes(checked.hole_counts()),
        "holes": holes(m.hole_counts()),
        "info" => (
        "info",
        "interface" => ("a DIR and the FILE to write", "[flags] DIR FILE"),
        "interface",
        "kernel_checked": m.all_admitted()
        "kind": e.kind.name(),
        "level_args": {"entries": level_args, "room": room.runs},
        "libraries": libraries,
        "library": m.library,
        "limits": {
        "lsp",
        "module": checked.module,
        "modules": (checked.modules.iter().zip(antt_elab::session::verdicts_among(&checked.modules)))
        "modules": [],
        "name": m.name,
        "native_extensions": trust.native_extensions,
        "nf" | "type" => ("a FILE and a NAME", "[flags] FILE NAME"),
        "nf",
        "nodes": {"entries": nodes, "room": room.nodes},
        "only lists the files that are not in the canonical layout; exit status 1 if there are any",
        "only": only.map(|lib| &project.libraries[lib].name),
        "origin": m.origin_name(),
        "origin": origin,
        "print" => ("a FILE and perhaps a NAME", "[flags] FILE [NAME]"),
        "print",
        "prints the canonical form of one file, and rewrites nothing",
        "prints the goals of the modules under DIR, which are otherwise only counted; a check of FILE always prints its own",
        "prints the normal form as the text of a module, in definitions that keep the sharing that the value has in memory (surface files)",
        "prints the normal form however long it is; else, past 1 MiB (counting what a print leaves out), only a beginning is printed, with exit status 3 (surface files)",
        "project": path(pf),
        "read_at": m.checked_file_at.as_ref().map(|p| p.display().to_string()),
        "reads and writes nothing in the cache, and checks everything in this run; without it, what the cache holds of unchanged text is trusted",
        "report" => ("one FILE or DIR", REPORT_TAKES),
        "report",
        "reused_declarations": checked.decls.iter().filter(|d| d.reused).count(),
        "reused_declarations": m.decls.iter().filter(|d| d.reused && !loaded(m)).count(),
        "rewrites `use M.{a}` as `from M use a`, and so on, and `module` as `mod`; a file that is not in the canonical layout is changed in those lines alone",
        "rewrites surface files in the canonical layout, 100 columns wide; it reads operators' fixities off the modules that a file's `use` lines name, and checks nothing",
        "room for N term nodes per session; needed only for a project too large for the default, and the arena-full message says when",
        "says what an editor would show at FILE:LINE:COL (both from 1), what antt filled in there or in all of FILE, or, at FILE:LINE:COL-LINE:COL, the type of the term in that stretch",
        "seconds": run.began.elapsed().as_secs_f64(),
        "serves the Language Server Protocol on standard input and output (docs/tooling.md)",
        "span": span(e.span),
        "started_over": session.first_attempt.is_some(),
        "stopped": a.stopped.as_ref().map(|s| &s.why),
        "stopped": checked.stopped.as_ref().map(|e| stopped_json(e, &span)),
        "stopped": m.stopped.as_ref().map(|e| stopped_json(e, &span)),
        "summary": antt_elab::report::summary(&e.words()),
        "sums": {
        "takes the project's interfaces on trust: interfaces that are not of one build can prove ⊥ together",
        "takes the project's interfaces only if the records in DIR, one for each step, show them to be of one build",
        "the most bytes of one hover type that is given (4096 or more); it shapes the size of the answer and nothing else",
        "the most kernel steps that one task may take; a task past it is refused with ResourceLimit",
        "the most memory that one task's values may take, as 16GiB or 512MiB; a task past it is refused with ResourceLimit",
        "the most memory that the whole run may hold; past it antt says so in one line and ends with exit status 3 (Linux only)",
        "tokens",
        "trust": on_what,
        "trust": trust_json(
        "type",
        "unused_use": checked.unused.iter().map(|leaf| span(*leaf)).collect::<Vec<_>>(),
        "unused_use": m.unused.iter().map(|leaf| span(*leaf)).collect::<Vec<_>>(),
        "up to N threads; where surface modules are elaborated, from 2 on up to N of them side by side, and a long file's proofs when some of the N are idle",
        "usage: antt check [--timings] [--step-limit N] [--memory-limit SIZE] [--arena-nodes N] [-j N] [--allow-holes] [--goals] [--no-advice] [--allow-axioms NAME,…] [--interfaces] [--recheck-links DIR] [--no-cache] [--allow-native-ext EXT,…] FILE|DIR | antt print [--standalone] [--step-limit N] [--memory-limit SIZE] [--arena-nodes N] [-j N] [--interfaces] [--recheck-links DIR] [--no-cache] [--allow-native-ext EXT,…] FILE [NAME] | antt print FILE.oantt | antt print --json [-j N] FILE.oantt…|FILE.iantt…|DIR… | antt print FILE.decls.oantt\n       \
        "usage: antt {cmd} {line} (`antt {cmd} --help` says what each flag does)"
        "verdict": tally.verdict.name(),
        "verdict": verdict.name(),
        "verdict": verdict.name(),
        "{file}: to say what it filled in, antt elaborated this file and edited texts of it, {} time(s) in all. Internal checks of antt's failed in those runs, {} time(s) in all, and antt went on. That is a bug in antt, not a mistake in your source. Please report the lines below, with the file, to {REPORT_BUGS_TO}.",
        "{file}: verdict rejected:elaborator-bug: the errors marked `Internal:` above are bugs in antt, not mistakes in your source. Every other declaration of this file that was not admitted has no error of its own: it was skipped for using one that was not admitted, or refused together with the rest of its `mutual` or `mod` block. Where such an error stopped a file or a module, what stands after it there, and every file that imports it, was not checked at all. Nothing in your source needs correcting because of this. An edit may work around the bug until it is fixed: for instance renaming an implicit parameter that a name antt generates clashes with. Please report those error lines, with the files they name, to {REPORT_BUGS_TO}"
        "{file}: verdict {}: nothing here was found wrong. What is rejected or stopped above met a limit of this run ({what}), or needs something that met it or nearly met it. That says nothing about the text. A run with more room may accept it: {remedy}{but_for_the_hole}",
        "{file}: {admitted} declaration(s) admitted, {rejected} rejected, {}{}{}{}{}{stopped}{imports_part}{cache_part}{native_part}{limits_part}",
        "{head} — an address-space limit such as ulimit -v is the usual cause (this process's \
        "{of}:   in `{}` of module `{module}` ({}): {}",
        "{of}: {times} in this run, and antt went on. That is a bug in antt, not a mistake in your source. Please report the lines below, with the files that were checked, to {REPORT_BUGS_TO}. What was admitted stands: the kernel checked it. A refused declaration named below may have been refused only because of this bug."
        "{}: library `{}`: source root {} does not exist",
        "{}: {libraries} {} checked together: {modules} module(s){}, {admitted} declaration(s) admitted, {rejected} not, in {:.2} s",
        && holes > 0
        && let Some(project) = project()
        && room().is_none_or(|left| left >= ROOM)
        &checked.decls,
        &session.globals,
        &session.plugins(),
        &session.table,
        &trust,
        (
        (
        (
        (
        ("check" | "print", [f]) => (f.clone(), None),
        ("nf" | "type" | "print", [f, n]) => (f.clone(), Some(n.clone())),
        (&mut f).take(PACK.len() as u64).read_to_end(&mut bytes)?;
        (0, 0, 0, 0, 0);
        (0, _) => {}
        (0, _) => {}
        (0, None) => "none of the checks by which this session admitted an item".to_string(),
        (0, Some(_)) => "none of the checks by which this session admitted an item of this library or of what it reaches".to_string(),
        (_, _, true) => ExitCode::from(COULD_NOT_TELL),
        (_, false) => 1,
        (_, given) => return miscalled(&cmd, given),
        (_, true) => exit_number(verdict),
        (_, true, _) => ExitCode::from(1),
        (c.not_cacheable, "not cacheable"),
        (c.unwritten, "elaborated but not written to the cache"),
        (checked.globals.limits().max_steps).saturating_mul(antt_terms::store::TOIL_PER_STEP);
        (n, 0) => parts.push(format!("{n} at a limit")),
        (n, 0) => parts.push(format!("{n} with errors")),
        (n, None) => format!("the checks of {n} of the kernel item(s) this session admitted"),
        (n, Some(_)) => {
        (n, stopped) => parts.push(format!("{n} at a limit ({})", stopped_early_part(stopped))),
        (n, stopped) => parts.push(format!("{n} with errors ({})", stopped_early_part(stopped))),
        (n, text)
        (None, []) => say(format_args!(
        (None, [one]) => say(format_args!(
        (None, limit) => {
        (None, many) => {
        (passed_over.iter()).for_each(|e| say(format_args!("antt: {file}: {e}")));
        (project.libraries.iter()).position(|l| l.src().and_then(real).as_ref() == Some(&at))
        (self.0.as_ref())
        (session.modules.iter()).zip(antt_elab::session::verdicts_among(&session.modules)),
        (Some(c), Some(l), Some(f)) => match (l.parse::<usize>(), c.parse::<usize>()) {
        (Some(f), None, None) if stretch.is_none() => {
        (Some(flag), _) => say(format_args!(
        (Some(n), _) => ArenaCapacity::with_nodes(n),
        (std::io::Write::write_all(&mut file, bytes))
        (text.split_once("\n  \"modules\": []")).expect("an empty list of modules");
        (true, ..) => ExitCode::from(CALLED_INCORRECTLY),
        (true, _) => CALLED_INCORRECTLY,
        )
        )
        )
        )) {
        )),
        )),
        )),
        )),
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
        *by_module.entry(item.module).or_default() += 1;
        ..
        ..CheckOptions::under(limits)
        ..Default::default()
        ..options_under(limits)
        ..opts
        ..opts
        ..opts
        .and_then(|()| std::fs::rename(&beside, &path));
        .and_then(|()| std::io::Write::write_all(&mut new, text.as_bytes()))
        .and_then(|old| new.set_permissions(old.permissions()))
        .and_then(|size| {
        .and_then(|s| s.parse::<u64>().ok())
        .and_then(|s| s.parse::<usize>().ok())
        .and_then(|s| {
        .any(|i| matches!(*i, ItemRef::Def(d) if g.is_prelude(d)))
        .chain(
        .chain(caught.iter().map(|(module, c)| caught_line(of, module, c)))
        .collect()
        .collect()
        .collect()
        .collect()
        .collect()
        .collect()
        .collect()
        .collect()
        .collect();
        .collect();
        .collect();
        .collect();
        .collect();
        .collect();
        .collect();
        .collect();
        .collect();
        .collect();
        .collect();
        .collect();
        .collect();
        .collect();
        .collect::<Vec<_>>()
        .count();
        .decls
        .difference(&amiss.own_at_a_limit)
        .elapsed()
        .filter(|&lib| src_of(&project, lib).is_dir())
        .filter(|&n| (lo..=hi).contains(&n))
        .filter(|&n| n >= 1)
        .filter(|(_, next)| !(next.opens_bracket() || *next == TokKind::Rw(Rw::Where)))
        .filter(|(_, src)| {
        .filter(|(d, g)| erased(d, g))
        .filter(|_| args[i] == FLAG)
        .filter(|axiom| !accepted.contains(axiom))
        .filter(|d| !d.depends_on_refused.is_empty())
        .filter(|d| d.status == Status::Admitted && !d.depends_on_refused.is_empty())
        .filter(|d| {
        .filter(|k| tokens.kind(TokIx(*k)) == TokKind::Name)
        .filter(|k| tokens.kind(TokIx(k - 1)) == TokKind::Rw(Rw::Mod))
        .filter(|lines| !lines.is_empty());
        .filter(|n| own_names.contains(n))
        .filter(|one| one.split(' ').next() == Some(cmd))
        .filter_map(|l| Some((l, l.src()?)))
        .flat_map(|(lib, turn)| match turn {
        .flat_map(|d| d.goals.iter().filter(|g| !erased(d, g)))
        .flat_map(|d| d.goals.iter().map(move |g| (d, g)))
        .flat_map(|line| line.split(" | antt "))
        .flat_map(|m| m.not_accepted.iter().cloned())
        .flat_map(|v| {
        .flatten()
        .get(i + 1)
        .get(i + 1)
        .into()
        .iter()
        .iter()
        .lock()
        .map(|(_, g)| lines.line_col(src, g.span.start).0)
        .map(|(d, kernel_view)| {
        .map(|(l, src)| format!("`{}` ({})", l.name, rel(src)))
        .map(|(lib, turn)| {
        .map(|(module, c)| {
        .map(|(module, items)| json!({"module": module, "items": items}))
        .map(|axiom| antt_text::names::stated(axiom).to_string())
        .map(|d| d.join("antt"))
        .map(|d| serde_json::json!({"name": d.name, "span": span(d.span), "depends_on_refused": d.depends_on_refused}))
        .map(|d| {
        .map(|e| {
        .map(|it| it.0)
        .map(|k| (k, tokens.kind(TokIx(k + 1))))
        .map(|k| antt_text::atoms::plain(tokens.text(src, TokIx(k))));
        .map(|line| line.trim_start_matches("usage:").trim())
        .map(|n| {
        .map(|one| one.strip_prefix("antt ").unwrap_or(one))
        .map(|o| antt_elab::report::obligation_json(o, span))
        .map(|w| {
        .map_or(("", &[][..]), |(f, o)| (&**f, o));
        .map_or(0, |it| it.as_nanos());
        .map_or(0, |kb| kb / 1024)
        .name("antt-terms".into())
        .ok()
        .or_else(|| absolute("HOME").map(|h| h.join(".cache/antt")));
        .or_else(|| given.iter().find(|a| a.starts_with('-')));
        .past_holes()
        .split_first()
        .stack_size(stack);
        .take_while(|line| !line.starts_with("antt help"))
        .then(|| antt_elab::report::lines_for_all(&blocks))
        .with_cache(cache_opt(no_cache, None))
        .with_natives(natives)
        .with_step_limit(step_limit)
        .write_all(format!("{line}\n").as_bytes());
        .zip(&kernel_views)
        // "loaded from the cache" | else as for the file itself; and, of a module not loaded from
        // (`--step-limit`, `--memory-limit` and `--allow-native-ext` leave the cache on: an artifact
        // (`jobs`: only a DIR has any)
        // (a long one goes on two lines)
        // (a name that is a word of the language is shown as a text writes it)
        // (a part of a module holds its items cluster by cluster: `antt_elab::carried`)
        // (a program has it in the JSON)
        // (a run that was killed may have left it)
        // (apart: nothing was found wrong in them)
        // (as at `usage_text`: a help text for this flag shows all the names)
        // (as for the file itself)
        // (as the flag takes a SIZE: a whole number of GiB or MiB)
        // (axioms: none of the three takes `--allow-holes`, and without it no definition with holes is admitted or loaded)
        // (held to the end, so that the line of progress is not drawn again)
        // (installed from records: none of a module loaded whole)
        // (it says nothing of the exit status, which is 3 where the panic refused a declaration with an `Internal` error)
        // (no colon: a file)
        // (no extension of its own, and the registry: each document's project file says which are enabled for it)
        // (no synopsis names it; the text below them does)
        // (not a probe, `{! e !}`: one that was not judged has no record either)
        // (nothing is written before all of it is known to be printable)
        // (null: the file's own library)
        // (refused here although the arena reserved before anything ran was not: this thread's
        // (the commands that take their flags through `take_flags` are among them)
        // (the name also means a type or a constructor, which `axioms_under` finds first: so all that the session holds)
        // (the text that `check_project`'s session is refused with as well)
        // (those that no flag named: the project file alone enabled them. One that both name is not here)
        // (under `ulimit -v` a helper's stack takes address space from the heap, so none starts)
        // (were two synopses of a command to name a flag, it is told once)
        // (what a host's tactic says is the tactic's, whatever its first word)
        // (where the goals are counted and not shown, the notes that explain nothing else are left out)
        // `--stdio` is what language clients habitually append (vscode-languageclient does for
        // a library with no module under its source root has checked nothing: not a pass
        // a library with no module under its source root has checked nothing: said, and not a pass
        // a module loaded from its checked artifact (antt_terms::trust), whose items
        // a module's file, relative to the working directory when it lies below it (the entry's
        // a run uses it when it has both)
        // a stdio transport); stdio is the only transport, so it is accepted and means nothing
        // address-space limit (ulimit -v, a sandbox), the rest left for the heap and the thread
        // admitted on trust likewise, and for one that is not admitted in full, as with an axiom or a hole
        // an entry of "modules" is written for the module that its "name" gives
        // an imported module's errors in full, its holes only counted: the goals being worked on
        // are the named file's, and this module's own `antt check` lists its own
        // arena-full refusal, which names the flag; but a quarter holding under 2²⁰ nodes fits
        // can follow is rejected ([ResourceLimit]) instead of aborting the process, and stop at
        // cause, at the first of them
        // declarations with holes and the goals they leave (the file's own; each module's below)
        // each was wholly admitted, and what `antt check`'s text prints of it (`module_json`)
        // every panic of antt's own that this run caught while it elaborated, and went on from, whatever became of the declaration, in
        // every panic of antt's own that those elaborations caught and went on from, as in `antt report`: always there
        // how full the session's term arena is now that the check is over
        // how many it admitted is its file's word)
        // if there is none. It moves no verdict
        // is told of a module or a declaration that came from the cache
        // many were unchanged since the run that wrote their files, and loaded from the cache
        // nothing real, so refuse to start instead
        // one analysis of one file: the calling thread alone (the answer is the same on any pool)
        // own path is printed as given)
        // probes the thread's budget, so a file too deep for it is reported, not a dead process
        // run that caught none. Of what THIS RUN elaborated: nothing
        // stack has since taken address space of its own — the same message, the same exit)
        // stacks. A project too large for that meets the
        // states the limits it was made under and the extensions whose module its source imports, and
        // summed over the file's declarations: kernel steps by task kind, metavariables, and the
        // the cache, how many declarations were installed from its pack
        // the check began again (`FirstAttempt::why` has the causes): all else here is the last attempt's
        // the checked-module artifact cache (docs/packaging.md §4.3a): on unless refused, and
        // the declarations not checked because another was not admitted: one line per root
        // the file's module, whose own items the file's own texts below write bare (null: the verdict is "no-module");
        // the kernel's rule (`for_address_space`): LARGE, or what fits a quarter of the
        // the leaves of the file's `use` lines that nothing uses, by their places: what `antt check` warns of. Always there, and empty
        // the library it belongs to when that is a declared DEPENDENCY of this file's library
        // the modules its imports made the session read (dependencies first): name, file, whether
        // the modules that it elaborated and in the file, and what the cache's writer could not read back: always there, and empty in a
        // the numbers of the module's own line. (Of a module that was taken from the cache there are reports only of what is not simply admitted:
        // the parser and formatter recurse as deep as the brackets they are given; the parser
        // the reads blob at the body's end (format 12), in words
        // the run's own line
        // the server's threads for checking documents, made once for the editor session; this
        // the session's tasks probe this thread's stack, so that an item nested deeper than it
        // the step limit
        // thread's stack budget, so a document too deep for it is a diagnostic, not a dead server
        // true exactly when "origin" is "elaborated this run"
        // true exactly when "origin" is "elaborated this run", as on each module entry below
        // wall-clock microseconds (machine-dependent); the two peak figures are the largest, not sums
        // were admitted on the verdicts recorded there, for one elaborated this run some of
        // what `antt check` warns of in them: empty where it warns of nothing. It moves no verdict, and `clean` is false already
        // what became of the library's modules, in one parenthesis: failures and holes, then how
        // what it holds is admitted without a check (antt_terms::trust)
        // what its declarations took, together; a module that was taken from the cache took nothing in this run
        // what the run was allowed, whether or not it is the default ("trust" says it only where it is not)
        // whether THIS run's kernel checked and admitted ALL the module's declarations: false for
        // whose unchanged groups were installed from their records, their items
        0 => return,
        0 => String::new(),
        0 => String::new(),
        0 => String::new(),
        0 => String::new(),
        0 => String::new(),
        0 => {}
        0 => {}
        0 => {}
        1 => ", 1 axiom".to_string(),
        1 => "1 file that is no module".to_string(),
        1 => "1 imported module has".to_string(),
        1 => "; 1 error outside any declaration".to_string(),
        1 => "an internal check of antt's failed once".to_string(),
        1 => not_accepted.push("1 imported module met a limit".to_string()),
        1 => parts.push("1 library left unchecked".to_string()),
        1 => say(format_args!(
        1 => say(format_args!(
        [] => FmtMode::Write,
        [_, _, _, _, _, _, ..] => {
        [cmd, rest @ ..] if rest.iter().any(|a| a == "--help" || a == "-h") => Some(cmd),
        [first, _, ..] if !each => {
        [flag] if flag == "--check" => FmtMode::Check,
        [flag] if flag == "--stdout" => FmtMode::Stdout,
        [help, cmd, ..] if matches!(help.as_str(), "help" | "--help" | "-h") => Some(cmd),
        _ => ("one FILE", "[flags] FILE"),
        _ => ExitCode::from(1),
        _ => ExitCode::SUCCESS,
        _ => format!(
        _ => None,
        _ => Ok((checked, verdict, None)),
        _ => return malformed(),
        _ => return None,
        _ => {
        _ => {
        a.caught.len()
        a.elaborations,
        admitted,
        after_all_that_they_rest_on, print_items_with_lets, with_what_is_named_after_it,
        all,
        allow_holes,
        allow_holes: is(&["check", "report"]) && take_flag(args, "--allow-holes"),
        amiss,
        amiss_part(&tally.amiss, tally.status == 0),
        among.is_none_or(|Among { all, these, .. }| {
        antt_elab::elab::Blank::Field => "field",
        antt_elab::elab::Blank::Implicit => "implicit",
        antt_elab::elab::Blank::Underscore => "underscore",
        antt_elab::names::shown(&c.declaration),
        antt_elab::session::check_project_below(&project, &present, folder.as_deref(), opts)
        antt_elab::session::Checked,
        antt_elab::session::origin_of_elaborated(&checked.decls, &checked.group_records)
        antt_elab::session::STOPPED_BEFORE_ANY_DECLARATION
        antt_elab::session::tell_where_names_are(&project, stack, modules);
        antt_elab::session::try_check_path(path, src, jobs.of(opts))
        antt_elab::session::Verdict,
        antt_elab::session::Verdict::MemoryLimit => (
        antt_elab::session::Verdict::OutOfMemory => (
        antt_elab::session::Verdict::OutOfStack => (
        antt_elab::session::Verdict::StepLimit => (
        antt_process_sys::exit_now(3)
        antt_terms::ErrorKind::ResourceLimit => ExitCode::from(COULD_NOT_TELL),
        Arena(_) | NotApart(_) => CALLED_INCORRECTLY,
        Arena(refused) if refused.why != antt_terms::ReserveError::TooLarge => COULD_NOT_TELL,
        arena_nodes,
        arena_nodes,
        args.first().map(String::as_str),
        Asked::All(items) => {
        Asked::For(items) => {
        assert!(
        assert!(
        assert!(!lines[0].contains("exit status"), "{}", lines[0]);
        assert!(got[0].get("kind").is_none(), "{}", got[0]);
        assert!(help_for("frobnicate", registry).is_none());
        assert!(lines[0].starts_with("F.antt: an internal check of antt's failed once in this run, and antt went on. That is a bug in antt"), "{}", lines[0]);
        assert!(lines[0].starts_with("F.antt: to say what it filled in, antt elaborated this file and edited texts of it, 3 time(s) in all. Internal checks of antt's failed in those runs, 2 time(s) in all"), "{}", lines[0]);
        assert!(notes.is_empty());
        assert!(usage.contains("--process-memory SIZE"));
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
        assert_eq!(caught_lines("F.antt", &[]), Vec::<String>::new());
        assert_eq!(fillings_json(&clean, "")["caught"], serde_json::json!([]));
        assert_eq!(got, None);
        assert_eq!(got, Some(PathBuf::from("/c")));
        assert_eq!(got, Some(PathBuf::from("/h/.cache/antt")));
        assert_eq!(got, Some(PathBuf::from("/x/antt")));
        assert_eq!(got.len(), notes.len());
        assert_eq!(got[0]["message"], "internal: of a host's", "{}", got[0]);
        assert_eq!(lines.len(), 2, "{lines:?}");
        assert_eq!(lines.len(), 3, "{lines:?}");
        assert_eq!(notes.len(), 1, "{notes:?}");
        assert_eq!(notes.len(), 2, "{notes:?}");
        assert_eq!(notes.len(), 2, "{notes:?}");
        assert_eq!(part.library, lib, "the parts come in the order given");
        assert_eq!(synopses(&usage, "print").len(), 4);
        at: at.map(|o| o as u32),
        axioms,
        axioms: axioms_named,
        axioms_part(&checked.decls),
        bare
        c.during.name(),
        c.what
        cache: cache_opt(no_cache, None),
        cached,
        checked.stopped.as_ref(),
        CheckedFile::Held(Validity::Loaded { reads } | Validity::Unopened { reads }) => {
        CheckedFile::Held(Validity::StandsAsJudged) => j["found"] = "stands-as-judged".into(),
        CheckedFile::NotFound => j["found"] = "not-found".into(),
        CheckedFile::PassedOver(why) => {
        CheckOptions {
        chosen.expect("no extension").core_session(g)
        COULD_NOT_TELL,
        Counts {
        d.goals.len() == 1
        declared,
        declared: is(&["report"]) && take_flag(args, "--declared"),
        doc["axioms"] = whole_names(rested_on);
        doc["axioms_not_accepted"] = whole_names(&checked.not_accepted);
        doc["axioms_not_accepted"] = whole_names(&m.not_accepted);
        doc["axioms_not_accepted"] = whole_names(&Vec::from_iter(not_accepted));
        doc["axioms_only_in_dependencies"] = whole_names(&unused);
        doc["axioms_reached"] = (reached.iter().map(|a| a.whole_name()))
        doc["declared"] = Value::Object(lists.collect());
        doc["folder"] = path(&folder).into();
        doc["header_warnings"] = header_warnings_json(&checked.header_warnings, &span);
        doc["header_warnings"] = header_warnings_json(&m.header_warnings, &span);
        doc["over_refused_bodies"] = over_refused.into();
        doc["rests_on"] = whole_names(&m.rests_on);
        doc["trust"]["cached_with_natives"] = checked.cached_with_natives.clone().into();
        enabled_by(&trust.native_extensions, flagged, &Enablers::of_antt())
        Err(code) => code,
        Err(code) => return code,
        Err(code) => return code,
        Err(code) => return code,
        Err(code) => return code,
        Err(code) => return code,
        Err(code) => return code,
        Err(e) => Err(checked_but_not_printed(file, &e)),
        Err(e) => {
        Err(e) => {
        Err(e) => {
        Err(e) => {
        Err(e) => {
        Err(e) => {
        Err(e) => {
        Err(e) => {
        Err(e) => {
        Err(e) => {
        Err(e) if e.kind() == std::io::ErrorKind::BrokenPipe => Ok(false),
        Err(exit) => exit,
        Err(exit) => return exit,
        Err(payload) => match payload.downcast_ref::<antt_terms::store::ResourceLimitExceeded>() {
        Err(refused) => Some(Err(refused.clone())),
        Err(refused) => {
        Err(why) => {
        Err(why) => {
        Err(why) => {
        Err(why) => {
        ExitCode::from(2)
        ExitCode::from(2)
        ExitCode::from(2)
        f(antt_terms::StackBudget::at_thread_entry(stack), hold)
        false => "",
        false => "",
        false => "note",
        false => CALLED_INCORRECTLY,
        false => CALLED_INCORRECTLY,
        false => format!(", or the source root of one: {}", roots.join(", ")),
        false => format!("; each task was allowed {}", parts.join(" and ")),
        false => Goals::Counted,
        false => None,
        false => out.line(format_args!("{before}{first_of_all}{first}{after}")),
        false => own,
        false => Project::locate(path).ok().flatten(),
        false => take_arena_nodes(args)?,
        false => take_jobs(args)?,
        false => take_memory_limit(args)?,
        false => Vec::new(),
        false => verdict,
        false => verdict,
        false if !path.to_str().is_some_and(antt_elab::ide::is_surface) => None,
        false if path.file_name().is_some_and(|n| n == PROJECT_FILE) => Project::read(path).ok(),
        file,
        flagged,
        flagged,
        flags.push(match (flag.strip_suffix(']'), words.get(n + 1)) {
        for &m in &of_this {
        for &m in of_this {
        for ((file, _), line) in some.iter().zip(lines) {
        for ((note, mut j), named) in notes.iter().zip(all).zip(named) {
        for (cmd, _) in COMMANDS {
        for (cmd, _) in COMMANDS {
        for (flag, _) in FLAGS {
        for (i, it) in share.iter().enumerate() {
        for (key, items) in bodies {
        for (mfile, name, goals, decls, assumed) in &holed {
        for (note, j) in notes.iter().zip(&got) {
        for (p, why) in &part.unusable {
        for block in antt_elab::report::obligations_text(&d.name, &d.obligations, at) {
        for cmd in CHECKING {
        for cmd in in_the_text {
        for con in &data.cons.items {
        for d in decls {
        for e in if folded { &[][..] } else { &d.errors[..] } {
        for flag in &named {
        for it in helpers {
        for name in project.axioms.iter().filter(idle) {
        for note in &notes {
        for p in [Some(whole), file].into_iter().flatten() {
        for_a_report: true,
        format!(
        format!(
        format!(", {assumed} of them admitted by their signatures (--allow-holes)")
        format!(", {unsolved} with undetermined implicits")
        format!("; from the cache {ON_TRUST}: {}", taken.join(", "))
        format!("{file}:{l}:{c}")
        format!("{file}:{l}:{c}")
        format!("{file}:{l}:{c}")
        format!("{holes} with holes ({})", notes.join("; "))
        format!("{holes} with holes")
        format!("{n} holes")
        given.extend(below);
        goals,
        goals: is(&["check"]) && take_flag(args, "--goals"),
        Goals::Blocks,
        hands_back: true,
        help += "exit status: 0 accepted; 1 refused; 2 called incorrectly; 3 could not tell: a limit was met, or only a bug in antt refused anything\n";
        help += "here 0 says only that it was printed: `antt check` says whether the file is accepted\n";
        help += &format!("  {flag}: {what}");
        help += &format!("{} antt {first}\n", ["usage:", "      "][n.min(1)]);
        help.push('\n');
        Here(std::env::current_dir().ok())
        here.rel(pf),
        here.rel(src_of(project, lib))
        holes,
        holes_part(holes, None, &checked.decls),
        if !(info.payload()).is::<antt_terms::store::ResourceLimitExceeded>() {
        if !e.requires().is_empty() {
        if !flag.starts_with('-') {
        if !json {
        if !part.unusable.is_empty() {
        if !part.unusable.is_empty() {
        if !path.is_dir() {
        if !rest.is_empty() {
        if !run.is_present[lib] {
        if a.to_str().is_none() {
        if below.is_empty() {
        if c.imports > 0 {
        if failed > 0 {
        if failed_deps > 0 {
        if file.ends_with(".core.antt") {
        if flags[..n].contains(flag) {
        if goals == Goals::Blocks {
        if holed > 0 {
        if holed_deps > 0 {
        if installed > 0 {
        if is_read {
        if json {
        if let Decl::Module { name, .. } = d {
        if let Ok(Some((checked, why))) = by_need
        if let Some((_, why)) = (checked.unlisted.as_ref()).filter(|(unlisted, _)| *unlisted == lib)
        if let Some((pf, only)) = project_file {
        if let Some(c) = cascades.iter().find(|c| c.first == i) {
        if let Some(until) = until {
        if let Some(wrong) = wrong {
        if let Written::AllOfIt = self.0
        if let Written::AllOfIt = self.0
        if libraries == 1 {
        if loaded > 0 {
        if mc.goals > 0 {
        if n > 0 {
        if name == "--allow-native-ext" {
        if name.is_some() || standalone {
        if not_listed {
        if own > 0 {
        if reports.iter().any(stands) {
        if s.modules == 0 {
        if self.gone {
        if self.gone {
        if self.record_pack {
        if sums.modules == 0 {
        if swept > 0 {
        if timings {
        imports: from_artifact + source_only + cached + unwritten,
        imports_part += &format!("; not accepted: {} (named above)", not_accepted.join(", "));
        imports_part += &format!("; {} holes (see above)", imported(holed.len()));
        installed: installed_in(&checked.modules, |m| installed(&m.group_records)),
        interface: true,
        interfaces,
        interfaces,
        j
        j["came"] = m.came().word().into();
        j["checked_file"] = checked_file_json(m);
        j["clean"] = false.into();
        j["counts"] = json!({
        j["elaboration_from_cache"] = from_cache.into();
        j["interfaces"] = json!({"linked": met.linked, "files": files});
        j["kernel_items"] = items.into();
        j["leads_to"] = leads_to.map(String::as_str).collect();
        j["limit"] = limit.name().into();
        j["limits"] = json!({
        j["message"] = format!("{message}{flags}").into();
        j["native_answers"] = (trust.native_answers.iter())
        j["native_extensions_by_the_project_file"] = (trust.native_extensions.iter())
        j["native_operations"] = names(&trust.native_operations).into();
        j["native_warnings"] = antt_elab::report::native_warnings_json(warnings);
        j["opened"] = opened(m).into();
        j["plugins"] = antt_elab::report::plugins_json(plugins);
        j["steps"] = match loaded(m) {
        j["wrote_why"] = why.as_str().into();
        jobs,
        jobs,
        jobs.of(CheckOptions {
        json!({"line": line, "column": column})
        json,
        json: is(&["info", "print"]) && take_flag(args, "--json"),
        kernel,
        let (admitted, items) = match m.origin.taken_from_its_file() {
        let (dir, to) = match rest.as_slice() {
        let (first, rest) = one.split_at(long.map_or(one.len(), |it| it.0));
        let (goals, decls, assumed) =
        let (l, c) = lines.line_col(o as usize);
        let (l, c) = lines.line_col(src, at.start);
        let (l, c) = lines.line_col(src, leaf.start);
        let (l, c) = lines.line_col(src, span.start);
        let (l, c) = lines.line_col(src, w.at().start);
        let (line, column) = lines.line_col(o as usize);
        let (mut admitted, mut rejected, mut holes, mut unsolved, mut outside, mut goals) =
        let (mut text, mut passed_over) = (String::new(), Vec::new());
        let (n, d) = (size(used.max_bytes), size(Limits::DEFAULT_MAX_BYTES));
        let (n, d) = (used.max_steps, Limits::DEFAULT_MAX_STEPS);
        let (one, two) = (
        let (part, of_this, sums) = match turn {
        let (plugins, width) = (Default::default(), antt_elab::fmt::WIDTH);
        let (start, end) = (g.span.start as usize, g.span.end as usize);
        let (start, end) = (offset as u32, until.unwrap_or(offset) as u32);
        let (they, at, one, all) = match bare.len() {
        let (version, build) = (
        let (whose, own) = match session.table.interfaces() {
        let _ = std::fs::remove_file(&new);
        let _stderr = std::io::stderr().lock();
        let a = fillings(text, None, no_cache, step_limit, natives, stack);
        let a_fault =
        let all = notes_json(&notes, &|_| serde_json::json!(null), Kinds::All);
        let answer = progress::checking(&file, |_| {
        let answer = |caught| Answer {
        let asked_for = session.modules.iter().filter(|m| m.asked_for);
        let assumed_part = if assumed > 0 {
        let at = (folder.as_deref()).unwrap_or_else(|| src_of(&project, library));
        let at = antt_elab::span::Span::default();
        let at = antt_elab::span::Span::default();
        let at = real(at)?;
        let before = &src[line_start(start)..start];
        let below = cached_files_below(&path);
        let below = cwd
        let bodies = match header.part {
        let brought = antt_elab::session::operators::of_file(path, &src, natives, stack);
        let by = enabled_by(&enabled.names(), flagged, &Enablers::of_antt());
        let by_need = progress::checking(file, |it| check_path_for_a_name(text, asked, with(it)));
        let bytes = match std::fs::read(&file) {
        let c = Counts::of(&reports_of(m));
        let cache = cache_opt(no_cache, jobs);
        let caught = |declaration: &str, during| Caught {
        let chosen = Chosen::of(kernel, g.limits(), NativeSet::default());
        let clean = answer(Vec::new());
        let commands: Vec<&str> = COMMANDS.iter().map(|(name, _)| *name).collect();
        let contents = src[start..end].strip_prefix("{!");
        let core = core_text(antt_text::Pool::default_parallel(), stack, kernel);
        let core = core_text(antt_text::Pool::new(0), stack, kernel);
        let core = core_text(antt_text::Pool::new(0), stack, kernel);
        let counts = |d: &&antt_elab::session::DeclReport| {
        let cwd = std::env::current_dir().ok();
        let Decl::Data(data) = d else { continue };
        let deps_how = match (of_deps - deps_loaded, deps_loaded) {
        let deps_part = match of_deps {
        let each = some.len().div_ceil(jobs);
        let entry = serde_json::json!({"module": "M", "declaration": "f", "during": "its-own-run", "what": "kernel invariant violated"});
        let file = (cwd.as_ref()).and_then(|c| project.file.strip_prefix(c).ok());
        let file = a.to_str().and_then(|s| {
        let file = file.display().to_string();
        let file = file.unwrap_or(&project.file).display();
        let file = |(file, sum): &(std::path::PathBuf, _)| json!({"file": file.display().to_string(), "sum": sum});
        let files = Vec::from_iter(met.files.iter().map(file));
        let first: Vec<_> = holed
        let first: Vec<String> = bare.iter().take(BARE_NAMED).map(usize::to_string).collect();
        let flag = word.trim_start_matches('[');
        let flushed = self.to.flush();
        let folded = antt_elab::report::Cascade::holds(d);
        let formatted = match laid {
        let front_ends = front_ends(&core, &surface);
        let front_ends = front_ends(&core, &surface);
        let got = cache_dir(
        let got = cache_dir(env(&[("ANTT_CACHE_DIR", ""), ("HOME", "/h")]), |n| {
        let got = cache_dir(env(&[("ANTT_CACHE_DIR", "/c"), ("HOME", "/h")]), |n| {
        let got = cache_dir(env(&[("XDG_CACHE_HOME", ""), ("HOME", "h")]), |n| {
        let got = notes_json(&[hosts], &|_| serde_json::json!(null), Kinds::Named);
        let got = notes_json(&notes, &|_| serde_json::json!(null), Kinds::Named);
        let has_holes = |goals: usize, decls: usize, assumed: usize| {
        let held = kept_till_exit(antt_elab::session::Held::new(false));
        let held = kept_till_exit(std::rc::Rc::new(antt_elab::session::Held::new(false)));
        let helper = |_| thread().spawn_scoped(scope, work).ok();
        let helpers = Vec::from_iter((1..jobs.min(most).min(shares.len())).filter_map(helper));
        let hit = answer(vec![("M".to_string(), one.clone()), ("M".to_string(), one)]);
        let hosts = Note::new(at, NoteKind::Tactic, format!("{INTERNAL_NOTE} of a host's"));
        let idle = |name: &&String| !rested_on.iter().any(|a| a.whole_name() == **name);
        let in_the_text: Vec<&str> = (usage.lines())
        let indent = |line: &str| line.len() - line.trim_start_matches(' ').len();
        let is_one = |a: &&String| {
        let laid = (brought.as_ref())
        let laid = match turns {
        let leads_to = imports.get(&m.name).into_iter().flatten();
        let lib = *lib;
        let LibrarySums {
        let LibrarySums {
        let limit = process_memory().unwrap_or(u64::MAX);
        let limits = globals.limits();
        let line_end = src[end..].find('\n').map_or(src.len(), |n| end + n);
        let line_start = |at: usize| src[..at].rfind('\n').map_or(0, |n| n + 1);
        let lines = caught_lines("F.antt", &[("L.A", &one), ("M", &two)]);
        let lines = caught_lines("F.antt", &[("M", &one)]);
        let lines = fillings_caught_lines("F.antt", &hit);
        let lines: Vec<_> = std::thread::scope(|threads| {
        let listed = std::fs::read_dir(&folder).and_then(|entries| {
        let lists = asked_for.map(|m| (m.name.clone(), declared_in(m, limits.stack).into()));
        let loaded = progress::checking(&file, |_| {
        let long = one
        let mc = print_decls(
        let mfile = m.path.as_ref().map_or_else(
        let modules_part = if parts.is_empty() {
        let more = if resting.len() > BARE_NAMED {
        let most = antt_terms::address_space_limit().map_or(8, |_| 1);
        let mut file = std::fs::File::create_new(&new)?;
        let mut input = stdin.lock();
        let mut j = module_json(m, verdict, &holes, Kinds::All);
        let mut line =
        let mut named = vec!["--process-memory".to_string()];
        let mut notes = Vec::new();
        let mut of_deps_notes = vec![deps_how];
        let mut out = std::io::BufWriter::new(WhileItIsRead {
        let mut output = std::io::stdout().lock();
        let mut parts: Vec<String> = Vec::new();
        let mut report = antt_elab::session::DeclReport::new(
        let mut reports = reports_of(m);
        let mut s = LibrarySums::default();
        let mut session = match antt_terms::Globals::try_with_limits(limits(
        let mut surface = (info_surface(stack, no_cache, step_limit, natives).with_kernel(kernel))
        let mut taken: Vec<String> = Vec::new();
        let mut text = String::new();
        let mut text = String::new();
        let mut texts = work();
        let n = met.files.len();
        let name = axiom.whole_name();
        let name = flag.split(' ').next().unwrap_or_default();
        let named = notes_json(&notes, &|_| serde_json::json!(null), Kinds::Named);
        let named: Vec<&str> = got.iter().filter_map(|j| j.get("kind")?.as_str()).collect();
        let named: Vec<String> = (resting.iter().take(BARE_NAMED))
        let names = registry.names();
        let names = unused.iter().map(|a| a.whole_name());
        let names: Vec<String> = names
        let new = format!("{at}.{}.new", std::process::id());
        let notes = match goals {
        let notes = NoteKind::ALL.map(|kind| Note::new(at, kind, "words"));
        let notes = NoteKind::ALL.map(|kind| Note::new(at, kind, "words"));
        let of = refused.map_or(format!("on {dir}"), |it| {
        let of_a_part = |(module, part): (&String, &Vec<u8>)| {
        let of_this: Vec<&antt_elab::session::ModuleReport> =
        let old = &src[c.offset as usize..(c.offset + c.delete) as usize];
        let one = Caught {
        let opts = CheckOptions { progress, ..opts };
        let opts = CheckOptions { progress, ..opts };
        let p = real(p).unwrap_or_else(|| p.to_path_buf());
        let p = std::path::PathBuf::from(v);
        let part = parts
        let path = std::path::Path::new(file);
        let places = antt_elab::session::Threads::new(self.0, move || antt_meter::left(limit));
        let project_file = match project_named(std::path::Path::new(&file)) {
        let read = antt_elab::artifact::Header::parse(bytes)
        let reads = match header.parsed_reads(&bytes) {
        let refused = run
        let refused = |why: String| {
        let registry = NativeRegistry::new(antt_native::ALL);
        let registry = NativeRegistry::new(antt_native::ALL);
        let registry = NativeRegistry::new(antt_native::ALL);
        let root = project.module_of(&at.join("Lib.antt"));
        let root = root.map(|it| project.name_of(&it));
        let said = antt_elab::report::header_warning_text(w);
        let said = antt_elab::report::native_warning_text(w);
        let said = antt_elab::report::to_paste(lines);
        let shown = |name| antt_elab::names::shown(name);
        let size = |bytes: u64| match bytes % (1 << 30) {
        let src = match std::fs::read_to_string(file) {
        let stands = |d: &antt_elab::session::DeclReport| {
        let status = f(stack, hold, &mut out);
        let stdin = std::io::stdin();
        let surface = antt_elab::ide::Surface::on_stack(stack)
        let surface = info_surface(stack, no_cache, step_limit, natives)
        let swept = sweep::sweep_stale_temporaries(&cache.dir);
        let takes = "`antt print --json` takes checked files (FILE.oantt), interfaces (FILE.iantt) and folders";
        let terms = match met.linked {
        let text = (&*file, &*src, &*held);
        let thread = || std::thread::Builder::new().stack_size(antt_terms::STACK_BYTES);
        let under = src[line_end..].lines().find(|l| !l.trim().is_empty());
        let usage = usage_text(NativeRegistry::new(antt_native::ALL));
        let usage = usage_text(registry);
        let usage = usage_text(registry);
        let v = var(k).filter(|v| !v.is_empty())?;
        let wall = std::time::Instant::now();
        let what = FLAGS
        let what = if v.is_empty() {
        let what = match f.blank {
        let whole = std::path::Path::new(&a);
        let why = own.and(checked.stopped.as_ref())?;
        let with_holes =
        let written = antt_lsp::info::write_tokens(&front_ends, &file, &src, &line_cols, &mut out)
        let written = self.to.write(bytes);
        let wrong = match rest.iter().find(|a| !is_one(a)) {
        libraries_unchecked,
        limit >> 20
        limits = limits.with_max_bytes(bytes);
        limits = limits.with_max_steps(n);
        limits: limits(stack, step_limit, None, None),
        line
        loaded: from_artifact,
        m.origin,
        match &a.stopped {
        match &e {
        match &f.outcome {
        match &fallback {
        match (at_a_limit, stopped_at_a_limit) {
        match answer {
        match antt_lsp::run(&mut input, &mut output, &front_ends) {
        match below {
        match bytes == PACK {
        match children_not_checked(src, checked) {
        match decls.iter().filter(counts).count() {
        match listed {
        match loaded {
        match m.origin {
        match m.verdict() {
        match mode {
        match passed_over.is_empty() {
        match read {
        match reads {
        match self.0 {
        match written {
        match written {
        match written_out_to_a_reader("report", piece) {
        memory_limit,
        memory_limit,
        ModuleOrigin::Source
        ModuleOrigin::SourceCached => ("a-checked-file", None),
        ModuleOrigin::SourceCachedInPart => ("a-checked-file-in-part", None),
        ModuleOrigin::SourceCachedInPart | ModuleOrigin::ArtifactInPart { .. }
        ModuleOrigin::SourceOnly(why) => ("a-source-only-mark", Some(why)),
        ModuleOrigin::SourceUnwritten(why) => ("could-not-write", Some(why)),
        move |k| {
        n => format!(
        n => format!(", {n} axioms"),
        n => format!("; {n} errors outside any declaration"),
        n => format!("internal checks of antt's failed {n} times"),
        n => format!("{n} files that are no modules"),
        n => format!("{n} imported modules have"),
        n => not_accepted.push(format!("{n} imported modules met a limit")),
        n => Ok(n.map(|n| n as usize)),
        n => parts.push(format!("{n} libraries left unchecked")),
        n => say(format_args!(
        n => say(format_args!(
        name => (format!("in `{name}`: "), format!(" (in `{name}`)")),
        name if let Some(block) = name.strip_suffix(".module.@generated") => (
        native_trust(&checked.globals).as_ref(),
        natives,
        natives,
        natives,
        no_advice,
        no_advice: is(&["check", "report"]) && take_flag(args, "--no-advice"),
        no_cache,
        no_cache: !is(&["interface"]) && take_flag(args, "--no-cache"),
        no_modules,
        None => !trust.on_trust.is_empty(),
        None => "",
        None => antt_text::Pool::default_parallel(),
        None => false,
        None => None,
        None => Taken::No,
        None => trust.assumed.into_iter().collect(),
        None => Vec::new(),
        None => {
        None => {
        None => {
        None if on_trust => Taken::Unlinked,
        None,
        not_accepted.push(format!(
        not_accepted.push(format!("{} errors", imported(in_error)));
        not_cacheable: source_only,
        notes.push("admitted by their signatures: --allow-holes".to_string());
        notes.push(format!(
        notes.push(goals_word(g));
        of_dependencies,
        of_dependencies_at_a_limit,
        of_this: Vec<&'r antt_elab::session::ModuleReport>,
        Ok(()) => ExitCode::SUCCESS,
        Ok(()) => Ok(true),
        Ok(_) => Ok(cap),
        Ok(_) => status,
        Ok(c) => c,
        Ok(cap) => cap,
        Ok(code) => code,
        Ok(ended) => ended.unwrap_or_else(|panic| std::panic::resume_unwind(panic)),
        Ok(flags) => flags,
        Ok(h) => h,
        Ok(it) => it,
        Ok(mut checked) => {
        Ok(mut checked) => {
        Ok(named) => json_line(file, *named),
        Ok(None) => {
        Ok(p) => p,
        Ok(root) => root,
        Ok(run) => kept_till_exit(run),
        Ok(run) => kept_till_exit(run),
        Ok(run) => run,
        Ok(s) => s,
        Ok(s) => s,
        Ok(s) => s,
        Ok(s) => s,
        Ok(s) => s,
        Ok(Some(project)) => project,
        Ok(text) => written_out(&text),
        Ok(text) => {
        on_what["assumed"] = with_holes
        on_what["cached_with_natives"] = session.cached_with_natives.clone().into();
        on_what["opened_for_nothing"] =
        Option<antt_elab::elab::error::ElabError>,
        out += "  to write these texts in, make ALL these edits (checked together: the file then \
        out += &match (c.delete, c.insert.is_empty()) {
        Out(Written::AllOfIt)
        out,
        out.ends(status)
        out.line(format_args!(
        out.line(format_args!(
        out.line(format_args!(
        out.line(format_args!("antt {version} (build {build})"));
        out.line(format_args!("antt: warning: {said}"));
        out.line(format_args!("{file}:{l}:{c}: warning: {said}"));
        out.line(format_args!("{help}"));
        out.line(format_args!("{line}"));
        out.line(format_args!("{}", usage_text(registry)));
        out.line(format_args!("{}{line}", if k == 0 { &*before } else { "" }));
        out.push_str(&format!(
        out.push_str(&format!(
        out.text(format_args!(
        out.text(format_args!(
        out.text(format_args!("{text}"));
        outside,
        outside_part(outside)
        over_axioms,
        own,
        own: (
        own_at_a_limit,
        p.is_absolute().then_some(p)
        part: &'r antt_elab::session::LibraryPart,
        parts.iter().map(of_a_part).collect()
        parts.push("some errors".to_string());
        parts.push(format!(
        parts.push(format!(
        parts.push(format!(
        parts.push(format!(
        parts.push(format!("{n} steps (--step-limit; the default is {d})"));
        parts.push(no_modules_part(amiss.no_modules));
        path.file_name().and_then(|n| n.to_str()) == Some(antt_elab::project::PROJECT_FILE);
        path: std::path::Path::new(file),
        print_in_lines(
        project.libraries[lib].name,
        proofs,
        proofs: is(&["nf"]) && take_flag(args, "--proofs"),
        Refused {
        refused_part(&checked.decls),
        rejected,
        rel(pf),
        report
        report.note_each(d.noted.iter().cloned());
        report.signature = antt_elab::report::Signature::Admitted;
        return 0;
        return code;
        return code;
        return code;
        return code;
        return code;
        return Err(exit);
        return Err(ExitCode::from(2));
        return Err(ExitCode::from(2));
        return Err(ExitCode::from(2));
        return Err(ExitCode::from(2));
        return ExitCode::from(2);
        return ExitCode::from(2);
        return ExitCode::from(2);
        return ExitCode::from(2);
        return ExitCode::from(2);
        return ExitCode::from(2);
        return ExitCode::from(2);
        return ExitCode::from(2);
        return ExitCode::from(2);
        return ExitCode::from(2);
        return ExitCode::from(CALLED_INCORRECTLY);
        return ExitCode::from(COULD_NOT_TELL);
        return ExitCode::from(status);
        return format!(
        return if bytes.starts_with(b"--@ antt-records ") {
        return match args.get(1..).unwrap_or_default() {
        return match rest.as_slice() {
        return match rest.as_slice() {
        return match rest.as_slice() {
        return miscalled("fmt", &files.into_iter().cloned().collect::<Vec<_>>());
        return miscalled(&cmd, &rest);
        return named.then(|| {
        return None;
        return None;
        return None;
        return of_a_folder(path).map(Some);
        return Ok((own, None));
        return Ok((project.file, Some((lib, None))));
        return Ok((project.file, Some((lib, Some(at)))));
        return Ok(NativeSet::none_of(registry));
        return Ok(None);
        return Ok(None);
        return Ok(None);
        return Ok(Vec::new());
        return on_kernel_stack(move |_| print_json(&rest, jobs_or_default(jobs)));
        return on_kernel_stack(move |stack| {
        return out.ends(ExitCode::SUCCESS);
        return out.ends(ExitCode::SUCCESS);
        return out.ends(ExitCode::SUCCESS);
        return out.ends(ExitCode::SUCCESS);
        return printing_on_kernel_stack(out, move |stack, _, out| {
        return printing_on_kernel_stack(out, move |stack, hold, out| {
        return Some(Err(Refused::unread(format!("cannot read it: {e}"))));
        return Some(exit_status(verdict));
        return Some(line(&bytes, None));
        return Some(p);
        return std::borrow::Cow::Borrowed(&m.decls);
        return String::new();
        return usage_error();
        return Vec::new();
        return Vec::new();
        return Vec::new();
        reused => format!("; {reused} from the cache {ON_TRUST}"),
        root.ok_or_else(|| format!("{dir} is the folder of no module"))
        rounds: antt_elab::fillings::ROUNDS,
        run.began.elapsed().as_secs_f64()
        s.installed = installed_in(of_this.iter().copied(), |m| {
        s.push_str("\n  (none in this build)");
        s.push_str(&format!("\n  {:<6} {}", e.name(), e.summary()));
        SAID.call_once(|| {
        say(format_args!(
        say(format_args!(
        say(format_args!(
        say(format_args!(
        say(format_args!(
        say(format_args!(
        say(format_args!(
        say(format_args!(
        say(format_args!(
        say(format_args!(
        say(format_args!(
        say(format_args!(
        say(format_args!(
        say(format_args!(
        say(format_args!(
        say(format_args!(
        say(format_args!(
        say(format_args!(
        say(format_args!(
        say(format_args!(
        say(format_args!(
        say(format_args!(
        say(format_args!(
        say(format_args!(
        say(format_args!(
        say(format_args!(
        say(format_args!(
        say(format_args!("antt: `{cmd}` is not a command"));
        say(format_args!("antt: LINE and COL are 1-based"));
        say(format_args!("antt: {file} has no line {line}"));
        say(format_args!("antt: {file}: {e}"));
        say(format_args!("antt: {refused}"));
        say(format_args!("antt: {refused}"));
        say(format_args!("antt: {why}"));
        say(format_args!("antt: {why}"));
        say(format_args!("{file}: note: native code enabled ({by})"));
        say(format_args!("{file}: {note}"));
        say(format_args!("{file}:{l}:{c}: {AXIOM_NOT_ACCEPTED}: {said}"));
        say(format_args!("{file}:{}", why.render(src)));
        say(format_args!("{line}"));
        say(format_args!("{line}"));
        say(format_args!("{line}"));
        say(format_args!("{line}"));
        say(format_args!("{}", elaborator_bug_line(file)));
        say(format_args!("{}: {AXIOM_NOT_ACCEPTED}: {said}", rel(pf)));
        say_unread_keys(&project);
        say_unread_keys_above(&file);
        say_unread_keys_above(file);
        self.0 = match e.kind() {
        self.text(format_args!("{line}\n"));
        self.unless_gone(flushed, ())
        self.unless_gone(written, bytes.len())
        serde_json::json!({
        session.elaboration_from_cache(),
        session_refused(&refused)
        session_refused(&refused)
        session_wanted: false,
        session_wanted: false,
        session_wanted: false,
        shared,
        shared: is(&["nf"]) && take_flag(args, "--shared"),
        shows: [root.clone()].into(),
        shows_goals: |_, _| false,
        Some("help" | "--help" | "-h")
        Some((_, (0, _) | (_, 0))) => {
        Some((_, (line, col))) => match antt_text::lexer::offset_of(&src, line, col) {
        Some((name, [ItemRef::Def(d)])) => {
        Some((name, _)) => checked.axioms_under(name).into_iter().collect(),
        Some(_) => "; stopped before the end of the file",
        Some(_) => antt_elab::session::on_trust_of(&session.globals, &session.table),
        Some(_) if a_definition => {
        Some(_) if verdict == antt_elab::session::Verdict::NoModule => {
        Some(Among {
        Some(bytes) => {
        Some(folder) => Taken::Linked(folder.into()),
        Some(k) => {
        Some(n) => antt_text::Pool::new(n - 1),
        Some(n) => {
        Some(n) => {
        Some(n) if (n as usize) < least => {
        Some(name) if checked.items_written(name).is_empty() => {
        src,
        standalone,
        standalone: is(&["print"]) && take_flag(args, "--standalone"),
        static SAID: std::sync::Once = std::sync::Once::new();
        status,
        std::thread::available_parallelism()
        step_limit,
        step_limit,
        stopped_at_a_limit,
        stopped_early,
        String::new()
        String::new()
        String::new()
        sums: LibrarySums,
        surface.asked_at(Some(antt_ide::Span { start, end }));
        tell_where_its_names_are(file, &src, &mut checked, stack);
        text: src,
        texts
        timings,
        timings: is(&["check"]) && take_flag(args, "--timings"),
        true => ", and the items admitted on trust had no check in it",
        true => "warning",
        true => after_all_that_they_rest_on(g, &own),
        true => COULD_NOT_TELL,
        true => COULD_NOT_TELL,
        true => Goals::Blocks,
        true => None,
        true => None,
        true => None,
        true => out.line(format_args!("{before}{first}{after}{last_of_all}")),
        true => Project::locate(path).ok().flatten(),
        true => String::new(),
        true => String::new(),
        true => take_axioms(args)?,
        true => take_type_limit(args)?,
        true => verdict.and(Verdict::AcceptedWithHoles),
        true => Verdict::NoModule,
        true => {
        trusted_items,
        turns,
        turns.push((
        type_limit,
        type_limit,
        unsolved,
        unsolved_part(unsolved),
        unwritten,
        use antt_elab::session::Status;
        use std::io::Write;
        use std::io::Write;
        use std::io::Write;
        Vec::new()
        verdict,
        verdict,
        verdict.name()
        Verdict::Accepted | Verdict::AcceptedWithAxioms | Verdict::AcceptedWithHoles => 0,
        Verdict::NoModule => CALLED_INCORRECTLY,
        Verdict::OutOfMemory
        Verdict::RejectedElaboratorBug
        Verdict::RejectedUser => 1,
        whole,
        whole: is(&["nf"]) && take_flag(args, "--whole"),
        with_what_they_mention,
        {
        {
        {
        {
        | ModuleOrigin::Artifact { .. }
        | ModuleOrigin::ArtifactInPart { .. } => ("nothing", None),
        | Verdict::BodyNotHanded => COULD_NOT_TELL,
        | Verdict::MemoryLimit
        | Verdict::OutOfMemory
        | Verdict::OutOfStack
        | Verdict::StepLimit
        |a: &String| a == FLAG || a.strip_prefix(FLAG).is_some_and(|r| r.starts_with('='));
        |child: &str| (checked.modules.iter()).any(|m| m.name == format!("{here}.{child}"));
        |d: &&antt_elab::session::DeclReport| d.status == antt_elab::session::Status::Axiom;
        |groups: &[antt_elab::incr::GroupRecord]| groups.iter().filter(|g| g.installed).count();
        |k| std::env::var_os(k),
        |note| say(format_args!("antt: {note}")),
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        } = *sums;
        } = self;
        } else if a.stopped.is_none() && a.fillings.is_empty() {
        } else {
        } else {
        } else {
        } else {
        } else {
        } else {
        } else {
        } else {
        })
        })
        })
        })
        })
        })
        })
        })
        })
        })
        })
        })
        })
        })
        })
        }) => (on_trust.iter()).any(|item| these.contains(&item.module[..])),
        })).collect::<Vec<_>>(),
        }).collect::<Vec<_>>(),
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
        });
        });
        });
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
    !matches!(m.checked_file, antt_elab::session::CheckedFile::Held(how) if how.unopened())
    "check",
    "info",
    "interface",
    "nf",
    "ON TRUST, neither elaborated nor checked again (--no-cache checks everything)";
    "print",
    "report",
    "tokens",
    "type",
    #[allow(non_snake_case)]
    #[test]
    #[test]
    #[test]
    #[test]
    #[test]
    #[test]
    #[test]
    #[test]
    #[test]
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
    (!globals.natives().is_empty()).then(|| globals.trust_report())
    (!on.is_empty()).then(|| {
    ("--json", "the answer as JSON, for a program"),
    (caught.iter())
    (checked, verdict): (&antt_elab::session::Checked, antt_elab::session::Verdict),
    (errors.iter())
    (file, src): (&str, &str),
    (file, src, held): (&str, &str, &antt_elab::session::Held),
    (g, turns): (&antt_terms::Globals, &antt_text::session::OutOfTurn<'_>),
    (globals.trust_report().assumed.iter())
    (jobs, declared): (&Jobs, bool),
    (name, a_definition): (Option<&str>, bool),
    (name, alone): (Option<&str>, Option<antt_elab::session::Wanted>),
    (natives, kernel): (NativeSet, Option<kernel::Given>),
    (natives, kernel): (NativeSet, Option<kernel::Given>),
    (notes.iter())
    (obligations.iter())
    (usage.lines())
    (warnings.iter())
    )
    )
    )
    )
    )
    )
    ) {
    ))
    ));
    ));
    ));
    ));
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
    );
    );
    );
    );
    );
    );
    );
    );
    );
    )?;
    .collect();
    .filter(|(n, _)| *n > 0)
    .into();
    .into_iter()
    .map(|(n, what)| format!("{n} {what}"))
    // (`--process-memory`: every command takes it, and no synopsis names it)
    // (`-j N`: N − 1 beside this one)
    // (`antt report FILE` takes no `-j`)
    // (`clean` is false where either says something)
    // (`FLAG=SIZE` is not a spelling: found here so that it gets the message below)
    // (`parts_of_very_large_terms` is `steps` × 32)
    // (`run` has refused a SIZE that cannot be read)
    // (`verdict` decides where `ok` stands: a module that could not be checked, or that only waits on
    // (a block that is opened again is listed once)
    // (a bound, so that no number given makes a thread for each file)
    // (a cache directory that could not be written: said once, whatever else is said)
    // (A check that has the old file open goes on reading that. And a link in either place is replaced, not written through.)
    // (a file system may ignore case)
    // (a library that was checked may be another's dependency: its modules are counted once, as its own)
    // (a module read from no file is located by its dotted name, as the text names it)
    // (a module that could not be loaded has stopped, and its text is empty)
    // (a name that is neither the file's own nor the kernel's is read as the end of the file reads it, in a second check)
    // (a pack is known by how it begins, and no more of it is read: packs are half of a cache's bytes)
    // (a path is given as the session has it, as in a module's `"file"`)
    // (a process that finds no build id in its own executable cannot tell which build it is:
    // (a project's folder means its own library)
    // (a session is told of an arena only if one was asked for: the cache goes by that)
    // (an import that only met a limit, or only waits on other modules, is counted apart: nothing in it was found wrong)
    // (as for the file itself: said only where there is one)
    // (asked only where the line speaks of it)
    // (At first only where a file had more than three: then proving one of four turned the blocks of the
    // (dependencies before dependents)
    // (every command takes it, and none sees it: `process_memory` reads it where it is needed)
    // (first remove temporaries left in the cache by interrupted checks)
    // (line ends inside strings are escaped and only top-level keys are indented by two, so this text occurs once)
    // (made at the first place that is printed: a file that is in order has none)
    // (made at the first warning: most files have none)
    // (made at the first warning: most files have none)
    // (mimalloc asks for 1 GiB of address space when the process starts — its default
    // (no list: nothing follows, or what follows is another switch)
    // (nothing comes here today: each thing that decides the status has its count above. It is for what may come to decide it)
    // (nothing is left to write, and a thread that returns gives its memory back slowly)
    // (of each module with notes that are only counted, how many)
    // (only a check of the whole project can tell, and only one in which nothing is missing from the list: a body with a hole may name the axiom)
    // (only what would then be taken: a library outside the project's folder may have no project file above it)
    // (reading the libraries must not end the run at its limit)
    // (so many at a time that what waits to be printed stays small)
    // (the `use` lines that several goals suppose are said once, below the last)
    // (the counts on the line are the file's own: what its imports add to the verdict comes after)
    // (the file's own declarations alone: the line speaks of the file, and an imported module's goals are not shown above it)
    // (the imported modules accepted with holes: their file, name, holes, holed declarations and how
    // (the innermost source root, where one lies in another)
    // (the limits are those that the run was given: a run that finds no module opens no session that has them)
    // (the module of an item that came in on trust was noted where it came in)
    // (The module of an item that this run CHECKED is noted nowhere, so it is guessed: the longest of the session's modules' names that the item's
    // (the modules whose errors are printed in their own library's turn, or were in an earlier one)
    // (the options below carry the flag's set: a check enables the project file's extensions itself)
    // (the parenthesis lists what applies: the hole count when the blocks were not printed
    // (two dashes first: a NAME may begin with one)
    // (what is said afterward is made of the modules' reports; of the session it asks only its limits and what came in on trust)
    // (whatever bears the name: one that cannot be read is the check's to report)
    // `antt check DIR` or `antt check …/antt-project.json`: every module of every library of that
    // `antt info`'s FILE:LINE:COL
    // `antt print --json`: checked files out of the cache, as data; nothing is loaded or checked
    // `antt print X.oantt`: a file out of the cache (docs/packaging.md §4.3a), listed for a
    // `arena_reserve` — and does without when it cannot have it, as shown by
    // `session::hold_the_rows_to_the_kernel` stops a run, in every build, in which the kernel holds a definition with no body that no row calls assumed.) The axioms follow, by use, as without the flag.
    // `where` block: then the proof is being written).
    // a `ResourceLimitExceeded` raised outside any task (e.g. the term arena filling while `antt
    // a command's own help: `--help` or `-h` anywhere after the command, and `antt help CMD`, `antt --help CMD`, `antt -h CMD`
    // A declaration that stands as `name = ?`, the hole its whole body and no binder before it: its
    // a file or directory named on the command line by a name that cannot be read by eye: what
    // A host that registers one should print the same list.)
    // a library's source root is missing or holds no module, so nothing of it is checked: antt was called incorrectly
    // a plain .antt file is the surface language; .core.antt the core text format
    // a size (pool.rs)
    // a source-only marker (no body, no digest): its header lines are all there is
    // a u32 id space, three quarters of it the scratch ids'; 2¹⁶ is a floor
    // A workspace around this one may build mimalloc without `no_thp`, and then mimalloc asks for huge pages.
    // above, and how many holed declarations stand in by their signatures)
    // all the libraries in one session: a module is looked at once, however many of them reach it
    // an accepted check printed.
    // and step counts of the run that wrote the record, perhaps another module's check
    // and stops, located in their files (a module read from no file is named by its dotted name)
    // antt then says of it ("…/Thm.antt: ok") would read as said of another.
    // Any argument that names
    // around it. It is a stub nobody is working on: a file of erased proofs has a hundred of them, at
    // auxiliaries its report lists) and counted for the rest: the imports' items and the
    // below reaches for a global
    // by name and by door: the file's own items and those of every module its imports read, but for axioms that the file does not rest on
    // check` loads a core file) is caught by no front door: print it here — the hook is silent
    // comfortably above the kernel's own prelude
    // definitions generated under this file's declarations
    // each file, with whether it was named itself; or what is refused before any file is read
    // every native extension compiled into this binary, by name (antt-native's immutable list,
    // extensions go before the rest, so that a forgotten list is reported as missing and not read
    // from the next flag.
    // from their binary form) or a module's record pack (its header lines, then a line per
    // goal is its signature, and the block adds the unfolded form and the variables of the sections
    // how its imports entered the session (docs/packaging.md §4.3a), and
    // how many kernel items the modules loaded whole brought in unchecked (antt_terms::trust)
    // In a tree of erased proofs nearly every import has holes: a line each was three quarters of what
    // in the kernel's tables, and so in the list above
    // instead, all or some (counted below, each marked "reused"); an installed one keeps the report
    // is of a module loaded from its checked artifact: `reports_of`)
    // line (a record literal's field `name = ?` stands further in), and nothing hangs under it (a
    // many of these stand in by their signatures. Said after the loop, in one line where they are many)
    // measurements)
    // named here once and nowhere else; the names are checked unique here);
    // nothing in a cache would match it and nothing it wrote would ever be used)
    // on-trust names are given for THIS FILE'S declarations (each one's kernel item, its sorts, the
    // one line per extension: its name, its summary, what it requires
    // one object for each declaration that is not admitted, and for any with a note (what there
    // other modules' declarations, does not clear `ok`)
    // other three on.)
    // own begins with.)
    // printed there too, so that a run that cannot have the thread prints nothing but why)
    // printing recurses as deep as the terms: on the kernel's large stack (the header lines are
    // project, or of the one library whose source root DIR is, all in ONE session (docs/tooling.md "Checking a library")
    // reader — a checked-module artifact (its header lines, then its kernel items disassembled
    // record and per read), told apart by their first line; nothing is loaded or checked
    // said only of a run in which a plug-in supplied a module. (The antt binary registers none.
    // said only of a run that enabled an extension: the modules that came from the cache and name an extension's module themselves
    // said only of a run that enabled an extension: what takes its answers, and which checks did
    // said only of a run that took interfaces
    // said only of a run that took some module's elaboration from the cache directory
    // said only of a run whose step or memory limit is not the default: what each task was allowed
    // said only where there is one: a module that the run opened and then did not need. It counts for no verdict and has no entry in "modules", but its items are
    // said only where there is one: the axioms that its declarations rest on
    // said only where there is one: the declarations that rest on a definition whose body was refused
    // said only where there is one: what `antt check` warns of beside "unused_use". It moves no verdict
    // something that exists is looked at, whatever it is an argument of, also as the FILE of
    // the commands that check: their flags first, from anywhere among the arguments, then FILE,
    // the core text format has no holes
    // The flags with a value go first, or `--memory-limit --no-cache 16GiB` would find its SIZE. The
    // the items that came in on trust, counted by the module that each was noted for as it came in; by the modules' names
    // the modules its imports made the session read, dependencies first: their own rejections
    // the pool starts a thread only when the checking phase has more ready items than threads
    // the registry is handed down from here, nothing
    // the run's own line: the libraries' counts together
    // then exits 3, "could not tell", instead of dying of the signal.
    // then NAME for nf and type
    // to take them and has done the checking to pay for it, up to this many; so far it is only
    // TODO: delete this flag once every file has the new import forms
    // Told by the text: the line is `name = ?` and nothing else, it stands as far in as the signature's
    // two or three thousand characters a block. Their blocks are left out, and a line says so.
    // Under `--allow-holes` the definitions with holes are told by the reports' rows. The kernel's list knows only what the session opened, and a module with a hole may stand as judged,
    // unopened, its rows kept on its line: so that list would miss a hole. (The rows miss nothing of the kernel's list but the built-in axioms:
    // what it prints is surface text, with imports
    // what the session admitted other than by its own kernel's check of a body against a type,
    // Where memory is refused to code that cannot go on without it, Rust says how much was asked for and aborts. antt
    // whether the file's declarations were elaborated this run or installed from its record pack
    // which library of `project` has the folder `at` for its source root
    // which modules this run did not elaborate itself: the session knows, the kernel cannot
    /// ([`exit_status`]); 2, whatever else is refused, if a library's source root is missing or holds no module (nothing of it was checked), or
    /// 1 if any module of any library is not admitted in full, 3 in place of that 1 where only a limit or a bug in antt is in the way
    /// [`take_flags`] takes for each command the flags that its synopses name, and no other of [`FLAGS`]: so the help, which is cut from the synopses, tells
    /// `antt report DIR`: of every note, and of a warning that it is one
    /// `antt report FILE`: of the kinds that have a name ([`antt_elab::report::NoteKind::name`]). A note of another kind has no `kind` there
    /// `ANTT_CACHE_DIR` wins when it is an absolute path; set but empty or relative it is skipped
    /// A library's `"sums"` in `antt report DIR`. Every field is named, so that a number which comes to the library's line comes here too.
    /// A note carries the name of its kind in the report's JSON, `"kind": "internal"`, if the kind has a name there: ten have, and a note of any
    /// and all its others
    /// as `own_at_a_limit`, for the same
    /// as `own`, for the modules that those libraries reach in their dependencies
    /// As `print!`.
    /// As `println!`.
    /// by library: whether its source root was there. (Looked at once: a folder that comes or goes while the run goes on does not part the
    /// can hold.)
    /// cannot be read, or holds what the listing refuses (`antt_elab::session::module_files`)
    /// command line (`antt check FILE`), whose holes are the ones being worked on
    /// each library that was asked for, by its place in the project file, in the order of the check
    /// every module of `antt check DIR` without `--goals` — a tree of erased proofs has thousands of holes, and the
    /// groups installed from their records in imported modules that were elaborated this run, and
    /// How a synopsis is read: a flag with its argument, a flag alone, and the two of `fmt`, which a bar parts.
    /// how many kernel items of either came in so, on trust
    /// how many kernel items their files hold
    /// how many libraries were checked, and their own modules, declarations admitted and not
    /// imported modules elaborated this run that cannot be cached
    /// imported modules elaborated this run whose files the cache directory could not take
    /// In `antt report DIR` every note has its kind, and the one kind that `antt check` labels a warning says so. Nothing else differs.
    /// in how many such modules
    /// it stands after one that could not be listed
    /// It was checked. `of_this`: the reports of its own modules and of those that they reach. With no module of its own (`sums.modules` is 0)
    /// its declarations that were admitted
    /// its files could not be listed (why): it and the libraries after it were not checked
    /// its help, every flag that a synopsis names has its line, and no line is left for a command or a flag that is gone. (What the lines say, no test
    /// its own modules
    /// its source root does not exist: nothing of it was checked
    /// list files that are not already canonical
    /// list of one module's is what `antt check` on that module's file (or `antt report`) gives
    /// locations are tried; those are skipped silently when empty or relative.
    /// no block, only the count in the module's summary line: the modules a file IMPORTS, and
    /// No line of a command's help passes 200 bytes, and each flag's line says something.
    /// Nothing is said of a run that caught nothing. Else a line that says what it means, and one for each.
    /// nothing of it was checked either.
    /// of `at_a_limit`: likewise
    /// of `failed`: the modules that stopped; some or all of their declarations are in no count
    /// of `failed`: the modules whose verdict is `rejected:elaborator-bug`
    /// of `failed`: those none of whose declarations has an error of its own (they wait on other modules' declarations)
    /// of `modules`: those that are accepted with holes
    /// of `modules`: those that themselves met a limit, and in which nothing else is wrong (the verdict is a limit's)
    /// of `modules`: those that were loaded from their checked artifacts
    /// of `modules`: those whose verdict does not build, but for those in `at_a_limit`
    /// of `of_deps`: likewise
    /// of `of_deps`: those that are not admitted in full
    /// of `of_deps`: those with holes that stand in
    /// Of one file's declarations. An axiom is in none of the counts ([`axioms_in`]).
    /// of the modules that were loaded, its own and its dependencies': those that were left unopened
    /// of those, loaded whole from their checked files
    /// of those, the modules that are reported for the library
    /// of those: how many stopped
    /// of those: how many stopped
    /// Of what could not be read at all.
    /// one block per hole — its location, context, `⊢` type and boundary: the file NAMED on the
    /// other kind has no `kind`. It goes by the note's kind and not by its words. Every note `antt report` writes goes through this function.
    /// Passes `written` on, but a broken pipe marks the reader gone and counts as `Ok(all)`.
    /// print the one file's canonical form
    /// reports from the libraries.)
    /// rewrite the file in place
    /// some module of the library has holes: `antt check DIR` counts its goals, and does not show them
    /// the declarations of modules elaborated this run that were installed from their records, and in how many modules
    /// The exit status of a command that would end with `status`. It is that, where all was written or the reader went away. After any other failure it is 2, with one line that says why:
    /// the file begins as a record pack does
    /// the file's own groups installed from their records, and all its groups
    /// the files under a library's source root that are no modules
    /// the format's number that the file states, if it is a checked file or a source-only mark of any format: this build's, in a file that is damaged
    /// the libraries of which nothing was checked: no source root, or no module under it
    /// the libraries that were asked for, dependencies before dependents
    /// The line that stands in the file's place.
    /// the modules of its dependencies that its imports reach
    /// the modules of the libraries that were checked whose verdict does not build, by name, but for those in `own_at_a_limit`
    /// the modules of those libraries that themselves met a limit, and in which nothing else is wrong
    /// the modules that declare or rest on an axiom which the check does not accept
    /// the modules the file imports, directly or through others, in a run that uses the cache
    /// The modules' verdicts together, folded as a file's is over its imports; `no-module` in place of one that builds, if a library or a file was not checked.
    /// the names of all the session's modules
    /// The usage text's synopses, [`COMMANDS`] and [`FLAGS`] are held to each other by name, both ways: every command of the usage text has its line and
    /// their kernel items
    /// these items: a file's own
    /// those with holes that stand in by their signatures (`--allow-holes`)
    /// What an answer on fillings caught stands in its JSON, always, and is said in words of its own where there is any.
    /// what of the run is not in order ([`amiss_part`])
    /// what the command takes.
    /// what the kernel holds for one declaration, given by its item (or, by a constructor's name that data types share, by theirs)
    /// what the session took on trust, each item with its module ([`antt_elab::session::on_trust_of`])
    /// whoever reads the output has only part of it, so the command's own status would mislead.
    /// with a note (it would otherwise resolve against the working directory), and the XDG/HOME
    [core, surface]
    ]
    ] {
    a_hole_bars_it: bool,
    admitted: usize,
    admitted: usize,
    after: &str,
    all
    All(Vec<antt_terms::globals::ItemRef>),
    All,
    all.dedup();
    all.extend(notes.iter().map(|d| {
    all.extend(toks.declared_in_blocks());
    all.retain(|axiom| !own.contains(axiom));
    all.retain(|t| !blocks.contains(t) || met.insert(toks.declared(&m.src, *t)));
    all.sort();
    all.sort_by_key(|d| d.span.start);
    all: &'a Names<'a>,
    all: &[A],
    all: (usize, usize, usize, usize),
    AllOfIt,
    allow_holes: bool,
    allow_holes: bool,
    amiss: Amiss<'r>,
    among: Option<&Among<'_>>,
    antt_bugs: usize,
    antt_elab::ide::Surface::on_stack(stack)
    antt_elab::report::advice_json(&mut j, &e.message.finding(), e.advice().as_deref());
    antt_elab::report::matter_json(&mut j, &e.message, span);
    antt_elab::report::message_json(&mut j, &e.words(), None, None);
    antt_elab::report::terms_json(&mut j, &e.message);
    antt_elab::session::natives_of(flagged, project.as_ref()).map_err(|why| {
    antt_elab::session::trust_over(&checked.globals, &checked.table, &axioms)
    antt_process_sys::exit_where_memory_ran_out(
    antt_process_sys::no_huge_pages();
    antt_text::ide::CoreText::on(pool, stack, Box::new(open))
    arena: Option<antt_terms::syntax::ArenaCapacity>,
    arena_nodes: Option<usize>,
    arena_nodes: Option<usize>,
    args.drain(k..k + 2);
    args.drain(k..k + 2);
    args: &[String],
    args: &mut Vec<String>,
    asked: Asked,
    assumed: usize,
    at: Option<usize>,
    at_a_limit: usize,
    axioms.iter().map(|a| a.whole_name()).collect()
    axioms: Vec<String>,
    before: &str,
    began: std::time::Instant,
    beside.push(format!(".{}.{now:x}.fmt", std::process::id()));
    Blocks,
    Box::new(move |offset| lines.line_col(offset))
    cache_write_failure_line(checked.cache_write_failure());
    cache_write_failure_line(session.cache_write_failure());
    cached: usize,
    Check,
    Checked {
    checked.map_err(|refused| {
    checked: &antt_elab::session::Checked,
    checked: &antt_elab::session::Checked,
    checked: &mut antt_elab::session::Checked,
    checked: antt_elab::session::ProjectChecked,
    CheckOptions {
    children.filter(|child| !is_read(child)).count()
    cmd: &str,
    const BARE_NAMED: usize = 3;
    const FLAG: &str = "--allow-axioms";
    const FLAG: &str = "--allow-native-ext";
    const HOLED_SHOWN: usize = 3;
    const PACK: &[u8] = b"--@ antt-records ";
    const ROOM: u64 = 1 << 30;
    core: &'a antt_text::ide::CoreText,
    count: impl Fn(&antt_elab::session::ModuleReport) -> usize,
    Counted,
    counts.fold((0, 0), |(sum, n), c| (sum + c, n + usize::from(c > 0)))
    Counts::of(decls)
    declaration: &str,
    declared: bool,
    decls.iter().filter(is_an_axiom).count()
    decls.iter().filter(|d| d.stands_in_with_holes()).count()
    decls: &'r mut [antt_elab::session::DeclReport],
    decls: &[antt_elab::session::DeclReport],
    decls: &[antt_elab::session::DeclReport],
    deps_loaded: usize,
    doc
    doc: &mut serde_json::Value,
    doc["trust"]["on_trust"] = on_trust_own.into();
    doc["trust"]["on_trust_elsewhere"] = on_trust_elsewhere.into();
    document_out(doc, exit_status(verdict))
    e: &antt_elab::elab::error::ElabError,
    e: &antt_elab::elab::error::ElabError,
    each: bool,
    Err(ExitCode::from(CALLED_INCORRECTLY))
    errors: &[antt_elab::elab::error::ElabError],
    exit_status(verdict)
    ExitCode,
    ExitCode::from(2)
    ExitCode::from(2)
    ExitCode::from(2)
    ExitCode::from(exit_number(verdict))
    ExitCode::from(if any_refused { 2 } else { 0 })
    ExitCode::from(match refusal.kind == at_a_limit {
    ExitCode::from(match refused {
    ExitCode::from(match stopped.could_not_tell {
    ExitCode::from(tally.status)
    ExitCode::from(u8::from(!refused.is_empty()))
    f: impl FnOnce(antt_terms::StackBudget) -> ExitCode + Send + 'static,
    f: impl FnOnce(antt_terms::StackBudget, antt_meter::Hold) -> ExitCode + Send + 'static,
    f: impl FnOnce(antt_terms::StackBudget, antt_meter::Hold, &mut Out) -> ExitCode + Send + 'static,
    failed: usize,
    failed_deps: usize,
    fallback
    file: &str,
    file: &str,
    file: &str,
    file: &str,
    file: &str,
    file: &str,
    file: &str,
    file: &str,
    file: &str,
    file: &str,
    file: &str,
    file: &str,
    file: &str,
    flagged: NativeSet,
    flagged: NativeSet,
    flagged: NativeSet,
    flags
    flags.push("--process-memory SIZE".to_string());
    fn a_command_takes_the_flags_that_its_synopses_name() {
    fn a_note_carries_the_name_of_its_kind_if_that_has_one() {
    fn a_run_that_caught_something_says_so() {
    fn an_empty_or_relative_cache_variable_names_no_directory() {
    fn ends(mut self, status: ExitCode) -> ExitCode {
    fn env<'a>(pairs: &'a [(&'a str, &'a str)]) -> impl Fn(&str) -> Option<OsString> + 'a {
    fn failed(&mut self, e: std::io::Error) {
    fn flush(&mut self) -> std::io::Result<()> {
    fn in_a_projects_report_every_note_has_its_kind() {
    fn json(&self) -> serde_json::Value {
    fn line(&mut self, line: std::fmt::Arguments<'_>) {
    fn line(&self, file: &std::path::Path) -> serde_json::Value {
    fn new() -> Out {
    fn no_line_of_a_commands_help_is_long() {
    fn now() -> Here {
    fn of(&self, opts: CheckOptions) -> CheckOptions {
    fn of(decls: &[antt_elab::session::DeclReport]) -> Counts {
    fn rel(&self, p: &std::path::Path) -> String {
    fn text(&mut self, text: std::fmt::Arguments<'_>) {
    fn the_flags_of_a_synopsis() {
    fn the_short_help_keeps_step_with_the_usage_text() {
    fn unless_gone<T>(&mut self, written: std::io::Result<T>, all: T) -> std::io::Result<T> {
    fn unread(why: String) -> Refused {
    fn what_the_fillings_caught_is_told() {
    fn write(&mut self, bytes: &[u8]) -> std::io::Result<usize> {
    for &lib in &run.order {
    for (_, e) in names.into_iter().filter_map(|name| registry.get(name)) {
    for (at, said) in antt_elab::report::axioms_not_accepted_in(checked) {
    for (i, d) in decls.iter().enumerate() {
    for (k, line) in lines.iter().enumerate() {
    for (lib, turn) in &tally.turns {
    for (n, flag) in flags.iter().enumerate() {
    for (n, one) in synopses.iter().enumerate() {
    for (n, what) in [
    for (n, word) in words.iter().enumerate() {
    for a in std::env::args_os().skip(1) {
    for axiom in &axioms {
    for axiom in &refused {
    for axiom in axioms {
    for c in &a.changes {
    for d in &cst.decls {
    for f in &a.fillings {
    for file in files {
    for item in antt_elab::session::on_trust_of(&session.globals, &session.table) {
    for line in caught_lines(&rel(pf), &session.all_caught()) {
    for line in caught_lines(file, &checked.all_caught()) {
    for line in fillings_caught_lines(file, a) {
    for line in others {
    for m in &checked.modules {
    for m in &checked.modules {
    for path in paths.iter().map(std::path::PathBuf::from) {
    for piece in pieces {
    for said in antt_elab::report::axioms_not_accepted_among(&session.modules) {
    for some in given.chunks(jobs * 32) {
    for w in table.native_warnings() {
    for w in warnings {
    For(Vec<antt_terms::globals::ItemRef>),
    format!(
    format!(
    format!(
    format!(
    format!("computing the normal form of {name}")
    format!("{n} stopped before the end, so the counts may fall short")
    format: Option<u32>,
    found
    found.sort_by(|a, b| a.0.cmp(&b.0));
    from_cache: Vec<&str>,
    globals: &antt_terms::Globals,
    goals: bool,
    goals: Goals,
    goals: Option<usize>,
    goals: usize,
    goals_not_shown: bool,
    gone: bool,
    help += "`antt help` has every command, every default, and the rules of the cache, the limits and the verdicts at length";
    help += &format!("{does}\n");
    here: &Here,
    hold: antt_meter::Hold,
    holed: usize,
    holed_deps: usize,
    holes: &dyn Fn(antt_elab::session::HoleCounts) -> serde_json::Value,
    holes: usize,
    holes: usize,
    if !a.changes.is_empty() {
    if !amiss.over_axioms.is_empty() {
    if !antt_elab::artifact::build_is_identified() {
    if !antt_elab::ide::is_surface(file) {
    if !antt_elab::ide::is_surface(file) {
    if !bare.is_empty() {
    if !checked.header_warnings.is_empty() {
    if !checked.not_accepted.is_empty() {
    if !CHECKING.contains(&cmd.as_str()) {
    if !from_cache.is_empty() {
    if !holed.is_empty() {
    if !limits_part(globals).is_empty() {
    if !m.header_warnings.is_empty() {
    if !m.not_accepted.is_empty() {
    if !m.rests_on.is_empty() {
    if !modules.is_empty()
    if !not_accepted.is_empty() {
    if !not_accepted.is_empty() {
    if !noted.is_empty() {
    if !over_refused.is_empty() {
    if !plugins.is_empty() {
    if !reached.is_empty() {
    if !rested_on.is_empty() {
    if !session.opened_for_nothing.is_empty() {
    if !trust.native_extensions.is_empty() {
    if !trust.native_extensions.is_empty() {
    if !trust.native_extensions.is_empty() {
    if !unused.is_empty() {
    if !unused.is_empty() {
    if ["check", "print", "nf", "type", "report", "interface"].contains(&cmd) {
    if ["print", "nf", "type"].contains(&cmd) {
    if a.caught.is_empty() {
    if advice {
    if allow_holes {
    if allow_holes {
    if amiss.no_modules > 0 {
    if antt_elab::ide::is_surface(&file) {
    if antt_elab::ide::is_surface(&file) {
    if antt_elab::ide::is_surface(file) {
    if args == ["--version"] {
    if args.first().is_some_and(|c| c == "fmt") {
    if args.first().map(String::as_str) == Some("lsp") {
    if args.iter().any(|a| a == FLAG) {
    if args.iter().any(|a| a == FLAG) {
    if assumed == 0 {
    if assumed > 0 && assumed == holes {
    if bytes == PACK {
    if caught.is_empty() {
    if checked.decls.is_empty() && checked.stopped.is_none() {
    if cmd == "check" {
    if cmd == "info" {
    if cmd == "interface" {
    if cmd == "print" && file.ends_with(".iantt") {
    if cmd == "print" && file.ends_with(".oantt") {
    if cmd == "print" && json {
    if cmd == "report" {
    if cmd == "tokens" {
    if declared {
    if decls > 0 {
    if elsewhere > 0 {
    if elsewhere > 0 {
    if enabled != flagged {
    if file.extension().is_none_or(|it| it != "iantt") {
    if files.is_empty() || (mode == FmtMode::Stdout && files.len() != 1) {
    if header.source_only {
    if holed.len() <= HOLED_SHOWN {
    if in_error > 0 {
    if items
    if items > 0 {
    if let (false, Some(message)) = (flags.is_empty(), j["message"].as_str()) {
    if let (Some(lines), Some(last)) = (&gathered, blocks.last()) {
    if let Err(code) = natives_looked_at_with(&file, natives) {
    if let Err(code) = natives_looked_at_with(file, natives) {
    if let Err(code) = natives_looked_at_with(file, natives) {
    if let Err(code) = natives_over(std::path::Path::new(&file), natives) {
    if let Err(code) = take_process_memory(&mut args) {
    if let Err(e) = header.intact(&bytes) {
    if let Err(e) = read {
    if let Ok(Some(project)) = antt_elab::project::Project::locate(std::path::Path::new(file)) {
    if let Some(asked) = name.zip(alone) {
    if let Some(bytes) = memory_limit {
    if let Some(cache) = &opts.cache {
    if let Some(e) = stopped {
    if let Some(Err(why)) = &session.carried {
    if let Some(exit) = not_a_module(file, src, &checked) {
    if let Some(first) = resting.first() {
    if let Some(folder) = folder.flatten() {
    if let Some(g) = goals
    if let Some(help) = of.and_then(|cmd| help_for(cmd, registry)) {
    if let Some(lib) = at.ancestors().find_map(|above| library_at(&project, above)) {
    if let Some(lib) = library_at(&project, dir) {
    if let Some(limit) = e.limit {
    if let Some(line) = out_of_room_line(file, verdict, a_hole_bars_it) {
    if let Some(met) = table.interfaces() {
    if let Some(met) = table.interfaces().filter(|it| !it.files.is_empty()) {
    if let Some(n) = step_limit {
    if let Some(note) = project.unread_note() {
    if let Some(p) = absolute("ANTT_CACHE_DIR") {
    if let Some(v) = var("ANTT_CACHE_DIR") {
    if let Some(why) = why {
    if let Some(why) = why {
    if line == 0 || col == 0 {
    if m.stopped.is_some() && m.src.is_empty() {
    if matches!(
    if n == 1 {
    if name.ends_with(".antt") || name.ends_with("antt-project.json") {
    if names.is_empty() {
    if no_advice && rest.iter().any(is_a_project) {
    if no_cache {
    if notes.is_empty() {
    if only.is_none() && tally.status == 0 && !holes {
    if only.is_some() {
    if own.symlink_metadata().is_ok() {
    if parts.is_empty() && !passes {
    if path.is_dir() {
    if rest.iter().any(|a| a.starts_with("--")) {
    if shared {
    if standalone && !g.trust_report().native_extensions.is_empty() {
    if status != 0 {
    if unsolved > 0 {
    if used.max_bytes != Limits::DEFAULT_MAX_BYTES {
    if used.max_steps != Limits::DEFAULT_MAX_STEPS {
    if verdict == antt_elab::session::Verdict::RejectedElaboratorBug {
    if waiting > 0 {
    imports: usize,
    installed: (usize, usize),
    installed: (usize, usize),
    interfaces: antt_elab::interface::Taken,
    is_present: Vec<bool>,
    j
    j
    j
    j["file_written"] = m.file_written.into();
    j["in_part"] = matches!(
    j["over_a_file_in_part"] = m.over_a_file_in_part.into();
    j["wrote"] = wrote.into();
    jobs.unwrap_or_else(|| {
    jobs: &Jobs,
    jobs: &Jobs,
    jobs: &Jobs,
    jobs: &Jobs,
    jobs: &Jobs,
    jobs: Option<usize>,
    jobs: usize,
    json!({
    json: bool,
    json: bool,
    json: bool,
    json: impl Fn(&A) -> serde_json::Value + Sync,
    kernel: Option<kernel::Given>,
    kinds: Kinds,
    kinds: Kinds,
    let ((installed, in_modules), (own, groups)) = (c.installed, c.own);
    let (_, does) = COMMANDS.iter().find(|(name, _)| *name == cmd)?;
    let (before, after) =
    let (col, line, file) = match (parts.next(), parts.next(), parts.next()) {
    let (decls, in_modules) = installed;
    let (file, name) = match (cmd.as_str(), rest.as_slice()) {
    let (first, others) = lines
    let (first_of_all, last_of_all) = match declaration {
    let (flagged, allow_holes, shown) = (opts.natives, opts.allow_holes, opts.shows_goals);
    let (flagged, allow_holes, stack) = (opts.natives, opts.allow_holes, opts.limits.stack);
    let (flagged, limits, allow_holes) = (opts.natives, opts.limits, opts.allow_holes);
    let (flagged, stack, advice) = (opts.natives, opts.limits.stack, !opts.no_advice);
    let (folder, opts) = (folder.flatten(), jobs.of(opts));
    let (from, line) = rest.rsplit_once('-')?;
    let (libraries, modules, admitted, rejected) = tally.all;
    let (libraries_checked, own_modules, admitted, rejected) = tally.all;
    let (library, folder) = only.unwrap_or((0, None));
    let (lo, hi) = (1usize << 16, antt_terms::syntax::SCRATCH as usize - 1);
    let (mut any_refused, mut is_read) = (false, true);
    let (mut flags, files): (Vec<_>, Vec<_>) = args.iter().partition(|arg| arg.starts_with('-'));
    let (mut folders, mut found): (_, Vec<Given>) = (vec![dir.to_path_buf()], Vec::new());
    let (mut from_artifact, mut source_only, mut cached, mut unwritten, mut trusted_items) =
    let (mut in_error, mut at_a_limit, mut waiting) = (0, 0, 0);
    let (mut ok, verdict) = (true, Verdict::of_file(&[], None, &session.modules));
    let (mut turns, mut all, mut amiss) = (Vec::new(), (0, 0, 0usize, 0), Amiss::default());
    let (mut unread, mut refused, mut at_a_limit) = (false, false, false);
    let (only, folder) = only.clone().unzip();
    let (only, folder) = only.unzip();
    let (only, folder) = only.unzip();
    let (opts, only) = (CheckOptions { carry, ..opts }, Some((library, folder)));
    let (pf, only) = match of_a_folder(std::path::Path::new(dir)) {
    let (project, checked) = (&run.project, &run.checked);
    let (project, session) = (&run.project, &run.checked.session);
    let (project, session) = (&run.project, &run.checked.session);
    let (rest, col) = spec.rsplit_once(':')?;
    let (Some(here), Ok(tokens)) = (&checked.module, antt_elab::token::lex(src)) else {
    let (stack, refusals_are_shown) = (opts.limits.stack, opts.carry.is_none());
    let (takes, line) = match cmd {
    let (toks, cst) = antt_elab::parse_file_with(&m.src, stack, &Default::default()).ok()?;
    let (what, remedy) = match verdict {
    let (wrote, why) = match &m.origin {
    let [nodes, fields, level_args, args] = globals.terms().final_lengths();
    let _ = std::io::stderr()
    let a_hole_bars_it = !allow_holes && checked.decls.iter().any(|d| !d.goals.is_empty());
    let above = |module: &str| (whole.strip_prefix(module)).is_some_and(|it| it.starts_with('.'));
    let absolute = |k: &str| -> Option<std::path::PathBuf> {
    let advice = !opts.no_advice;
    let all = decls.iter_mut().flat_map(|d| &mut d.errors).chain(stopped);
    let Amiss {
    let answered = match (answers.count(), among) {
    let answers = (trust.native_answers.iter()).filter(|a| counts(&a.item));
    let arena = match arena_capacity(arena_nodes) {
    let arena_nodes = match is(&["info", "tokens"]) {
    let around = before.len() + after.len() + last_of_all.len();
    let asked = antt_elab::fillings::Request {
    let asked = arena_nodes.map(|_| arena);
    let assumed = decls.iter().filter(|d| d.stands_in_with_holes()).count();
    let at = (m.path.as_ref()).map_or(m.name.clone(), |it| it.display().to_string());
    let at = real(dir).unwrap_or_default();
    let at = |leaf: &antt_elab::span::Span| {
    let at = |o: u32| {
    let at = |span: antt_elab::span::Span| {
    let at_a_limit = antt_elab::elab::error::ElabErrorKind::ResourceLimit.name();
    let axioms = AcceptedAxioms::TheProjectsAnd(axioms_named.clone());
    let axioms = checked.axioms_rested_on();
    let axioms = globals.trust_report().assumed;
    let axioms = match is(&["check", "report", "interface"]) {
    let axioms: std::collections::BTreeSet<_> = match items.as_ref().map(|it| (it.0, &it.1[..])) {
    let backtrace_asked = std::env::var_os("RUST_BACKTRACE").is_some_and(|v| v != "0");
    let bare = if goals == Goals::Blocks {
    let bare: Vec<usize> = (decls.iter())
    let before = format!("{place}: {kind}: ");
    let began = std::time::Instant::now();
    let blocks: Vec<&antt_elab::report::Goal> = (decls.iter().filter(|_| goals == Goals::Blocks))
    let but_for_the_hole = match a_hole_bars_it {
    let bytes = antt_elab::interface::written(&root, &session.handed_back.parts);
    let bytes = args
    let cache_part = cache_part(&FromCache {
    let cached = checked.cached_with_natives.len();
    let cached = match cached {
    let cap = match (arena_nodes, antt_terms::address_space_limit()) {
    let carry = Some(antt_elab::session::Own {
    let cascades = antt_elab::report::cascades(decls);
    let checked = checked.inspect(|it| say_the_interfaces(&it.table));
    let checked = checked_or_refused(file, src, opts.clone(), jobs)?;
    let checked = progress::checking(file, |progress| {
    let checked = progress::shown("checking modules", |progress| {
    let children = (1..tokens.len() as u32)
    let counts = modules.into_iter().filter(|m| !loaded(m)).map(count);
    let counts = |item: &str| {
    let Counts {
    let cwd = std::env::current_dir().ok();
    let cwd = std::env::current_dir().ok();
    let declaration_reports: Vec<serde_json::Value> = (reports.iter())
    let decls: Vec<serde_json::Value> = checked
    let default = "nine tenths of the machine's memory, or of the container's";
    let default = format!("{}GiB", antt_terms::store::Limits::DEFAULT_MAX_BYTES >> 30);
    let default = std::panic::take_hook();
    let dir = cache_dir(
    let elsewhere = (amiss.of_dependencies_at_a_limit)
    let elsewhere = amiss.of_dependencies.difference(&amiss.own).count();
    let enabled = natives_over(std::path::Path::new(file), flagged)?;
    let ended = antt_meter::run(thread, limit, out_of_room(limit), move |hold| {
    let erased = |d: &antt_elab::session::DeclReport, g: &antt_elab::report::Goal| {
    let every_name: Names<'_> = session.modules.iter().map(|m| &m.name[..]).collect();
    let fallback = absolute("XDG_CACHE_HOME")
    let file = file.to_owned();
    let file = file.to_owned();
    let file = file.to_string();
    let file = m.path.as_ref().map(|p| p.display().to_string());
    let flag = (given.iter().find(|a| a.starts_with("--")))
    let FLAG = flag;
    let flags = antt_elab::message::antt_syntax::the_commands_flags(&e.message);
    let Flags {
    let folder = folder.flatten().map(|it| format!(", folder {}", rel(&it)));
    let folder = folder.unwrap_or_default();
    let folder = rel(project.file.parent().unwrap_or(dir));
    let from_cache = checked.elaboration_from_cache();
    let gathered = (blocks.iter().filter(|g| !g.uses.is_empty()).count() > 1)
    let gib = antt_terms::STACK_BYTES >> 30;
    let given = take_process_memory(&mut args)?;
    let goals = |m: &antt_elab::session::ModuleReport| match shown(&m.name, m.asked_for) {
    let head = format!(
    let head = format!(
    let head = format!(
    let header = match antt_elab::artifact::Header::parse(&bytes) {
    let here = Here::now();
    let holes = tally.verdict == antt_elab::session::Verdict::AcceptedWithHoles;
    let holes = |h: antt_elab::session::HoleCounts| json!({"declarations": h.declarations, "goals": h.goals});
    let holes = |h: antt_elab::session::HoleCounts| json!({"declarations": h.declarations, "goals": h.goals});
    let hook = antt_elab::panic_hook::quiet_resource_limit_unwinds(default, backtrace_asked);
    let imported = |n: usize| match n {
    let imports = &session.imports;
    let installed =
    let interfaces = match links.and_then(|k| args.drain(k..k + 2).next_back()) {
    let is = |cmds: &[&str]| cmds.contains(&cmd);
    let is_a_project = |a: &String| std::path::Path::new(a).is_dir() || a.ends_with(".json");
    let is_a_project_file =
    let is_an_axiom =
    let is_flag =
    let is_read =
    let is_told = !is(&["info", "tokens", "interface"]);
    let it = (checked.module.as_deref()).map(|module| (module, src, missed));
    let item = *checked.items_written(name).first()?;
    let items = match standalone {
    let items = name.map(|name| (name, checked.items_written(name)));
    let jobs = jobs.clamp(1, 64);
    let jobs = match is(&["info", "tokens"]) {
    let kernel_views = antt_elab::report::kernel_views(&checked);
    let kind = match note.kind.is_a_warning() {
    let label = format!(" (in `{declaration}`)");
    let least = antt_elab::report::SHOWN_CAP;
    let libraries: Vec<Value> = (tally.turns.iter())
    let library_at = |project: &Project, at: &std::path::Path| {
    let limit = process_memory().unwrap_or(u64::MAX);
    let limits_part = limits_part(&checked.globals);
    let line = |bytes: &[u8], root: Option<&str>| {
    let line_of = |(file, named): &Given| match named {
    let lines = antt_elab::report::note_laid_out(&note.words(), before.len(), &label);
    let lines = antt_elab::span::LineMap::new(&src);
    let lines = antt_text::lexer::LineMap::new(src);
    let lines = antt_text::lexer::LineMap::new(src);
    let lines = antt_text::lexer::LineMap::new(text);
    let lines = e.lines(around);
    let lines = std::cell::LazyCell::new(|| antt_elab::span::LineMap::new(&m.src));
    let lines = std::cell::LazyCell::new(|| antt_elab::span::LineMap::new(src));
    let lines = std::cell::LazyCell::new(|| antt_elab::span::LineMap::new(src));
    let lines = std::cell::LazyCell::new(|| antt_elab::span::LineMap::new(src));
    let lines = std::cell::LazyCell::new(|| antt_elab::span::LineMap::new(src));
    let links = args.iter().position(|a| a == "--recheck-links");
    let links = links.filter(|k| is_told && k + 1 < args.len());
    let listed = antt_elab::interface::listed(&bytes).map_err(Refused::unread);
    let located = file.clone().unwrap_or_else(|| m.name.clone());
    let malformed = || {
    let memory_limit = match is(&["info", "tokens"]) {
    let message = antt_text::names::one_line(&message);
    let message = e.for_the_command();
    let met = session.table.interfaces().expect("it wrote one");
    let missed = names_missed(&mut checked.decls, &mut checked.stopped);
    let mode = match flags[..] {
    let modules = texts_side_by_side(&to_say, jobs.0, |&(m, verdict)| {
    let modules = Vec::from_iter(modules.filter(|it| !it.2.is_empty()));
    let mut all = antt_elab::session::axioms_rested_on(&session.modules);
    let mut all = cst.declares();
    let mut all = m.decls.clone();
    let mut args: Vec<String> = std::env::args().skip(1).collect();
    let mut args: Vec<String> = std::env::args().skip(1).collect();
    let mut behind = std::collections::BTreeMap::new();
    let mut beside = path.clone().into_os_string();
    let mut blocks = std::collections::BTreeSet::new();
    let mut by_module: std::collections::BTreeMap<String, usize> = Default::default();
    let mut bytes = Vec::new();
    let mut checked = match checked_or_refused(file, &src, opts, &Jobs(1)) {
    let mut counters = antt_elab::session::DeclCounters::default();
    let mut doc = json!({
    let mut doc = json!({
    let mut doc = serde_json::json!({
    let mut flags = Vec::new();
    let mut flags: Vec<String> = synopses.iter().flat_map(|one| flags_of(one)).collect();
    let mut given: Vec<Given> = Vec::new();
    let mut help = String::new();
    let mut holed: Vec<(String, String, usize, usize, usize)> = Vec::new();
    let mut imports_part = String::new();
    let mut is_present = vec![false; project.libraries.len()];
    let mut j = json!({
    let mut j = serde_json::json!({
    let mut j = serde_json::json!({
    let mut limits = antt_terms::store::Limits::on(stack);
    let mut met = std::collections::BTreeSet::new();
    let mut mislaid = false;
    let mut new = std::fs::File::create_new(&beside)?;
    let mut not_accepted = Vec::new();
    let mut not_listed = false;
    let mut noted = Vec::new();
    let mut notes: Vec<String> = Vec::new();
    let mut on_what = trust_json(
    let mut order = only.map_or_else(|| project.check_order(), |lib| vec![lib]);
    let mut out = if c.loaded + installed + own > 0 {
    let mut out = Out::new();
    let mut out = std::io::stdout().lock();
    let mut out = String::new();
    let mut out = String::new();
    let mut parts = checked.libraries.iter();
    let mut parts = stretch.map_or(spec, |(from, _)| from).rsplitn(3, ':');
    let mut parts = Vec::new();
    let mut parts: Vec<String> = Vec::new();
    let mut pieces = vec![before, "\n  \"modules\": ["];
    let mut s = String::from(
    let mut steps = (0u64, 0u64, 0u64);
    let mut texts = std::thread::scope(|scope| {
    let mut told: Names<'_> = (tally.turns.iter())
    let name = to.to_ascii_lowercase();
    let named = |t| (behind.remove(&t)).unwrap_or_else(|| toks.declared(&m.src, t).to_string());
    let names = registry.names();
    let native = native_trust(&session.globals);
    let native_part = native_part(
    let natives = antt_terms::native::NativeSet::none_of(registry);
    let natives = take_natives(args, registry)?;
    let nearer = others.filter(|m| above(&m.name) && m.name.len() > own.map_or(0, str::len));
    let next = std::sync::atomic::AtomicUsize::new(0);
    let next = || shares.get(next.fetch_add(1, std::sync::atomic::Ordering::Relaxed));
    let no_module = antt_elab::elab::error::ElabErrorKind::NoModule;
    let not_accepted: std::collections::BTreeSet<_> = (session.modules.iter())
    let now = std::time::UNIX_EPOCH
    let of = match &args[..] {
    let old = std::fs::OpenOptions::new().append(true).open(&path)?;
    let on: Vec<String> = [
    let on_trust = is_told && take_flag(args, "--interfaces");
    let on_trust = match among {
    let on_trust = match native {
    let on_trust = match on_trust {
    let on_trust_elsewhere = trust.on_trust.len() - on_trust_own.len();
    let on_trust_own: Vec<&str> = (names(&trust.on_trust).into_iter())
    let one = match roots.is_empty() {
    let open = move |g: antt_terms::Globals| {
    let options_under = move |limits| CheckOptions {
    let opts = CheckOptions {
    let opts = CheckOptions {
    let opts = CheckOptions {
    let origin = if checked.stopped.is_some() && checked.decls.is_empty() {
    let others = checked.modules.iter().chain(&checked.opened_for_nothing);
    let over_refused: Vec<serde_json::Value> = (m.decls.iter())
    let own = checked.module.as_deref().filter(|it| above(it));
    let own = dir.join(PROJECT_FILE);
    let own = match asked {
    let own = session.axioms_rested_on();
    let own_names: antt_text::hashed::TextSet<&str> = (kernel_views.iter().flatten())
    let part = |rejected: bool, [of, despite]: [&str; 2]| {
    let path = std::fs::canonicalize(path)?;
    let path = std::path::Path::new(file);
    let path = |p: &std::path::Path| p.display().to_string();
    let pool = match jobs {
    let pos = |o: u32| {
    let present: Vec<usize> = (order.iter().copied())
    let project = match antt_elab::project::Project::read(pf) {
    let project = match path.is_dir() {
    let project = match Project::locate(dir) {
    let project = || antt_elab::project::Project::locate(file.as_ref()).ok()?;
    let put = |at: &str, bytes: &[u8]| {
    let read = std::fs::File::open(file).and_then(|mut f| {
    let real = |p: &std::path::Path| std::fs::canonicalize(p).ok();
    let record = antt_elab::interface::record(&root, &bytes, met);
    let refused = not_accepted(globals, accepted);
    let refused = |refused| {
    let registry = NativeRegistry::new(antt_native::ALL);
    let rel = |p: &std::path::Path| here.rel(p);
    let rel = |p: &std::path::Path| {
    let reports = reports_of(m);
    let rested_on = session.axioms_rested_on();
    let rested_on = session.axioms_rested_on();
    let resting: Vec<_> = (decls.iter())
    let room = globals.terms().shared().capacity();
    let room = || antt_meter::left(process_memory().unwrap_or(u64::MAX));
    let root = antt_elab::project::Project::read(&pf).and_then(|project| {
    let root = match root {
    let roots: Vec<String> = (project.libraries.iter())
    let run = match run_project(&pf, &only, opts, jobs, &Here::now()) {
    let run = match run_project(pf, &only, opts, jobs, &here) {
    let run = match run_project(pf, &only, opts, jobs, &Here::now()) {
    let session = &checked.session;
    let session = &run.checked.session;
    let shares = Vec::from_iter(all.chunks(32).enumerate());
    let shown = dir.display();
    let Some((_, _, notes)) = m.origin.taken_from_its_file() else {
    let Some((cmd, mut rest)) = args.split_first().map(|(c, r)| (c.clone(), r.to_vec())) else {
    let Some(i) = args.iter().position(is_flag) else {
    let Some(i) = args.iter().position(|a| a == "--arena-nodes") else {
    let Some(i) = args.iter().position(|a| a == flag) else {
    let Some(k) = args.iter().position(|a| a == FLAG) else {
    let Some(k) = args.iter().position(|a| a == FLAG) else {
    let Some(limit) = antt_terms::address_space_limit() else {
    let Some(list) = args.get(k + 1).filter(|s| !s.starts_with('-')).cloned() else {
    let Some(m) = nearer.max_by_key(|m| m.name.len()) else {
    let Some(offset) = antt_text::lexer::offset_of(&src, line, col) else {
    let Some(spec) = args.get(k + 1).filter(|s| !s.starts_with('-')).cloned() else {
    let Some(trust) = trust else {
    let span = |s: antt_elab::span::Span| antt_elab::report::place_json(&located, m, &lines, s);
    let span = |s: antt_elab::span::Span| span_json(file, &src, &lines, &[], s);
    let src = match std::fs::read_to_string(&file) {
    let src = match std::fs::read_to_string(&file) {
    let src = match std::fs::read_to_string(file) {
    let src = match std::fs::read_to_string(file) {
    let src = match std::fs::read_to_string(file) {
    let src = project.libraries[lib].src();
    let stack = antt_terms::STACK_BYTES;
    let status = tally(&run).status;
    let status: u8 = match (mislaid || not_listed, ok) {
    let step_limit = take_step_limit(args)?;
    let stopped = match checked.stopped {
    let stretch = a_stretch(spec);
    let synopses = synopses(&usage, cmd);
    let tally = tally(&run);
    let tally = tally(&run);
    let text = (std::path::Path::new(file), src);
    let text = serde_json::to_string_pretty(&keys_sorted(doc)).expect("a JSON value serializes");
    let text = serde_json::to_string_pretty(&keys_sorted(doc)).expect("a JSON value serializes");
    let text = |&(n, share): &(usize, &[A])| {
    let text = |t| toks.text(&m.src, t);
    let thread = std::thread::Builder::new()
    let threads = jobs_or_default(jobs).saturating_sub(1);
    let times = match caught.len() {
    let to_say = Vec::from_iter(
    let toil_limit =
    let trust = antt_elab::session::trust_over(&session.globals, &session.table, &rested_on);
    let trust = trust_of_file(&checked);
    let trust = trust_of_file(checked);
    let turns = (flags.iter().position(|it| *it == "--turn-imports")).map(|at| flags.remove(at));
    let turns = turns.is_some();
    let type_limit = match is(&["tokens"]) {
    let until = match stretch {
    let unused = only_in_dependencies(session, only);
    let unused = only_in_dependencies(session, only);
    let usage = usage_text(registry);
    let usage_error = || usage(registry);
    let used = globals.limits();
    let verdict = checked.verdict();
    let verdict = checked.verdict();
    let verdict = checked.verdict_were_its_axioms_accepted();
    let verdict = match m.decls.iter().any(|d| !d.depends_on_holes.is_empty()) {
    let verdict = match verdict.builds() && status != 0 {
    let warnings = table.native_warnings();
    let whole = antt_text::session::item_name(&checked.globals, item)?;
    let why = "antt: --step-limit takes a positive number of steps";
    let why = "antt: -j takes a positive number of threads";
    let why = checked.stopped.as_ref().filter(|e| e.kind == no_module)?;
    let why = format!("antt: --type-limit takes a number of bytes, {least} or more");
    let with = |progress| {
    let words: Vec<&str> = synopsis.split(' ').collect();
    let work = || Vec::from_iter(std::iter::from_fn(next).map(text));
    let written = (old.metadata())
    libraries_unchecked: usize,
    limits
    limits.arena = arena;
    loaded: usize,
    loaded: usize,
    m.library.as_deref().filter(|of| *of != library)
    m.origin.taken_from_its_file().is_some()
    m: &antt_elab::session::ModuleReport,
    m: &antt_elab::session::ModuleReport,
    m: &antt_elab::session::ModuleReport,
    match &m.checked_file {
    match (amiss.own.len(), amiss.stopped_early) {
    match (amiss.own_at_a_limit.len(), amiss.stopped_at_a_limit) {
    match (args.get(i + 1))
    match (flag, given) {
    match (unread, refused, at_a_limit) {
    match amiss.libraries_unchecked {
    match antt_elab::records::print(bytes) {
    match antt_terms::syntax::SharedTerms::reserve(cap) {
    match args
    match args.iter().position(|a| a == flag) {
    match at_a_limit {
    match axioms.len() {
    match axioms.len() {
    match axioms_in(decls) {
    match b {
    match bytes.filter(|&b| b > 0) {
    match checked {
    match checked_or_refused(file, src, opts, jobs) {
    match decls.iter().filter(|d| d.reused).count() {
    match e.kind {
    match ended {
    match modules {
    match n {
    match name {
    match others.is_empty() && around + first.len() <= antt_elab::report::LINE {
    match out.write_all(text.as_bytes()).and_then(|()| out.flush()) {
    match outside {
    match parts.is_empty() {
    match print_items_with_lets(g, &items, stack, antt_elab::long::shortened) {
    match put(&format!("{to}.record"), &record).and_then(|()| put(to, &bytes)) {
    match std::panic::catch_unwind(move || command(kernel)) {
    match take_number(args, "--type-limit", &why)? {
    match unused {
    match verdict {
    match written_out_to_a_reader("report", &(text + "\n")) {
    matches!(
    memory_limit: Option<u64>,
    memory_limit: Option<u64>,
    modules: impl IntoIterator<Item = &'m antt_elab::session::ModuleReport>,
    modules: impl Iterator<Item = antt_elab::session::Reported<'r>>,
    modules: usize,
    move |held| {
    mut note: impl FnMut(&str),
    mut out: Out,
    name: &str,
    Named,
    natives: NativeSet,
    natives: NativeSet,
    natives: NativeSet,
    natives: NativeSet,
    no_advice: bool,
    no_cache: bool,
    no_cache: bool,
    no_cache: bool,
    no_cache: bool,
    no_cache: bool,
    no_cache: bool,
    no_modules: usize,
    not_cacheable: usize,
    notes: &[antt_elab::report::Note],
    NotListed(&'r str),
    NotReached,
    NotThere,
    obligations: &[antt_elab::report::Obligation],
    of_dependencies: std::collections::BTreeSet<&'m str>,
    of_dependencies_at_a_limit: std::collections::BTreeSet<&'m str>,
    of_deps: usize,
    Ok(())
    Ok(Flags {
    Ok(given.or_else(antt_meter::default_limit).unwrap_or(u64::MAX))
    Ok(is_a_project_file.then(|| (path.to_path_buf(), None)))
    Ok(list.split(',').map(String::from).collect())
    Ok(take_number(args, "-j", why)?.map(|n| n as usize))
    on_kernel_stack(move |stack| {
    on_kernel_stack(move |stack| {
    on_kernel_stack_holding(move |stack, hold| {
    on_kernel_stack_holding(|stack, _| f(stack))
    on_trust: &'a [antt_elab::session::OnTrust],
    on_what["on_trust_by_module"] = (by_module.iter())
    only: &Option<Only>,
    only: Option<Only>,
    only: Option<Only>,
    only: Option<usize>,
    opts: CheckOptions,
    opts: CheckOptions,
    opts: CheckOptions,
    opts: CheckOptions,
    opts: CheckOptions,
    opts: CheckOptions,
    order.retain(|&lib| project.libraries[lib].src().is_some());
    order: Vec<usize>,
    out
    out
    out
    out: &mut Out,
    out: &mut Out,
    out: &mut Out,
    out: &mut Out,
    out: &mut Out,
    out: &mut Out,
    out: &mut Out,
    out: &mut Out,
    out: Out,
    out: Out,
    outside: usize,
    over_axioms: std::collections::BTreeSet<&'m str>,
    own: (usize, usize),
    own: std::collections::BTreeSet<&'m str>,
    own_at_a_limit: std::collections::BTreeSet<&'m str>,
    part(true, ["of the rejected ", ""]) + &part(false, ["", " despite undetermined implicits"])
    parts.iter().map(|part| format!(", {part}")).collect()
    path: &std::path::Path,
    pf: &std::path::Path,
    pf: &std::path::Path,
    pf: &std::path::Path,
    pieces.extend([if to_say.is_empty() { "]" } else { "\n  ]" }, after, "\n"]);
    pieces.extend(modules.iter().map(String::as_str));
    plugins: &[antt_elab::plugin::Behind],
    pool: antt_text::Pool,
    present.iter().for_each(|&lib| is_present[lib] = true);
    print_axioms(&rel(pf), &rested_on);
    print_axioms(file, &checked.axioms_rested_on());
    print_header_warnings(file, src, &checked.header_warnings, out);
    print_native_warnings(&checked.table, out);
    print_native_warnings(&session.table, out);
    print_unused(file, src, &checked.unused, true, out);
    printing_on_kernel_stack(out, move |stack, _, out| {
    printing_on_kernel_stack(out, move |stack, _, out| {
    printing_on_kernel_stack(out, move |stack, _, out| {
    printing_on_kernel_stack(out, move |stack, _, out| {
    progress::checking(file, |_| antt_elab::fillings::answer_in(&asked, held))
    project: antt_elab::project::Project,
    project: impl FnOnce() -> Option<antt_elab::project::Project>,
    proofs: bool,
    quiet_resource_limit_unwinds();
    reached: &[antt_elab::session::ListedAxiom],
    record_pack: bool,
    registry.select(&spec).map_err(|e| {
    registry: NativeRegistry,
    registry: NativeRegistry,
    rejected: usize,
    rejected: usize,
    rested_on: &[antt_elab::session::RestedOn],
    s
    s = s.replace("REPORT_BUGS_TO", REPORT_BUGS_TO);
    say(format_args!(
    say(format_args!(
    say(format_args!(
    say(format_args!(
    say(format_args!(
    say(format_args!(
    say(format_args!("antt: {}", refusal.why));
    say(format_args!("not printed [{:?}]", e.kind));
    say(format_args!("{at}:{}", m.stopped.as_ref()?.render(&m.src)));
    say(format_args!("{file}:{}", why.render(src)));
    say(format_args!("{of}: checked, but {message}"));
    say(format_args!("{}", usage_text(registry)));
    say_the_interfaces(&session.table);
    say_the_interfaces(&session.table);
    say_unread_keys(&project);
    say_unread_keys_above(file);
    say_unread_keys_above(file);
    serde_json::json!({
    serde_json::json!({"version": env!("CARGO_PKG_VERSION"), "kernel_build": antt_elab::artifact::kernel_build()})
    serves: &mut dyn FnMut(&antt_elab::session::Checked) -> bool,
    session: &antt_elab::session::LibraryChecked,
    shared: bool,
    Some((from, (line.parse().ok()?, col.parse().ok()?)))
    Some(all.into_iter().map(named).collect())
    Some(antt_elab::session::Cache { dir, threads })
    Some(exit_status(m.verdict_were_its_axioms_accepted()))
    Some(ExitCode::from(2))
    Some(format!(
    Some(help)
    Some(listed.and_then(|(root, parts)| {
    span: &dyn Fn(antt_elab::span::Span) -> serde_json::Value,
    span: &dyn Fn(antt_elab::span::Span) -> serde_json::Value,
    span: &dyn Fn(antt_elab::span::Span) -> serde_json::Value,
    span: &dyn Fn(antt_elab::span::Span) -> serde_json::Value,
    span: &dyn Fn(antt_elab::span::Span) -> serde_json::Value,
    spec: &str,
    src.expect("a library that a project file declares is one of files")
    src: &str,
    src: &str,
    src: &str,
    src: &str,
    src: &str,
    src: &str,
    src: &str,
    src: &str,
    stack: antt_terms::StackBudget,
    stack: antt_terms::StackBudget,
    stack: antt_terms::StackBudget,
    stack: antt_terms::StackBudget,
    stack: antt_terms::StackBudget,
    stack: antt_terms::StackBudget,
    stack: antt_terms::StackBudget,
    stack: antt_terms::StackBudget,
    stack: antt_terms::StackBudget,
    standalone: bool,
    standalone: bool,
    status: u8,
    std::borrow::Cow::Owned(all)
    std::fs::read_to_string("/proc/self/status")
    std::iter::once(head)
    std::iter::once(head)
    std::mem::ManuallyDrop::new(it)
    std::panic::set_hook(Box::new(move |info| {
    std::process::exit(tally.status.into())
    Stdout,
    step_limit: Option<u64>,
    step_limit: Option<u64>,
    step_limit: Option<u64>,
    step_limit: Option<u64>,
    step_limit: Option<u64>,
    step_limit: Option<u64>,
    step_limit: Option<u64>,
    stopped: &'r mut Option<antt_elab::elab::error::ElabError>,
    stopped: Option<&antt_elab::elab::error::ElabError>,
    stopped_at_a_limit: usize,
    stopped_at_a_limit: usize,
    stopped_early: usize,
    stopped_early: usize,
    surface: &'a antt_elab::ide::Surface,
    table: &antt_elab::elab::Table,
    take_number(args, "--step-limit", why)
    take_size(args, "--memory-limit", &default)
    take_size(args, "--process-memory", default)
    Tally {
    tell_where_names_are(project, stack, it.into_iter());
    texts.into_iter().map(|it| it.1).collect()
    texts.sort_by_key(|it| it.0);
    then_the_axioms(&mut doc, &checked.axioms_rested_on(), &checked.axioms());
    then_the_axioms(&mut doc, &rested_on, &session.axioms());
    then_the_flags(&mut j, e);
    these: &'a Names<'a>,
    timings: bool,
    to: W,
    trust: &antt_terms::globals::TrustReport,
    trust: Option<&antt_terms::globals::TrustReport>,
    trusted_items: usize,
    trusted_items: usize,
    turns: Vec<(usize, Turn<'r>)>,
    type_limit: Option<usize>,
    type_limit: Option<usize>,
    unopened: usize,
    unopened_items: usize,
    unsolved: usize,
    UntilItFailed(std::io::Error),
    UntilTheReaderWent,
    unused: &[antt_elab::span::Span],
    unwritten: usize,
    use antt_elab::artifact::Validity;
    use antt_elab::cst::{ConDecl, Decl};
    use antt_elab::fillings::Answer;
    use antt_elab::interface::Taken;
    use antt_elab::project::{PROJECT_FILE, Project};
    use antt_elab::project::{PROJECT_FILE, Project};
    use antt_elab::report::{Caught, CaughtDuring};
    use antt_elab::report::{Caught, CaughtDuring};
    use antt_elab::report::{goal_json, span_json};
    use antt_elab::report::{INTERNAL_NOTE, Note, NoteKind};
    use antt_elab::session::SessionRefused::{Arena, NotApart};
    use antt_elab::session::Status;
    use antt_elab::session::Verdict;
    use antt_elab::session::Verdict;
    use antt_elab::session::{check_path_for_a_name, check_path_naming};
    use antt_elab::session::{CheckedFile, ModuleOrigin};
    use antt_elab::session::{ModuleOrigin, Verdict};
    use antt_elab::session::{Status, Verdict};
    use antt_elab::token::{Rw, TokIx, TokKind};
    use antt_terms::globals::ItemRef;
    use antt_terms::globals::ItemRef;
    use antt_terms::store::Limits;
    use antt_terms::syntax::ArenaCapacity;
    use antt_text::session::{
    use serde_json::json;
    use serde_json::json;
    use serde_json::json;
    use serde_json::{Value, json};
    use std::ffi::OsString;
    use std::io::Read;
    use std::io::Write;
    use std::io::Write;
    use std::path::PathBuf;
    use super::*;
    use super::cache_dir;
    use super::caught_lines;
    use super::{fillings_caught_lines, fillings_json};
    use super::{Kinds, notes_json};
    v.iter().map(|s| &**s).collect()
    var: impl Fn(&str) -> Option<std::ffi::OsString>,
    Vec::from_iter(all.filter(|it| antt_elab::session::misses_a_name(it)))
    verdict: antt_elab::session::Verdict,
    verdict: antt_elab::session::Verdict,
    verdict: antt_elab::session::Verdict,
    waiting: usize,
    warnings: &[antt_elab::scope::HeaderWarning],
    warnings: &[antt_elab::scope::HeaderWarning],
    while let Some(folder) = folders.pop() {
    whole: bool,
    why: String,
    Write,
    written.inspect_err(|_| _ = std::fs::remove_file(&beside))
    written_out_to_a_reader("print", text).map(|_| ())
    {
    {
    {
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
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    } = &tally.amiss;
    } = match take_flags(&cmd, &mut rest, registry) {
    } = print_decls(
    } else if assumed > 0 {
    } else if assumed >= holed {
    } else if c.imports > 0 {
    } else {
    } else {
    } else {
    } else {
    } else {
    } else {
    } else {
    } else {
    })
    })
    })
    })
    })
    })
    })
    })
    })
    })
    })
    })
    })
    })
    })
    })
    })
    })
    }))
    }));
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
    });
    });
    });
    });
    });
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
#![deny(clippy::print_stdout, clippy::print_stderr, clippy::dbg_macro)]
#![forbid(unsafe_code)]
#[cfg(test)]
#[cfg(test)]
#[cfg(test)]
#[cfg(test)]
#[cfg(test)]
#[derive(Clone)]
#[derive(Clone, Copy, Default)]
#[derive(Clone, Copy, PartialEq, Eq)]
#[derive(Clone, Copy, PartialEq, Eq)]
#[derive(Clone, Copy, PartialEq, Eq)]
#[derive(Default)]
) -> (usize, usize) {
) -> [&'a dyn antt_ide::FrontEnd; 2] {
) -> antt_elab::fillings::Answer {
) -> antt_elab::ide::Surface {
) -> antt_terms::store::Limits {
) -> antt_text::ide::CoreText {
) -> Counts {
) -> ExitCode {
) -> ExitCode {
) -> ExitCode {
) -> ExitCode {
) -> ExitCode {
) -> ExitCode {
) -> ExitCode {
) -> ExitCode {
) -> ExitCode {
) -> ExitCode {
) -> ExitCode {
) -> Option<ExitCode> {
) -> Option<std::path::PathBuf> {
) -> Option<String> {
) -> Option<String> {
) -> Option<Vec<String>> {
) -> Result<
) -> Result<(), ExitCode> {
) -> Result<antt_elab::session::Checked, ExitCode> {
) -> Result<antt_terms::syntax::ArenaCapacity, ExitCode> {
) -> Result<Flags, ExitCode> {
) -> Result<Option<(std::path::PathBuf, Option<Only>)>, ExitCode> {
) -> Result<ProjectRun, ExitCode> {
) -> serde_json::Value {
) -> serde_json::Value {
) -> serde_json::Value {
) -> serde_json::Value {
) -> std::borrow::Cow<'_, [antt_elab::session::DeclReport]> {
) -> String {
) -> String {
) -> Vec<&'r mut antt_elab::elab::error::ElabError> {
) -> Vec<antt_elab::session::RestedOn> {
) -> Vec<serde_json::Value> {
) -> Vec<serde_json::Value> {
) -> Vec<serde_json::Value> {
) -> Vec<String> {
) {
) {
) {
) {
) {
) {
// (what a command prints goes through [`Out`], and what it says on standard error through [`say`], but for the line of [`progress`])
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//!
//!
//!                            (except the three interner indexes, ≈0.6 GiB at 2²⁹, committed
//!                            (surface files; docs/slow-checks/4-long-run.md)
//!                            `m ≤ n`, is not computed
//!                            a core file — a surface file's per-declaration cost is in `report`)
//!                            a quarter of it; it is ADDRESS SPACE, committed only as used
//!                            admitted, nothing unfolded. Of a surface file: the items that its own declarations were elaborated to
//!                            after COMMAND, or before it; also antt help COMMAND; stdout, exit 0)
//!                            and report take it too
//!                            and type take -j too. A surface file's own elaboration takes one
//!                            and what antt filled in for a `_` or an omitted implicit argument there
//!                            arena")
//!                            being one: the others are started only when more items are ready
//!                            check the modules at DIR, and write what they show into FILE (docs/tooling.md)
//!                            checked again (docs/packaging.md §4.3a); nf, type, report and info
//!                            chosen types, compiled in: `--help` lists them; each one's
//!                            declaration, reporting each one not admitted and every hole's goal)
//!                            definition that is refused, which stays refused; report
//!                            elaborated and checked in this run. Without the flag what the cache
//!                            every command takes it
//!                            file lists under "axioms"; what declares or rests on another is
//!                            holds of unchanged text is taken ON TRUST, neither elaborated nor
//!                            holes is admitted BY ITS SIGNATURE, as a definition with no body,
//!                            in memory: for closed first-order data too large to print as a tree
//!                            instead of the default;
//!                            is trusted, not checked; print, nf, type, report, info and tokens
//!                            it takes -j as `antt check DIR` does; with --declared it also lists the names that each module under DIR declares
//!                            itself, unless it rests on a native extension, which `antt check` does not use in a core file
//!                            larger than what the default leaves room for (about 500 million
//!                            line are the same for every N (docs/parallelism.md); print, nf
//!                            mentions (`NAME.@…`), and the proposition symbols that those mention
//!                            modules' checked files, out of the cache, as JSON: one line for each file, or for each part of an interface (docs/tooling.md); it takes -j
//!                            more than SIZE of memory all told, instead of the default, nine
//!                            more than SIZE of memory instead of the default, 8GiB. SIZE is a
//!                            nf, type and report take it too (docs/parallelism.md "The session
//!                            nodes with no address-space limit; the arena-full message tells
//!                            print leaves out, only a beginning is printed
//!                            print, nf, type
//!                            print, nf, type, report and info take it too
//!                            read from the cache or written to it; report takes it too
//!                            refused; report takes it too
//!                            requirements must be named too). What an enabled one computes
//!                            so that what uses it is still checked (it keeps status has-holes;
//!                            surface file's imports reach) elaborated side by side, on
//!                            take it too
//!                            take it too
//!                            takes it too (docs/elaborator/s5-metavariables.md §5.7)
//!                            tenths of the machine's or the container's (crates/antt-meter);
//!                            than threads are busy and the file's checking so far pays for
//!                            the other tables in proportion) instead of the default — 2²⁹, or
//!                            the type of the term that stands in that stretch, up to but not including the second position
//!                            the verdict is at best "accepted:with-holes", exit 0); so is a
//!                            them (default N: the available parallelism, at most 8) — the
//!                            them in a proof; it is a look, and judges nothing). In a surface file a proof, such as one of
//!                            thread
//!                            threads
//!                            under an address-space limit (ulimit -v, a sandbox) what fits in
//!                            under their flag (also --help, -h; stdout, exit 0)
//!                            verdict and every line printed except times and --timings' last
//!                            when the session opens), so the one reason to set it is a library
//!                            whole number with its unit, MiB or GiB: 16GiB, 512MiB;
//!                            you when); print,
//!                            … a surface declaration whose signature checks but whose body has
//!                            … and before it everything that it mentions, at any remove, so that what is printed is a core file that checks by
//!                            … each item's check (and an `nf`) refused once its values take
//!                            … each item's check (and an `nf`) refused past N kernel steps
//!                            … each session's term arena reserves room for N term nodes (and
//!                            … reading and writing nothing in the cache directory: everything is
//!                            … the process ends, with one line and exit status 3, once it holds
//!                            … with no further runs for advice on FILE, and nothing of FILE
//!                            … with the named axioms accepted, beside those that the project
//!                            … with the named native extensions enabled (Rust implementations of
//! `--memory-limit`; also where the process's limits refuse the address space that antt needs, and
//! ```
//! ```text
//! `antt` — check a file of definitions, in the surface language (`.antt`, `antt-elab`) or the
//! antt check --allow-axioms NAME,… FILE|DIR
//! antt check --allow-holes FILE|DIR
//! antt check --allow-native-ext EXT,… FILE|DIR
//! antt check --arena-nodes N FILE|DIR
//! antt check --memory-limit SIZE FILE|DIR
//! antt check --no-advice FILE
//! antt check --no-cache FILE|DIR
//! antt check --step-limit N FILE
//! antt check --timings FILE  … and print per-item admission time and what its check read (TSV;
//! antt check -j N FILE       … checking a core file on up to N threads, the calling thread
//! antt check -j N FILE|DIR   … and from -j 2 on with up to N modules (a library's; those a
//! antt check FILE            check every definition in FILE, in order (a surface file: per
//! antt COMMAND --help        that command's own help, a line for each of its flags (or -h; either may stand anywhere
//! antt fmt --check FILE…     … or only list the files that are not in it (exit 1 if any)
//! antt fmt --stdout FILE     … or print the canonical form of one file
//! antt fmt --turn-imports FILE…  … rewrite the imports as `from M use a`, and `module` as `mod`
//! antt fmt FILE…             rewrite surface-language files in the canonical layout
//! antt help                  this text, with the native extensions this build offers listed
//! antt info FILE             the same for every `_` and omitted implicit argument of the file (docs/tooling.md)
//! antt info FILE:LINE:COL    what the editor would show at that position (1-based; --json for a program),
//! antt info FILE:LINE:COL-LINE:COL
//! antt interface DIR FILE
//! antt lsp [--stdio]         serve the Language Server Protocol on stdin/stdout (docs/tooling.md)
//! antt nf --proofs FILE NAME … with the proofs computed too
//! antt nf --shared FILE NAME … as the text of a module, in definitions that keep the sharing that the value has
//! antt nf --whole FILE NAME  … however long it is: without this, of a surface file's normal form over 1 MiB, counting what a
//! antt nf FILE NAME          check FILE, then print NAME's β-normal form (abstract definitions unfold too, whoever may unfold
//! antt print --json FILE.oantt…|FILE.iantt…|DIR…
//! antt print --standalone FILE [NAME]
//! antt print FILE            check FILE, then print what the kernel holds of it, in the core text format: each item's type and term as they were
//! antt print FILE NAME       … only what the kernel holds for the declaration NAME: its item, the items named after it that it
//! antt report DIR            what `antt check DIR` checks, in the same way and with the same exit status, as one JSON document (docs/tooling.md);
//! antt report FILE.antt      the check of a surface file as one JSON document (docs/elaborator s7 §7.1)
//! antt tokens FILE           as JSON, what `antt info` shows at each token that the editor colors (docs/tooling.md)
//! antt type FILE NAME        check FILE, then print NAME's type (a surface file: with its signature's braces, `{x : A} →`)
//! antt … --process-memory SIZE
//! could not go on without it.
//! declarations not admitted are holed ones standing in by their signatures). 1: REFUSED: something
//! errors, a file that is no module of a library. 3: COULD NOT TELL: nothing is refused, and a limit
//! Except for lsp, a command's flags may stand anywhere among its arguments.
//! Exit status: 0 on success (under `--allow-holes` also when the only
//! for), or only a bug in antt rejected anything, or the system refused the process memory where it
//! in the text is rejected (the error kind is printed in brackets, as fixtures write it; `info`
//! instead reports the rejection as a diagnostic and exits 0). 2: CALLED INCORRECTLY: usage or I/O
//! print a definition's normal form or type. All kernel work runs on the kernel's large stack.
//! textual core format (`.core.antt`, `antt-text`; the extension alone decides), optionally
//! was met (the machine's memory, `--process-memory`, the term arena, the stack, `--step-limit`,
//! where the file checked and a limit kept `nf`, `type` or `print` from printing what was asked
///
///
///
/// ", 1 axiom" or ", N axioms" on the summary line of a file or a module: how many axioms it declares itself, which the count of
/// ", admitted by their signatures (--allow-holes)" for N holed declarations when all of them stand in
/// "N with holes (…)" for a summary line: how many holed declarations, how many of those stand in
/// ([`natives_over`]), are together the whole of what the run trusts); the empty
/// ([`report_project`]).
/// ([`run_project`]), every module's declarations reported as
/// (`antt_elab::report::Caught`: a panic that was caught, or something that the cache's writer could not read back): none for a run
/// (`antt_elab::session::axioms_rested_on`). Nothing where there is none. `of`: the file or folder that was checked.
/// (`antt_elab::session::trust_over`); which modules' elaboration was taken from the cache; and
/// (`LibraryChecked::cached_with_natives`): native code may have answered when earlier runs checked them, and the cached
/// (`memory_limit` is SIZE in bytes), and the session arena's capacity (`None`:
/// (`opts.allow_holes`), every declaration not admitted is a holed one standing in by its
/// (A project file that cannot be read is the command's own to report. A core file, or a file out of the cache, is no
/// (admitted/has-holes/unsolved/rejected/skipped), `depends_on_unadmitted`, `steps`, `memory`,
/// (and the error that stopped it, if any) as `FILE:LINE:COL: …` lines. It returns [`Counts::of`] the declarations: the
/// (antt_terms::trust): the kernel items of modules loaded from their
/// (docs/elaborator/s7-report-and-formatter.md §7.1–§7.2): `antt`, `file`, `verdict` (one of
/// (docs/packaging.md §2.2), the dependencies' modules that its imports reach
/// (docs/packaging.md §4.3a; docs/parallelism.md "Incrementality"): what was taken from the cache
/// (Not in the words of a module's own line, "stopped before the end of the file": outside scripts count that phrase.)
/// (The whole usage text is long, and says nothing of what was wrong.)
/// [`antt_elab::session::tell_where_names_are`], if one of `modules` misses a name and the process has memory to spare.
/// [`antt_meter::default_limit`], else no limit. Read off the command line each time it is asked, so
/// [`antt_terms::try_with_large_stack`], whose calling thread sleeps until the work ends: this one has the watching to do.)
/// [`cache_part`] for one module's line of a directory check: how many of its declarations were
/// [`check_surface`] reports a file's (a module loaded from the cache, unchanged since the run that
/// [`checked_or_refused`] for a command that may be given a name, with the file's verdict and the scope checker's refusal of the name. `alone`: all that is wanted of the name, if a check by need
/// [`exit_status`], as a number.
/// [`natives_over`] for a command that only looks at `file` (`info`, `tokens`) and prints no summary: it says on standard
/// [`on_kernel_stack_holding`] for an `f` that prints on standard output as it goes. `out` goes to the thread with it, and the command ends as [`Out::ends`] says.
/// [`on_kernel_stack`] for an `f` that writes over a user's file, which it does under the hold, so that the
/// [`say_unread_keys`] of the project file that governs the surface file `file`, if one does.
/// [`say_what_the_fillings_caught`]'s lines. (One bug is met again in each elaboration, so it stands here as often.)
/// [`take_memory_limit`]'s.
/// [`tell_where_names_are`] for the checked file `file`.
/// [`written_out`], for whoever has more to write: `Ok(false)` says that the reader has gone away. `what`: what a failure's line calls the text.
/// `"clean"` looks at that is not empty. With `name`, which may be another module's, the axioms are those that it is or rests on; without, the file's.
/// `$XDG_CACHE_HOME/antt`, else `$HOME/.cache/antt`; `None` when none of them names one. A
/// `--allow-axioms NAME,…` anywhere in `args`, removed with its list if present: the names. Without the flag, none.
/// `--allow-native-ext EXT,…` anywhere in `args`, removed with its list if present: the
/// `--allow-native-ext` named. `plugins`: those behind the run.
/// `--arena-nodes N` anywhere among `args`: removed, and `Some(N)`.
/// `--arena-nodes N` asked. Reserved once here and let go, so that a process whose address-space
/// `--memory-limit SIZE` anywhere among `args`: removed, and `Some` of SIZE in bytes, the most
/// `--process-memory SIZE` anywhere among `args`, whatever the command: removed, and `Some` of SIZE
/// `--step-limit N` anywhere among `args`: removed, and `Some(N)`, the most kernel steps one item's
/// `--type-limit BYTES` anywhere among `args`: removed, and `Some(BYTES)`, the most bytes of one hover type that
/// `-j N` anywhere among `args`: removed, and `Some(N)`, the most threads at work.
/// `-j N`, or without it what the machine has, up to the core loader's default cap.
/// `-j N`: the most threads that are at work.
/// `a_definition`: the answer is about a definition of that name.
/// `accepted`; and the exit status. The whole session was made in this run, so the kernel's own list is the whole list.
/// `antt check DIR` says, of the same run ([`run_project`]) and by the same numbers ([`Tally`]), and the same exit status. Each module that the session
/// `antt check FILE.antt` on a surface file: elaborate it declaration by declaration through
/// `antt check` on a project: the libraries of the project file `pf`, all or `only` one, checked in one session
/// `antt check` prints the same information as text. Exit status as for `check`: 0 iff the verdict
/// `antt fmt`: the surface language's canonical layout (`antt_elab::fmt`). A file that cannot be
/// `antt info [--json] [--no-cache] [--step-limit N] [--allow-native-ext EXT,…] FILE:LINE:COL`: the token, type and
/// `antt info FILE`.
/// `antt info` at a position, or `antt tokens`, could not look at the file: why, on standard error, and the exit
/// `antt interface DIR FILE`: checks the modules at DIR, and writes what they show into FILE ([`antt_elab::interface`]).
/// `antt lsp`: the language server over stdio until the editor says `exit` (docs/tooling.md).
/// `antt print --json FILE.oantt… | FILE.iantt… | DIR…`: each checked file as ONE LINE of JSON on stdout, by antt's own reader ([`antt_elab::artifact::Header::json`];
/// `antt print X.decls.oantt`: a module's record pack (`antt_elab::records`) — its header lines,
/// `antt print X.oantt`: the artifact's header lines, then its items as
/// `antt print`: what was asked for, out of what the kernel `g` holds after the check of `file`, on standard output as core text. It is made by
/// `antt report DIR`: a project's check as ONE JSON document on stdout (docs/tooling.md, "A project's check as JSON", names each key): all that
/// `antt report FILE`: the check of a surface file as ONE JSON document on stdout
/// `antt tokens [--no-cache] [--step-limit N] [--type-limit BYTES] [--allow-native-ext EXT,…] FILE`: one JSON object on stdout, from one analysis of
/// `antt tokens` gives. It shapes the size of the answer and nothing else. Less than a display shows is a usage error.
/// `antt_elab::fmt::MAX_INDENT`; under `--turn-imports`, it does not parse, or a block would move) is reported and left alone, and the remaining files are still
/// `antt_text::binary::print` lists them, then its recorded reads of other modules in words. Exit 2, with nothing on stdout,
/// `ArenaCapacity::for_this_process`, taken when the session opens).
/// `cached`: how many of the modules spoken of were taken from the cache and import an extension's module
/// `cmd`'s own help: its synopses as the usage text has them, what it does, and a line for each flag that they name. `None`: antt has no
/// `counters`, goals (§7.2 `Goal`: structured context, cofibration, `Shown` goal, boundary,
/// `decided_by`), errors (kind/span/message), `notes` and `auxiliary` —, `counters` summed over
/// `declaration`: the name of the declaration that is refused, or nothing. A refusal that fits one line ends in it, "(in `t`)". Any other
/// `DependsOnUnadmitted` lines are printed in full either way; only the goal blocks differ, and the
/// `FILE:LINE:COL-LINE:COL` taken apart: `FILE:LINE:COL`, and the second line and column. `None` for any other text.
/// `FILE:LINE:COL: warning: …`. A warning refuses nothing, and moves no verdict and no exit status. It is printed for the file that was
/// `flag N` anywhere among `args`: removed, and `Some(N)`. Anything but a whole number from 1 up after
/// `FLAG SIZE` anywhere among `args` ([`take_memory_limit`] has the rules); `default` is for the message.
/// `flag` anywhere in `args`, removed if present.
/// `flagged`: the extensions that `--allow-native-ext` named. The others were enabled by the project file, and the line says so.
/// `lowering`, `first_difference` and the info tree are not built).
/// `pf` is the project file itself. `only`: one of its libraries, by its place in the
/// `PLACE: warning: ` for a note that is a warning ([`antt_elab::report::NoteKind::is_a_warning`]), and then the
/// `private` on a clause), which the declaration counts before it leave out.
/// `trust` is empty, those items' too, and nothing came from the cache. `flagged`: the extensions that
/// `trust`, which is [`antt_elab::session::trust_over`] of `globals`, and below it what the session took from the cache (`from_cache`). `clean`: every list of
/// A command that was given a flag that it does not take, or too few arguments or too many: what is wrong, then its own line of usage, on stderr;
/// A constructor is `T.c`, and a name of a named block `X.f`. `None`: the module could not be loaded, or its text does not parse.
/// a declaration of `file` itself that was stopped or skipped had met a hole by then. No limit fills a hole, so the line then says that more room alone will not do.
/// A declaration's errors as the report's JSON (s7 §7.2), spans located by `span`. The file's own
/// A declaration's notes as the report's JSON, spans located by `span` (a note can quote a printed
/// A declaration's undetermined implicits as the report's JSON, spans located by `span`.
/// A module's `"checked_file"` in `antt report DIR`: what the run made of the module's file in the cache, and what it wrote there.
/// A module's declaration reports. Of a module LOADED from its cached file there are two kinds, given
/// A module's list under `"declared"` in `antt report --declared DIR`. It is read off the text, since the cache keeps no such list.
/// A panic hook is process-global state by nature — the one piece this program has; it is taken
/// A project's check, before anything is said of it: what `antt check DIR` says in words ([`check_project`]) and `antt report DIR` as JSON
/// A reader that has gone away (`antt check … | head`) has what it wanted: nothing more is written, and that is no failure. After any other failure (a full disk) nothing more is
/// A report's `"antt"`: which antt made it. (The build's stamp is what a cache entry must carry to be used by this binary.)
/// A report's `"caught"`: what the run caught ([`caught_lines`]), each with its module.
/// A report's `"trust"`, but for what it says of the items that came in on trust, which a file's report and a project's each say in their own way:
/// A usage error: the text on stderr, exit 2.
/// address-space limit what fits a quarter of it, or what
/// admitted declarations before it leaves out. Empty for none, so the line of a text with no axiom is what it was. `decls`: its
/// After a check's summary, always: a line that counts the axioms which what was checked declares or rests on, and one line for each, by its whole name
/// After the check of a core file: a line that counts the axioms that it declares, one line for each, and a refusal for each that is not among
/// all that rests on them carrying it in their `depends_on_holes`); `holes` counts the holed
/// also stand on a library's line hold no ", with ", at which the tests cut that line.
/// and decide the exit code. `allow_holes`: whether the check ran under `--allow-holes`.
/// and set here, in the binary, and nowhere in the libraries.
/// and the number of goals in the holed declarations, printed or not.
/// answered (`TrustReport::native_answers`). A check that failed, the elaborator's own work and an
/// antt could not tell: a limit was met (memory, the stack, steps, `--memory-limit`), or only a bug in antt stood in the way.
/// antt was called incorrectly: a usage error, a file that is no module of a library, a project file that cannot be read.
/// antt was called incorrectly; 3 if nothing is refused and antt could not tell.
/// antt's lines and columns, for `antt_lsp::info`.
/// antt-elab's `elab::termmap::outside_a_task`), or else reaches [`run`]'s catch, which prints
/// antt-text's printer of core text from the kernel's tables alone: none of the elaborator's tables is read, so what a front end misread shows as it
/// any of it is elaborated, wherever the error stands: that module has 0 admitted and 0 rejected.
/// any working copy. `None` under `--no-cache` or when no directory can be named.
/// are listed when they have errors, which are printed once in a run (an import of one
/// arena is refused although the one reserved before anything ran was not (the checking threads'
/// artifacts, and the declarations of modules elaborated this run whose unchanged groups were
/// begins with it, "in `t`: ", where it is seen by a reader who cuts the line.
/// belong to no declaration (a clause before any signature, a fixity line naming nothing,
/// but a cache that does not fill makes later runs cold, which should not be silent.
/// by their signatures (`assumed` of them do), ", K of them admitted …" when only some do (a holed
/// by their signatures under `--allow-holes` (none do without it), and — when the goal blocks
/// cache.)
/// can bring it. `serves`: whether that check's session did.
/// cannot be opened (its term arena refused): 3, or 2 if a library that stands before the first one with a source root has none.
/// check (or one `nf`) may take before it is refused with `[ResourceLimit]` — for the rare input
/// check shows the notes and counts the holes a cold one does, at the same places; the notes'
/// checked, why, as `antt check` says it, and exit 2.
/// checked. Why is said on standard error, and this is the exit status: 2 if the project file cannot be read. Where the session
/// checks it.
/// Checks the libraries of the project file `pf`, all or `only` one, in one session ([`antt_elab::session::check_project`]). `Err`: nothing was
/// command finds an argument too many, or takes it for FILE or NAME.
/// command's, parted by " | antt ". (Not by every bar: `fmt [--check | --stdout]` has one of its own.)
/// costs what lies in it, and no other file.
/// could begin there is no document: why is said on standard error, as `antt check DIR` says it.
/// counts by status, the count of errors outside any declaration (which are in none of the four),
/// Counts the modules that `src` declares by `mod` and this check did not read.
/// declaration with an undetermined implicit beside its hole does not count), "" when none.
/// declarations ([`print_surface`]): the error that stopped it, and each declaration's errors,
/// declarations and an imported module's ([`module_json`]) are both built here, so that what the
/// declarations and their goals, on the
/// declarations that stand in by their signatures, are axioms or were skipped, and none was installed from a record).
/// declares or rests on. `"axioms_reached"`: every axiom of the modules that the run reports, and then the file's own.
/// default here: `false`, `None`, no native extension.
/// default: what each of its tasks was allowed. A verdict reached under a raised limit is one that a
/// definition site at a position, and the file's diagnostics — the hover/definition the editor
/// docs/tooling.md). No fillings. The exit status is that of `antt info` at a position.
/// docs/tooling.md, "A checked file as JSON", names each key), so that no program need decode the format by itself. The files come in the order given; of a
/// each, on standard output, as [`print_unused`]'s warnings are. A warning is about the run and about no file, so a check prints it once, after all that it
/// enabled implicitly: the flag as written, and the project file's `"native-extensions"` as written
/// error that native code is enabled, where the project file enabled what no flag on the command line shows.
/// Every file in `dir` or below it whose name ends in `.oantt`, by path. No link to a folder is followed. A folder that cannot be listed stands among them, refused: it
/// Every place that raises the payload inside a task sits under the kernel's catch; one raised
/// everything that those items mention, directly or indirectly, before them.
/// exit 2. An argument that begins with a dash is what is wrong, and is named: a flag that the command does not take, or one given twice.
/// failure is passed on.
/// failure is said in one line; exit 2. (`print!` panics on both, and a print can have megabytes.)
/// file and on each of `modules`. `trust` says, for the whole session (the file and every module
/// file, at its first such leaf: a folder's check says a line of each module, and a large tree has thousands of such leaves.
/// file: that library alone is checked, with what its modules reach of the others ([`of_a_folder`]). Of a library with declared dependencies
/// fixtures included; checking on `core`'s pool of threads) and the surface language (every
/// folder, every `.oantt` file in it or below it, by path, but for the record packs. An interface has a line for each of its parts. The kernel items are not given: [`print_artifact`] lists them.
/// for `ANTT_CACHE_DIR`, which someone set on purpose, `note` is told so.
/// For a command that asks something of a checked file: if `file` is no module of a library, and so was not
/// For a program: the blanks, and the edits that write all their texts together.
/// For a terminal: one line for each blank, at the place to ask for it; then the edits.
/// for any print ([`written_out`]): nothing more is written, and the run goes on through its files, so that a file refused after that point is still named on stderr and still makes the exit
/// form"): `$ANTT_CACHE_DIR`, else `$XDG_CACHE_HOME/antt`, else `$HOME/.cache/antt` — outside
/// Gives `doc`, a report, its two lists of axioms, each by its whole name, and each list said only where it has one. `"axioms"`: those that what was checked
/// guess what a bare number counts. Anything else, or the flag twice, is a usage error (exit 2).
/// had read of other modules, and reached by nothing that the run had to check. Empty when there were none.
/// here in file order as an elaborated module's are: those that the file keeps whole (of its declarations that stand in by
/// here, because reading it inside the hook would allocate.
/// holds and how many it has `room` for.
/// holes they hold, so the line carries the count the blocks would have shown.
/// How a check's lines show a path: from the working directory, where it lies below that.
/// How a summary says that something came from the cache.
/// How full the node table and the three run tables of the session's term arena are, for `antt report DIR`: under the table's name, how many `entries` it
/// How many of `decls` are axioms.
/// How many of `decls` have holes and stand in by their signatures (`--allow-holes`).
/// How much `antt check` says about holes. Errors, notes, undetermined implicits and the
/// how the command ended.
/// if it is not an artifact this build can decode (an older format, a damaged file); exit 3 if nothing is wrong
/// If the module of `name` was stopped, prints the stop and returns the exit code: its paths may be misread.
/// If the thread cannot be started (under `ulimit -v` there may be no room for its stack), print
/// in a run that enabled none.)
/// in bytes, the most memory that the process may hold ([`process_memory`]). SIZE is spelled as
/// in there ([`fillings`]). LINE and COL are 1-based, COL in characters, as error messages print
/// installed from their records (`installed`: how many, and in how many modules), both without a kernel check. Empty when there were none.
/// installed from their records. Empty when none was.
/// installs one (`antt_elab::incr::GroupRecord::installed`).
/// Installs this command's panic hook: [`antt_elab::panic_hook::quiet_resource_limit_unwinds`], made
/// is `accepted` or `accepted:with-axioms` (`axioms` lists those that the file declares or rests on) — or, under `--allow-holes`,
/// it (under `lsp`, the server's catches, which cannot name it).
/// it is not 0.
/// item admitted on trust are not among them. The count is the session's: imports included.
/// item and to a module, the module, and the names of the module that members of the item cover; and under `"through"`, where it is another module's table that gives the
/// its imports read), which kernel items were admitted by their type alone (of the axioms, those in `axioms`), which of this file's
/// Its keys `"stopped"` and `"declaration_reports"` carry what `antt check`'s text prints of such a module's
/// its messages by the same printer; the check on the printer is that its text reads back: `crates/antt-export/tests/reads_back.rs`.) `standalone`: with
/// its signature (its `status` still `has-holes`, `assumed` true, its users checked, and they and
/// itself). Asked here so that a list that cannot be had is a usage error (exit 2), said once, before anything is checked.
/// key. The text comes in order, in several pieces, without the brackets.
/// like one, since a module that stops has few or none in them. (A program goes by the exit status.)
/// limit (`ulimit -v`) is below it stops now with both remedies named, rather than part-way in.
/// may not have been printed above the line (`goals` is then `Some(count)`) — how many
/// means all its libraries. `None`: it is a file to be checked by itself.
/// memory one task's values may take before the task is refused with `[ResourceLimit]`. SIZE is a
/// met; or a module of a lower step of the build came so close to it that it has no checked file, or one for another value of it. `a_hole_bars_it`: the run was made without `--allow-holes`, and
/// mode is kept. A file that may not be written is left alone.
/// module of a project: the flag alone counts for it.)
/// modules that rest on them.
/// Modules' names.
/// named (`each`), a line for each leaf, or past a few for each line of the text, ten at most; and in a check of a folder for the modules of the libraries that are checked, one line for each
/// Names, as a JSON list takes them.
/// native extensions it names, selected from `registry` (`NativeRegistry::select`: every name
/// never fit was asked for incorrectly.
/// never look like a pass where the exit status is other than 0. `passes` says that the status is 0. The counts of declarations beside it can look
/// No file is half-read. One that cannot be read, is of another format or is damaged has a line that says so in its place ([`Refused`]), and why on stderr too;
/// note's own first words, which may be fixed. The declaration's name, "(in \`t\`)", ends the first sentence. So where that sentence fits its line,
/// notes and undetermined implicits, located in ITS file. A hole's printed context is left to
/// notes that explain nothing but what those blocks show (`DeclReport::noted_without_goals`).
/// of `modules` (these and `notes` are this build's additions to §7.1; `imports` with hashes,
/// Of `n` files under a library's source root that are no modules: one that no `mod` line names, say.
/// Of `n` modules that stopped, with errors or at a limit. Some or all of such a module's declarations are in no count. A layout or parse error stops a file before
/// Of a check of a whole project: the axioms that its outside dependencies declare or rest on, and its own libraries do not.
/// Of a module whose cached file stood ([`loaded`]): whether its items went into the session, or it was left unopened.
/// Of which notes a report tells the kind.
/// On a summary line: how many definitions that were refused, or left with undetermined implicits, stand in by their signatures.
/// On standard error: what the elaborations of an answer on fillings caught. Nothing where they caught nothing.
/// on this thread's stack budget, the step limit
/// on trust, neither elaborated nor checked again. One clause, counts only. Empty for a run that
/// once, here, for the words and for the JSON.
/// One entry of the report's `"modules"` list: a module the file's imports made the session read.
/// One library of a project, and the folder below its source root whose modules are meant, if not all.
/// One library's share of a session that holds several, for [`native_part`].
/// One line on stderr when this run could not save what it made to its cache directory (`why`:
/// one summary line. The modules its imports reached come before that line, each with its errors in full,
/// ones — the report's `holes.goals`.
/// Only the goals of the file that was given are shown; `check --goals` says otherwise.
/// operating system's reason, and — under an address-space limit, the usual cause — everything
/// or is damaged.
/// other `.antt`). Their claims are disjoint, so the order is immaterial.
/// outside any group), kind, the declaring name's span, signature, status
/// outside any task meets a catch of the libraries' own (`store::catch_resource_limit`, as in
/// parser read or the formatter follow, or would have a line indented past
/// Peak resident set size of this process in MB (Linux `VmHWM`), 0 where unavailable.
/// place that says which command takes which flag. A flag that `cmd` does not take stays in `args`,
/// plain run may not reach.
/// Print a surface file's check — its own diagnostics, its imported modules', the summary line —
/// Print one file's per-declaration errors, notes, obligations and — under `Goals::Blocks` — goals
/// printed where [`print_unused`]'s warnings are.
/// Prints `note`, which stands at `place` and is about `declaration`, in lines ([`antt_elab::report::note_laid_out`]). It begins `PLACE: note: `, or
/// Prints a warning of the leaves of the file's `use` lines that nothing uses (`antt_elab::session::ModuleReport::unused`), as
/// Prints what `e` says, in lines ([`antt_elab::report::laid_out`]): the first between `before` and `after`, the others as they are.
/// Prints what else the file's header is warned of, and its paths (`antt_elab::session::ModuleReport::header_warnings`), as `FILE:LINE:COL: warning: …`, a line for each. It is
/// Prints what the session warns of in the native extensions that it enabled (`antt_elab::elab::Table::native_warnings`), as `antt: warning: …`, a line for
/// probe), obligations (§7.2 `Obligation`: origin, constraints with their stuck reason,
/// processed; the exit status is 2 if any file could not be read or written, else 1 if any is refused, other
/// Puts `text` in the place of the file at `path` in one step, since another run may be reading that file for its fixities. A symlink's target is replaced, and the file's
/// Puts this command's flag for each limit that `e` speaks of raising after the `message` of `e`'s object `j`, which may have been cut
/// read has one entry, which is an entry of a file's report ([`module_json`]) with the numbers of the module's own line. Where no check
/// read or is refused (it is a core file, its project file is refused, it does not parse, may use an operator whose declaration cannot be read, is nested deeper than the thread's `stack` budget lets the
/// read, flushed or freed, for the working thread is in the middle of something.
/// refusal's are.
/// refuses is a usage error (exit 2) saying why — an unknown name lists the available ones.
/// registered and named once, and every requirement of a named extension named too — nothing is
/// replaced if `--step-limit N` was given, the byte budget replaced if `--memory-limit SIZE` was
/// report says of one cannot drift from what it says of the other.
/// report's JSON: the file's own at the top level, an imported module's in its entry.
/// report`'s `trust.clean` is then false: in how many ADMITTED items' own kernel checks native code
/// reports; of a module that came from the cache, loaded or unopened, these hold a row for each axiom ([`antt_elab::session::axioms_of`]).
/// rule; a relative path would put the cache inside whatever working copy the command runs in) —
/// Run `f` on a thread with the kernel's 1 GiB stack, as [`antt_terms::with_large_stack`] does,
/// run's own elaboration and kernel checks, a clause for each of the four lists `antt report`'s
/// Runs on the kernel's large stack like every other command, since analyzing a document
/// says `accepted:with-holes` at best if a declaration rests on a hole or a refused body.
/// says of the files there. A warning moves no exit status of its own. The extensions that ship draw none.
/// Says on standard error on what terms the session took interfaces, if it took any.
/// Says on standard error which keys of `project`'s file antt did not read, if any.
/// Says that the source root of the library `lib` of the project file `pf` does not exist (the likely typo in a relative path to a sibling
/// Serializes `json` of each of `all` on up to `jobs` threads (eight at most), as the elements of a pretty-printed array under a top-level
/// set when the flag is absent. A missing list, a second occurrence, or a list the registry
/// short.
/// signature.
/// silent for the kernel's `ResourceLimitExceeded` payload. `RUST_BACKTRACE` is read once,
/// SPACE — nothing resident until used; docs/parallelism.md "The session arena"), or under an
/// spelling to both and a path of this file goes through it, that module, with `"rooted"`: whether the path stands behind `package`.
/// stacks have since taken address space of their own), the same message and exit 3.
/// standard error, and the process ends at once with exit status 3. Nothing of the run's is
/// Standard output, for a command that prints a line or a piece at a time. [`run`] makes the only one, and it is handed down to whatever prints. (`print!` and `println!` panic
/// status 2.
/// status: 3 (could not tell) where a limit was met, else 2 (called incorrectly: the file is no module of a library).
/// such command. No line passes 200 bytes, since many readers cut longer ones; the usage text has lines of over 1,600.
/// summary line per library and one for the run. The numbers on those lines and the exit status are the [`Tally`]'s.
/// term too: cut like an error's message).
/// text was written into the file's text and that elaborated again before it is given out.
/// than at a limit, or (under `--check`) is not already formatted, else 3 if any met one of the two limits, else 0.
/// that caught nothing. The list does not set the exit status.
/// that claims address space before any work is done, so that a limit can be chosen.
/// that failed says only "has errors"), and summed up in one count, apart from this library's
/// that genuinely needs more than the default allows, or to stop a suspect one sooner. It applies
/// that module's own report: here a declaration's holes are a number. `verdict`: the module's, among the session's modules (`antt_elab::session::verdicts_among`). The entry
/// that no static holds it.
/// that stands in that stretch of the file ([`a_stretch`]), and the file's diagnostics; nothing is said of what antt filled in.
/// The axioms of a core file, as it writes their names, that are not among `accepted`. It belongs to no project, so the flag alone accepts them.
/// The bytes past which `antt nf` prints only a beginning.
/// The cache directory from the environment `var`: `$ANTT_CACHE_DIR`, else
/// The checked-module artifact cache (antt-elab `artifact.rs`; docs/packaging.md §4 "first
/// The command line proper ([`run`] wraps it).
/// The commands that check a file or a project. They take their flags through [`take_flags`].
/// the directory and the operating system's error): verdicts and exit codes do not depend on it,
/// The error that stopped a file before its end (it does not parse, an import was refused) as the
/// The exit status of `antt info FILE` where nothing could be said of the file.
/// The exit status of a command that gives `verdict`: 0 if it builds; 1 if something is refused; 2 if
/// The exit status where a session could not be opened: antt could not tell, for want of memory; but a size that can
/// the file (the two peak figures: the largest), `stopped`, `modules`, and `origin` with `reused_declarations` on the file and on each
/// the file: under `tokens`, what `antt info --json FILE:LINE:COL` says at the first character of each
/// the first line by itself has the form of a note of one line, for whoever reads the output line by line. The other lines are two spaces in, as a
/// the flag is a usage error (exit 2) that says `why`. A second `flag` is left in `args`, where the
/// The flags of `cmd`, one of [`CHECKING`], taken out of `args` wherever they stand. This is the one
/// The flags that `synopsis` names, each as it is spelled there, with its argument: "--step-limit N".
/// The front end for core texts.
/// The front ends the editor commands answer from: the core text format (`.core.antt`, kernel
/// the kernel (`antt_elab::session::check_file`) and print, per declaration that did not go
/// The library that `m` is of, where that is not `library`, whose turn it is: a dependency's module, which `library`'s imports reach.
/// The limits every kernel task of this command opens with: the kernel's defaults
/// The line after a file's summary line when its verdict is `rejected:elaborator-bug`.
/// The line after a file's summary line when its verdict is a limit's: `out-of-memory`, `out-of-stack`, `memory-limit`, `step-limit`. The limit was
/// The line for one thing that was caught ([`caught_lines`]).
/// The line of [`print_json`] for `file` (of an interface, the lines), or why it is refused. `None`: it is a record pack that was not `named` itself, but lies in a folder that was.
/// The lines that say that a check of antt's own failed in the run, and that it went on, whatever became of the declaration
/// The most memory that this process may hold: `--process-memory SIZE` of its command line, else
/// The native extensions of a command on `path`, a file or a folder: those of the flag (`flagged`) and
/// the notes on what stands counted, and its holes counted, not listed (`Goals::Counted`; in one line between them where more than
/// The program, with `kernel` in the judge's place. (What `antt info` fills in is checked by the judge all the same.)
/// The project that `path`, the FILE|DIR of `antt check` or `antt report`, names, if it names one: a folder ([`of_a_folder`]), or a project file itself, which
/// The report's `"header_warnings"`: each with its kind, its place and its words. A `CoveredName` also has, as data, the spelling that the header gives both to an
/// the run goes on, and then ends with exit status 2. On up to `jobs` threads: the files have nothing to do with one another. A reader that goes away is no failure, as
/// The session arena's reservation: `ArenaCapacity::LARGE` (2²⁹ term nodes, ≈27 GiB of ADDRESS
/// The session's trust report, if the session enabled a native extension. (The report clones a name per item, for nothing
/// The source root of the library `lib` of a project that was read from its file.
/// the step and memory limits, when they are not the defaults.
/// The sum of `count` over the modules elaborated this run (not loaded whole), and in how many of them
/// The summary line's "; N error(s) outside any declaration" (empty for none): the errors that
/// The summary line's clause on what the verdict rests on besides this run's own work
/// The summary line's part about native extensions, said of a session that enabled one, as `antt
/// The summary line's part about the limits, said of a session whose step or memory limit is not the
/// The summary's clause for the modules of a DIRECTORY check that were left unopened: unchanged, like all that they
/// The summary's clauses for what was admitted on trust among the modules of a DIRECTORY check
/// The surface file `file` checked, after [`say_unread_keys_above`] — or, when its session's term
/// The surface front end of `antt info`. (A file's imports are loaded by need from the checked-module
/// The synopses of `cmd` in `usage`, the usage text, each without its "antt ": the text's first lines, down to `antt help`'s, hold every
/// The usage text, with the native extensions this build offers listed under their flag.
/// the verdict is `accepted:with-holes`: every declaration admitted or a holed one admitted by
/// The whole names of `axioms`, as a JSON list.
/// the whole project. The source root of a library of the project file that governs it (`Project::locate`) means that library, and a folder below it the modules there. Any other folder is refused,
/// The words hold no " not", " module(s)" or " declaration(s) admitted", by which antt's tests and outside scripts find the line's counts. Those that
/// their signatures under `--allow-holes`, are axioms, or were plainly skipped), and, for each admitted declaration that has notes, a report
/// them. `antt info FILE`: what antt filled in anywhere in the file, and nothing else. `antt info FILE:LINE:COL-LINE:COL`: the type of the term
/// then a line per record and per read. Exit 2 if it is not a pack of a format this build reads,
/// This file may not use it: `clippy::print_stderr` is denied at its head. Here the failure is dropped: it can be said nowhere, and it decides nothing, since the exit status still tells
/// those that the project file over `path` names (`antt_elab::session::natives_of`, which every check asks again for
/// three have holes): the goals shown are the named file's. Exit 0 iff every declaration was admitted — or, under `--allow-holes`
/// through, its errors as `FILE:LINE:COL: Kind: message` and its goals with their context; then
/// to every task of the run alike.
/// token that the editor colors, and once the file's diagnostics (`antt_lsp::info::write_tokens`;
/// totals. One that is not admitted in full fails the run here as in its own library's turn.
/// tree). That is that library's failure: the others are still checked.
/// uses no cache, or has no import and nothing of its own to take.
/// variable that is set but EMPTY or RELATIVE names no directory and the next is tried (XDG's own
/// was misread, and its evaluator only gives the types of the `let`s in a long item. (The caller has asked the elaborator which items a NAME or a FILE stands for. The elaborator prints some of
/// were installed without a check and how many elsewhere, and the native extensions enabled
/// What [`on_kernel_stack`] prints when the thread cannot be started: what was asked for, the
/// What [`print_decls`] counted: declarations by status, and the goals (holes) in the has-holes
/// What [`print_json`] was given: a file, with whether it was named itself or found in a folder; or a folder or a file of which nothing can be had, with the reason.
/// What [`take_flags`] found. A flag that was not given, or that the command does not take, has its
/// What `antt check DIR` checks: the project file, and which of its libraries (`None`: all). A folder that holds a project file means
/// What `antt fmt` does with each file's canonical form.
/// What `antt nf`, `antt type` and `antt print` say of a file that checked when computing or printing
/// What `antt print FILE NAME` says where `file` checked and the kernel holds nothing under `name`; exit 2.
/// What `antt print` was asked for.
/// What `antt report` takes, in a line of usage.
/// What `antt type`, `nf` and `print` advise where a surface file has nothing under NAME.
/// What `nf`, `type` and `print` print on stderr with their answer: what the answer rests on besides this
/// What a check hands back is not freed: the process is about to end, and freeing a large session takes seconds.
/// What a check of a FILE took from the cache, for its summary line. Declaration groups (a declaration
/// What a project's check comes to: every number that `antt check DIR` says of a library or of the run, the verdict, and the exit status. It is made
/// What a project's check found of one library, in numbers: what its summary line says.
/// What antt filled in at byte `at` of the file, or anywhere in it (`antt_elab::fillings`): each
/// What became of one library in a project's check.
/// What each command does, in a line, for its own help ([`help_for`]).
/// What each flag does, in a line, for a command's own help ([`help_for`]). The usage text has the defaults, and more on some of them.
/// What has become of what a command printed ([`Out`]).
/// What is done when the process holds more than `limit` bytes: one line on
/// What of a run over a project is not in order: all that can make its exit status other than 0.
/// What the check of a file rests on beside its own kernel checks ([`antt_elab::session::trust_over`]).
/// What the last line of a run over a project says behind its count of modules. Empty where all is in order. People read that line alone, so it must
/// what was asked for met a limit, and their exit status then. `of`: the file, and the name asked for.
/// where [`run`] finds it and names it through [`miscalled`], or it is taken for FILE or NAME.
/// where the write fails, and a panic would lose the run's verdict. This file may not use them: `clippy::print_stdout` is denied at its head.)
/// Whether `verdict` says that a limit was met and nothing else is wrong.
/// Whether a module was loaded whole from its checked artifact (what reports it has are then of its
/// while this thread watches what the process holds ([`antt_meter::run`]).
/// whole number followed by its unit, `MiB` or `GiB`. The unit is required, so that nobody has to
/// Why [`print_json`] gives nothing of a file, with what tells the reasons apart as data.
/// why and return exit code 3, where `with_large_stack` panics. (It does not call
/// With `among` (one library of a session that holds several) it is of the items of that library's modules alone. `trust`: [`native_trust`].
/// with it and an item is passed over, being nested too deep for the stack or too large to write out.
/// with its signature, a mutual block, an `open`) are counted by the mark the session sets where it
/// with just those (what its artifact kept of them, `antt_elab::artifact::NotedDecl`). So a warm
/// with the folders that can be given: exit 2.
/// wording is that of the session that elaborated the module.
/// would show, for the command line (docs/tooling.md, "two front doors") — and what antt filled
/// write is not cut off.
/// Writes `line` and a newline on standard error, in one write. `eprintln!` panics where standard error cannot be written, and a panic would lose the run's verdict.
/// Writes `text` to standard output. A reader that has gone away (`antt print … | head`) has what it wanted, and that is no failure. Any other
/// Writes a report's document to standard output, and gives `status`, the run's; or the status of a document that could not be written ([`written_out`]).
/// Writes to `to` until a broken pipe, and then takes and drops everything, so that the command reaches its own exit status: a reader that has gone away has what it wanted. Any other
/// written either, and the exit status says so ([`Out::ends`]).
/// wrote its file, gets the notes and the skipped declarations' errors that the file kept and one line saying so), then a
/// §7.1's four values), `declarations` — each with name (empty for a scope error
> {
];
];
];
const CALLED_INCORRECTLY: u8 = 2;
const CHECKING: [&str; 8] = [
const COMMANDS: [(&str, &str); 10] = [
const COULD_NOT_TELL: u8 = 3;
const FLAGS: [(&str, &str); 25] = [
const LONG_NORMAL_FORM: usize = 1 << 20;
const ON_TRUST: &str =
const REPORT_TAKES: &str = "[flags] FILE.antt|DIR";
const WHAT_A_NAME_MAY_BE: &str = "Write the name as you would at the end of the file, or write its whole path, `lib.M.x`. For anything else, such as a name to which a `use` line passes arguments, ask `antt info` at a use of it";
enum Asked {
enum FmtMode {
enum Goals {
enum Kinds {
enum Turn<'r> {
enum Written {
fn a_core_files_axioms(file: &str, globals: &antt_terms::Globals, accepted: &[String]) -> ExitCode {
fn a_stretch(spec: &str) -> Option<(&str, (usize, usize))> {
fn all_caught_json(caught: &[(&str, &antt_elab::report::Caught)]) -> Vec<serde_json::Value> {
fn amiss_part(amiss: &Amiss<'_>, passes: bool) -> String {
fn antt_json() -> serde_json::Value {
fn arena_capacity(
fn arena_fills(globals: &antt_terms::Globals) -> serde_json::Value {
fn assumed_clause(assumed: usize, holed: usize) -> String {
fn axioms_in(decls: &[antt_elab::session::DeclReport]) -> usize {
fn axioms_part(decls: &[antt_elab::session::DeclReport]) -> String {
fn blank_name(b: antt_elab::elab::Blank) -> &'static str {
fn cache_dir(
fn cache_opt(no_cache: bool, jobs: Option<usize>) -> Option<antt_elab::session::Cache> {
fn cache_part(c: &FromCache) -> String {
fn cache_write_failure_line(why: Option<&str>) {
fn cached_files_below(dir: &std::path::Path) -> Vec<Given> {
fn caught_line(of: &str, module: &str, c: &antt_elab::report::Caught) -> String {
fn caught_lines(of: &str, caught: &[(&str, &antt_elab::report::Caught)]) -> Vec<String> {
fn check_project(
fn check_surface(
fn checked_but_not_printed(of: &str, e: &antt_text::refusal::Refusal) -> ExitCode {
fn checked_file_json(m: &antt_elab::session::ModuleReport) -> serde_json::Value {
fn checked_naming(
fn checked_or_refused(
fn children_not_checked(src: &str, checked: &antt_elab::session::Checked) -> usize {
fn command(kernel: Option<kernel::Given>) -> ExitCode {
fn computing(name: &str) -> String {
fn core_text(
fn could_not_look(refusal: &antt_lsp::info::Refusal) -> ExitCode {
fn declared_in(
fn document_out(doc: serde_json::Value, status: ExitCode) -> ExitCode {
fn elaborator_bug_line(file: &str) -> String {
fn errors_json(
fn exit_number(verdict: antt_elab::session::Verdict) -> u8 {
fn exit_status(verdict: antt_elab::session::Verdict) -> ExitCode {
fn fillings(
fn fillings_caught_lines(file: &str, a: &antt_elab::fillings::Answer) -> Vec<String> {
fn fillings_json(a: &antt_elab::fillings::Answer, src: &str) -> serde_json::Value {
fn fillings_text(a: &antt_elab::fillings::Answer, file: &str, src: &str) -> String {
fn flags_of(synopsis: &str) -> Vec<String> {
fn fmt(
fn front_ends<'a>(
fn goals_word(n: usize) -> String {
fn header_warnings_json(
fn help_for(cmd: &str, registry: NativeRegistry) -> Option<String> {
fn holes_part(
fn info(
fn info_of_file(
fn info_surface(
fn installed_in<'m>(
fn interface(dir: &str, to: &str, opts: CheckOptions, jobs: &Jobs) -> ExitCode {
fn jobs_or_default(jobs: Option<usize>) -> usize {
fn json_line(file: &std::path::Path, named: bool) -> Option<Result<String, Refused>> {
fn kept_till_exit<T>(it: T) -> std::mem::ManuallyDrop<T> {
fn kernel_thread_refused(why: &std::io::Error) -> String {
fn limits(
fn limits_part(globals: &antt_terms::Globals) -> String {
fn line_cols(text: &str) -> Box<dyn Fn(usize) -> antt_lsp::info::Pos + '_> {
fn loaded(m: &antt_elab::session::ModuleReport) -> bool {
fn lsp(registry: NativeRegistry, kernel: Option<kernel::Given>) -> ExitCode {
fn may_be_misread(
fn met_a_limit(verdict: antt_elab::session::Verdict) -> bool {
fn miscalled(cmd: &str, given: &[String]) -> ExitCode {
fn module_json(
fn names(v: &[std::sync::Arc<str>]) -> Vec<&str> {
fn names_missed<'r>(
fn native_part(
fn native_trust(globals: &antt_terms::Globals) -> Option<antt_terms::globals::TrustReport> {
fn natives_looked_at_with(file: &str, flagged: NativeSet) -> Result<(), ExitCode> {
fn natives_over(path: &std::path::Path, flagged: NativeSet) -> Result<NativeSet, ExitCode> {
fn no_modules_part(n: usize) -> String {
fn not_a_module(file: &str, src: &str, checked: &antt_elab::session::Checked) -> Option<ExitCode> {
fn not_accepted(globals: &antt_terms::Globals, accepted: &[String]) -> Vec<String> {
fn not_there(here: &Here, pf: &std::path::Path, project: &antt_elab::project::Project, lib: usize) {
fn notes_json(
fn nothing_named(name: &str, file: &str, advice: &str) -> ExitCode {
fn nothing_said(stopped: &antt_elab::fillings::Stopped) -> ExitCode {
fn obligations_json(
fn of_a_dependency<'m>(m: &'m antt_elab::session::ModuleReport, library: &str) -> Option<&'m str> {
fn of_a_folder(dir: &std::path::Path) -> Result<(std::path::PathBuf, Option<Only>), ExitCode> {
fn on_kernel_stack(
fn on_kernel_stack_holding(
fn only_in_dependencies(
fn opened(m: &antt_elab::session::ModuleReport) -> bool {
fn options_under(limits: antt_terms::store::Limits) -> CheckOptions {
fn out_of_room(limit: u64) -> impl FnOnce(u64) + Send + 'static {
fn out_of_room_line(
fn outside_part(outside: usize) -> String {
fn peak_rss_mb() -> u64 {
fn print_artifact(file: &str, bytes: Vec<u8>, mut out: Out) -> ExitCode {
fn print_axioms(of: &str, axioms: &[antt_elab::session::RestedOn]) {
fn print_decls(
fn print_header_warnings(
fn print_held(
fn print_in_lines(
fn print_json(paths: &[String], jobs: usize) -> ExitCode {
fn print_native_warnings(table: &antt_elab::elab::Table, out: &mut Out) {
fn print_note(note: &antt_elab::report::Note, place: &str, declaration: &str, out: &mut Out) {
fn print_records(file: &str, bytes: &[u8], out: &mut Out) -> ExitCode {
fn print_surface(
fn print_unused(
fn printing_on_kernel_stack(
fn process_memory() -> Result<u64, ExitCode> {
fn project_named(
fn quiet_resource_limit_unwinds() {
fn refused_part(decls: &[antt_elab::session::DeclReport]) -> String {
fn replace(path: &std::path::Path, text: &str) -> std::io::Result<()> {
fn report(file: &str, opts: CheckOptions) -> ExitCode {
fn report_project(
fn reports_of(
fn rests_on(
fn reused_part(decls: &[antt_elab::session::DeclReport]) -> String {
fn run_project(
fn say(line: std::fmt::Arguments<'_>) {
fn say_the_interfaces(table: &antt_elab::elab::Table) {
fn say_unread_keys(project: &antt_elab::project::Project) {
fn say_unread_keys_above(file: &str) {
fn say_what_the_fillings_caught(file: &str, a: &antt_elab::fillings::Answer) {
fn session_refused(refused: &antt_elab::session::SessionRefused) -> ExitCode {
fn src_of(project: &antt_elab::project::Project, lib: usize) -> &std::path::Path {
fn standing_in(decls: &[antt_elab::session::DeclReport]) -> usize {
fn stopped_early_part(n: usize) -> String {
fn stopped_json(
fn synopses<'u>(usage: &'u str, cmd: &str) -> Vec<&'u str> {
fn take_arena_nodes(args: &mut Vec<String>) -> Result<Option<usize>, ExitCode> {
fn take_axioms(args: &mut Vec<String>) -> Result<Vec<String>, ExitCode> {
fn take_flag(args: &mut Vec<String>, flag: &str) -> bool {
fn take_flags(
fn take_jobs(args: &mut Vec<String>) -> Result<Option<usize>, ExitCode> {
fn take_memory_limit(args: &mut Vec<String>) -> Result<Option<u64>, ExitCode> {
fn take_natives(args: &mut Vec<String>, registry: NativeRegistry) -> Result<NativeSet, ExitCode> {
fn take_number(args: &mut Vec<String>, flag: &str, why: &str) -> Result<Option<u64>, ExitCode> {
fn take_process_memory(args: &mut Vec<String>) -> Result<Option<u64>, ExitCode> {
fn take_size(args: &mut Vec<String>, flag: &str, default: &str) -> Result<Option<u64>, ExitCode> {
fn take_step_limit(args: &mut Vec<String>) -> Result<Option<u64>, ExitCode> {
fn take_type_limit(args: &mut Vec<String>) -> Result<Option<usize>, ExitCode> {
fn tally(run: &ProjectRun) -> Tally<'_> {
fn tell_where_its_names_are(
fn tell_where_names_are<'r>(
fn texts_side_by_side<A: Sync>(
fn then_the_axioms(
fn then_the_flags(j: &mut serde_json::Value, e: &antt_elab::elab::error::ElabError) {
fn tokens(
fn trust_json(
fn trust_of_file(checked: &antt_elab::session::Checked) -> antt_terms::globals::TrustReport {
fn trusted_part(items: usize, installed: (usize, usize)) -> String {
fn unopened_part(modules: usize, items: usize) -> String {
fn unsolved_part(unsolved: usize) -> String {
fn usage(registry: NativeRegistry) -> ExitCode {
fn usage_text(registry: NativeRegistry) -> String {
fn whole_names(axioms: &[antt_elab::session::RestedOn]) -> serde_json::Value {
fn written_out(text: &str) -> Result<(), ExitCode> {
fn written_out_to_a_reader(what: &str, text: &str) -> Result<bool, ExitCode> {
impl Counts {
impl Here {
impl Jobs {
impl LibrarySums {
impl Out {
impl Refused {
impl<W: std::io::Write> std::io::Write for WhileItIsRead<W> {
impl<W: std::io::Write> WhileItIsRead<W> {
mod cache_dir_tests {
mod caught_lines_tests {
mod fillings_caught_tests {
mod help_tests {
mod notes_json_tests {
mod progress;
mod sweep;
pub fn run(kernel: Option<kernel::Given>) -> ExitCode {
struct Amiss<'m> {
struct Among<'a> {
struct Counts {
struct Flags {
struct FromCache {
struct Here(Option<std::path::PathBuf>);
struct Jobs(usize);
struct LibrarySums {
struct Out(Written);
struct ProjectRun {
struct Refused {
struct Tally<'r> {
struct WhileItIsRead<W> {
type Given = (std::path::PathBuf, Result<bool, Refused>);
type Names<'m> = std::collections::BTreeSet<&'m str>;
type Only = (usize, Option<std::path::PathBuf>);
use antt_elab::report::{AXIOM_NOT_ACCEPTED, REPORT_BUGS_TO, keys_sorted};
use antt_elab::session::kernel::{self, Chosen};
use antt_elab::session::{AcceptedAxioms, CheckOptions, Enablers, enabled_by};
use antt_terms::native::{NativeRegistry, NativeSet};
use std::process::ExitCode;
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
