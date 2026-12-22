





























































                                        "agda2antt: {m}: {} is asked of it and its dump does not hold it (the exported names that fit did not bring it, and the walk from all of them failed); it is named again in the closing line, and emit writes a hole where it is used",
                                        q.text
                                    );
                                    .collect::<Vec<_>>()
                                    .iter()
                                    .join(" "),
                                    .map(|q| &*q.text)
                                    break 'run;
                                    eprintln!(
                                    eprintln!("agda2antt: {m}: NOT dumped: {e}");
                                    failed.push((m.clone(), e.to_string()));
                                    st.given_up.insert(key(q));
                                "agda2antt: {m}: the walk from all its exported names failed ({}); the walk from the {} that fit what is asked of it is what its dump holds, or is made now, and what that does not bring is given up",
                                "agda2antt: {m}: {} exported names ({:.1}s)",
                                "agda2antt: {m}: {} is asked of it and its dump, made from the same exported names as would be taken now, does not hold it; it is named again in the closing line, and emit writes a hole where it is used",
                                "agda2antt: {m}: {} was asked of it and its dump does not hold it (a seed that Agda would not take, a name that no exported name leads to where the walk from all of them failed or was the one made, or a root limited by --seed); it is named again in the closing line, and emit writes a hole where it is used",
                                &lacking
                                &still.iter().map(|q| &*q.text).collect::<Vec<_>>().join(" "),
                                .cloned()
                                .collect();
                                .collect::<Vec<_>>()
                                .filter(|n| seeds.contains(*n))
                                .iter()
                                .iter()
                                .join(", "),
                                .map(|s| s.as_str())
                                // (its dump as it stands is that walk's)
                                300
                                300
                                break 'run;
                                e.len(),
                                Err(e) => {
                                for q in &lacking {
                                narrow.len()
                                Ok(t) => t,
                                preview_line(e.to_string().lines().next().unwrap_or(""), 200),
                                q.text
                                q.text
                                seeds.insert(s);
                                t0.elapsed().as_secs_f64()
                                }
                                }
                            "(seeds-all)".to_string()
                            "agda2antt: {m}: {} is asked of it and its dump, made from all its exported names, does not hold it; it is named again in the closing line, and emit writes a hole where it is used",
                            "agda2antt: {m}: {} is asked of it and no exported name of it leads there by its spelling: it is dumped from all its {} exported names (this can bring more than the closure needs)",
                            "agda2antt: {m}: {} name(s) asked of it are not in its dump ({}): it is dumped once more, from all its exported names",
                            "agda2antt: {m}: {} name(s) asked of it are not in its dump, which was made from the exported names that fit them ({}): it is dumped once more, from all its exported names",
                            "{m} exports no {} (its exported names: {})",
                            )
                            )
                            );
                            );
                            );
                            );
                            .collect(),
                            .collect::<Vec<_>>()
                            .filter_map(|text| seed_for(&m, text, &exported)),
                            .iter()
                            .iter()
                            .join(" "),
                            .map(str::to_string)
                            .map(|q| &*q.text)
                            .split_whitespace()
                            .trim_end_matches(')')
                            // (what its older dump, if one was read, mentions is still followed)
                            // (what its older dump, if one was read, mentions is still followed)
                            absent
                            break 'run;
                            break 'run;
                            e
                            eprintln!(
                            eprintln!(
                            eprintln!(
                            eprintln!(
                            eprintln!("agda2antt: {m}: NOT dumped: {e}");
                            eprintln!("agda2antt: {m}: NOT dumped: {e}");
                            exported.len()
                            failed.push((m.clone(), e.to_string()));
                            failed.push((m.clone(), e.to_string()));
                            format!(" again ({} more name(s) asked of it)", lacking.len())
                            format!("(seeds {})", list.join(" "))
                            format!("all its {} exported names", exported.len())
                            format!("{} of its {} exported names", list.len(), exported.len())
                            if st.path.is_some() && made_from == seeds {
                            lacking.len(),
                            list = exported
                            match ag.dump(&m, &list) {
                            None => unfit.push(q),
                            preview_line(
                            preview_line(
                            preview_line(&exported.join(" "), 600)
                            q.text
                            q.text,
                            seeds = narrow.clone();
                            Some(s) => {
                            st.exported = Some(e.clone());
                            st.given_up.insert(key(q));
                            st.given_up.insert(key(q));
                            st.whole_failed = true;
                            st.widen = false;
                            still.len(),
                            String::new()
                            todo.push_back(m.clone());
                            }
                            }
                            }
                        ""
                        ", one of which cannot be read"
                        "agda2antt: {m}: {n} definitions of its own dumped{} to {} from {} ({:.1}s); the rest of its closure is left to other dumps",
                        "{}\n{dumped}",
                        && !st.given_up.contains(&key(q))
                        && !st.whole_failed
                        && e.principal == syntax::Principal::NotSaid
                        &lacking
                        )
                        );
                        );
                        );
                        );
                        .cloned()
                        .collect()
                        .collect();
                        .collect();
                        .collect::<Vec<_>>()
                        .collect::<Vec<_>>()
                        .filter(|n| seeds.contains(*n))
                        .filter(|q| !st.have.contains(&key(q)))
                        .filter_map(|l| l.strip_prefix(emit::MARKER))
                        .into());
                        .iter()
                        .iter()
                        .iter()
                        .iter()
                        .join(" ")
                        .join(" ")
                        .map(str::to_string)
                        .map(|s| s.as_str())
                        .map(|s| s.as_str())
                        // A walk that was WIDENED to all the exported names (for a name that no
                        // an exported name that fits a name's spelling need not lead to it: all the
                        // exported name fits, or that a fitting one did not bring) and fails,
                        // exported names are tried before the name is given up
                        // for memory say, is not the file's failure: the walk from the names
                        // that fit is what the closure needs; what it does not bring is given up.
                        300
                        continue;
                        eprintln!(
                        eprintln!(
                        eprintln!(
                        eprintln!(
                        Err(e) => return Err(e),
                        Err(e) => return Err(e),
                        Err(e) if o.closure && seeds != narrow && !wants_whole => {
                        Err(e) if o.closure => {
                        Err(e) if o.closure => {
                        for q in &lacking {
                        for q in still {
                        format!("(end {n})\n")
                        format!("{l}\n")
                        hand_written.insert(at);
                        if !todo.contains(&m) {
                        if again {
                        if all {
                        if list.len() == exported.len() {
                        l.trim_start_matches("(seeds")
                        match seed_for(&m, &q.text, &exported) {
                        o.seeds.iter().filter(|s| !exported.contains(s)).collect();
                        Ok(e) => {
                        Ok(t) => t,
                        path.display(),
                        return Err(format!(
                        run = false;
                        seeds.extend(exported.iter().cloned());
                        seeds.extend(exported.iter().cloned());
                        st.given_up.insert(key(q));
                        st.old_names
                        st.widen = true;
                        st.widen = true;
                        st.widen = true;
                        t1.elapsed().as_secs_f64()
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
                        } else {
                        },
                        },
                    !text.contains(&format!("\n{parent} = ?\n")) && text.contains(clause),
                    "agda2antt: {m}: it leads to {} more file(s): {}",
                    "agda2antt: {m}: its dump in the work directory ({n} definitions) lacks {} name(s) asked of it ({})",
                    "agda2antt: {m}: its dump in the work directory ({n} definitions) was made from other names than --seed gives now: dumped again, from those and these"
                    "agda2antt: {m}: its dump in the work directory ({n} definitions) was made from some of its exported names and all are wanted here: dumped again"
                    "agda2antt: {m}: its dump in the work directory is not whole ({entry_lines} records{}; the macro's count says {declared:?}): dumped again",
                    "agda2antt: {m}: its dump in the work directory is older than its source: dumped again"
                    "agda2antt: {m}: its dump in the work directory was made by an older agda2antt (its functions lack '(principal …)'): dumped again"
                    "agda2antt: {m}: its dump is already in the work directory ({n} definitions): read, not dumped again"
                    "agda2antt: {m}: what it leaves to other dumps is in {} file(s) that are neither among the roots given nor dumped in the work directory (a dump that IS there may have been made by need and lack what is asked here: only the --closure command looks): {}",
                    "emit-names.tsv and emit-units.tsv were not written (the modules were): the name '{field}' has a space, a tab or a line break in it, which the table cannot hold"
                    "nestp (node l r) i n = with-180 l r i (λ x x'. nestp l x x') (λ x. nestp r x i) (λ x. nestp l x i) n differ",
                    "nestp",
                    "nestq (node l r) b a = (let e = even? a in (elim e [ false ↦ nestq l b (suc a) | true ↦ with-250 l r a (λ x. nestq l x a) (λ x. nestq r x a) b (even? (suc a)) ]))",
                    "nestq",
                    "pick k s (node l r) a = (let e = even? a in (elim e [ true ↦ pick k s l (suc a) | false ↦ pick k s r (suc (suc a)) ]))",
                    "pick",
                    "reach (node l r) i n = with-108 l r i (λ x. reach l i x) (λ x. reach r i x) n differ",
                    "reach",
                    "{case}, {parent}:\n{text}"
                    "{module}"
                    && !not_whole
                    && !other_seeds
                    && !summary.contains("is left as Agda shows it"),
                    && l.contains("a definition of Cubical.Core.Glue")
                    && l.contains("Cubical.Core.Glue.Glue")),
                    && made_from == seeds
                    && r[2] == u[2]
                    && r[5].split(',').any(|t| t == "uncurried")),
                    && st.seeded.is_some()
                    && text.contains("\nwith-108 l r i rec1 rec2 _ (same refl) = rec2 i\n"),
                    )
                    );
                    );
                    );
                    );
                    .all(|r| (r[3] == "record-constructor") == (r[2] == "-")),
                    .and_then(|s| s.to_str())
                    .is_some_and(|m| modules.contains(&m))
                    .iter()
                    .ok()
                    .parse::<usize>()
                    .strip_suffix(')')?
                    // (or an earlier dump of it did not bring what a fitting name should have)
                    // in the work directory is never half a dump
                    // that a later run that finds it knows; written beside and renamed, so that a dump
                    // the dump says what it was made from (a line that no reader of records looks at), so
                    _ => header_of(text),
                    absent
                    absent.len(),
                    agda_runs += 1;
                    bad_command_line(&format!("--library {} is given twice", file.display()));
                    bad_command_line(&format!("--seconds {v} is not a number"))
                    break 'run;
                    eprintln!(
                    exported.iter().cloned().collect()
                    for q in &lacking {
                    for q in &st.asked {
                    format!("{} (type (sort (slit 0))){}", &l[..ty], &l[defn..])
                    fresh
                    fresh.len(),
                    head if head.contains(MODIFIED) => head.to_string(),
                    if !absent.is_empty() {
                    if !seeded_root && made_from != every && !st.whole_failed {
                    if !src.join(&at).exists() && port_src.join(&at).exists() {
                    if !still.is_empty() && !all && !seeded_root && !st.whole_failed {
                    if l.starts_with("(end ") {
                    if let Some(q) = unfit.first()
                    if parsed.is_err() {
                    if st.widen && !st.whole_failed {
                    l.replacen(name, unfolded, 1)
                    l.to_string()
                    lacking.len(),
                    let absent: Vec<&String> =
                    let all = list.len() == exported.len();
                    let at = names::Names::module_path(Path::new(""), module);
                    let beside = dumps.join(format!("{m}.dump.writing"));
                    let dumped = format!(
                    let dumped = match ag.dump(&m, &list) {
                    let import = antt_library::Import::read(line);
                    let lib = emit::Library::parse(&dumped)?;
                    let list: Vec<String> = exported
                    let mut list = list;
                    let mut unfit: Vec<&syntax::QName> = Vec::new();
                    let n = dumped.lines().filter(|l| l.starts_with("(entry ")).count();
                    let Some(module) = import.and_then(|it| into.module_at(it.path())) else {
                    let still: Vec<&syntax::QName> = lacking
                    let t1 = std::time::Instant::now();
                    matches!(e.defn, syntax::Defn::Function(_))
                    narrow = seeds.clone();
                    None => match ag.module_contents(&m) {
                    preview_line(
                    seeds.extend(
                    seeds.extend(exported.iter().cloned());
                    seeds.extend(exported.iter().cloned());
                    seeds.extend(o.seeds.iter().cloned());
                    Some(e) => e.clone(),
                    st.have = lib.order.iter().map(key).collect();
                    st.made = true;
                    st.path = Some(path.clone());
                    st.seeded = Some(
                    st.seeded = Some(Default::default());
                    st.seeded = Some(seeds);
                    st.seeded.clone().unwrap_or_default()
                    st.seeded.clone().unwrap_or_default();
                    st.seeded_whole = all;
                    st.seeded_whole = true;
                    std::fs::read_to_string(&expected).unwrap(),
                    std::fs::rename(&beside, &path)?;
                    std::fs::write(&beside, &dumped)?;
                    std::fs::write(&expected, &text).unwrap();
                    text = Some(dumped);
                    text,
                    text.lines()
                    todo.push_back(f);
                    {
                    || !text.contains("18028724283362331725]")
                    }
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
                    } else {
                    } else {
                    },
                    };
                    };
                !matches!(r[4], "skipped" | "inline"),
                " (emit writes a hole where one is used): {}",
                "-- HOLE: constructor LeftOut.SameLevels.m1 does not quantify the parameters"
                "-- HOLE: constructor LeftOut.SameLevels.m1 has no entry in the dump: make"
                "-- HOLE: OwnCtorField.W prints as 'W' here, and so does a hidden argument"
                "--agda-dir is no longer an option (Agda2Antt.agda is built into agda2antt): drop it",
                "14 such calls got them back from the type of the next argument, 0 keep '_' there"
                "Agda leaves the leading arguments out of calls of functions it treats like projections: {} such calls got them back from the type of the next argument, {} keep '_' there (antt fills those in, or reports \"was not determined\" at the call)",
                "agda2antt-with-named-type-{case}-{}",
                "agda2antt: {m}: {n} definitions in its closure dumped to {} ({:.1}s)",
                "agda2antt: {m}: {reexported} of its exported names belong to other files (it re-exports them): they are left to those files' dumps"
                "agda2antt: {m}: {} exported names ({:.1}s)",
                "depth mentions {n}: {depth:?}"
                "EmptyCopy._.Empty, Param.Empty, Under.In._.Empty are data types without constructors and of"
                "f : {x : Sub-T} → (x' : Base⋅.◌≡◌ {A = Sub-T} x package.fixture.OwnCtorField.x) → ℕ"
                "of {} and {} only one is there: run emit again with this work directory, then prune",
                "They are".to_string()
                "{case}:\n{text}"
                "{case}:\n{text}"
                "{dashes:?}"
                "{order:?}: {summary}"
                "{order:?}: {summary}"
                "{order:?}: {uv2}"
                "{order:?}: {wp}"
                "{parent}: {text}"
                "{r:?} in block {}",
                "{} and {} do not go together line by line: run emit again with this work directory, then prune",
                "{}: the copy has other 'mod' lines than the port's own file",
                "{}: {openers} line(s) of the emitted text hold '{{-', which antt reads as the start of a block comment. The converter writes none, so unless a hand-written override of this module holds one, a printer has set a name that begins with a hyphen directly after a brace: what antt reads of this module may then lack whole declarations, and it is a defect of agda2antt to report",
                && !before.contains("\tinline\t");
                && !before.contains("\tskipped\t")
                && l.ends_with("They are: Cubical.Foundations.Equiv.Base.idEquiv")),
                && let Ok(lib) = &parsed
                && let Some(pruned) = mark_pruned(&o.work, root())?
                && lib.entries.values().any(|e| {
                && rows
                && text.contains("\npub record Sq (_ : ?) : Type 0 where\n"),
                && u[2] == victim.1
                &o.antt,
                &out_dir,
                &scratch.join(name),
                &to,
                (
                (
                (
                (
                (Some(s), Some(d)) => s > d,
                (Some(ty), Some(defn)) if l.starts_with("(entry [\"LeftOut.SameLevels.m1\"") => {
                )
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
                .all(|s| st.seeded.as_ref().is_some_and(|had| had.contains(s)));
                .and_then(|into| read_libraries(&o).and_then(|ls| emit(&o, &into, &ls, &dumps)))
                .any(|(r, u)| r[0].contains(".with-")
                .any(|l| l.contains("declared in a different file")
                .any(|l| l.strip_prefix(emit::MARKER) == Some(u[2]));
                .any(|m| m == "HiddenIndex.Same")
                .any(|r| r[0].contains(".with-") && r[5].split(',').any(|t| t == "calls-passed-in")),
                .collect()
                .collect();
                .collect();
                .collect();
                .collect();
                .collect();
                .collect();
                .collect::<String>(),
                .collect::<Vec<_>>()
                .collect::<Vec<_>>()
                .filter(|f| !modules.contains(*f) && !dumps.join(format!("{f}.dump")).is_file())
                .filter(|f| files[*f].path.is_none() && !todo.contains(*f))
                .filter(|l| !l.starts_with("(entry [\"PV."))
                .find(&format!("{}{name}\n", emit::MARKER))
                .find(|l| l.starts_with("(seeds"))
                .find(|q| &*q.text == name)
                .into());
                .iter()
                .iter()
                .iter()
                .iter()
                .iter()
                .iter()
                .iter()
                .iter()
                .iter()
                .iter()
                .join(", ")
                .join("; ")
                .lines()
                .lines()
                .lines()
                .lines()
                .lines()
                .map(str::trim)
                .map(|(m, e)| format!("{m} ({})", preview_line(e.lines().next().unwrap_or(""), 200)))
                .map(|(q, _)| &*q.text)
                .map(|l| format!("{l}\n"))
                .map(|l| {
                .map(|m| fixture.join(format!("dumps/{m}.dump")))
                .map(|m| scratch.join(format!("cut/{m}.dump")))
                .map(|p| p.strip_prefix(root).unwrap().to_path_buf())
                .map(|text| {
                .or_else(|| Some(rest.split_once(MODIFIED)?.1.split_once('\n')?.1))
                .order
                .seeds
                .skip(1)
                .starts_with("--agda-flags has --cohesion: nothing is dumped."),
                .starts_with("--agda-flags has --erased-cubical: nothing is dumped."),
                .take(shown)
                .unwrap_or(rest),
                .unwrap_or_default()
                .unwrap_or_default()
                .unwrap_or_else(|| bad_command_line(&format!("{a} is given no value")))
                .unwrap_or_else(|| panic!("no declaration {name} in:\n{text}"));
                .unwrap_or_else(|| panic!("not found: {needle}"))
                .unwrap_or_else(|| panic!("{name} is in the dump"));
                .zip(&unit_rows)
                // (a dump that stands and was made from all the exported names cannot be
                // (a ported file keeps its authors' lines)
                // (said nothing: it was asked for)
                // --seed's for a root; and what is asked of it.
                // a dump read from the work directory says; for one that does not say, the exported
                // already, the names are given up. Either way what the dump mentions is read below.
                // before in this run ('narrow' is what is fallen back to then)
                // bettered: the names it lacks are given up without a run of Agda)
                // directory, may need it. Then: all the exported names for a file that wants them;
                // held: other dumps, of this run or of another root's run in the same work
                // lack again. Then all the exported names are tried (the exported name that fits a
                // name's spelling need not lead to it); where the dump was made from all of them
                // names that its records lie under), so that the new dump holds what the old one
                // the exported names the seeds, unless the walk from all of them has failed
                // The same seeds as its dump was made from bring the same dump: what it lacks it will
                // The seeds. What its dump was made from before (this run's last dump of it, or what
                // what is asked of it: the exported names that fit; a name that none fits makes all
                _ => false,
                _ => l.to_string(),
                after.left
                again: false,
                again: false,
                agda: PathBuf::from("/nonexistent/agda"),
                agda: PathBuf::from("/nonexistent/agda"),
                agda_flags: String::new(),
                agda_flags: String::new(),
                antt: PathBuf::new(),
                antt: PathBuf::new(),
                assert!(
                assert_eq!(
                assert_eq!(before, now);
                assert_eq!(now.split('\t').nth(4), Some("pruned"), "{now}");
                at.display()
                before.written + after.written,
                closure: false,
                closure: false,
                cmd: "emit".into(),
                cmd: "emit".into(),
                continue;
                continue;
                continue;
                cut(dashes),
                depth.iter().any(|m| m == n),
                eprintln!(
                eprintln!(
                eprintln!(
                eprintln!(
                eprintln!(
                eprintln!(
                eprintln!(
                eprintln!(
                eprintln!(
                eprintln!("agda2antt: prune: {pruned} name(s) whose declarations are no longer in the tree are now marked pruned in {}", o.work.join("emit-names.tsv").display());
                explicit: false,
                explicit: false,
                files_under(&p, ext, out);
                first_order: false,
                first_order: false,
                fixture.join(format!("agda/{name}.agda-lib")),
                for line in std::fs::read_to_string(p).unwrap().lines() {
                format!("The first {shown} of {}", namesakes.len())
                found_here = Some(lib.order.len());
                guessed_files.insert(f.clone());
                has_block,
                header_note: "Do not edit by hand: regenerate.".into(),
                header_note: "Do not edit by hand: regenerate.".into(),
                homeless.push(q.text.to_string());
                if !todo.contains(&f) {
                if !wants_whole {
                if l.starts_with(r#"(entry ["WithNamedType._.with-44""#) {
                if o.libraries.contains(&file) {
                if run {
                if seeded_root {
                if st.path.is_some()
                if st.path.is_some() && st.seeded_whole && !other_seeds && !not_whole {
                if st.seeded.is_none() {
                if st.seeded_whole {
                if std::env::var_os("AGDA2ANTT_BLESS_FIXTURES").is_some() {
                l.strip_prefix("(end ")?
                let emitted = scratch.join(format!("{name}/src/{module}.antt"));
                let every: std::collections::BTreeSet<String> = exported.iter().cloned().collect();
                let expected = fixture.join(format!("expected/{module}.antt"));
                let exported = match &st.exported {
                let file = absolute(&a, val());
                let head = match split_head(&was).0 {
                let made_from: std::collections::BTreeSet<String> = if st.seeded_whole {
                let module = dump.file_stem().unwrap().to_str().unwrap();
                let mut narrow = seeds.clone();
                let mut run = true;
                let mut seeds: std::collections::BTreeSet<String> =
                let t0 = std::time::Instant::now();
                let text = format!("{LICENSE}\n{text}");
                let text = std::fs::read_to_string(emitted).unwrap();
                let text = std::fs::read_to_string(from).unwrap();
                let text = tree::below_the_license(&text);
                let to = expected.join(at);
                let v = val();
                let was = std::fs::read_to_string(&to).unwrap_or_default();
                libraries.push(stand_in(&fixture, &scratch, "agda-builtin"));
                libraries: vec![fixture.join("agda").join("slips.agda-lib")],
                libraries: vec![fixture.join("agda").join("with-named-type.agda-lib")],
                library: "cubical-0.9",
                mo.module
                more.insert(f);
                names.len(),
                names_file.display(),
                names_file.display(),
                names_table: None,
                names_table: None,
                None => lib = Some(l),
                None => {}
                o.libraries.push(file);
                o.seconds = v.parse().unwrap_or_else(|_| {
                o.work = absolute(&a, val());
                o.work_given = true;
                only: Vec::new(),
                only: Vec::new(),
                out.push(p);
                out: Some(scratch.join(format!("tree-{tag}")).join("src")),
                out: Some(src.clone()),
                own: false,
                own: false,
                p.file_stem()
                path.display(),
                port_src: "port/cubical/src",
                preview_line(&missing.join(" "), 2000)
                qualified_labels: false,
                qualified_labels: false,
                rest: Vec::new(),
                rest: Vec::new(),
                return Err(format!(
                root(),
                root: None,
                root: None,
                seconds: 60,
                seconds: 60,
                seeds: Vec::new(),
                seeds: Vec::new(),
                Some("(seeds-all)") => {
                Some("two dashes followed by white space"),
                Some(acc) => acc.merge(l),
                Some(l) => {
                st.have = lib.order.iter().map(key).collect();
                st.old_names = lib.order.iter().map(|q| q.text.to_string()).collect();
                st.path = Some(path.clone());
                std::fs::create_dir_all(to.parent().unwrap()).unwrap();
                std::fs::read_to_string(port_src.as_ref().unwrap().join(at)).unwrap(),
                std::fs::read_to_string(src.join(at)).unwrap(),
                std::fs::write(to, head + text).unwrap();
                std::process::id()
                summary.contains("resolved to their originals: 1 data types")
                summary.contains("UV2._.T is left as Agda shows it"),
                summary.exists().then_some(summary.as_path()),
                summary.push_str(&format!("  hole in {d}: {h}\n"));
                support: "Cubical.Core.Everything".into(),
                support: "Cubical.Core.Everything".into(),
                t0.elapsed().as_secs_f64()
                t1.elapsed().as_secs_f64()
                terms: None,
                terms: None,
                text = Some(found.clone());
                text.contains("\"Cubical.Core.Glue.Glue\" ")
                text.contains("\nwith-108 l r i rec1 rec2 n differ = rec1 n\n")
                text.contains("a call in WithNamedType.with-140 has the variable 'x', which WithNamedType.with-140 binds itself, as argument 1 of WithNamedType.deep, which matches on that argument"),
                text.contains(&format!("\nabbrev pub {parent} : ")),
                text.replace("18028724283362331725]", "905512288029696967]"),
                u[1] == victim.0 && u[2] == victim.1 && !matches!(r[4], "skipped" | "inline")
                u[2]
                unit_rows[rows.iter().position(|r| r == *w).unwrap()][2],
                units_file.display()
                units_file.display()
                uv2.contains("\nt = snd (suc (suc zero)) (one zero)\n"),
                w[2]
                whole_files: false,
                whole_files: false,
                work: scratch.join("work"),
                work: scratch.join(format!("work-{tag}")),
                work_given: true,
                work_given: true,
                wp.contains("constructor PV.T.two of an undumped type"),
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
                } else if st.whole {
                } else {
                } else {
                })
                })
                })
                });
                };
                };
                };
            !declaration(&used2, "honest").contains("honest i = V i"),
            !reordered.is_empty(),
            !summary.contains(GUESSED),
            !text.contains(" = ?\n") && !text.contains("\n  where\n") && !text.contains("\ngo"),
            !text.contains(" = ?\n") && !text.contains("\nmid"),
            "  pub Neighbor-R-fst0 : A",
            ""
            "-".to_string()
            "--again" => o.again = true,
            "--agda" => o.agda = PathBuf::from(val()),
            "--agda-dir" => gone(
            "--agda-flags has {flag}: nothing is dumped. Under that flag Agda takes marks on binders that its reflection does not show ('@♭', '@++', '@tick'), so no dump would have them, and the translation would leave them out without a word. Take the flag out if the library checks without it; if not, the library has no translation."
            "--agda-flags" => o.agda_flags = val(),
            "--antt" => o.antt = PathBuf::from(val()),
            "--closure" => o.closure = true,
            "--closure, --whole-files and --again need --own: a dump without --own holds its root's whole closure already",
            "--cubical" => gone("--cubical was renamed --library"),
            "--explicit-implicits" => o.explicit = true,
            "--first-order" => o.first_order = true,
            "--header-note" => o.header_note = val(),
            "--library" => {
            "--names" => o.names_table = Some(PathBuf::from(val())),
            "--only" => o.only.push(val()),
            "--out" => o.out = Some(PathBuf::from(val())),
            "--own" => o.own = true,
            "--qualified-labels" => o.qualified_labels = true,
            "--root" => o.root = Some(PathBuf::from(val())),
            "--seconds" => {
            "--seed goes with ONE root module: the names it gives are exported names of that module",
            "--seed needs --own: a dump without --own always starts from all its root's exported names",
            "--seed" => o.seeds.push(val()),
            "--support" => o.support = val(),
            "--terms" => o.terms = Some(PathBuf::from(val())),
            "--whole-files and --again need --closure: they say how the files that a closure run reaches, or finds already dumped, are treated",
            "--whole-files" => o.whole_files = true,
            "--work" => {
            ".Neighbor-R-fst0",
            "/a -- b",
            "/a -b/x",
            "/a$b/x",
            "/a--- b",
            "/a---- b",
            "/a----- b",
            "/a--\tb",
            "/a--\u{a0}b",
            "/a--b/x",
            "/a/b.agda-lib",
            "/a/x--",
            "/a\nb",
            "/a\rb",
            "/a\u{2028}b",
            "/a\u{2029}b",
            "/a\u{85}b",
            "/a\u{b}b/x",
            "/a\u{c}b",
            "; what a dump holds is its root's whole closure, or with --own what the root's own file declares"
            "\nabbrev pub typed : (f : ℕ) → (n : ℕ) → (rec : ℕ) → Base⋅.◌≡◌ {A = ℕ} rec rec\n";
            "a module is missing from the fixture's sources or its imported-modules.txt:\n{summary}"
            "a namesake of another file is a hole:\n{spoof}"
            "a namesake of Glue is not the library's Glue:\n{used2}"
            "a record's constructor, and nothing else, has no identifier"
            "a type in its own declaration is a hole that says why:\n{text}"
            "agda2antt-copies-labels",
            "agda2antt: no source file was found for {g}: it is in no dump; pass the library that declares it with --library"
            "agda2antt: sample: {} applications of first-order functions written to {}",
            "another module's idEquiv on the i = i1 face is a hole:\n{impostor}"
            "Base.ℕ",
            "copies",
            "cubical-slips",
            "HiddenIndex.Same.same-leaf",
            "HiddenIndex.Same.same-node",
            "HiddenIndex.Shape",
            "Neighbor-R-fst0 = zero",
            "no source file under the libraries' directories for any module that {q} could belong to: {GUESSED} (pass the library that declares it with --library)\n"
            "printed bare it is a hole too:\n{alone}"
            "the constructor in the record:\n{text}"
            "the constructor under the hidden argument:\n{text}"
            "the fixture has re-ordered with-functions"
            "the fixture has uncurried with-functions"
            "the fixture has with-functions that called their parents"
            "the fixture's dump no longer has the order it is about"
            "the library's idEquiv on both faces is V:\n{honest}"
            "the modules emitted (with the hand-written ones they import) and the modules committed"
            "the second projection applied to one argument more is a hole:\n{applied}"
            "the summary names the namesake:\n{summary}"
            "unglue over it is a hole:\n{ungl}"
            "{cmd} takes no --only: that option restricts which modules 'emit' and 'port' WRITE (they still read every dump they are given){dump_note}"
            "{cmd} takes none of --own, --closure, --whole-files, --again, --seed: they go with 'dump --own' and 'port --own', which write each root's own definitions only"
            "{option} {path:?} has {found} in it, which Agda's libraries file cannot hold: use a path without it"
            "{said}"
            "{said}"
            "{summary2}"
            "{summary}"
            "{summary}"
            "{summary}"
            "{text}"
            "{text}"
            "{text}"
            "{text}"
            "{text}"
            "{} and {} have different numbers of lines: run emit again with this work directory, then prune",
            "{} definition(s) have the same qualified name as a definition of {} but were declared in a different file. The converter treats them as ordinary definitions, not as those built-ins, so terms that use them may become holes. If this is unexpected, rename the module that declares them. If every built-in file is listed, the dumps were not made by the Agda these hashes were taken from (2.8.0): make them with it. {}: {}",
            "{} file(s) could not be dumped (the others are in {}; once what failed is mended, a larger heap say, the same command again dumps only those files and what they lead to): {}",
            "{}: {} declarations, {} with holes, {} skipped -> {}",
            "{}\t{}\t{}\t{}\t{}\t{paths}\t{projection}\n",
            && !o
            && !st.seeded_whole
            && (o.only.is_empty() || o.only.contains(&n.file))
            && st.path.is_some()
            &b.agda,
            &b.identifier,
            &b.module,
            &b.unit,
            'run: {
            (o.names_table.as_ref()).expect("parse_args requires --names with --first-order");
            (o.work.clone(), scratch.join(format!("tree-{tag}")))
            )
            )
            )
            )
            )
            ) && text.contains("\n  m1 : ?\n"),
            ) && text.contains("\n  m1 : ?\n"),
            ) && text.matches("-- HOLE: OwnCtorField.").count() == 1,
            ));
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
            .as_deref()
            .asked
            .cloned()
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
            .collect::<Vec<_>>()
            .count();
            .expect("parse_args requires --root for residue and prune")
            .expect("the record is in the dump");
            .expect("UV2.w in the dump");
            .filter(|(r, u)| {
            .filter(|l| !l.starts_with("(entry [\"LeftOut.SameLevels.m1\""))
            .filter(|l| !l.starts_with("(entry [\"LeftOut.sq\""))
            .filter(|l| *l != marker)
            .filter(|q| !st.have.contains(&key(q)) && !st.given_up.contains(&key(q)))
            .filter(|r| r[0].contains(".with-") && r[5].split(',').any(|t| t == "with-reordered"))
            .find(|(r, _)| r[3] == "data" && r[4] == "whole")
            .find(|l| l.starts_with("(entry [\"UV2.w\""))
            .find(|q| &*q.text == "Capture.Σ′")
            .flat_map(|lib| lib.include.iter().cloned())
            .flat_map(|lib| lib.include.iter().cloned())
            .flatten()
            .into());
            .into());
            .iter()
            .iter()
            .iter()
            .iter()
            .iter()
            .iter()
            .iter()
            .iter()
            .iter()
            .join(", ")
            .join("../../fixtures/surface/libraries")
            .join("\n");
            .join("src");
            .join(library)
            .lines()
            .lines()
            .lines()
            .map(|(_, u)| (u[1].to_string(), u[2].to_string()))
            .map(|(what, s)| format!("{what} {s:.1} s"))
            .map(|e| e.path())
            .map(|l| format!("{l}\n"))
            .map(|l| match (l.find(" (type "), l.find(" (data-cons ")) {
            .map(|l| {
            .map(|m| fixture.join(format!("dumps/{m}.dump")))
            .map(|s| s.to_string())
            .order
            .unwrap();
            .unwrap();
            .unwrap_or_else(|e| panic!("{}: {e}", dir.display()))
            .zip(&unit_rows)
            .zip(&unit_rows)
            // 'deep' and its with-function: holes that say what is wrong with the call
            // 'snd (one zero)' of the applied module: Agda's term is 'PV.snd _ (one zero)', and
            // (a dump that does not say what it was made from: the exported names that its
            // (a dump that was cut short is not one: its records must parse, and the macro's own
            // (asked even where its dump holds the name already: a later dump of that file is
            // (only a work directory that was named: the default one may hold another run's table)
            // agda runs in the work directory, so what it is handed is made absolute
            // count of them must match the '(entry' lines)
            // no Agda is run: asking this one where Agda keeps its primitive modules finds
            // nothing (a fixture whose dumps reach them lists them in its imported-modules.txt)
            // original's 'two' (the emitter's rule for a constructor that two types list has a
            // records lie under are found when the file's exported names are known, below; its
            // records' names are kept for that even where the dump itself is not used)
            // seeded from all that is asked of it, and must not lose what this one needs)
            // the copies pass resolves the copy, which was made for 'one' alone and lists the
            // the module's argument comes back from the copied constructor's declared type
            // the residue is published from the work directory, not committed
            // unit test of its own in emit/mod.rs)
            // UV2 declares no data type: its 't' and 'w' are at the original's type
            // whole; a with-function that is left is a declaration of its own before its parent
            0,
            ] {
            again: false,
            again: false,
            again: false,
            again: false,
            again: false,
            again: false,
            again: false,
            again: false,
            again: false,
            agda: o.agda.clone(),
            agda: PathBuf::from("/nonexistent/agda"),
            agda: PathBuf::from("/nonexistent/agda"),
            agda: PathBuf::from("/nonexistent/agda"),
            agda: PathBuf::from("/nonexistent/agda"),
            agda: PathBuf::from("/nonexistent/agda"),
            agda: PathBuf::from("/nonexistent/agda"),
            agda: PathBuf::from("/nonexistent/agda"),
            agda: PathBuf::from("/nonexistent/agda"),
            agda_flags: "--without-K".into(),
            agda_flags: "--without-K".into(),
            agda_flags: "--without-K".into(),
            agda_flags: String::new(),
            agda_flags: String::new(),
            agda_flags: String::new(),
            agda_flags: String::new(),
            agda_flags: String::new(),
            agda_flags: String::new(),
            all_clean = false;
            alone.contains(NOT_V) && alone.contains("alone i = ?"),
            antt: PathBuf::new(),
            antt: PathBuf::new(),
            antt: PathBuf::new(),
            antt: PathBuf::new(),
            antt: PathBuf::new(),
            antt: PathBuf::new(),
            antt: PathBuf::new(),
            antt: PathBuf::new(),
            antt: PathBuf::new(),
            applied.contains(NOT_V) && applied.contains("applied q i = ?"),
            args.next()
            assert!(
            assert!(
            assert!(
            assert!(
            assert!(
            assert!(
            assert!(
            assert!(
            assert!(
            assert!(!clean, "it must not emit as if nothing were wrong");
            assert!(!clean, "{case}: 'deep' must stay a hole:\n{text}");
            assert!(!text.contains("\n  where\n"), "{case}:\n{text}");
            assert!(!uv2.contains("\ndata "), "{order:?}: {uv2}");
            assert!(!wp.contains("\npl = zero\n"), "{order:?}: {wp}");
            assert!(n < whole.lines().filter(|l| l.starts_with("(entry ")).count());
            assert!(out.iter().any(|m| m == n), "Σ' mentions {n}: {out:?}");
            assert!(same.iter().any(|m| m == n), "Same mentions {n}: {same:?}");
            assert!(text.contains("\ndeep = ?\n"), "{case}:\n{text}");
            assert!(text.contains(spelled), "no {spelled:?} in Neighbor");
            assert!(wp.contains("\npl = ?\n"), "{order:?}: {wp}");
            assert!(wp.contains("\npl = suc zero\n"), "{order:?}: {wp}");
            assert_eq!(
            assert_eq!(
            assert_eq!(
            assert_eq!(
            assert_eq!((e, a_fixture), (c, expects), "{}", at.display());
            assert_eq!(cut(end), Some("a line end"), "{end:?}");
            assert_eq!(cut(ok), None, "{ok:?}");
            assert_eq!(r.len(), 7, "{r:?}");
            assert_eq!(r[0], u[0]);
            at("(entry [\"CycleOrder._.typed\"", &dump) < at("(entry [\"CycleOrder._.mid\"", &dump),
            closure: false,
            closure: false,
            closure: false,
            closure: false,
            closure: false,
            closure: false,
            closure: false,
            closure: false,
            closure: false,
            cmd: "emit".into(),
            cmd: "emit".into(),
            cmd: "emit".into(),
            cmd: "emit".into(),
            cmd: "emit".into(),
            cmd: "emit".into(),
            cmd: "emit".into(),
            cmd: "emit".into(),
            cmd: o.cmd.clone(),
            cols[4] = "pruned";
            continue;
            continue;
            continue;
            continue;
            continue;
            doctored_dumps.push(to);
            dumps.display(),
            dumps.retain(|p| {
            emit(&o, &into, &libraries, &dumps)
            emit(&o, &libraries, &dumps).unwrap();
            emit(&o, &libraries, &dumps).unwrap();
            emit(&o, &libraries, &dumps).unwrap();
            emit(&o, &read_libraries(&o).unwrap(), &dumps).is_ok()
            emit::entry_mentions(&lib.entries[q], &mut elsewhere);
            emit::entry_mentions(&lib.entries[q], &mut out);
            emit::entry_mentions(&lib.entries[q], &mut wanted);
            eprintln!(
            eprintln!(
            eprintln!(
            eprintln!("agda2antt: prune: {kept} declarations kept, {dropped} dropped, {removed} module(s) with none left removed (every module now admitted in full)");
            eprintln!("agda2antt: {e}");
            eprintln!("agda2antt: {line}");
            ExitCode::FAILURE
            explicit: false,
            explicit: false,
            explicit: false,
            explicit: false,
            explicit: false,
            explicit: false,
            explicit: false,
            explicit: false,
            explicit: false,
            failed
            failed.len(),
            false => format!("{EXPECT}{LICENSE}"),
            file: root.join(format!("{library}.agda-lib")),
            files.into_iter().collect::<Vec<_>>().join(", "),
            files_under(&expected, "antt", &mut old);
            files_under(&fixture.join("dumps"), "dump", &mut dumps);
            first_order: false,
            first_order: false,
            first_order: false,
            first_order: false,
            first_order: false,
            first_order: false,
            first_order: false,
            first_order: false,
            first_order: false,
            for (from, at) in emitted.iter().zip(rel(&emitted, &src)) {
            for (parent, clause) in [
            for dump in &dumps {
            for f in more {
            for h in hs {
            for p in &emitted {
            format!(
            format!(
            format!(" ({} of them again, as more was asked)", agda_runs - made)
            format!(", {read} read from the work directory as they were")
            fs_create(dir)?;
            header_note: "Do not edit by hand: regenerate.".into(),
            header_note: "Do not edit by hand: regenerate.".into(),
            header_note: "Do not edit by hand: regenerate.".into(),
            header_note: "Do not edit by hand: regenerate.".into(),
            header_note: "Do not edit by hand: regenerate.".into(),
            header_note: "Do not edit by hand: regenerate.".into(),
            header_note: "Do not edit by hand: regenerate.".into(),
            header_note: "Do not edit by hand: regenerate.".into(),
            header_note: o.header_note.clone(),
            held.insert(key(q));
            honest.contains("honest i = V i Nat Nat (") && !honest.contains("HOLE"),
            if !absent.is_empty() {
            if !fresh.is_empty() {
            if !other.have.contains(&key(q)) {
            if !seen.insert(key(q)) {
            if field.contains(['\t', ' ', '\n']) {
            if finder.guessed().len() > guesses {
            if guessed_files.contains(&f) {
            if is_root && o.again {
            if name == "left-out-cubical" {
            if o.work_given
            if other.asked.iter().any(|a| a == q) {
            if other_seeds {
            if p.is_dir() {
            if shown < namesakes.len() {
            if st.seeded.is_none()
            if turned {
            impostor.contains(NOT_V) && impostor.contains("impostor i = ?"),
            in_libraries_file("--library", file);
            include: vec![root],
            let (expects, a_fixture) = (head.starts_with(EXPECT), !tree::only_mod_lines(e));
            let (head, c) = split_head(&c);
            let _ = std::fs::remove_dir_all(&scratch);
            let _ = std::fs::remove_dir_all(&scratch);
            let _ = std::fs::remove_dir_all(&scratch);
            let absent: Vec<&String> = more
            let c = std::fs::read_to_string(expected.join(at)).unwrap();
            let clean = emit(&o, &libraries, &dumps).unwrap();
            let clean = emit(&o, &read_libraries(&o).unwrap(), &[dump]).unwrap();
            let cut: String = kept
            let declared = found.lines().find_map(|l| {
            let dump = scratch.join("dumps").join("WithNamedType.dump");
            let dumps = ["Above", "Woven"].map(|m| fixture.join(format!("dumps/{m}.dump")));
            let dumps = dump(&o, &libraries, &o.rest)?;
            let dumps: Vec<PathBuf> = o.rest.iter().map(PathBuf::from).collect();
            let dumps: Vec<PathBuf> = order
            let dumps: Vec<PathBuf> = order
            let e = std::fs::read_to_string(src.join(at)).unwrap();
            let e = tree::below_the_license(&e);
            let entry_lines = found.lines().filter(|l| l.starts_with("(entry ")).count();
            let f = finder.module_of(q);
            let file = names::Names::module_path(&root, module).with_extension("agda");
            let file = names::Names::module_path(&root.join("src"), module);
            let fixture = fixtures.join(name);
            let folder = scratch.join("overrides").join(folder);
            let found = std::fs::read_to_string(&path)?;
            let fresh: Vec<&String> = more
            let from = text
            let guesses = finder.guessed().len();
            let has_block = module_text(u[1])
            let kept: Vec<&str> = whole
            let l = emit::Library::parse(&std::fs::read_to_string(d)?)?;
            let libraries = read_libraries(&o).unwrap();
            let libraries = read_libraries(&o)?;
            let line = format!(
            let mut dumps = Vec::new();
            let mut libraries = read_libraries(&o).unwrap();
            let mut old = Vec::new();
            let mut out = Vec::new();
            let n = kept.iter().filter(|l| l.starts_with("(entry ")).count();
            let n = text.lines().filter(|l| l.starts_with("(entry ")).count();
            let names = ag.module_contents(m)?;
            let newer_source = match (finder.source_file(&m).and_then(|s| when(&s)), when(&path)) {
            let o = emitting(
            let o = Opts {
            let o = Opts {
            let other = files.entry(f.clone()).or_default();
            let out_dir = o.work.join("residue");
            let parsed = emit::Library::parse(&found);
            let path = dumps.join(format!("{m}.dump"));
            let project = r#"{"name": "fixture"}"#;
            let q = lib
            let rest = &text[from..];
            let scratch = std::env::temp_dir().join(format!(
            let src = scratch.join("src");
            let summary = o.work.join("emit-summary.txt");
            let summary = std::fs::read_to_string(o.work.join("emit-summary.txt")).unwrap();
            let summary = std::fs::read_to_string(o.work.join("emit-summary.txt")).unwrap();
            let t0 = std::time::Instant::now();
            let t1 = std::time::Instant::now();
            let text = ag.dump(m, &names)?;
            let text = format!("abbrev pub {name} : ℕ\n{name} = zero\n");
            let text = std::fs::read_to_string(d).unwrap();
            let text = std::fs::read_to_string(src.join("WithNamedType.antt")).unwrap();
            let to = doctored.join(d.file_name().unwrap());
            let to = rest[1..].find(emit::MARKER).map_or(rest.len(), |k| k + 1);
            let turned = u[1] == victim.0
            let uv2 = std::fs::read_to_string(scratch.join("src/UV2.antt")).unwrap();
            let when = |p: &Path| std::fs::metadata(p).and_then(|m| m.modified()).ok();
            let whole = std::fs::read_to_string(fixture.join(format!("dumps/{m}.dump"))).unwrap();
            let wp = std::fs::read_to_string(scratch.join("src/WP.antt")).unwrap();
            let wp = std::fs::read_to_string(scratch.join("src/WP.antt")).unwrap();
            lib.order.iter().map(|q| lib.entries[q].clone()).collect();
            libraries.push(stand_in(&fixture, &scratch, imported.library));
            libraries: o.libraries.clone(),
            libraries: vec![fixture.join("agda").join("cannot-tell.agda-lib")],
            libraries: vec![fixture.join("agda").join("glue-impostor.agda-lib")],
            libraries: vec![fixture.join("agda").join("own-ctor-field.agda-lib")],
            libraries: vec![fixture.join("agda").join(format!("{name}.agda-lib"))],
            libraries: vec![fixture.join("agda/cycle-order.agda-lib")],
            libraries: vec![fixture.join("agda/ownership.agda-lib")],
            libraries: vec![fixture.join("agda/ownership.agda-lib")],
            libraries: vec![library],
            list.display()
            match &mut lib {
            match found
            mo.decls,
            mo.module,
            mo.skipped,
            mo.with_holes,
            modules.extend([n.file.clone(), n.module.clone()]);
            name: library.to_string(),
            names_file.display(),
            names_table: None,
            names_table: None,
            names_table: None,
            names_table: None,
            names_table: None,
            names_table: None,
            names_table: None,
            names_table: None,
            names_table: None,
            namesakes
            namesakes.len(),
            None => lib = Some(l),
            None => tree::below_the_license(text),
            None,
            of("HiddenIndex.Same.same-leaf")
            Ok(true)
            old.iter().for_each(|it| std::fs::remove_file(it).unwrap());
            old.retain(|it| !src.join(it.strip_prefix(&expected).unwrap()).exists());
            only: Vec::new(),
            only: Vec::new(),
            only: Vec::new(),
            only: Vec::new(),
            only: Vec::new(),
            only: Vec::new(),
            only: Vec::new(),
            only: Vec::new(),
            only: Vec::new(),
            other.asked.push(q.clone());
            out.iter().map(|q| q.text.to_string()).collect()
            out.push(path);
            out: Some(scratch.join("second/src")),
            out: Some(scratch.join("src")),
            out: Some(scratch.join("src")),
            out: Some(scratch.join("src")),
            out: Some(scratch.join("src")),
            out: Some(src.clone()),
            out: Some(src.clone()),
            out: Some(src.clone()),
            out: Some(src.clone()),
            own: false,
            own: false,
            own: false,
            own: false,
            own: false,
            own: false,
            own: false,
            own: false,
            own: false,
            path.display()
            Path::new(env!("CARGO_MANIFEST_DIR")).join("fixtures/slips/dumps/Capture.dump"),
            Path::new(env!("CARGO_MANIFEST_DIR")).join("fixtures/slips/dumps/HiddenIndex.dump"),
            ps.iter()
            qualified_labels: false,
            qualified_labels: false,
            qualified_labels: false,
            qualified_labels: false,
            qualified_labels: false,
            qualified_labels: false,
            qualified_labels: false,
            qualified_labels: false,
            qualified_labels: labeled.is_some(),
            r.agda, r.module, r.identifier, r.kind, r.state
            r.paths.join(",")
            rel(&committed, &expected).into_iter().collect(),
            residue::run(
            rest: Vec::new(),
            rest: Vec::new(),
            rest: Vec::new(),
            rest: Vec::new(),
            rest: Vec::new(),
            rest: Vec::new(),
            rest: Vec::new(),
            rest: Vec::new(),
            rest: Vec::new(),
            rest[..to].to_string()
            return Err(format!(
            return Err(format!(
            root: None,
            root: None,
            root: None,
            root: None,
            root: None,
            root: None,
            root: None,
            root: None,
            root: None,
            roots.push(p);
            roots.push(p);
            rows.iter()
            rows.iter()
            rows.iter().any(|r| r[3] == "record-constructor")
            s => o.rest.push(s.to_string()),
            s if s.starts_with("--") => bad_command_line(&format!("there is no option {s}")),
            said.to_string()
            said.to_string()
            seconds: 0,
            seconds: 0,
            seconds: 0,
            seconds: 60,
            seconds: 60,
            seconds: 60,
            seconds: 60,
            seconds: 60,
            seconds: 60,
            seeds: Vec::new(),
            seeds: Vec::new(),
            seeds: Vec::new(),
            seeds: Vec::new(),
            seeds: Vec::new(),
            seeds: Vec::new(),
            seeds: Vec::new(),
            seeds: Vec::new(),
            seeds: Vec::new(),
            Some("--library PATH/NAME.agda-lib")
            Some("--names WORK/emit-names.tsv, the names that emit gave")
            Some("either --terms TERMS.json or --first-order with the dumps to read")
            Some(&["Neighbor", "UsePerm", "AtValue"]),
            Some(&Imported {
            Some(acc) => acc.merge(l),
            Some(rest) => (rest.strip_prefix(LICENSE))
            spoof.contains(NOT_V) && spoof.contains("spoof i = ?"),
            st.whole = true;
            std::env::temp_dir().join(format!("agda2antt-cannot-tell-{}", std::process::id()));
            std::env::temp_dir().join(format!("agda2antt-cycle-order-{}", std::process::id()));
            std::env::temp_dir().join(format!("agda2antt-glue-impostor-{}", std::process::id()));
            std::env::temp_dir().join(format!("agda2antt-left-out-{}", std::process::id()));
            std::env::temp_dir().join(format!("agda2antt-misplaced-{}", std::process::id()));
            std::env::temp_dir().join(format!("agda2antt-own-ctor-field-{}", std::process::id()));
            std::env::temp_dir().join(format!("agda2antt-ownership-cut-{}", std::process::id()));
            std::env::temp_dir().join(format!("agda2antt-ownership-{}", std::process::id()));
            std::fs::copy(port_src.as_ref().unwrap().join(at), src.join(at)).unwrap();
            std::fs::create_dir_all(&folder).unwrap();
            std::fs::create_dir_all(dir)?;
            std::fs::create_dir_all(file.parent().unwrap()).unwrap();
            std::fs::create_dir_all(scratch.join("dumps")).unwrap();
            std::fs::create_dir_all(src.join(at).parent().unwrap()).unwrap();
            std::fs::create_dir_all(tree)?;
            std::fs::read_to_string(&list).unwrap_or_else(|e| panic!("{}: {e}", list.display()));
            std::fs::read_to_string(file)
            std::fs::read_to_string(names::Names::module_path(&tree.join("src"), module))
            std::fs::read_to_string(table).map_err(|e| format!("{}: {e}", table.display()))?;
            std::fs::write(
            std::fs::write(&dump, text_of_dump).unwrap();
            std::fs::write(&path, &text)?;
            std::fs::write(file, "").unwrap();
            std::fs::write(folder.join(format!("{name}.antt")), text).unwrap();
            std::fs::write(scratch.join(format!("cut/{m}.dump")), cut).unwrap();
            std::fs::write(tree.join("antt-project.json"), project)?;
            String::new()
            String::new()
            String::new()
            summary.contains(
            summary.contains(
            summary.contains("module-application copies resolved to their originals"),
            summary.lines().any(|l| l.starts_with("1 definition(s) have the same qualified name as a definition of Cubical.Foundations.Equiv.Base but were declared in a different file.")
            summary.push('\n');
            summary.push_str(&line);
            summary2
            support: "Cubical.Core.Everything".into(),
            support: "Cubical.Core.Everything".into(),
            support: "Cubical.Core.Everything".into(),
            support: "Cubical.Core.Everything".into(),
            support: "Cubical.Core.Everything".into(),
            support: "Cubical.Core.Everything".into(),
            support: "Cubical.Core.Everything".into(),
            support: "Cubical.Core.Everything".into(),
            support: o.support.clone(),
            terms.len(),
            terms: None,
            terms: None,
            terms: None,
            terms: None,
            terms: None,
            terms: None,
            terms: None,
            terms: None,
            terms: None,
            text.contains(
            text.contains(
            text.contains(
            text.contains(
            text.contains("-- HOLE: constructor LeftOut.sq has no entry in the dump: make")
            text.contains("c : Base⋅.◌≡◌ {A = Sub-T} package.fixture.OwnCtorField.x x"),
            text.find(needle)
            true => format!("{LICENSE}\n"),
            turned += 1;
            ungl.contains("-- HOLE: unglue whose r = 1 equivalence is not the identity"),
            units
            units_file.display()
            wanted,
            whole_files: false,
            whole_files: false,
            whole_files: false,
            whole_files: false,
            whole_files: false,
            whole_files: false,
            whole_files: false,
            whole_files: false,
            whole_files: false,
            work.join("emit-units.tsv"),
            work: scratch.join("work"),
            work: scratch.join("work"),
            work: scratch.join("work"),
            work: scratch.join("work"),
            work: scratch.join("work"),
            work: scratch.join("work"),
            work: scratch.join("work"),
            work: scratch.join("work"),
            work: scratch.join("work2"),
            work_given: true,
            work_given: true,
            work_given: true,
            work_given: true,
            work_given: true,
            work_given: true,
            work_given: true,
            work_given: true,
            work_given: true,
            written_into(&o)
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
            } else if lacking.is_empty() {
            } else if let Ok(lib) = &parsed
            } else if let Ok(lib) = &parsed {
            } else if newer_source {
            } else if not_whole && lacking.is_empty() {
            } else if p.extension().and_then(|e| e.to_str()) == Some(ext) {
            } else if parsed.is_err() || declared != Some(entry_lines) {
            } else {
            } else {
            } else {
            })
            })
            })
            }),
            });
            });
            },
            };
            };
            };
        "-- Copyright 2026 Anthropic PBC\n-- SPDX-License-Identifier: Apache-2.0\n";
        "agda2antt: before emission, {:.1} s for {} definitions: {}",
        "agda2antt: sample: {} terms: {ok} evaluated; {errors} with an error (Agda refused the term, its value is not plain data, or the module that imports the terms' modules did not load: each entry says which); {skipped} not evaluated (no answer in {} s, or Agda ended); values in {}",
        "agda2antt: {} file(s) in all: {made} dumped by this run in {agda_runs} run(s) of the walk{}{}; {records} definitions; {} name(s) that they mention are in none of these dumps{}",
        "dump" => read_libraries(&o).and_then(|ls| dump(&o, &ls, &o.rest)).map(|_| true),
        "dump" | "emit" | "port" | "sample" if o.libraries.is_empty() => {
        "dump" | "port" if o.rest.is_empty() => Some("a module to dump"),
        "emit" => {
        "emit" if o.rest.is_empty() => Some("a dump to emit from"),
        "emit" | "port" if o.out.is_none() => Some("--out SRC"),
        "port" => written_into(&o).and_then(|into| {
        "prune" => residue::prune(root(), &o.antt).and_then(|(kept, dropped, removed)| {
        "residue" => {
        "residue" | "prune" if o.root.is_none() => Some("--root TREE"),
        "sample" => read_libraries(&o).and_then(|ls| sample(&o, &ls)),
        "sample" if o.first_order && o.names_table.is_none() => {
        "sample" if o.first_order && o.rest.is_empty() => Some("a dump to read the types from"),
        "sample" if o.first_order == o.terms.is_some() => {
        "sample" if o.out.is_none() => Some("--out VALUES.json"),
        "usage: agda2antt (dump|emit|port) --library PATH/NAME.agda-lib [--library ...] [--agda-flags \"FLAGS\"] [--work DIR] --out SRC [--agda BIN] [--header-note \"TEXT\"] [--support MODULE] [--explicit-implicits] [--qualified-labels] [--only MODULE]... [--own [--closure [--whole-files] [--again]] [--seed NAME]...] ARGS...   (dump takes no --out; --only, --explicit-implicits and --qualified-labels are for emit and port, --own and what goes with it for dump and port)\n       agda2antt residue --root TREE --antt BIN [--work DIR]   (writes DIR/residue/)\n       agda2antt prune --root TREE --antt BIN [--work DIR]   (keep only admitted declarations; a module with none is left out; with --work, DIR/emit-names.tsv gets 'pruned' for the names that went)\n       agda2antt sample --library PATH/NAME.agda-lib [--library ...] [--agda-flags \"FLAGS\"] [--work DIR] --out VALUES.json (--terms TERMS.json | --first-order --names emit-names.tsv DUMP...) [--seconds N] [--agda BIN]   (Agda's values of closed terms; with --first-order the terms are made from the dumps' types and written beside VALUES.json)"
        "with-functions' calls on recursive fields (lift.rs)",
        &agda,
        &asks,
        &list_bytes,
        &mut took,
        (&a.module, &a.agda, &a.identifier, &a.unit).cmp(&(
        (Err(_), Err(_)) => return Ok(None),
        (Ok(names), Ok(units)) => (names, units),
        )
        )
        )
        )
        )
        )
        ))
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
        .any(|w| w == "--erased-cubical")
        .any(|w| w[0] == '-' && w[1] == '-' && w[2].is_whitespace())
        .arg("--print-agda-data-dir")
        .as_deref()
        .as_deref()
        .as_deref()
        .collect()
        .collect();
        .collect();
        .collect();
        .count()
        .count();
        .expect("parse_args requires --out for emit and port");
        .expect("parse_args requires --out for emit and port");
        .expect("parse_args requires --out for sample");
        .filter(|f| f.path.is_some() && !f.made)
        .filter(|l| !l.trim_start().starts_with("--") && l.contains("{-"))
        .filter(|q| !held.contains(&key(q)))
        .filter(|s| !s.is_empty() && *s != "_")
        .find(|c| exported.contains(c))
        .flat_map(|lib| lib.include.iter().cloned())
        .into());
        .into());
        .into());
        .iter()
        .iter()
        .iter()
        .map(|file| agda::AgdaLib::read(file))
        .map(|k| parts[..k].join("."))
        .map(|q| q.text.to_string())
        .name("main".into())
        .ok()?;
        .out
        .out
        .out
        .output()
        .rev()
        .split('.')
        .split_whitespace()
        .stack_size(1 << 30);
        .then_some("two dashes followed by white space")
        .unwrap();
        .unwrap();
        .unwrap();
        .unwrap_or_else(|e| bad_command_line(&format!("{option} {path:?} cannot be used: {e}")))
        .values()
        .windows(3)
        // '-}' as one comment, whatever stands between, so a '{-' that some printer lets
        // 'dump --own --closure' reads, from one file's dump, which names its definitions
        // (a block that holds more than one name: a data type with its constructors)
        // (a definition whose qualified name is the library's, letter for letter, in a file of
        // (a function applied to a pair that holds the library's idEquiv is not that idEquiv)
        // (a root with --seed whose dump in the work directory was made from other names)
        // (a root, or any file with --whole-files, wants a dump made from all the exported names:
        // (and a namesake of Glue itself: the same dumps with the hash of Cubical/Core/Glue.agda's
        // (as Agda lists a module's names: a constructor both bare and under its type, a field
        // (no room for such a stack, under a limit on address space; a limit that leaves room for
        // (so that the 'use' paths begin with the library fixture's name)
        // (the same under a hidden argument of that name, which is a label and is not primed)
        // (the same where that module's idEquiv is the only one imported, and so printed bare)
        // (the two fields: 'zero', and 'suc zero' with its own argument)
        // (unglue over the impostor's Glue asks the same question of its equivalence system)
        // a constructor and a field are listed under their type: themselves; a member that is
        // A constructor that the dumps do not hold, which no dump of Agda's lacks: with its line
        // a constructor: its data type; a function: what its type and clauses name
        // a data type: its indices' types and its constructors
        // A dump that is already in the work directory (--closure only: a plain --own dumps what
        // a dump that says it was made from some of them will not do; one that does not say is
        // a field: its kind and how antt projects it; a record's constructor: no identifier
        // a member of a named submodule; the parts that anonymous modules add do not count
        // a name that no exported name leads to by its spelling (a with-function, a private
        // a record: its constructor and its fields (another fixture dump has one)
        // a second run marks nothing more
        // a small module takes the form that its overrides have
        // a whole-closure dump of each root, one after another
        // a with-function that the with pass re-ordered: the tag stands on its own row, which is a
        // an uncurried with-function that is a declaration of its own carries the tag itself
        // and have no record here, and what the root re-exports
        // becomes what it stands for, 'k ≡ k'
        // both orders of the dump files: with the user's first a LEFT copy would be the last type
        // constructor-less types it cannot tell apart, and no refusal
        // declaration has that block's marker line in its module's file
        // declaration's
        // declarations vanish without a word: the run says so and does not count as clean.
        // give them: 'honest' is then no Glue of the library's and must not come out as V)
        // helper), and a name of another file
        // hidden 'unknown', then the two fields)
        // in the with-function's TYPE (the first place in its entry) the name applied, 'Same k',
        // in WithDetermines ('untag h' in 'span'); calls of record fields do not count; none left
        // it is given). What it says it was made from is taken over in every case, so that a
        // left out the type would be another type.
        // Likewise a constructor whose type does not begin with the data type's parameters, and a
        // mention, and dumps the files of those it has no entry for
        // names (the order in which the walk met them)
        // names changed to another file's, as a file Cubical.agda with a nested Core.Glue would
        // new dump of the file keeps what the old one held (another root's run in the same
        // not listed: what it lies under
        // older agda2antt.
        // one whose calls of its parent are passed to it
        // only one of the two files there: an error too; neither: nothing to do
        // prune: take one block out of one module by hand; its names turn, and nothing else
        // record's constructor that the dumps do not hold: it alone would show an erased record.
        // seven columns; the units file goes with it line for line; every row that has a
        // taken on trust)
        // that lists the original's constructor, which is where the value once came out wrong
        // the declaration, a literal and a projection of one field
        // the development's own: the name's text is not enough)
        // the dump, made by need, has the helper 'typed' BEFORE the helper 'mid' that its type
        // The emitter writes line comments only. antt reads the text from a '{-' to a later
        // the hand-written ones are laid beside the emitted ones, and the tree of 'mod' lines is
        // the names that this file's dump leaves to other dumps: what its definitions mention
        // the port's hand-written modules that a generated module imports
        // the same on every run, byte for byte
        // the stack and then not for the heap ends the run)
        // the two files out of step: an error, and the table as it was
        // through (a name that begins with a hyphen directly after a brace) can make
        // two dashes before any white space, wherever the two stand in a longer run
        // under its record; 'E.k' stands for a member that is listed under nothing)
        // unless it is a root's under --again, older than its own source, cut short, or made by an
        // what is asked of it and not there
        // what src/params.rs said: eight calls of functions in Dropped, five in DroppedHidden, one
        // what the copies pass relies on for such a copy, from source: 'w = PV.two zero (suc
        // what the pass said, as the summary keeps it: the copies it resolved, the
        // work directory may need it). The dump itself is read in place of a run of Agda,
        // written for all of them, as a run into the port's own folder finds them
        // zero)', written in UV2 after the open, has the ORIGINAL's one parameter first (one
        /// copies of
        /// port's hand-written modules (the support module), which the library fixture holds
        /// that library's port, under antt's top level: the generated modules import the
        /// the library's name, which each generated module gives on its second line
        ] {
        ] {
        ] {
        ] {
        ] {
        _ => names::Spellings::default(),
        _ => None,
        _ => unreachable!("parse_args refuses every other command"),
        _ => {
        again: false,
        agda: o.agda.clone(),
        agda: o.agda.clone(),
        agda: PathBuf::from("agda"),
        agda::AgdaLib {
        agda_flags: agda::CUBICAL_FLAGS.into(),
        all_clean &= mo.with_holes == 0 && mo.skipped == 0;
        antt: PathBuf::from("antt"),
        asks.len(),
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
        assert!(!clean, "it must not emit as if nothing were wrong:\n{text}");
        assert!(!clean, "the impostors must be holes:\n{summary}");
        assert!(!dumps.is_empty(), "no dumps under {}", fixture.display());
        assert!(!dumps.is_empty(), "no dumps under {}", fixture.display());
        assert!(!dumps.is_empty(), "no dumps under {}", fixture.display());
        assert!(!dumps.is_empty(), "no dumps under {}", fixture.display());
        assert!(!run("Above", "Scale-one") && !run("Woven.First", "a"));
        assert!(!scratch.exists());
        assert!(!summary.contains("left as Agda shows it"), "{summary}");
        assert!(!summary.contains(GUESSED), "{summary}");
        assert!(at(typed, &text) < at(step, &text) && at(step, &text) < at(go, &text));
        assert!(clean, "the fixture emits with holes:\n{summary}");
        assert!(clean, "{text}");
        assert!(expected > 1, "the block taken out holds several names");
        assert!(field[6].starts_with('.'), "{field:?}");
        assert!(mark_pruned(&work, &tree).is_err());
        assert!(mark_pruned(&work, &tree).is_err());
        assert!(run("Above", "Few-a") && run("Above.Few", "a"));
        assert!(run("Above.Scale", "one") && run("Woven", "First-a"));
        assert!(text.lines().any(|l| l == marker));
        assert_eq!(
        assert_eq!(block_comment_openers("f : {A : T} → { -≟- : A} → A\n"), 0);
        assert_eq!(block_comment_openers(text), 2);
        assert_eq!(broken.len() + 1, whole.lines().count());
        assert_eq!(cut.len() + 1, whole.lines().count());
        assert_eq!(dashed, ["Mark", "First", "parts"], "{summary}");
        assert_eq!(mark_pruned(&work, &tree).unwrap(), None);
        assert_eq!(mark_pruned(&work, &tree).unwrap(), Some(0));
        assert_eq!(mark_pruned(&work, &tree).unwrap(), Some(expected));
        assert_eq!(names, read(&work_b, "emit-names.tsv"));
        assert_eq!(read(&work, "emit-names.tsv"), after);
        assert_eq!(rows.len(), unit_rows.len());
        assert_eq!(s("A.B..extendedlambda0"), None);
        assert_eq!(s("A.B._+_"), Some("_+_".into()));
        assert_eq!(s("A.B._.D.c"), Some("D.c".into()));
        assert_eq!(s("A.B._.f"), Some("f".into()));
        assert_eq!(s("A.B.D.c"), Some("D.c".into()));
        assert_eq!(s("A.B.E.k"), Some("E".into()));
        assert_eq!(s("A.B.f"), Some("f".into()));
        assert_eq!(s("A.B.R.fld"), Some("R.fld".into()));
        assert_eq!(s("A.B.Sub.g"), Some("Sub.g".into()));
        assert_eq!(s("A.B.with-12"), None);
        assert_eq!(s("A.Bf"), None);
        assert_eq!(s("A.C.f"), None);
        assert_eq!(two.matches("(arg hrw (unknown))").count(), 1, "{two}");
        assert_eq!(two.matches("(arg vrw ").count(), 3, "{two}");
        assert_eq!(units, read(&work_b, "emit-units.tsv"));
        assert_ne!(edited, as_dumped.lines().collect::<Vec<_>>().join("\n"));
        bad_command_line(
        bad_command_line(
        bad_command_line(
        bad_command_line(
        bad_command_line("dump takes no --out: it writes its dumps under the --work directory");
        bad_command_line(&format!(
        bad_command_line(&format!(
        bad_command_line(&format!(
        bad_command_line(&format!("there is no command {cmd}"));
        bad_command_line(&format!("{cmd} needs {what}"));
        closure: false,
        cmd,
        const NOT_V: &str = "-- HOLE: Glue whose r = 1 side is not (A , idEquiv A)";
        em.overrides = Some(overrides.clone());
        emit(&o, &libraries, &dumps).unwrap();
        emit(&o, &read_libraries(&o).unwrap(), &[broken_dump]).unwrap();
        emit(&o, &read_libraries(&o).unwrap(), &[cut_dump]).unwrap();
        emit::entry_mentions(&capture.entries[sigma], &mut out);
        emit::modules::plan(&em, into)
        emits_a_library(
        emits_a_library(name, &format!("agda2antt-{name}"), None, imported)
        emits_its_library(
        emits_its_library("passed", None);
        emitted.clear();
        entries.sort();
        eprintln!(
        eprintln!(
        eprintln!("agda2antt: STALE OVERRIDE {is} is not applied: its place is {belongs}");
        eprintln!("agda2antt: {line}");
        eprintln!("agda2antt: {line}");
        eprintln!("agda2antt: {line}");
        eprintln!("agda2antt: {line}");
        eprintln!("agda2antt: {line}");
        Err(_) => run(),
        Err(e) => {
        explicit: false,
        files.entry(m.clone()).or_default().whole = true;
        files_under(&expected, "antt", &mut committed);
        files_under(&fixture.join("dumps"), "dump", &mut dumps);
        files_under(&fixture.join("dumps"), "dump", &mut dumps);
        files_under(&fixture.join("dumps"), "dump", &mut dumps);
        files_under(&fixture.join("dumps"), "dump", &mut dumps);
        files_under(&fixture.join("dumps"), "dump", &mut dumps);
        files_under(&src, "antt", &mut emitted);
        files_under(&src, "antt", &mut emitted);
        first_order: false,
        flags: o.agda_flags.clone(),
        flags: o.agda_flags.clone(),
        for ((before, now), u) in names.lines().zip(after.lines()).zip(&unit_rows) {
        for (case, text_of_dump) in [("as-dumped", as_dumped.clone()), ("edited", edited)] {
        for (d, hs) in &mo.hole_notes {
        for (r, u) in rows.iter().zip(&unit_rows) {
        for at in &hand_written {
        for at in &hand_written {
        for at in &wanted {
        for d in &dumps {
        for d in &o.rest {
        for dashes in [
        for end in [
        for field in [&r.agda, &r.module, &r.identifier, &r.unit, projection] {
        for file in &o.libraries {
        for m in ["WP", "UV2"] {
        for m in modules {
        for module in modules.lines().filter(|l| !l.is_empty()) {
        for n in [
        for n in ["Base.ℕ", "Base.ℕ.suc", "HiddenIndex.Same.same-node"] {
        for n in ["Capture._,_", "Capture.Σ′.fst", "Capture.Σ′.snd"] {
        for name in ["left-out-cubical", "left-out"] {
        for ok in [
        for order in [["WP", "UV2"], ["UV2", "WP"]] {
        for order in [["WP", "UV2"], ["UV2", "WP"]] {
        for p in entries {
        for parent in ["ee", "te", "ae", "pe", "ke"] {
        for q in &lib.order {
        for q in &lib.order {
        for q in elsewhere.iter().filter(|q| !lib.entries.contains_key(*q)) {
        for spelled in [
        for w in &reordered {
        format!("{}…", s.chars().take(n).collect::<String>())
        header_note: "Do not edit by hand: regenerate.".into(),
        if !matches!(cols[4], "skipped" | "inline" | "pruned") && !blocks.contains(unit[2]) {
        if !tree.join("antt-project.json").exists() {
        if agda_runs > made {
        if cols.len() != 7 || unit.len() != 3 || cols[0] != unit[0] {
        if failed.iter().any(|(f, _)| *f == m) {
        if let Some(dir) = list.parent() {
        if let Some(dir) = path.parent() {
        if let Some(imported) = imported {
        if let Some(modules) = labeled {
        if let Some(n) = found_here {
        if let Some(n) = names.get(q)
        if let Some(p) = prim_root(&o.agda) {
        if let Some(p) = prim_root(&o.agda) {
        if let Some(port_src) = &port_src {
        if m == o.support {
        if missing.is_empty() {
        if mo.decls == 0 && !mo.passes_on {
        if more.is_empty() {
        if must_run {
        if o.closure && st.path.is_none() && !st.made && st.seeded.is_none() && path.is_file() {
        if o.closure {
        if o.closure {
        if o.whole_files {
        if openers > 0 {
        if reexported > 0 {
        if std::env::var_os("AGDA2ANTT_BLESS_FIXTURES").is_some() {
        imported: Option<&Imported>,
        in_libraries_file("--work", &o.work);
        labeled: Option<&[&str]>,
        lap = now;
        let (names, units) = (read(&work, "emit-names.tsv"), read(&work, "emit-units.tsv"));
        let (path, last) = q.text.rsplit_once('.').unwrap_or(("", &q.text));
        let (work, tree) = run("a");
        let (work_b, _) = run("b");
        let _ = emit(&o2, &libraries, &doctored_dumps).unwrap();
        let _ = std::fs::remove_dir_all(&scratch);
        let _ = std::fs::remove_dir_all(&scratch);
        let _ = std::fs::remove_dir_all(&scratch);
        let _ = std::fs::remove_dir_all(&scratch);
        let _ = std::fs::remove_dir_all(&scratch);
        let _ = std::fs::remove_dir_all(&scratch);
        let _ = std::fs::remove_dir_all(&scratch);
        let _ = std::fs::remove_dir_all(&scratch);
        let _ = std::fs::remove_dir_all(&scratch);
        let _ = std::fs::remove_dir_all(&scratch);
        let _ = std::fs::remove_dir_all(&scratch);
        let _ = std::fs::remove_dir_all(&scratch);
        let _ = std::fs::remove_dir_all(&scratch);
        let _ = std::fs::remove_dir_all(&scratch);
        let _ = std::fs::remove_dir_all(&scratch);
        let _ = std::fs::remove_dir_all(&scratch);
        let _ = std::fs::remove_dir_all(&scratch);
        let _ = std::fs::remove_dir_all(&scratch);
        let _ = std::fs::remove_dir_all(&scratch);
        let after = read(&work, "emit-names.tsv");
        let again = st.made;
        let alone = declaration(&only, "alone");
        let applied = declaration(&used, "applied");
        let as_dumped = std::fs::read_to_string(&dump).unwrap();
        let at = |needle: &str, text: &str| {
        let blocks = kept.entry(module.to_string()).or_insert_with(|| {
        let broken: Vec<String> = (whole.lines())
        let broken_dump = scratch.join("LeftOut.dump");
        let capture = emit::Library::parse(&text).unwrap();
        let clean = emit(&o, &libraries, &dumps).unwrap();
        let clean = emit(&o, &libraries, &dumps).unwrap();
        let clean = emit(&o, &read_libraries(&o).unwrap(), &dumps).unwrap();
        let clean = emit(&o, &read_libraries(&o).unwrap(), &dumps).unwrap();
        let cut: Vec<&str> = (whole.lines())
        let cut_dump = scratch.join("LeftOut.dump");
        let dashed = summary.lines().filter(|l| l.contains("-x: "));
        let dashed: Vec<_> = dashed.filter_map(|l| l.split(' ').nth(6)).collect();
        let declaration = |text: &str, name: &str| -> String {
        let depth = of("HiddenIndex.depth");
        let doctored = scratch.join("doctored");
        let dump = fixture.join("dumps").join("WithNamedType.dump");
        let dump = std::fs::read_to_string(&dumps[1]).unwrap();
        let dump_note = if cmd == "dump" {
        let dumps: Vec<PathBuf> = ["Base", "CycleOrder"]
        let edited: String = as_dumped
        let entries: Vec<syntax::Entry> =
        let expected = here
        let expected: usize = rows
        let exported: Vec<String> = ["f", "D", "c", "D.c", "R", "R.fld", "E", "Sub.g", "_+_"]
        let field = rows.iter().find(|r| r[3] == "field").expect("a field");
        let file = format!("{}.antt", spellings.name_in(&module, last.into()));
        let file = names::Names::module_path(&tree.join("src"), &victim.0);
        let files: BTreeSet<&str> = namesakes.iter().map(|(_, file)| *file).collect();
        let fixture = fixtures.join("left-out");
        let fixture = here.join("fixtures").join("cannot-tell");
        let fixture = here.join("fixtures").join("glue-impostor");
        let fixture = here.join("fixtures").join("own-ctor-field");
        let fixture = here.join("fixtures").join("slips");
        let fixture = here.join("fixtures").join("with-named-type");
        let fixture = here.join("fixtures").join(name);
        let fixture = Path::new(env!("CARGO_MANIFEST_DIR")).join("fixtures/cycle-order");
        let fixture = Path::new(env!("CARGO_MANIFEST_DIR")).join("fixtures/left-out");
        let fixture = Path::new(env!("CARGO_MANIFEST_DIR")).join("fixtures/modules");
        let fixture = Path::new(env!("CARGO_MANIFEST_DIR")).join("fixtures/ownership");
        let fixture = Path::new(env!("CARGO_MANIFEST_DIR")).join("fixtures/ownership");
        let fixtures = Path::new(env!("CARGO_MANIFEST_DIR")).join("fixtures");
        let go = "\ngo (suc (suc f)) n = step f n (go f n)\n";
        let header_of = |text: &str| match tree::only_mod_lines(text) {
        let here = Path::new(env!("CARGO_MANIFEST_DIR"));
        let here = Path::new(env!("CARGO_MANIFEST_DIR"));
        let here = Path::new(env!("CARGO_MANIFEST_DIR"));
        let here = Path::new(env!("CARGO_MANIFEST_DIR"));
        let here = Path::new(env!("CARGO_MANIFEST_DIR"));
        let here = Path::new(env!("CARGO_MANIFEST_DIR"));
        let here = Path::new(env!("CARGO_MANIFEST_DIR"));
        let honest = declaration(&used, "honest");
        let impostor = declaration(&used, "impostor");
        let into = antt_library::AnttLibrary::at(&src).unwrap();
        let is_root = modules.contains(&m);
        let l = emit::Library::parse(&text)?;
        let lacking: Vec<syntax::QName> = st
        let lib = emit::Library::parse(&text).unwrap();
        let lib = emit::Library::parse(&text)?;
        let lib = emit::Library::parse(&text)?;
        let lib = lib.expect("parse_args requires a dump with --first-order");
        let libraries = read_libraries(&o).unwrap();
        let libraries = read_libraries(&o).unwrap();
        let libraries = read_libraries(&o).unwrap();
        let line = format!(
        let line = format!(
        let list = fixture.join("imported-modules.txt");
        let list = out.with_file_name("TERMS.json");
        let marker = format!("{}{}", emit::MARKER, victim.1);
        let module = spellings.module(path.split("._").next().unwrap_or(path));
        let module = unit[1];
        let module_text = |module: &str| {
        let modules =
        let must_run = st.path.is_none() || !lacking.is_empty() || not_whole || other_seeds;
        let mut cols: Vec<&str> = row.split('\t').collect();
        let mut committed = Vec::new();
        let mut doctored_dumps = Vec::new();
        let mut dumps = Vec::new();
        let mut dumps = Vec::new();
        let mut dumps = Vec::new();
        let mut dumps = Vec::new();
        let mut dumps = Vec::new();
        let mut elsewhere = emit::Library::elsewhere(&text)?;
        let mut em = emit::Emitter::new(&lib, &names, o.explicit);
        let mut emitted = Vec::new();
        let mut entries: Vec<PathBuf> = std::fs::read_dir(dir)
        let mut found_here: Option<usize> = None;
        let mut hand_written: BTreeSet<PathBuf> = BTreeSet::new();
        let mut lib: Option<emit::Library> = None;
        let mut libraries = read_libraries(&o).unwrap();
        let mut libraries = read_libraries(&o).unwrap();
        let mut mo = emit::emit_module(&em, into, &m);
        let mut more: std::collections::BTreeSet<String> = std::collections::BTreeSet::new();
        let mut names = names::Names::new(roots);
        let mut o = emitting(fixture.join("agda/left-out.agda-lib"), &scratch);
        let mut out = Vec::new();
        let mut out = Vec::new();
        let mut roots: Vec<PathBuf> = libraries
        let mut roots: Vec<PathBuf> = libraries
        let mut seen: std::collections::HashSet<QNameKey> = std::collections::HashSet::new();
        let mut sorted = serde_json::json!(terms);
        let mut text: Option<String> = None;
        let mut val = || {
        let name = r#"(def ["WithNamedType._.Same" 22 6585185611309806101] (arg vrw (var 0)))"#;
        let not_whole = wants_whole && st.seeded.is_some() && !st.seeded_whole;
        let now = std::time::Instant::now();
        let o = emitting(fixture.join("agda/left-out.agda-lib"), &scratch);
        let o = emitting(fixture.join("agda/modules.agda-lib"), &scratch);
        let o = Opts {
        let o = Opts {
        let o = Opts {
        let o = Opts {
        let o = Opts {
        let o = Opts {
        let o = Opts {
        let o2 = Opts {
        let of = |name: &str| -> Vec<String> {
        let only = std::fs::read_to_string(src.join("Impostor").join("Only.antt")).unwrap();
        let openers = block_comment_openers(&mo.text);
        let other_seeds = seeded_root
        let out: Vec<String> = out.iter().map(|q| q.text.to_string()).collect();
        let path = dumps.join(format!("{m}.dump"));
        let path = names::Names::module_path(out, &m);
        let paths = if r.paths.is_empty() {
        let port_src = imported.map(|i| here.join("../..").join(i.port_src));
        let project = format!(r#"{{"name": "{library}"}}"#);
        let projection = r.projection.as_deref().unwrap_or("-");
        let read = |dir: &Path, file: &str| std::fs::read_to_string(dir.join(file)).unwrap();
        let read = |file: &str| std::fs::read_to_string(src.join(file)).unwrap();
        let reexported = elsewhere.len();
        let rel = |ps: &[PathBuf], root: &Path| -> Vec<PathBuf> {
        let reordered: Vec<&Vec<&str>> = rows
        let rest = match text.strip_prefix(EXPECT) {
        let root = scratch.join(library);
        let rows: Vec<Vec<&str>> = names.lines().map(|l| l.split('\t').collect()).collect();
        let run = |folder: &str, name: &str| {
        let run = |tag: &str| -> (PathBuf, PathBuf) {
        let s = |text: &str| seed_for("A.B", text, &exported);
        let said = dump(&o, &read_libraries(&o).unwrap(), &["LeftOut".to_string()]).unwrap_err();
        let said = dump(&o, &read_libraries(&o).unwrap(), &["LeftOut".to_string()]).unwrap_err();
        let same = of("HiddenIndex.Same");
        let scratch =
        let scratch =
        let scratch =
        let scratch =
        let scratch =
        let scratch =
        let scratch =
        let scratch =
        let scratch = std::env::temp_dir().join(format!("agda2antt-flags-{}", std::process::id()));
        let scratch = std::env::temp_dir().join(format!("agda2antt-table-{}", std::process::id()));
        let scratch = std::env::temp_dir().join(format!("{library}-{}", std::process::id()));
        let seeded_root = is_root && !o.seeds.is_empty();
        let shown = namesakes.len().min(12);
        let sigma = capture
        let Some(text) = text else {
        let spoof = declaration(&spoofed, "spoof");
        let spoofed = std::fs::read_to_string(src.join("Impostor").join("Spoof.antt")).unwrap();
        let src = here.join("../../fixtures/surface/libraries/agda2antt-copies-labels/src");
        let src = scratch.join("src");
        let src = scratch.join("src");
        let src = scratch.join("src");
        let src = scratch.join("src");
        let st = files.entry(m.clone()).or_default();
        let step = "\nstep f n rec = pick rec (typed f n rec)\n";
        let summary = emits_its_library("copies", None);
        let summary = emits_its_library("modules", None);
        let summary = emits_its_library("slips", None);
        let summary = std::fs::read_to_string(o.work.join("emit-summary.txt")).unwrap();
        let summary = std::fs::read_to_string(o.work.join("emit-summary.txt")).unwrap();
        let summary2 = std::fs::read_to_string(o2.work.join("emit-summary.txt")).unwrap();
        let table =
        let table =
        let terms = sample::first_order_terms(&lib, &names, &sample::name_table(&table));
        let text = "-- a line comment may say {- anything -}\nf : { -≟- : T} → T\ng : {-≟- : T} → T\n  h {-x- = -x-} y\n";
        let text = read("Neighbor.antt") + &read("Neighbor/D.antt");
        let text = std::fs::read_to_string(
        let text = std::fs::read_to_string(
        let text = std::fs::read_to_string(&file).unwrap();
        let text = std::fs::read_to_string(d)?;
        let text = std::fs::read_to_string(p)?;
        let text = std::fs::read_to_string(scratch.join("src/CycleOrder.antt")).unwrap();
        let text = std::fs::read_to_string(scratch.join("src/LeftOut.antt")).unwrap();
        let text = std::fs::read_to_string(scratch.join("src/LeftOut.antt")).unwrap();
        let text = std::fs::read_to_string(src.join("CannotTell.antt")).unwrap();
        let text = std::fs::read_to_string(src.join("OwnCtorField.antt")).unwrap();
        let tree = o.out.as_deref().unwrap().parent().unwrap();
        let two = &w[w.find("(con [\"PV.T.two\"").expect("a term of PV.T.two")..];
        let typed =
        let unfolded = r#"(def ["Base._≡_" 18 11325685553391049916] (arg hrw (def ["Base.ℕ" 2 11325685553391049916])) (arg vrw (var 0)) (arg vrw (var 0)))"#;
        let ungl = declaration(&used, "ungl");
        let unit: Vec<&str> = unit.split('\t').collect();
        let unit_rows: Vec<Vec<&str>> = units.lines().map(|l| l.split('\t').collect()).collect();
        let used = std::fs::read_to_string(src.join("Impostor").join("Use.antt")).unwrap();
        let used2 = std::fs::read_to_string(scratch.join("second/src/Impostor/Use.antt")).unwrap();
        let uv2_dump = std::fs::read_to_string(fixture.join("dumps/UV2.dump")).unwrap();
        let victim = rows
        let w = uv2_dump
        let wanted: BTreeSet<PathBuf> = rel(&emitted, &src).into_iter().collect();
        let wants_whole = st.whole && !seeded_root;
        let whole = std::fs::read_to_string(fixture.join("dumps/LeftOut.dump")).unwrap();
        let without: String = text
        lib.order.len(),
        libraries.push(stand_in(&fixture, &scratch, "cubical-0.9"));
        libraries: copied,
        libraries: libraries.to_vec(),
        libraries: Vec::new(),
        library: &'static str,
        library: &str,
        match &mut lib {
        match a.as_str() {
        missing.len(),
        name: &str,
        name_rows.append(&mut mo.names);
        names.assign(&entries);
        names.place(layout);
        names.push_str(&format!(
        names::Names::new(roots)
        names_table: None,
        None
        o.agda_flags = "--erased-cubical --erasure".into();
        o.agda_flags = "--without-K --cohesion".into();
        o.root
        o.seconds,
        Ok(_) => ExitCode::SUCCESS,
        Ok(work) => (work.join()).unwrap_or_else(|panic| std::panic::resume_unwind(panic)),
        only: Vec::new(),
        Opts {
        out,
        out.display()
        out.len(),
        out.push('\n');
        out.push_str(&cols.join("\t"));
        out: None,
        overrides.join(module).join(file).is_file()
        own: false,
        own: false,
        own: o.own,
        passes.insert(
        passes.push(line);
        passes.push(line);
        port_src: &'static str,
        qualified_labels: false,
        rest: Vec::new(),
        return Err("--agda-flags has --erased-cubical: nothing is dumped. When a module under that flag imports a --cubical module, Agda treats every name of it as erased, and the dump would mark its constructors erased. Use --cubical: such a module imports both kinds.".into());
        return Err("no dumps given".into());
        return Err(format!(
        return Err(format!(
        return Err(format!(
        return Err(format!("{stale} override(s) not applied because they are stale (see above); update, move or delete them").into());
        return Ok(out);
        return Some("a line end");
        root: None,
        roots.push(p);
        s.to_string()
        sample::read_terms(&list)?
        sample::read_terms(o.terms.as_deref().expect("parse_args requires --terms"))?
        seconds: 60,
        seeds: Vec::new(),
        Some(PathBuf::from(s).join("lib").join("prim"))
        sorted.sort_all_objects();
        started.elapsed().as_secs_f64(),
        std::fs::create_dir_all(&doctored).unwrap();
        std::fs::create_dir_all(&o.work).unwrap();
        std::fs::create_dir_all(&o.work).unwrap();
        std::fs::create_dir_all(&o.work).unwrap();
        std::fs::create_dir_all(&scratch).unwrap();
        std::fs::create_dir_all(scratch.join("cut")).unwrap();
        std::fs::read_to_string(&names_file),
        std::fs::read_to_string(&units_file),
        std::fs::remove_file(work.join("emit-names.tsv")).unwrap();
        std::fs::remove_file(work.join("emit-units.tsv")).unwrap();
        std::fs::write(
        std::fs::write(&broken_dump, broken.join("\n")).unwrap();
        std::fs::write(&cut_dump, cut.join("\n")).unwrap();
        std::fs::write(&file, without).unwrap();
        std::fs::write(&list, serde_json::to_string_pretty(&sorted)? + "\n")?;
        std::fs::write(&path, &mo.text)?;
        std::fs::write(scratch.join("antt-project.json"), project).unwrap();
        std::time::Duration::from_secs(o.seconds),
        summary
        summary.push('\n');
        summary.push('\n');
        summary.push_str(&format!(
        summary.push_str(&line);
        summary.push_str(&line);
        super::emit(o, &written_into(o)?, libraries, dumps)
        support: "Cubical.Core.Everything".into(),
        table if table.is_file() => names::Spellings::read(&std::fs::read_to_string(table)?)?,
        terms: None,
        text.split_at(text.len() - rest.len())
        took.iter()
        took.push((what, now.duration_since(lap).as_secs_f64()));
        tree::lay(&src).unwrap();
        tree::lay(out)?;
        units.push_str(&format!("{}\t{}\t{}\n", r.agda, r.declared_in, r.unit));
        use super::cut_in_libraries_file as cut;
        wanted.extend(emit::Library::elsewhere(&text)?);
        whole_files: false,
        work: o.work.clone(),
        work: o.work.clone(),
        work: std::env::temp_dir().join("agda2antt"),
        work_given: false,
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
        } else {
        } else {
        } else {
        } else {
        } else {
        } else {
        }),
        }),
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
    (1..=parts.len())
    (q.text.to_string(), q.idx, q.module_hash)
    ) -> String {
    ) {
    );
    );
    );
    );
    );
    )?;
    // (a group with a hand-written override is left alone: the override was written against the
    // (an unknown command is told so before its options are judged)
    // (checked against the dump files themselves, not against what the loop remembers of them)
    // (dropped.rs)
    // (every place two dashes stand, overlapping ones too: 'a--- b' is cut at its second dash)
    // (step, seconds) for each step before emission, printed as one line on stderr at the end
    // (uncurry.rs)
    // (withs.rs)
    // --only means something to the commands that write modules, and to no other: the others
    // --own: each file's dump holds that file's own definitions. The roots are dumped from all
    // a label that two fields share is reported here and, through 'passes', in emit-summary.txt
    // a with-function that keeps a recursive field as its own argument: its calls of the parent
    // after the copies pass, so that every call of a with-function is a call of the original
    // Agda name's last part, under the part before the first anonymous module)
    // and again: a value declared through another application of the module had another copy of
    // before names and roots are computed: what a module application copies becomes the
    // before the calls' left-out arguments are read off types again: a copied projection's clause
    // definition given as a λ with hidden arguments binds those on the left (eta.rs)
    // definition mentions a name, or a root re-exports one, is dumped too, from the names asked
    // every module that has at least one name, unless --only restricts
    // every other call of a parent from its where- and with-functions (passed.rs)
    // gets the parameters Agda left out of it, and its record argument becomes a plain variable
    // in the work directory is read instead (the conditions stand at 'found_here' below): so a
    // is its original applied to only some arguments binds the rest where the two differ, and a
    // it finally stands, the default too
    // last, because the passes above change types and this one compares signatures: a copy that
    // names whose file could not be found: their guessed module is no file to dump (a guess is
    // of it (from all its exported names with --whole-files), and a file whose dump is already
    // on that copy are made in the clause (lift.rs)
    // only the commands that run Agda write a libraries file; the work directory is checked as
    // original, and the copies get no names
    // record
    // refuse it, so that it is not taken for a limit on what they read or dump
    // remembered per file, so the later names of that file come back with it and no new guess)
    // run that failed part-way is taken up again by the same command.
    // signatures as they are. The names are not assigned yet, so the file is looked for by the
    // the arguments Agda dropped from calls are written back while a copy's type still says what
    // the closing line: over every dump of the closure, this run's and those it read
    // the copy was applied to (params.rs)
    // the record in its type, and only now do that type and the function's type name the same
    // their exported names (or from --seed's); with --closure every file of which a dumped
    // under the output directory, the hand-written ones too
    // which file is a module antt reads off 'mod' lines: written from the files that now stand
    // withs::reorder reads a with-function's arguments as Agda made them, so this runs after it
    ///
    /// '--own' dumps holds when the file declaring the data type was not dumped (outside 'dump
    /// 'dump --own' (and 'port --own'): each root's dump holds that file's own definitions only
    /// 'dump' refuses a flag whose marks no dump shows before it runs Agda (there is none here).
    /// (AGDA2ANTT_BLESS_FIXTURES=1 writes them: read them against the Agda sources).
    /// --own''s contract: README, "Commands"). The left copy lists PV.T.two, which has no entry, and
    /// --work was given (the default is one directory for every run)
    /// 2.8.0: its README says how) must emit exactly the library fixture
    /// [`super::emit`], which takes the antt library's name from the project file beside the output
    /// A committed module's head (the gate's header line, if it has one, and the license lines), and the rest.
    /// A fixture development fixtures/NAME (Agda sources and their dumps, made with Agda
    /// a name is asked of it that no exported name fits, or that a fitting one did not bring
    /// a widened walk failed in this run (for memory, say): it is dumped from the names asked of
    /// against the Agda sources before committing it. Returns the run's emit-summary.txt.
    /// AGDA2ANTT_BLESS_FIXTURES=1 rewrites the library from what is emitted: read the new text
    /// An Agda library that a fixture development's sources import, as the test stands in for
    /// asked names that a dump of this run did not bring: not asked for again
    /// be admitted in full. Each module there is the emitted text below the gate's header line and the license
    /// calls its parent on the parts: it stays a hole.
    /// declarations beside it are whole. The texts are in each fixture's expected/
    /// dumped by this run (and not only read)
    /// each hand-written module of the port that a generated module imports, which must equal
    /// either order of the dumps.
    /// emit and port: every field label is written 'Module-Record-label' (README, Commands)
    /// emit-names.tsv over the slips fixture (it has where-helpers, re-ordered and uncurried
    /// emits_its_library against the library fixture 'library'. With 'labeled', only the dumps
    /// emitter asks a library only where a module's source file is.
    /// exactly the names of a block that is gone.
    /// field of the same spelling: its whole path, never 'c : … x x' (field ≡ field).
    /// fixture's README says why it could not). Now the call is written where the name stood.
    /// fixtures/cannot-tell: five functions whose where-helper only names a call of them. They were
    /// fixtures/cubical-slips: shapes over the cubical library (its README says which).
    /// fixtures/cycle-order (its README says what): a where-helper whose TYPE names a sibling that
    /// fixtures/glue-impostor: a Glue whose i = i1 face is ANOTHER module's definition called
    /// fixtures/left-out and left-out-cubical: what antt's text cannot say is a hole, and the
    /// fixtures/NAME/imported-modules.txt lists those modules and the test makes an empty
    /// fixtures/own-ctor-field: an own constructor of a named submodule against a later record's
    /// fixtures/ownership (its README says what): a data type copied for one of its constructors
    /// fixtures/passed: helpers that call the function they belong to (its README says which).
    /// fixtures/surface/libraries/agda2antt-NAME, whose modules antt's fixture gate requires to
    /// fixtures/with-named-type: a plain 'with' is matched in the clause, however Agda has written
    /// folder: if the test has laid none, one is laid first, for a library 'fixture'.
    /// from those asked of it
    /// given): a root given on the command line, or any file under --whole-files
    /// hand; the outer 'with' of 'nestq'). Another with-function's calls of its parent are passed
    /// has the helpers in.
    /// holes while the converter had to tell which arguments antt's induction hypothesis fixes (the
    /// idEquiv is not antt's V and must be a hole, however that name is printed; the library's
    /// imported-modules.txt lists, and returns that directory as the library 'library': the
    /// it is dumped from all its exported names BY RIGHT (a root: from --seed's, if any are
    /// it only, and what they do not bring is given up
    /// it: neither the library nor Agda is installed where the tests run.
    /// its dump file, if it has one (this run's, or one found in the work directory)
    /// its walk is WIDENED to all its exported names though it has no right to them ('whole'):
    /// lines; a file that holds 'mod' lines alone (tree.rs) has the license lines alone above it.
    /// lists the other as the original's own; the copy is resolved and the value is Agda's, in
    /// Makes an empty source file under 'scratch' for each module that the fixture's
    /// must not be taken for its type (its 0 parameters would print 'pl = zero'): 'pl' is a hole.
    /// name, and antt's fixture gate admits the text.
    /// names a recursive call states its type of the argument it is passed, whatever order the dump
    /// nested 'with' ('nestp'; the inner one of 'nestq'). 'deep' matches on the RECURSIVE FIELD and
    /// None, every dump is emitted, without the flag.
    /// of fixtures/NAME for the modules it lists are emitted, and with --qualified-labels. With
    /// one. The emitter finds a name's module by looking for the module's source file, so
    /// own idEquiv on both faces is V.
    /// record literals, projections and copatterns spell a field by its record's module and
    /// sample --first-order: the emit-names.tsv to take each function's antt name and tags from
    /// sample: make the list from the dumps' types instead
    /// sample: seconds Agda may take over one term
    /// sample: the list of terms to evaluate
    /// source file for each. The fixture library then also holds the slices of those modules
    /// that dump was made from all the file's exported names
    /// that the closures reach, which are emitted and compared like the rest, and a copy of
    /// the file's exported names, once Agda has listed them (one Agda run, kept for a re-dump)
    /// the names its dump has a record for
    /// the names of the records of a dump found in the work directory that does not say what it
    /// the names of this file that other dumps mention or re-export
    /// The options of an 'emit' over the library file 'library', into 'scratch'/src.
    /// The ownership fixture's two dumps with every entry of the file PV cut out: what a set of
    /// the port's.
    /// the seeds of its dump: of its last dump by this run, or those that a dump read from the
    /// the table goes with the emitted tree, is the same on every run, and 'prune' marks in it
    /// the tree residue and prune work on; they require it
    /// the with-function's arguments' types ('pick', also with one type unfolded in the dump by
    /// Three of the copies fixture's roots with --qualified-labels: record declarations,
    /// to it: where its match determines a variable of the parent's clause ('reach'), and through a
    /// was made from (a new dump of the file starts from the exported names they lie under)
    /// what a generated module says of how to regenerate it, after the libraries' names
    /// where emit and port write the modules; they require it
    /// With 'imported', the dumps' closures reach into that library and into Agda's built-in
    /// with --own --closure: a root is dumped again though its dump is in the work directory
    /// with --own --closure: every file reached is dumped from all its exported names, not only
    /// with --own: the files that the dumped definitions mention are dumped too, until none is left
    /// with --own: the walk of each root starts from these of its exported names only
    /// with-functions, records, constructors, fields, folded λs and Agda names that repeat):
    /// work directory says it was made from ('None': no dump yet, or one that does not say)
    again: bool,
    agda: PathBuf,
    agda_flags: String,
    antt: PathBuf,
    antt_library::AnttLibrary::at(out)
    asked: Vec<syntax::QName>,
    chars
    closure: bool,
    cmd: String,
    const EXPECT: &str = "-- expect: accept\n";
    const LICENSE: &str =
    const MODIFIED: &str = "-- Modified by ";
    dumps: &[PathBuf],
    em.calls_passed_in = passed.passed.iter().map(|(g, _)| g.clone()).collect();
    em.clause_refused = dropped.refused.iter().cloned().collect();
    em.declined = passed.declined.iter().cloned().collect();
    em.dropped = plan.dropped;
    em.overrides = Some(overrides);
    em.provenance = format!("({}, Agda 2.8.0). {}", made_from.join(", "), o.header_note);
    em.qualified_labels = o.qualified_labels;
    em.stale_overrides.set(plan.misplaced.len());
    em.support_module = o.support.clone();
    em.uncurried = uncurried.split.iter().map(|(g, _)| g.clone()).collect();
    em.with_reordered = reordered.moved.iter().cloned().collect();
    eprintln!(
    eprintln!(
    eprintln!(
    eprintln!(
    eprintln!("agda2antt: {what}");
    eprintln!("agda2antt: {what}; nothing done");
    explicit: bool,
    exported: Option<Vec<String>>,
    first_order: bool,
    fn a_copy_made_for_one_constructor_gives_agda_s_value_in_either_order() {
    fn a_flag_whose_marks_reflection_does_not_show_is_refused() {
    fn a_glue_face_that_is_merely_called_idequiv_is_a_hole() {
    fn a_helper_s_type_that_names_a_call_is_stated_of_the_argument() {
    fn a_helper_that_only_names_a_call_is_written_out() {
    fn a_name_asked_of_a_file_is_dumped_from_the_exported_name_it_lies_under() {
    fn a_with_function_s_calls_are_passed_to_it_or_its_hole_says_why() {
    fn an_emitted_module_with_a_block_comment_opener_is_counted() {
    fn an_override_in_the_folder_of_the_other_form_fails_the_run() {
    fn an_own_name_that_a_nearer_one_hides_is_a_whole_path_or_a_hole() {
    fn emit(o: &Opts, libraries: &[agda::AgdaLib], dumps: &[PathBuf]) -> R<bool> {
    fn emits_a_library(
    fn emits_its_library(name: &str, imported: Option<&Imported>) -> String {
    fn emitting(library: PathBuf, scratch: &Path) -> Opts {
    fn files_under(dir: &Path, ext: &str, out: &mut Vec<PathBuf>) {
    fn own_dumps_that_lack_the_declaring_file_give_a_hole_and_no_value() {
    fn split_head(text: &str) -> (&str, &str) {
    fn stand_in(fixture: &Path, scratch: &Path, library: &str) -> agda::AgdaLib {
    fn the_copies_fixture_emits_the_library_antt_s_fixture_gate_admits() {
    fn the_cubical_slips_fixture_emits_the_library_antt_s_fixture_gate_admits() {
    fn the_modules_fixture_emits_the_library_antt_s_fixture_gate_admits() {
    fn the_name_table_goes_with_the_emitted_tree_and_prune_marks_what_went() {
    fn the_passed_fixture_emits_the_library_antt_s_fixture_gate_admits() {
    fn the_slips_fixture_emits_the_library_antt_s_fixture_gate_admits() {
    fn what_a_file_s_definitions_mention_is_what_a_bounded_dump_follows() {
    fn what_agda_s_libraries_file_cannot_hold_is_found() {
    fn what_antt_s_text_cannot_say_is_a_hole_and_never_left_out() {
    fn with_qualified_labels_the_copies_fixture_emits_the_library_antt_s_fixture_gate_admits() {
    for (is, belongs) in &plan.misplaced {
    for (row, unit) in names.lines().zip(units.lines()) {
    for d in dumps {
    for g in &homeless {
    for layout in plan.layouts {
    for line in &passes {
    for line in em.labels_written_alike() {
    for line in plan.lines {
    for m in modules {
    for m in modules {
    for p in &out {
    for q in &lib.order {
    for q in names.guessed() {
    for r in sorted {
    fs_create(&o.work)?;
    given_up: std::collections::HashSet<QNameKey>,
    have: std::collections::HashSet<QNameKey>,
    header_note: String,
    homeless.dedup();
    homeless.sort();
    if !["dump", "emit", "port", "residue", "prune", "sample"].contains(&cmd) {
    if !failed.is_empty() {
    if !namesakes.is_empty() {
    if !o.only.is_empty() && !matches!(cmd, "emit" | "port") {
    if !o.own {
    if !o.seeds.is_empty() && !o.own {
    if !o.seeds.is_empty() && o.rest.len() > 1 {
    if (o.whole_files || o.again) && !o.closure {
    if before.written + after.written + after.left > 0 {
    if cmd == "dump" && o.out.is_some() {
    if let Some(flag) = agda::hides_marks(&o.agda_flags) {
    if let Some(found) = cut_in_libraries_file(&path.to_string_lossy()) {
    if let Some(p) = prim_root(&o.agda) {
    if let Some(what) = needs {
    if matches!(cmd, "dump" | "port" | "sample") {
    if names.lines().count() != units.lines().count() {
    if o.agda_flags
    if out.is_dir() {
    if own_options && !matches!(cmd, "dump" | "port") {
    if own_options && !o.own {
    if s.chars().count() <= n {
    if s.is_empty() {
    if stale > 0 {
    if text.contains(['\n', '\r', '\u{c}', '\u{85}', '\u{2028}', '\u{2029}']) {
    into: &antt_library::AnttLibrary,
    let (asks, list_bytes) = if o.first_order {
    let (names, units) = match (
    let (names_file, units_file) = (work.join("emit-names.tsv"), work.join("emit-units.tsv"));
    let (ok, errors, skipped) = sample::write_values(
    let after = params::recover(&mut lib);
    let ag = agda::Agda {
    let agda = agda::Agda {
    let before = params::recover(&mut lib);
    let chars: Vec<char> = text.chars().collect();
    let cmd = args.next().unwrap_or_else(|| usage());
    let cmd = o.cmd.as_str();
    let copied = sample::copied_libraries(libraries, &o.work)?;
    let dropped = dropped::apply(&mut lib, o.explicit);
    let dumps = o.work.join("dumps");
    let entries: Vec<syntax::Entry> = lib.order.iter().map(|q| lib.entries[q].clone()).collect();
    let expanded = eta::apply(&mut lib, o.explicit, &refused);
    let lifted = lift::apply(&mut lib, &reordered.partly);
    let made = files.values().filter(|f| f.made).count();
    let made_from: Vec<&str> = libraries.iter().map(|lib| lib.name.as_str()).collect();
    let mut agda_runs = 0usize;
    let mut all_clean = true;
    let mut args = std::env::args().skip(1);
    let mut em = emit::Emitter::new(&lib, &names, o.explicit);
    let mut failed: Vec<(String, String)> = Vec::new();
    let mut files: std::collections::BTreeMap<String, OwnFile> = std::collections::BTreeMap::new();
    let mut finder = {
    let mut guessed_files: std::collections::HashSet<String> = std::collections::HashSet::new();
    let mut held: std::collections::HashSet<QNameKey> = std::collections::HashSet::new();
    let mut homeless: Vec<String> = Vec::new();
    let mut kept: std::collections::HashMap<String, BTreeSet<String>> = Default::default();
    let mut lap = started;
    let mut lib: Option<emit::Library> = None;
    let mut mark = |what: &'static str, took: &mut Vec<(&str, f64)>| {
    let mut missing: Vec<String> = wanted
    let mut modules: BTreeSet<String> = BTreeSet::new();
    let mut name_rows: Vec<emit::NameRow> = Vec::new();
    let mut names = names::Names::new(roots);
    let mut names = String::new();
    let mut o = Opts {
    let mut out = String::new();
    let mut passes = copies::resolve(&mut lib)?.lines();
    let mut roots: Vec<PathBuf> = libraries
    let mut sorted: Vec<&emit::NameRow> = rows.iter().collect();
    let mut summary: String = passes.iter().map(|l| format!("{l}\n")).collect();
    let mut todo: std::collections::VecDeque<String> = modules.iter().cloned().collect();
    let mut took: Vec<(&str, f64)> = Vec::new();
    let mut turned = 0;
    let mut units = String::new();
    let mut wanted: Vec<syntax::QName> = Vec::new();
    let namesakes = emit::namesakes(lib.order.iter());
    let needs = match cmd {
    let o = parse_args();
    let out = o
    let out = o
    let out = o
    let out = std::process::Command::new(agda)
    let out: Vec<PathBuf> = files.values().filter_map(|f| f.path.clone()).collect();
    let overridden = |q: &syntax::QName| {
    let overrides = port.join("overrides");
    let own_options = o.own || o.closure || o.whole_files || o.again || !o.seeds.is_empty();
    let parts: Vec<&str> = rest
    let passed = passed::apply(&mut lib, &overridden);
    let plan = {
    let port = out.parent().unwrap_or(Path::new("."));
    let read = files
    let records = held.len();
    let refused = dropped.refused.iter().map(|(f, _)| f.clone()).collect();
    let reordered = withs::reorder(&mut lib);
    let rest = text.strip_prefix(file)?.strip_prefix('.')?;
    let result: R<bool> = match o.cmd.as_str() {
    let room = std::thread::Builder::new()
    let root = || {
    let s = String::from_utf8_lossy(&out.stdout).trim().to_string();
    let Some(mut lib) = lib else {
    let spellings = match port.join("SPELLINGS.tsv") {
    let stale = em.stale_overrides.get();
    let started = std::time::Instant::now();
    let uncurried = uncurry::apply(&mut lib);
    libraries: &[agda::AgdaLib],
    libraries: Vec<PathBuf>,
    made: bool,
    mark(
    mark("arguments bound on the left (eta.rs)", &mut took);
    mark("arguments left out of calls (params.rs)", &mut took);
    mark("arguments left out of calls again (params.rs)", &mut took);
    mark("copied fields' clauses (dropped.rs)", &mut took);
    mark("helpers' calls of their parents (passed.rs)", &mut took);
    mark("module-application copies (copies.rs)", &mut took);
    mark("reading the dumps", &mut took);
    mark("record arguments taken apart (uncurry.rs)", &mut took);
    mark("with-functions' argument order (withs.rs)", &mut took);
    match result {
    match room.spawn(run) {
    missing.dedup();
    missing.sort();
    names.assign(&entries);
    names.library = into.name().to_string();
    names.spellings = spellings;
    names_table: Option<PathBuf>,
    o
    o.libraries
    o: &Opts,
    Ok(())
    Ok(all_clean)
    Ok(out)
    Ok(Some(turned))
    Ok(true)
    old_names: Vec<String>,
    only: Vec<String>,
    out: Option<PathBuf>,
    own: bool,
    passes.extend(dropped.lines());
    passes.extend(expanded.lines());
    passes.extend(lifted.lines());
    passes.extend(passed.lines());
    passes.extend(reordered.lines());
    passes.extend(uncurried.lines());
    path: Option<PathBuf>,
    qualified_labels: bool,
    rest: Vec<String>,
    root: Option<PathBuf>,
    seconds: u64,
    seeded: Option<std::collections::BTreeSet<String>>,
    seeded_whole: bool,
    seeds: Vec<String>,
    sorted.sort_by(|a, b| {
    std::fs::create_dir_all(&dumps)?;
    std::fs::create_dir_all(&o.work)?;
    std::fs::create_dir_all(dir).map_err(|e| format!("{}: {e}", dir.display()).into())
    std::fs::write(&names_file, out)?;
    std::fs::write(o.work.join("emit-summary.txt"), summary)?;
    std::fs::write(work.join("emit-names.tsv"), names)?;
    std::fs::write(work.join("emit-units.tsv"), units)?;
    std::path::absolute(&path)
    std::process::exit(2)
    std::process::exit(2)
    struct Imported {
    support: String,
    terms: Option<PathBuf>,
    text.lines()
    usage()
    use super::*;
    while let Some(a) = args.next() {
    while let Some(m) = todo.pop_front() {
    whole: bool,
    whole_failed: bool,
    whole_files: bool,
    widen: bool,
    work: PathBuf,
    work_given: bool,
    write_name_table(&o.work, &name_rows)?;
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
    } else {
    } else {
    } else {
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
#![forbid(unsafe_code)]
#[cfg(test)]
#[cfg(test)]
#[derive(Default)]
#[global_allocator]
) -> R<bool> {
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//!
//!
//!                                                          (--closure: and, by need, what
//!                                                          --work, the names of what was
//!                                                          committed)
//!                                                          DIR/emit-names.tsv
//!                                                          dropped are marked 'pruned' in
//!                                                          M's whole closure, or with --own
//!                                                          mention declare; README.md)
//!                                                          none left is removed; with
//!                                                          only what M's own file declares
//!                                                          the files those definitions
//!                                                          under TREE/src; a module with
//!                                                          writes DIR/residue/ (never
//!                    --first-order --names TSV DUMP...)    Agda's values of closed terms
//!                   [--seed NAME]...] MODULE...            run Agda, write DIR/dumps/M.dump:
//!   agda2antt dump --library LIB --work DIR [--own [--closure [--whole-files] [--again]]
//!   agda2antt emit --library LIB --out SRC DUMP...         write antt modules under SRC
//!   agda2antt port --library LIB --work DIR --out SRC MODULE...   both
//!   agda2antt prune --root TREE --antt BIN [--work DIR]   keep only admitted declarations
//!   agda2antt residue --root TREE --antt BIN [--work DIR]  antt report over TREE/src,
//!   agda2antt sample --library LIB [--work DIR] --out VALUES.json (--terms TERMS.json |
//! "src": every 'use' path that is written begins with that library's name.
//! --agda-flags "FLAGS" gives the flags the generated Agda modules are checked under (default:
//! agda2antt — translate an Agda library (elaborated, through Agda's reflection) into antt
//! generated antt module says, after the libraries' names, of how to regenerate it.
//! LIB is a library's .agda-lib file; --library is given once for every library that a root
//! module, or anything it imports, belongs to (Agda's built-in library needs none).
//! surface modules. The tool was built for Agda's cubical library. See
//! The folder above SRC, which is TREE, holds the antt-project.json that lists SRC as a library's
//! tools/agda2antt/README.md.
//! what a module that imports the cubical library needs). --header-note "TEXT" is what each
/// 'sample': the values Agda computes for a list of closed terms, written as VALUES.json; with
/// --first-order the list is made first, from the types in the dumps, and written beside it as
/// --library files and of the generated library's own file (under --work) into one, where Agda
/// A line for a log: at most 'n' characters of it, with a mark where it was cut.
/// After 'prune': the rows of WORK/emit-names.tsv (if the emission that made the tree wrote one
/// An option of an earlier version: say what to write instead and run nothing.
/// cannot be made absolute is refused.
/// constructors (a numeral, a list) is nested as deep as it is long: on the main thread's 8 MiB a
/// copies of the libraries under the work directory.
/// declaration is the block that WORK/emit-units.tsv names for it, found by its '-- @generated'
/// dumped a large library.
/// else '-'): README.md, "emit-names.tsv", says what each kind, state and tag means.
/// emit-units.tsv: for the same names in the same order, the antt module and the spelling of
/// emitter gave an antt name, tab-separated, no header: the Agda qualified name, the antt module,
/// ends an entry at a line end and cuts it at two dashes followed by white space (a dollar sign
/// exported name fits. A name that fits by its spelling need not lead there.
/// How many lines of an emitted module hold '{-' outside a line comment (see its use in 'emit').
/// if it is listed (a constructor 'D.c' and a field 'R.f' are), else the longest listed name
/// is no table.
/// is written doubled there, Agda::libraries_file).
/// line in the module's file under ROOT/src. Returns how many rows it turned, None where there
/// Makes the value 'path' of 'option' absolute, against the current directory when it is
/// numeral of 3,000 ended the run with "has overflowed its stack". So the work is done on a thread
/// One file of an '--own' run: what its dump holds and what other dumps ask of it.
/// Prints what is wrong with the command line, then the usage; runs nothing.
/// project file that is missing or names no such library is then told at once, and not after Agda has
/// Refuses a path that Agda's libraries file cannot hold: agda2antt writes the paths of the
/// relative (the file need not exist yet). Agda runs in the work directory, so a path that
/// tab, a space or a line break in it would break a reader of the table, so it is an error.
/// TERMS.json (src/sample.rs; README.md, "The name table and the value sampler"). Agda runs on
/// that it lies under; the parts that anonymous modules add ('_') do not count. None where no
/// the antt identifier, the kind, what became of its declaration, the rewritings the declaration
/// The antt library that 'emit' and 'port' write modules into. They ask for it before they do anything else: a
/// the declaration that holds the name, which is what 'prune' keeps or drops. A name with a
/// The exported name of 'file' to start from for the name 'text' of that file: the name itself
/// The name table beside emit-summary.txt. emit-names.tsv: one line for each Agda name the
/// The passes and the printers recurse as deep as a term is nested, and a value written out in
/// there) whose declaration is no longer in the tree get 'pruned' for their state. A row's
/// went through (tags joined by commas, or '-'), and for a field how antt projects it ('.fun',
/// What emit-summary.txt says of a name whose module had to be guessed from its spelling.
/// What in 'text' Agda's reader of a libraries file would end or cut an entry at, if anything.
/// What tells one Agda name from another: its text, its index in its file, its file's hash.
/// What the driver reads from each --library file.
/// with more room, which is address space that is used only as far as it is needed.
const GUESSED: &str = "its module was guessed from its name";
fn absolute(option: &str, path: String) -> PathBuf {
fn bad_command_line(what: &str) -> ! {
fn block_comment_openers(text: &str) -> usize {
fn cut_in_libraries_file(text: &str) -> Option<&'static str> {
fn dump(o: &Opts, libraries: &[agda::AgdaLib], modules: &[String]) -> R<Vec<PathBuf>> {
fn emit(
fn fs_create(dir: &Path) -> R<()> {
fn gone(what: &str) -> ! {
fn in_libraries_file(option: &str, path: &Path) {
fn key(q: &syntax::QName) -> QNameKey {
fn main() -> ExitCode {
fn mark_pruned(work: &Path, root: &Path) -> R<Option<usize>> {
fn parse_args() -> Opts {
fn prim_root(agda: &Path) -> Option<PathBuf> {
fn read_libraries(o: &Opts) -> R<Vec<agda::AgdaLib>> {
fn run() -> ExitCode {
fn sample(o: &Opts, libraries: &[agda::AgdaLib]) -> R<bool> {
fn seed_for(file: &str, text: &str, exported: &[String]) -> Option<String> {
fn usage() -> ! {
fn write_name_table(work: &Path, rows: &[emit::NameRow]) -> R<()> {
fn written_into(o: &Opts) -> R<antt_library::AnttLibrary> {
mod agda;
mod antt;
mod antt_library;
mod command_line_tests {
mod copies;
mod dropped;
mod emit;
mod eta;
mod fixture_tests {
mod lift;
mod lifted;
mod names;
mod params;
mod passed;
mod residue;
mod sample;
mod sexp;
mod syntax;
mod tree;
mod uncurry;
mod users;
mod withs;
pub fn preview_line(s: &str, n: usize) -> String {
static GLOBAL: mimalloc::MiMalloc = mimalloc::MiMalloc;
struct Opts {
struct OwnFile {
type QNameKey = (String, u64, u64);
type R<T> = Result<T, Box<dyn std::error::Error>>;
use std::collections::BTreeSet;
use std::path::{Path, PathBuf};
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
