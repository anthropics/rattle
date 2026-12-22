


































































                        "loaded ({} of {} kernel items, admitted on trust; the others when they are asked for)",
                        && (declared.strip_prefix(d)).is_some_and(|rest| rest.starts_with('.')))
                        format!("left unopened, and now refused ({e:?}): the check starts over")
                        l.items, header.items
                    "all" => std::sync::Arc::clone(exports),
                    "antt: cache: {name}: left unopened, and now refused ({why}): the check starts over"
                    && !crate::artifact::is_not_looked_up(exports, spelling) =>
                    ),
                    _ => self.graph.view(j, exports, ""),
                    continue;
                    Err((_, e)) => {
                    false => "",
                    false => hash(&self.graph.view(j, exports, "")),
                    graph.was_opened(k, l.exports, done, (table, &globals));
                    loader,
                    Loading::of(graph, k, cache).of_the_source(&header.source),
                    Ok(l) => format!(
                    rest
                    rest.shows = shows.or(rest.shows);
                    true => "; or something in a directory that this check reads below it",
                    true => hash(exports),
                    || (matches!(row.kind, GlobalKind::Lifted)
                    }
                "its `--@ reaches` line rewritten in {:.1} ms ({} bytes)",
                "met a limit of this run, which ends it. The file is left as it is. If a check without the cache passes under the same limits, something in the cache directory is at fault, not necessarily this file: empty {}{}",
                && !a_row_was_found
                && !d.errors.iter().any(by_a_limit);
                && r.owner.is_some_and(then_a_part))
                &mut *opened_late,
                &mut globals,
                &mut row_index.borrow_mut(),
                &|of| graph.outside_view(of, done, builtins),
                (
                (!bodyless.is_empty()).then_some(&bodyless[..]),
                (e.at_a_limit() && !lasts(e.limit)) || e.cut_short == Some(CutShort::ByALimit)
                (k, &m.text.name, ranks[k], seen),
                (rest, header),
                ));
                ),
                .and_then(|(_, shows)| shows.clone());
                .any(listed)
                .as_deref_mut()
                .chain(self.refused.iter().map(String::as_str))
                .clone(),
                .expect("a check over parts goes by need");
                .filter(|(content, _)| *content == header.content)
                .get_or_init(|| match whole {
                .map(|(_, g)| g.site.file),
                .map_err(crate::artifact::Refused::PartWay)
                .map_or(path.display(), ReadFrom::display)
                .to_string(),
                _ => &row.name,
                also.push(j);
                continue;
                crate::artifact::Header::parse(&bytes).map(|header| Some((bytes, header)))
                crate::report::say(format_args!(
                crate::report::say(format_args!("antt: cache: {}: {said}", m.text.name));
                d == declared.as_str()
                Err((k, crate::artifact::Refused::NothingAdmitted(why))),
                Err((k, crate::artifact::Refused::NothingAdmitted(why))),
                Err(not_entered) => return (globals, Err(not_entered)),
                Err(not_entered) => return (globals, Err(not_entered)),
                false => header.sites_fit(&m.text.src),
                false => it.refused.push(d.name.clone()),
                FileId(k as u32 + 1),
                GlobalKind::Con { sort } => &table.get(sort).name,
                GlobalKind::Field { record, .. } => &table.get(record).name,
                globals,
                globals,
                graph.was_opened(j, exports, done, (table, &globals));
                header.intact(text)?;
                if (exports.whole || view != "all")
                layers[lib] = (1 + below.max().unwrap_or(0)).min(ABOVE_EVERY_MODULE - 1);
                let below = project.libraries[lib].deps.iter().map(|&d| layers[d]);
                let denoted = crate::artifact::Header::modules_denoted(interface.as_ref(), seen);
                let interface = leads.and_then(|(_, header)| header.interface_once());
                let leads = part.filter(|it| crate::carried::shows_a_module(it.1));
                let name = &m.text.name;
                let now = crate::artifact::spelled(self.table, self.globals, &t, spelling).hash();
                let part = m.file().and_then(CachedFile::whole);
                let said = match &opened {
                let seen = crate::artifact::Seen::Whole;
                let t = match view {
                let table_of = |of: &str| graph.outside_view(of, done, builtins);
                let to = (&mut *table, &mut *scope_globals, index);
                loader.enter_the_rows_left((k, &globals), to, &table_of)
                match self.reads_below {
                None => crate::artifact::TakenApart::of(text, header, shows),
                now == r.read.hash || a_steps && (r.read.hash, now) == (NAME_FREE, NAME_NOT_CARRIED)
                Ok(exports) => graph.was_opened(k, exports, done, (table, &globals)),
                Ok(l) => {
                open_where_it_leads!(loader, denoted);
                refreshing.elapsed().as_micros() as f64 / 1000.0,
                return (globals, Err(not_entered));
                return None;
                return Ok(());
                return Ok(l);
                scope_globals,
                self.cache_dir.display(),
                self.refused.push(declared.clone());
                Some(mut rest) => {
                table,
                true => it.skipped.push(d.clone()),
                true => Ok(()),
                w.bytes.len()
                }
                }
                }
                })
                };
                };
            "a file is held to a hash only in a check that holds a part"
            "antt: loading {}'s checked artifact {} {next}",
            "it could NOT be deleted ({e}): delete {} yourself, or run without the cache",
            "it could NOT be recorded source-only or removed ({e}), so every run that uses the cache will stop here the same way until the cache directory can be written — run without the cache meanwhile"
            "it has been deleted, re-run".to_string()
            "it lies in a directory that this check only reads, and it could NOT be recorded source-only in the cache directory ({e}), so every run over these directories will stop here the same way until the cache directory can be written or that file is made anew — run without the cache meanwhile"
            && (!whole || !now.in_part())
            && (h.part().is_some() || h.source() == m.source_hash)
            && let Some((lent, by)) = below::pack_below(&opts.cache_below, name, library)
            && now.kernel() == crate::artifact::kernel_id()
            && now.source() == source_hash
            && of == content
            && Some(now.content()) != judged
            &mut row_index.borrow_mut(),
            &|of| graph.outside_view(of, done, builtins),
            (!bodyless.is_empty()).then_some(&bodyless[..]),
            (&m.text.name, rank),
            (held.as_ref()).is_ok_and(|t| (!whole || t.whole) && t.waits().is_none())
            (None, None, None) => Err("it was read from nowhere".to_string()),
            (None, None, Some(path)) => file.rest_read(path).map(Some),
            (None, Some(bytes), _) => {
            (resolve.project().into_iter()).flat_map(|(p, _)| p.libraries.iter().enumerate())
            (self.graph.mods[j].artifact.as_ref()).filter(|f| f.head().part().is_some())
            (Some((j, exports)), Some((view, spelling)))
            (Some(_), ..) => Ok(None),
            (Some(w.bytes), how)
            (stated.holds(&globals, table, came).map(|()| l))
            )
            );
            );
            );
            );
            .and_then(|&j| Some((j, self.done.get(j)?.as_ref()?.as_ref().ok()?)));
            .and_then(|owner| self.graph.index.get(owner))
            .any(|t| t.starts_with(crate::carried::NOTHING))
            .chain(library.map(|lib| self.layers[lib]))
            .flatten()
            .is_some_and(|&j| self.graph.mods[j].is_part())
            .is_some_and(|w| w.starts_with(LOAD_REFUSED) || w.starts_with(LOADER_PANICKED))
            .iter()
            .map(std::sync::Arc::new);
            .max()
            .shown_by_file(content)
            .unwrap_or(1);
            // (a load by need wants no more of the bytes than `rest`)
            // (dependencies before dependents)
            // (if it is still kept from the module's turn; otherwise it is read from these bytes)
            // (nothing of it has been decoded)
            // (the job has held it to its checksum and its text)
            // (what counts as a module's name has no owner: "" asks whether the file was written over any part)
            // (what was kept whole was held to its checksum at the module's turn)
            _ => opts.has_records(),
            _ => self.holds_by_its_owners_file(r.by_ref()),
            _ if let Some(header) = fetched => Ok(Some((Vec::new(), header))),
            _ if m.written_at.get().is_some() => true,
            ahead: Default::default(),
            allow_holes: opts.allow_holes,
            asked_outside: Default::default(),
            block_uses: opts.for_a_report.then(Default::default),
            brought_as_path: Vec::new(),
            builtins,
            cache,
            cache_dir: cache.dir.clone(),
            came_upon: None,
            caught: Default::default(),
            checks: None,
            clippy::disallowed_methods,
            continue;
            continue;
            continue;
            continue;
            continue;
            counts_goals: false,
            covered: Vec::new(),
            crate::artifact::shallow_exports_hash(self.table, self.globals, t)
            crate::elab::Named::Item(field) => Some(field),
            crate::elab::Named::Variable(_) => None,
            crate::report::say(format_args!("antt: cache: {}: {said}", m.text.name));
            declarations,
            declarations,
            decls: Vec::new(),
            done,
            door: Default::default(),
            encode: opts.item_encoder,
            enter_given_tactics(&m.text, FileId(k as u32 + 1), table, scope_globals);
            Err(e) => format!("left unopened, and now refused ({e:?}): the check starts over"),
            Err(why) => return (globals, Err((k, why))),
            false => crate::artifact::Seen::Whole,
            false => Some((self.graph.mods[j].is_part()).then(|| crate::carried::NOTHING.into())),
            fault,
            felt_as_stated: None,
            fields_opened: None,
            file: FileId(0),
            FileId(k as u32 + 1),
            filled: Vec::new(),
            for (j, exports) in opened_late.tables.drain(..) {
            for lib in project.check_order() {
            for_a_print: false,
            format!(
            format!("panicked; {}", retired_words(&retired))
            free_names: Vec::new(),
            gather: Gather::Nothing,
            globals,
            globals,
            globals: t.globals,
            graph,
            graph.told.a_whole_load(l.items, nodes);
            group_is_built: false,
            group_reads: Vec::new(),
            groups: Vec::new(),
            hashed.is_none() || self.graph.over_parts,
            header,
            header_warnings: Vec::new(),
            height = height.max(stands & HIGHEST);
            height: vec![0; graph.mods.len()],
            holed_names,
            if !(self.skipped.iter().map(|d| d.name.as_str()))
            if !of_the_text {
            if !was_kept {
            if cache_debug {
            if cache_debug {
            if let Err(not_entered) = came {
            if rest.is_some() {
            if row.kernel != KernelRef::Unadmitted {
            in_a_trial: None,
            info: Vec::new(),
            instances: Vec::new(),
            instances_brought: 0,
            instances_pass: Vec::new(),
            instances_read: Default::default(),
            items,
            items,
            its.hash(ReadKind::Iface).is_some() && its.hash(r.kind).unwrap_or(NAME_FREE) == r.hash
            judging_a_probe: None,
            k,
            kept: Default::default(),
            kernel_prefix: format!("{module}."),
            key_prefix: key_prefix(opts),
            layer = layer.max(Some(stands >> (LAYER_AT - HEIGHT_AT)));
            layer: vec![1; graph.mods.len()],
            layers
            layers,
            let (text, header) = whole.expect("held just above");
            let by_a_limit = |e: &ElabError| {
            let came = $loader.enter_and_open(&mut globals, table, (Vec::new(), led_to), rows);
            let came = came.and_then(|()| {
            let came = loader.enter_and_open(&mut globals, table, (Vec::new(), vec![k]), rows);
            let came = table.came_since(&globals, before).into_iter();
            let declared = match row.kind {
            let file = (self.graph.mods[j].file()).filter(|_| self.content[j].is_some())?;
            let header = whole.expect("held just above").1;
            let how = format!(
            let index = &mut *row_index.borrow_mut();
            let index = &mut *row_index.borrow_mut();
            let its = its();
            let its = its();
            let led_to = graph.led_to($denoted);
            let listed = |d: &str| {
            let loader = loader
            let mut layers = vec![0u64; project.libraries.len()];
            let nodes = globals.terms().nodes_written() - nodes_before;
            let of_the_text = matches!(d.blame(), Blame::User | Blame::Others | Blame::Run)
            let opened = crate::artifact::open_by_need(
            let retired = retire_artifact(&self.path, &self.source_hash, &why, self.lies_below);
            let row = table.get(row);
            let rows = Some((&mut *scope_globals, &mut *index, &mut *opened_late));
            let rows = Some((&mut *scope_globals, index, &mut *opened_late));
            let shows = (graph.shown.borrow().get(&k))
            let Some(stated) = stated else {
            let taken = (its.hash(ReadKind::Scope)).or(its.hash(ReadKind::Iface));
            let why = "its checked file is not the one that an earlier run judged".to_string();
            let why = format!("RoundTrip({LOADER_PANICKED:?})");
            library_named,
            library_named.entry(library.name.clone()).or_insert(lib);
            lies_below: m.lies_below(),
            limit_felt: None,
            lists: Default::default(),
            loader.in_hand(Some(k), numbered(ranks[k]).after);
            loader.in_hand(Some(k), numbered(ranks[k]).after);
            loader.not_late(table, k);
            loader.open_a_part_late(table, k, graph.part_to_open(k, cache, ranks[k], true));
            loader: None,
            looked_at: Default::default(),
            match came {
            match crate::incr::reuse::is_plainly_skipped(d) && !reads_unknown.contains(&d.name) {
            match m.lacks_its_text() {
            match opened {
            match rest {
            matches!(i.kind, Projection | Label)
            may_cite: None,
            module: m.text.name.clone(),
            module: self.graph.mods[j].text.name.clone(),
            most_levels: 0,
            names_pass: Default::default(),
            next_binds: Default::default(),
            next_blocks_bind: Vec::new(),
            next_patterns_read: Vec::new(),
            next_rebinds: Vec::new(),
            next_walked: None,
            no_advice: false,
            None => file.whole().expect("just seen"),
            None => m.unread.is_some(),
            None => self.root,
            None,
            not_entered: None,
            not_read_back: 0,
            note_types: opts.record_info,
            notes,
            notes,
            Ok(l) => format!("loaded ({} kernel items, admitted on trust)", l.items),
            Ok(l) => l,
            open_refused: false,
            open_where_it_leads!(loader, rest.denotes(seen));
            opened_here: std::sync::Arc::new([]),
            opened_late: Default::default(),
            pack: None,
            path,
            path.display()
            pf.lent_by = Some(by);
            pf.pack.borrow_from(lent);
            prim: Some(t.prim),
            privacy: None,
            qualifiers_like_modules: Default::default(),
            question_met: None,
            r.kind == NameTaken && antt_text::names::Made::Clauses.above(r.name).is_some();
            rank: vec![0; graph.mods.len()],
            read: (m.cached_at.as_ref())
            reads_below: !graph.below.is_empty(),
            reads_missing: None,
            reason = "read when the check is over, for the editor's answers, which no cache record keeps"
            recorder: recorder_for(opts, Gather::Nothing),
            refused: Vec::new(),
            reported: Set::default(),
            rests_on: RestsOn::default(),
            return (
            return (
            return list.clone();
            return self.graph.mods.iter().any(DepModule::is_part);
            return Some(file.head().tables()[usize::from(whole)].clone());
            return Some(file.head().tables()[usize::from(whole)].clone());
            return Some(word.to_string());
            Road::Gathering(_) => false,
            Road::Named(_, told) if told.gather.get() != Gather::Nothing => named,
            root: resolve.project().and_then(|(_, root)| root),
            row_index,
            row_index: crate::incr::NameIndex::default(),
            rows.filter(|(_, g)| fields.contains(&g.kernel))
            scope_globals,
            scope_globals,
            sealed_as: None,
            self.cells[j][usize::from(whole)]
            self.module, self.read
            self.source_hash = source.to_string();
            shares: Default::default(),
            signatures.insert(site, shown);
            signatures: t.signatures,
            skipped: Vec::new(),
            skipped_on_reads_unknown: Default::default(),
            Some((bytes, header)) => (&bytes[..], header),
            Some((file, at)) => file.whole().is_none() && file.rest_read(at).is_err(),
            Some(name) => self.library_named.get(&name[..]).copied(),
            source_hash: m.source_hash.clone(),
            stands_here: Default::default(),
            table,
            table,
            table: t.table,
            tables: [table(false)?, table(true)?],
            tactic_calls: None,
            take_what_was_opened!();
            taken.is_some() == (r.hash == NAME_TAKEN)
            text,
            true => graph.view_wanted(k),
            true => self.table_hash(j, whole).map(Some),
            units: Vec::new(),
            unscoped_instances: Vec::new(),
            use crate::elab::InfoKind::{Label, Projection};
            walked: Vec::new(),
            whole.expect("held just above"),
            whole_types: opts.whole_types.map(crate::elab::HoverRoom::new),
            why = None;
            {
            {
            {
            || ((of_clauses || !matches!(r.kind, Scope | Iface | Body | NameTaken | RestsOn))
            || (r.kind == crate::records::ReadKind::ModuleNamed && then_a_part(""))
            }
            }
            }
            }
            }
            }
            }
            }
            }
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
            };
            };
            };
        !h.source_only() && of_this_text(h) && (h.part().is_some() || h.not_for(limits).is_none())
        !now.source_only()
        "kernel={build} natives={natives:?} holes={allow_holes} max_bytes={max_bytes} max_steps={max_steps} arena_nodes={nodes} arena_runs={runs} arena_interned={interned}{folds}{heads}{parts}{by}{added_natives}"
        "{} {}\n--@ kernel {}\n--@ source {}\n--@ why {}\n",
        #[expect(
        && !(named && opts.no_advice)
        && !at.lies_below()
        && !retires
        && (why.strip_prefix("RoundTrip(\""))
        && a_lower_step_answers_for(below, name)
        && let Some(lower) = below::read_below(below, name, head_alone, allow_holes)
        && match road {
        && write_marker(path, source_hash, why).is_ok()
        &mut crate::by_need::OpenedLate,
        &mut self,
        &mut Vec<usize>,
        &self,
        (!it.skipped.is_empty() || !it.refused.is_empty()).then_some(it)
        ($loader:expr, $denoted:expr) => {
        () => {
        (allow_holes, steps_last): (bool, bool),
        (given_tactic_site(&m.text, n, file), shown)
        (globals, loaded)
        (hashed.is_some() && self.of_a_part(r))
        (layer.min(ABOVE_EVERY_MODULE - 1) << (LAYER_AT - HEIGHT_AT)) | height.min(HIGHEST)
        (r.owner.and_then(|owner| self.graph.index.get(owner)))
        (r.owner.and_then(|owner| self.shows_of(owner))).is_some_and(|shows| held_by(&shows, r))
        (resolutions.iter().map(|r| r.site.file)).collect();
        (self.graph.index.get(module)).is_some_and(|&j| self.content[j].is_some())
        (self.height[k] > 0).then_some(self.rank[k])
        (stands << HEIGHT_AT) | (hash & ((1 << HEIGHT_AT) - 1))
        )
        ));
        ),
        ),
        ),
        );
        );
        );
        );
        )]
        .and_then(|()| crate::atomic_write::write_atomic(path, &w.bytes))
        .and_then(|bytes| crate::artifact::Header::parse(&bytes).ok());
        .collect();
        .filter(|_| loader.is_some() && wanted.len() > 1);
        .filter(|i| {
        .filter_map(|i| match i.names.first()?.of {
        .flatten();
        .ok()
        .then(|| token::lex_with(&m.src, guests).ok())
        // (`key_context`'s `types=` holds `note_types`, and a group whose types are recorded saves no record)
        // (a `use` line that nothing uses counts for nothing here: to take it off moves no number)
        // (a checked file has it in the hash of its source: `DepGraph::kernel`)
        // (a file another process removed meanwhile is as good as removed)
        // (a part leaves them out with the body)
        // (a part states no hash of its module's table: a word stands there, which a file of a module above the part states in its turn)
        // (a row or an item of that name in the owner's file means that the name is taken)
        // (an item that rests on no axiom has no entry of this kind)
        // (What counts as a module's name, which only the display asks, goes by the modules that the session holds and the items that they
        // (what its head states with no body: its axioms, which its report has had since its own turn. They were read then,
        // (what was looked for and not found is shown by no entry)
        // a group of which types are recorded has no record
        // A limit of the session's (a full term arena) says nothing against the file
        // a record holds goals and notes as they were shown. (A checked file holds notes alone, which are true in either form, and no count goes by it.)
        // a refusal that is kept holds what these ask for
        // An address of this thread, no plain setting. A run with less stack can take a record that it could not have made: a known fault
        // antt-text's, unless a test puts a wrong one in its place
        // be any file loaded before it, or the project's own size. So nothing is
        // brought. A session over parts holds fewer than the step that wrote the file: of what that step reached, only what is carried.)
        // BY NEED: its rows and its data declarations; the rest when it is asked for. No group of the kernel's is
        // from the same bytes; if they cannot be read now, the load refuses whatever has no body)
        // here or by a job, and let go once the module is loaded.)
        // in `key_context`, of the modules in which it acts
        // in the key of a group with a hole (`Elaborating::key_of`); a file's goals say whether they were only counted
        // it acts only in such a group
        // it decides what is taken from below, which counts as what lies below does
        // It is read only where a module's report is complete ([`ModuleReport::not_accepted`])
        // It is told what has happened, between two modules, and gives nothing back
        // It says which modules are opened. It should not change what a group elaborates to, though a run that leaves modules unopened gives its items other numbers
        // nothing of it goes into the cache
        // on hashes so. (The caller withdraws what a refused load brought.)
        // opened: what its types need of lower modules enters too, and stays.
        // retired, and the line says how to tell.
        // that happened to be loading when it was reached: what filled the arena may
        // that; no type does
        // the file in which it acts has no records
        // the list is made of the text, and is in no group's record; a file says whether it has one
        // the parameter of that name stands for it
        // THE RULE of [`crate::carried`]: a lower step's file for which its step stated a hash is taken only where all that its items rest
        // These five say where saved results lie and which are read or written. They should change how a result is reached and never the result. Tests hold
        // what the module's own turn left out, since it reads more than the file's head. (The rest of the file is read
        // What they answer is in the reads
        // who does the work shows in nothing that is kept
        after: first,
        ahead.forgets(true);
        ahead.wanted(files.collect(), true);
        allow_holes: _,
        arena,
        assert!(
        axioms: _,
        bool,
        by_statement: _,
        cache: _,
        cache_below: _,
        carry: _,
        computed_types: _,
        crate::artifact::FORMAT,
        crate::artifact::kernel_id(),
        crate::artifact::SOURCE_ONLY_MARK,
        crate::incr::Recorder::default()
        crate::incr::Recorder::default()
        crate::incr::Recorder::enabled()
        crate::incr::Recorder::enabled()
        crate::incr::reuse::PackFile::open(cache.records_path_of(name), name, library);
        crate::report::say(format_args!(
        declared_signatures(&m.src, &toks, &cst, m.file, false)
        decls: &[DeclReport],
        done[k] = Some(Ok(std::sync::Arc::new(exports)));
        Elaborating {
        else {
        enter_given_tactic(text, n, supplied, t, file, table, scope_globals);
        enter_given_tactics(&m.text, FileId(k as u32 + 1), table, scope_globals);
        Err(_) => Retired::Stuck(first),
        Err(e) => (None, format!("its `--@ reaches` line NOT rewritten: {e}")),
        Err(e) => format!(
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => Retired::Removed,
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => {
        false => crate::artifact::sha256(format!("{names:?} {added:?}").as_bytes()),
        false => format!(" parts={parts_of_the_goal:?}"),
        false => ModuleOrigin::Artifact {
        fault: TestFault,
        first,
        folds,
        for &row in rows {
        for (lib, library) in
        for (site, shown) in given_tactics_shown(m, file, &table.home.mounts) {
        for d in decls.iter().filter(|d| !is_filed(d, allow_holes)) {
        for stands in imports {
        for_a_report: _,
        format!("{:?}", (it.name(), it.requires(), computes, ships))
        globals = back;
        globals.begin_group();
        globals.set_unfold_rank(numbered(ranks[k]).after);
        h.kernel() == crate::artifact::kernel_id()
        hashed: Option<&below::Stated>,
        heads,
        held_under(shows, its, r)
        if !led_into.contains(&file) {
        if cache_debug {
        if done[k].is_some() {
        if let Err(why) = held {
        if let Ok(l) = &loaded {
        if let Some((loader, rest)) = loader.as_deref_mut().zip(rest) {
        if let Some((loader, rest)) = loader.as_deref_mut().zip(rest.as_ref()) {
        if let Some((of, list)) = self.graph.shown.borrow().get(&j)
        if let Some(file) =
        if let Some(word) = unread.and_then(standing::Unread::table_of_a_part) {
        if m.is_built() {
        if m.is_part() {
        if r.kind == crate::records::ReadKind::ModuleNamed {
        if self.source_hash.is_empty() {
        if why.is_some()
        implicits_shown: _,
        interfaces: _,
        interned,
        item_encoder: _,
        keeps_files: _,
        keeps_records: _,
        kernel,
        kind => its().hash(kind) == Some(r.hash),
        last: first | ((1 << PLACE_BITS) - 1),
        led_into.extend(
        let (back, loaded) = load_on_trust(
        let (fetched, rest) = fetched.unzip();
        let (globals, loaded) = crate::artifact::load(
        let (m, file) = (&graph.mods[k], FileId(k as u32 + 1));
        let (mut layer, mut height) = (library.map(|lib| self.layers[lib]), 0);
        let a_row_was_found = r.kind == Named && ![NAME_FREE, NAME_NOT_CARRIED].contains(&r.hash);
        let at_hand = |held: &&crate::scope::Loaded| {
        let before = table.items_so_far(&globals);
        let bodyless: Vec<String> = rows.iter().map(|d| d.name.clone()).collect();
        let computes = it.scalar().map(|it| (it.sort(), it.ops()));
        let content = self.content[j].as_ref()?;
        let covered = Covered::among(file.head().passes());
        let declared = declared_signatures(&m.text.src, &toks, &cst, file, false);
        let exports = graph.supplied(k, l.exports, covered, done, (table, &globals));
        let exports = held.as_ref().ok()?;
        let fetched = ahead.and_then(|it| it.take(&k)?);
        let fetched = fetched.and_then(|it| it.under(&graph.file_to_open(k)?.head));
        let files = shut.filter_map(|&k| Some((k, graph.file_to_open(k)?)));
        let hash = u64::from_str_radix(&name["sha256:".len()..][..12], 16).expect("hex");
        let hash = |t: &crate::scope::ModuleExports| {
        let held = (r.owner.as_deref())
        let held = whole.map_err(String::clone).and_then(|(text, header)| {
        let its = || self.0.get_or_insert_with(|| (of, shows.under(r.name))).1;
        let j = self.graph.index.get(owner);
        let kept = graph.kept_whole.borrow_mut().remove(&k);
        let l = match loaded {
        let lasts = |limit| steps_last && matches!(limit, Some(Limit::Steps | Limit::Toil));
        let layers: Vec<u64> = resolve.project().map_or_else(Vec::new, |(project, _)| {
        let library = library.map_or(self.root, |name| self.library_named.get(name).copied());
        let library = match &m.text.library {
        let list = self.graph.mods[j]
        let loaded = loaded.and_then(|l| {
        let lost = |m: &DepModule| match m.file().zip(m.cached_at.as_ref()) {
        let m = &graph.mods[k];
        let m = &graph.mods[k];
        let m = &graph.mods[k];
        let m = j.map(|&j| &self.graph.mods[j]);
        let mname = table.home.mounts.in_a_mark(&m.text.name);
        let module = mounts.in_a_mark(&m.text.name);
        let mut it = InPart {
        let mut library_named: crate::hash::TextMap<String, usize> = Default::default();
        let name = crate::artifact::sha256(name.as_bytes());
        let next = if unwinding.is::<antt_terms::store::ResourceLimitExceeded>() {
        let nodes_before = globals.terms().nodes_written();
        let now = header.head();
        let of = (r.name.as_ptr(), r.name.len(), place);
        let of_clauses =
        let Ok((toks, cst)) = parse_module(&m.text.src, token::Guests::new(&plugins, stack)) else {
        let options = crate::tactic::options_shown(t.code.options());
        let path = m.place(cache);
        let rank = graph.ranks.as_ref().expect("the checking loop has begun")[k];
        let read = match (file.whole(), kept, &m.cached_at) {
        let rest = loader.is_some().then(|| {
        let rows = file.head().without_bodies(&m.text.src).unwrap_or_default();
        let rows = table.rows();
        let said = match &loaded {
        let seen = match opens_late {
        let ships = (it.module(), it.children());
        let shown = format!("({module}) {written}{options}: {}", t.code.summary());
        let shut = wanted.iter().filter(|k| done[**k].is_none());
        let Some(file) = m.file() else {
        let Some(held) = (self.done.get(j)?.as_ref()).filter(|held| held.is_err() || at_hand(held))
        let table = |whole: bool| match views[usize::from(whole)] {
        let unread = self.graph.mods[j].unread.as_deref();
        let was_kept = kept.is_some();
        let whole = read.as_ref().map(|read| match read {
        let why = "its `--@ reaches` line NOT rewritten: the header could not be re-parsed";
        let written = crate::tactic::shapes_shown(t.code.shapes(), &t.name);
        limits,
        line.tables
        list
        lists_tactics: _,
        Loading {
        Loading::of(graph, k, cache).unwound(&*unwinding);
        match (held, r.read.name.split_once(' ')) {
        max_bytes,
        max_steps,
        module: &str,
        mut self,
        natives,
        no_advice: _,
        nodes,
        normal_form_of: _,
        Ok(()) => "it has been deleted, re-run".to_string(),
        Ok(()) => Retired::Removed,
        Ok(()) => {
        Option<&mut crate::by_need::Loader>,
        opts: &CheckOptions,
        parts_of_the_goal,
        passes: _,
        pf.prefix_without_the_flag = Some(key_prefix_under(opts, false));
        place: usize,
        places: _,
        progress: _,
        r: crate::artifact::ReadRef<'_>,
        r: crate::artifact::ReadRef<'_>,
        ReadKind::Named => its().hash(r.kind).unwrap_or(NAME_FREE) == r.hash,
        ReadKind::NameTaken => {
        ReadKind::RestsOn => {
        ReadKind::Standing => shows.stand(r.name),
        reads_unknown: &crate::hash::TextSet<String>,
        record_info: _,
        Retired::Marked => "it is now recorded source-only — re-run".to_string(),
        Retired::Removed => "it has been removed from the cache — re-run".to_string(),
        Retired::StaysBelow(e) => format!(
        Retired::Stuck(e) => format!(
        return (false, false);
        return (None, why.to_string());
        return lower;
        return Retired::Marked;
        return Retired::StaysBelow(first);
        return;
        rows: &[GlobalId],
        runs,
        self
        self
        self.0 = self.0.filter(|(was, _)| *was == of);
        self.content[j].as_ref()?;
        self.graph.keeps_the_list(j, content, list.clone());
        self.has_file(owner) && self.shows_of(owner).is_none() && m.is_some_and(lost)
        self.height.resize(modules, 0);
        self.height[k] = 1 + (graph.imports_used(k).map(|i| self.height[i]).max()).unwrap_or(0);
        self.layer.resize(modules, 1);
        self.layer[k] = (graph.imports_used(k).map(|i| self.layer[i]))
        self.rank.resize(modules, 0);
        self.rank[k]
        self.rank[k] = Self::number(&m.text.name, Self::stands(self.layer[k], self.height[k]));
        self.shows(*self.graph.index.get(owner)?)
        self.table_hash(*self.graph.index.get(module)?, whole)
        Self::stands(layer.unwrap_or(1), height + 1)
        session_wanted: _,
        shows: &'s crate::artifact::Shown,
        shows_goals: _,
        signatures.absorb(declared.map_values(|_, s| format!("({mname}) {s}")));
        Some(
        Some(crate::artifact::SeenLine {
        source_hash,
        stack: _,
        std::panic::resume_unwind(unwinding)
        t: EntryTables,
        table.end_group(&mut globals, loaded.is_ok(), true);
        table.items_are(Some(k));
        table: &Table,
        take_what_was_opened!();
        then_a_part: &dyn Fn(&str) -> bool,
        toks.and_then(|toks| Some((parse::parse(&m.src, &toks, guests.stack).ok()?, toks)));
        true => ModuleOrigin::ArtifactInPart {
        true => String::new(),
        true => String::new(),
        types_within: _,
        UnfoldRanks {
        use crate::records::ReadKind::{Body, Iface, NameTaken, Named, RestsOn, Scope};
        use crate::records::{NAME_FREE, NAME_NOT_CARRIED};
        use crate::records::{NAME_FREE, NAME_NOT_CARRIED};
        whole_types: _,
        why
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
        } else {
        })
        })
        })
        });
        });
        });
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
        };
        };
        };
        };
        };
        };
        };
    !a_file_was_written_since(path, source_hash, judged, false)
    (above_stale || no_file || again[k], no_file)
    (at, read)
    (globals, Ok(()))
    (graph, limits): (&DepGraph, &antt_terms::store::Limits),
    (lines.into_iter()).any(|line| {
    (mut loader, opened_late, also, opens_late): (
    (opts.keeps_records)(&m.text.name, named || m.artifact_found())
    (pf, why)
    (resolutions, info, table): (&[Resolution], &[Info], &Table),
    (text, header): (&[u8], &crate::artifact::Header),
    )
    )
    ) -> bool {
    ) -> bool {
    ) -> Elaborating {
    ) -> InPart {
    ) -> Option<InPart> {
    ),
    .into_bytes()
    // (a cache's own directory into which nothing has been saved yet need not be there)
    // (a part is of no text)
    // (a session that records all hover types — the editor's, `antt info`'s — keeps no records of
    // (in the list's order, by which their modules are checked)
    // (the file may have been read below a cache's own directory into which nothing has been saved yet)
    // (the modules to whose tables the rows of a table lead, and what those of a plug-in import, are opened before it)
    // (what an opening needed has been opened with it)
    // [`EntryFile::gather`] is not `Nothing`)
    // the file: a record would carry no hover entries to reproduce; nor does one whose
    /// ([`check_entry_file`]) or a module another front end submits group by group
    /// (`then_a_part("")`: the file's mark, [`crate::artifact::Stated::over_parts`]).
    /// (session/entry.rs). `module`: its name, the prefix of its kernel names.
    /// (the loop has not come to it, or it was stopped).
    /// [`Self::stands`] of a module of `library`, by that of the imports that count.
    /// [`Self::table_hash`] of the module named `module`.
    /// [`SoFar::shows`] of the module named `owner`.
    /// `cells`. If the loop left it unopened: what the head of its file states. `None` for a module with no table
    /// `pub` ones. If the session holds the module: computed on first use from its table in `done`, and remembered in
    /// `shows`: the list of the owner at `place` among the file's names.
    /// `steps_last`: a refusal at the step limit counts as lasting, since a task's steps go by the texts. `reads_unknown`: [`Elaborating::skipped_on_reads_unknown`].
    /// `unwinding` has come out of the load. It ends the run: the caller hands it on.
    /// a module's name.
    /// a source-only marker stands in its place
    /// and every run makes the module anew.
    /// first asked for, of a loaded module or of one whose list was let go.
    /// for something that says nothing lasting of the text: a limit of the run (the ceiling of a tactic's call is none), or a fault of antt's own; and where one stands in by its signature and cannot be filed, as with a probe.
    /// it (the marker's error): the next run will meet the same file
    /// line for it says so), whatever it is now, and it is no read of a row, a type, a body, a member, the axioms under an item, or a name that the part showed. No item's typing hangs on
    /// name), which a step that saw a part and one that sees the whole answer differently, both honestly.
    /// neither: the next run will meet the same file (the first error, the marker's)
    /// no marker could be written, but the file is gone: the next run elaborates from source
    /// Of a module that was not read, the file says which source it is of.
    /// Of a module whose declarations ended as `decls` say. `None`: all are filed; or the module is to have no such file. That is so where a declaration was not admitted
    /// OVER A PART: the file is `hashed` ([`DepGraph::stated`]), and the read is of a module that came as a part. The hash of what
    /// part's word for both views, consumed or not: so whoever judges the file later knows that it was written over a part. For a view that was consumed it is the word on the part's `exports` line.)
    /// Puts on the list of the refused each of `rows`, the module's own rows, that stands for nothing in the kernel and belongs to no declaration that is listed yet.
    /// rows, all rows). `None`: the module has no file in this run, or no table. (Of a module that came as a part the line has the
    /// So a read on which an item's typing hangs is skipped only where its owner is a part in this run. Then the check holds a part,
    /// So the file states all that its rows lack ([`crate::artifact::Stated::states_what_its_rows_lack`], which has the rule),
    /// so the hash is made again of all that enters.
    /// such a read: it goes by the whole of the module (that its table lacks a name, the order of its definitions, who shares a constructor's
    /// the file lies below the cache, where it stays, and no marker could be written in the cache's own directory to hide
    /// the file that was read, which may lie below the cache's own directory
    /// the file's items rest on stands in its place ([`crate::carried`], THE RULE).
    /// The graph has `modules` modules now: some have entered since the loop began.
    /// The hash of module `j`'s table ([`crate::artifact::shallow_exports_hash`]), of all its rows (`whole`) or of the
    /// The high bits of a number.
    /// The line of a cached file for module `j`, whose table the file's module consumed in these `views` (the `pub`
    /// The loop has come to the module `k`, after all that it imports, and its edges are settled: its number.
    /// The number of the module `k`, if the loop has come to it.
    /// The state an ENTRY's declaration groups are admitted into: the file a check names
    /// valid: as the run wrote it, as it was kept when the module was left unopened, or read from the file when
    /// WHAT COUNTS AS A MODULE'S NAME, which only the display asks, for a lower step's file whose module reached a part where it was written
    /// What module `j` shows its readers ([`crate::artifact::shows`]), if it has a file that this run wrote or found
    /// what the owner's file shows. `a_steps`: it is of a lower step's file, and that step answers for a name that it did not find where this run has a part that lacks rows.
    /// where the cache's own directory has the module's file
    /// Whether the [`crate::records::ReadKind::Named`] read `r` reads now as it did: by its owner's table if the session holds it, else by
    /// whether the check reads directories below the cache's own
    /// Whether the module named `module` has a file that this run wrote or found valid.
    /// Whether the read `r` is of a module of which the session has a part alone; or, in a session that holds a part, asks what counts as
    /// Whether the read `r` reads now as it did, by what its owner's file shows.
    /// Whether the read `r`, which a checked file lists, is not asked. There are three cases.
    /// Whether what `owner` shows cannot be had because another run has written its file anew since this one loaded or wrote it, or since its line was made.
    /// WRITTEN OVER A PART: the read is of a module that was a part where the file, a lower step's, was written (`then_a_part`: the file's
    again: &mut [bool],
    again[k] = !above_stale && !no_file && m.file_states_a_refusal();
    allow_holes: bool,
    antt_text::binary::Numbering {
    below.holders(name).next().is_some() && below::Stated::of(below, name, "").is_some()
    below: &Lower,
    builtins: &Builtins,
    builtins: &Builtins,
    bytes: &[u8],
    cache: &Cache,
    cache: &Cache,
    cache: &Cache,
    cache: &Cache,
    cache_debug: bool,
    cache_dir: std::path::PathBuf,
    crate::atomic_write::write_atomic(path, marker_text(source_hash, why).as_bytes())
    declarations: usize,
    done: &[Option<crate::scope::Loaded>],
    done: &mut [Option<crate::scope::Loaded>],
    file: FileId,
    file: FileId,
    file: FileId,
    fn shows(&self, j: usize) -> Option<std::sync::Arc<crate::artifact::Shown>> {
    fn stands(layer: u64, height: u64) -> u64 {
    fn table_hash(&self, j: usize, whole: bool) -> Option<String> {
    for &k in loaded {
    for &k in wanted {
    for (n, (supplied, t)) in given.enumerate() {
    format!(
    format!(
    given.enumerate().map(move |(n, t)| {
    Globals,
    globals: Globals,
    graph: &DepGraph,
    graph: &DepGraph,
    graph: &DepGraph,
    h.source_only()
    head_alone: bool,
    held_under(shows, || shows.under(r.name), r)
    helps.any(|help| help.runs > 0 && help.line.is_none())
    holed_names: Option<&[String]>,
    if !fields.is_empty() {
    if let Some(ahead) = ahead {
    if lies_below {
    if loaded.is_empty() {
    if m.unread.is_some() {
    if opts.allow_holes {
    if opts.cache.is_some() && opts.has_records() && gather == Gather::Nothing {
    if opts.cache.is_some() {
    if over_parts
    in_part: bool,
    items: usize,
    its: impl FnOnce() -> crate::artifact::ShownUnder<'s>,
    judged: Option<&str>,
    judged: Option<&str>,
    k: usize,
    k: usize,
    key_prefix_under(opts, opts.allow_holes)
    let (all, names) = (natives.registry(), natives.registry().names());
    let (at, read) = below::read_first(cache, below, name, head_alone, allow_holes);
    let (mut pf, mut why) =
    let (site, home) = (given_tactic_site(text, n, file), format!("{}.", text.name));
    let above_stale = graph.imports(k).any(|i| stale[i] && !again[i]);
    let added = Vec::from_iter(all.filter(|it| !it.1.comes_with_antt()).map(said));
    let added_natives = added_natives(*natives);
    let ahead = (graph.for_turns.as_ref().map(|it| &it.openings))
    let all = names.iter().filter_map(|name| all.get(name));
    let antt_terms::store::Limits {
    let antt_terms::syntax::ArenaCapacity {
    let at = text.src.len() as u32 + 1 + n as u32;
    let build = crate::artifact::kernel_id();
    let by = kernel.map_or(String::new(), |it| format!(" by={:?}", it.name));
    let by = supplied.by.as_deref().unwrap_or_default();
    let CheckOptions {
    let code = std::sync::Arc::clone(&t.code);
    let Err(first) = folder.and_then(|()| write_marker(path, source_hash, why)) else {
    let fields: crate::hash::Set<KernelRef> = (info.iter())
    let first = u128::from(rank) << PLACE_BITS;
    let folder = path.parent().map_or(Ok(()), std::fs::create_dir_all);
    let folds = folds.map_or("", |_| " folds");
    let given = (text.plugin.iter()).flat_map(|s| s.tactics.iter().map(move |t| (s, t)));
    let given = m.text.plugin.iter().flat_map(|s| &s.tactics);
    let head = m.artifact.as_ref().map(CachedFile::head);
    let heads = heads.map_or("", |_| " heads");
    let identity = format!("{by}\0{}", supplied.identity);
    let is_a_text = (m.plugin.as_ref()).is_none_or(|it| it.built.is_none());
    let lies_there = std::fs::read(path)
    let loading = std::panic::AssertUnwindSafe(|| {
    let m = &graph.mods[k];
    let m = &graph.mods[k];
    let mut helps = decls.iter().filter_map(|d| d.unfolding_help.as_deref());
    let mut led_into: crate::hash::Set<FileId> =
    let named = road.named() == Some(&m.text.name);
    let no_file = !head.is_some_and(serves);
    let of_this_text = |h: crate::artifact::Head<'_>| {
    let parsed =
    let parts = match parts_of_the_goal.is_empty() {
    let plugins = resolve.plugins();
    let raw = is_a_text
    let refreshing = std::time::Instant::now();
    let retires = matches!(&read, Ok(file) if retires_a_file_that_failed_to_load(file.head()));
    let said = |(_, it): (_, antt_terms::native::ExtensionRef)| {
    let serves = |h: crate::artifact::Head<'_>| {
    let Some(w) = crate::artifact::refreshed(bytes, reaches) else {
    let span = Span { start: at, end: at };
    let toks = raw.and_then(|raw| layout::layout(&m.src, raw).ok());
    let why = h.why();
    library: &str,
    lies_below: bool,
    lies_below: bool,
    lies_there.is_some_and(|header| {
    lines: impl IntoIterator<Item = &'l crate::artifact::SeenLine>,
    loaded: &[usize],
    m: &'m DepModule,
    macro_rules! open_where_it_leads {
    macro_rules! take_what_was_opened {
    Marked,
    match (path.parent().map_or(Ok(()), std::fs::create_dir_all))
    match added.is_empty() {
    match in_part {
    match r.kind {
    match removed {
    match retired {
    match std::fs::remove_file(path) {
    module: String,
    mounts: &'m antt_text::show::Mounts,
    mut globals: Globals,
    n: usize,
    name: &str,
    name: &str,
    notes: Vec<crate::artifact::NotedDecl>,
    Option<((*const u8, usize, usize), crate::artifact::ShownUnder<'s>)>,
    opts: &CheckOptions,
    over_parts: bool,
    parsed.map_or_else(Map::default, |(cst, toks)| {
    path: &std::path::Path,
    path: &std::path::Path,
    path: &std::path::Path,
    path: &std::path::Path,
    path: &std::path::Path,
    path: std::path::PathBuf,
    pub(crate) fn of_the_source(mut self, source: &str) -> Loading {
    pub(crate) fn unwound(&self, unwinding: &(dyn std::any::Any + Send)) {
    pub(super) fn come_to(&mut self, graph: &DepGraph, k: usize) -> u64 {
    pub(super) fn for_entry(
    pub(super) fn has_file(&self, module: &str) -> bool {
    pub(super) fn holds(
    pub(super) fn holds_by_its_owners_file(&self, r: crate::artifact::ReadRef<'_>) -> bool {
    pub(super) fn line(&self, j: usize, views: [bool; 2]) -> Option<crate::artifact::SeenLine> {
    pub(super) fn lost_the_file_of(&self, owner: &str) -> bool {
    pub(super) fn make_room(&mut self, modules: usize) {
    pub(super) fn new(graph: &DepGraph, resolve: &Resolve<'_>) -> UnfoldRanks {
    pub(super) fn not_asked(
    pub(super) fn number(name: &str, stands: u64) -> u64 {
    pub(super) fn of(
    pub(super) fn of(&self, k: usize) -> Option<u64> {
    pub(super) fn of(graph: &DepGraph, k: usize, cache: &Cache) -> Loading {
    pub(super) fn of_a_part(&self, r: crate::artifact::ReadRef<'_>) -> bool {
    pub(super) fn over(&self, library: Option<&str>, imports: impl Iterator<Item = u64>) -> u64 {
    pub(super) fn says_as_read(&self, r: &crate::artifact::OwnedRead, a_steps: bool) -> bool {
    pub(super) fn shows_of(&self, owner: &str) -> Option<std::sync::Arc<crate::artifact::Shown>> {
    pub(super) fn table_of(&self, module: &str, whole: bool) -> Option<String> {
    pub(super) fn with_the_rows_that_nothing_names(
    r: crate::artifact::ReadRef<'_>,
    ranks: &[u64],
    reaches: &[String],
    read: String,
    reads_below: bool,
    Removed,
    resolve: &mut Resolve<'_>,
    Result<crate::artifact::Loaded, crate::artifact::Refused>,
    row_index: &std::cell::RefCell<crate::incr::NameIndex>,
    row_index: &std::cell::RefCell<crate::incr::NameIndex>,
    scope_globals: &mut GlobalTable,
    scope_globals: &mut GlobalTable,
    scope_globals: &mut GlobalTable,
    scope_globals: &mut GlobalTable,
    shows: &'s crate::artifact::Shown,
    signatures: &mut Map<Site, String>,
    Site { file, span }
    source_hash: &str,
    source_hash: &str,
    source_hash: &str,
    source_hash: &str,
    source_hash: String,
    stack: antt_terms::StackBudget,
    stale: &[bool],
    stated: Option<&below::Stated>,
    StaysBelow(std::io::Error),
    std::panic::catch_unwind(loading).unwrap_or_else(|unwinding| {
    Stuck(std::io::Error),
    supplied: &crate::plugin::Supplied,
    t: &crate::plugin::NamedTactic,
    table.enter_tactic(scope_globals, &t.name, code, identity, site, &home)
    table: &mut Table,
    table: &mut Table,
    table: &mut Table,
    table: &mut Table,
    text: &ModuleText,
    text: &ModuleText,
    use crate::records::{NAME_FREE, NAME_TAKEN, ReadKind};
    wanted: &[usize],
    whole: bool,
    why: &str,
    why: &str,
    why: &str,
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
    } = crate::artifact::arena_asked_for(*arena);
    } = limits;
    } = opts;
    } else {
    } else {
    })
    })
    })
    })
    })
    });
    };
    };
    };
    };
    };
    };
#[allow(clippy::too_many_arguments)]
#[allow(clippy::too_many_arguments)]
#[derive(Debug)]
#[derive(Default)]
#[must_use]
) -> (
) -> (bool, bool) {
) -> (crate::incr::reuse::PackFile, Option<String>) {
) -> (Globals, Result<(), (usize, crate::artifact::Refused)>) {
) -> (Option<Vec<u8>>, String) {
) -> (ReadFrom, Result<CachedFile, Result<String, std::io::Error>>) {
) -> bool {
) -> bool {
) -> bool {
) -> bool {
) -> crate::ast::GlobalId {
) -> impl Iterator<Item = (Site, String)> + 'm {
) -> ModuleOrigin {
) -> Retired {
) -> std::io::Result<()> {
) {
) {
) {
);
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! Cached files: their keys and markers, what they are judged by, and loading them.
///
///
///
///
///
/// ([`write_marker`]); failing that (a full disk, a name too long for a temporary beside it) the file
/// (`over_parts`) the check's own directory serves no module for which a lower step states a hash: if a directory below has a file, that file is
/// (a file's records are only ever looked up in one; a run without the cache keys and records nothing).
/// [`held_by`] for the reads of one file, in their order. The reads of one name stand together, so what is shown under it is looked for once.
/// [`held_by`]. `its`: what `shows` has under the read's name.
/// [`key_prefix`] for a session under `opts` with `--allow-holes` (`allow_holes`) or without it, whatever `opts` says of that.
/// [`write_marker`] for a run that elaborated a module and could write no checked file for it. Such a marker only records that, so it
/// `lies_below`: the file that failed was read below the cache's own directory ([`CheckOptions::cache_below`]), where it
/// `path` with that line brought up to date ([`crate::artifact::refreshed`]), so that the next run can judge it apart from
/// A cached file's reads of their modules may not be asked again, so a file must not pass between registries that state different ones.
/// A hash of what the native extensions state that the host has added to antt's own, enabled or not; empty if it added none.
/// A module's checked file that is being loaded, whole ([`load_on_trust`]) or item by item (`crate::by_need::Loader`): what is needed to say which file it was, and to get it
/// A named text that gathers reads its own, and does not write it.
/// a row of the resolution table and by nothing else. The rows are the scope checker's, and those that an editor makes of the
/// A source-only marker's text for this build.
/// Adds to `signatures` those of the modules loaded from the cache (`loaded`, by graph index) that a name of the checked file
/// and the `use` lines that nothing uses, is what the file that will be judged states. (The own directory can hold a file or a marker of such a
/// and this source at `path` since this run read what lay there: for a run under other limits, or over another state of the
/// and, after a panic, to get that file out of the NEXT run's way.
/// artifact of this build for its source, or one that states other `limits`. `stale`: the first of these for the modules that it imports. `again`: which of those are elaborated only because their files state a
/// back: not an editor's that records all types, nor one that gathers ([`Road::Gathering`]), nor one whose host wants none.
/// begins with; and where the cache's own directory has no usable pack of the module, the module's pack in a directory below lends its records. (Where it has one, none below is read: an empty
/// behind it the definition's PLACE among the module's definitions, in the order in which they were admitted. A definition has
/// builds by its own calls. They stand above all that they import ([`UnfoldRanks`]).
/// could not be (`removed`: what `std::fs::remove_file` said; a file already gone is as good),
/// definitions go by their places in the part. All those of an entry file have the entry's number with the place 0: among them the id decides.
/// definitions stand in that order. So of two of them conversion unfolds first the one that was admitted later, in whatever order they
/// enter a kernel; and between two modules' definitions the modules' numbers decide, as ever. `after`: the number with the place 0. A part's
/// Enters the rows of the tactics that its plug-in gives the module of `text`, in the plug-in's order. Call it before loading the module's
/// every session, so it reads the same and its artifact lists every read whichever session wrote
/// file is left. Whoever reads it judges it for itself. `judged`: the content hash of the whole file that this run read at the
/// file, which holds no tactic's row and names each by its stable name, as it names what a `use` line brought.
/// For an editor's session: what hovering the name of each tactic that its plug-in gives the module `m` shows, by the row's place. `mounts`: the reader's.
/// Get a known-bad artifact out of the next run's way: a source-only marker in its place, whole
/// gives way to a whole file. Other processes write into the directory too, and one of them may have put a checked file of this build
/// has written it since the run read the place. `whole`: only a file of a module that was admitted whole counts.
/// How many bits a definition's place has, behind its module's number ([`numbered`]).
/// is in use, an editor's session included. An import is elaborated without hover types in
/// is there, whole or not at all ([`crate::atomic_write::write_atomic`]): a marker that cannot be
/// It says whether the marker was written.
/// it; an editor's session that records all types leaves its record pack alone ([`uses_record_packs`]).
/// its `GroupRecord` says `admitted: false`). And the room of the session's term arena, which is no
/// its cache file could, shows none.
/// leads into, each marked with its module's name, and those of their plug-ins' tactics: what hover shows of an imported name. A hover looks a signature up by the site of
/// Load module `k` from its cached file, its items admitted on trust ([`crate::artifact::load`]). What unwinds out of
/// loaded, and the pass ended there; which, and why.
/// Loads `wanted`, modules that the checking loop has left unopened, in the order in which the loop came to them. It is called before anything is asked of the session for a module,
/// many modules, and its names lead into few. A text that this thread's stack cannot parse, though the stack of the check that wrote
/// marker [`DepGraph::visit_named`] still reads the text's paths and unused leaves from the file below ([`DepGraph::file_that_may_come_late`]).
/// module from an earlier run, in which the file below was stale and the check made the module itself.) One thing of the own directory's
/// module's imports, there may be nothing against writing one. So the place is looked at again, right before the write, and such a
/// modules whose files are taken from below. (The check's own modules, which no listed directory may hold, cost no look.)
/// native extensions enabled, `allow_holes`, and the resource limits (budget
/// Neither opens the file that is there. A rename puts another file under the name, and a removal takes the name away.
/// not enter the kernel in the graph's order. Of two definitions of two modules conversion unfolds the one of greater
/// Of the module `k`, as far as can be told before its imports are in: whether it is to be elaborated; and whether that is because the cache has no
/// out of the next run's way, if something unwinds out of the load ([`Loading::unwound`]).
/// pack hides a bad one below it, as a mark hides a checked file.) A run without the flag looks under its own key alone.
/// place and found unusable, if there was one: over that file the marker goes.
/// projections and labels that the elaborator recorded. So a module that no such row leads into is not parsed: a file's imports reach
/// Put a source-only marker for this source and build at `path`, in place of whatever artifact
/// rank ([`UnfoldRanks`]), and a check in which two modules' ranks tie is refused, so that order doesn't count. `Err`: one of them could not be
/// refusal; it is set for `k`.
/// removed.
/// So where `path` is a symbolic link, the link goes and the file behind it is left as it is.
/// stays until the graph is whole: a marker that retires a file which failed to load ([`DepGraph::take_lower_files_from_below`]). For such a
/// stays. Then nothing is removed at `path`, its module's place in the cache's own directory, and only a marker
/// taken, as a check from nothing takes it. So what the graph takes from a module's file at its visit, the text's paths
/// task's limit: so that a run takes no work from one whose arena had other room.
/// The checked file of the module `name`, for the module's visit: [`below::read_first`], with one exception. In a check that could hold a part
/// The layer for definitions that belong to no module of the import graph: an entry file's, and those that a host
/// the load ends the run: the tables' state after it is not vouched for. It is caught to say which file was loading
/// The numbers that the kernel is given for the definitions of the module whose number is `rank` ([`UnfoldRanks`]): the module's number, and
/// The options, the limits and the arena's room are each taken apart with every field named and no `..`: whoever adds a field must say here (and, of an option, in `standing::key`)
/// The origin of a module that was taken from its checked file; `in_part`: the file is of a module that was not admitted whole ([`crate::artifact::Stated::in_part`]).
/// The place of the row of the `n`-th tactic that its plug-in gives the module of `text`: past the text's end.
/// The read recorder for the file being checked: recording when a cache directory is in use
/// The read recorder for the modules of the import graph: recording whenever a cache directory
/// The record pack of the module `name` of `library`, for a check under `opts` over `cache`; and why there is no usable one, if there is none.
/// The row of `t`, the `n`-th tactic that its plug-in gives the module of `text` ([`enter_given_tactics`]).
/// the same number where its module is elaborated ([`Table::number_the_next`]) and where the module's checked file is loaded, in which the
/// The same, where that file made the loader panic.
/// the session. Returns the bytes if they were written, and how it went, for the cache's debug line.
/// The signatures that the text of `m` writes; none if a plug-in built it or it doesn't parse.
/// The words that begin a marker's reason, inside its `RoundTrip("…")`, where the file that it replaced failed part-way through loading.
/// there hides the file from the next run. (Where the module reaches a part, not even that: [`DepGraph::take_lower_files_from_below`].)
/// this sentence ties a field to those), or why neither.
/// Under `--allow-holes` a record that a run WITHOUT the flag made may be installed too, held to its reads like any other: so the pack is told what such a record's key
/// verdicts are functions of them; a group refused at a limit is never written as a record —
/// What a message about a cache file that had to be deleted says next: that it was, or, when it
/// What a message about an artifact that failed to load says next ([`retire_artifact`]).
/// What a session's options fix for every group key (crate::incr): the kernel build (`artifact::kernel_id`), the
/// What became of an artifact that failed to load and must not be met again.
/// what to do instead.
/// Where a module's layer and its height begin in its number ([`UnfoldRanks`]), and the greatest height that fits.
/// Whether a checked file of this build for this source lies at `path` that is not the one which this run judged there (`judged`: that file's content hash, if there was one): another process
/// whether it goes into the key, and ask whether a checked file must state it too (`Header::not_for`, `not_without`, `not_without_holes`: nothing but
/// Whether one of these lines of a checked file says that its module was a part where the file was written ([`SoFar::line`]).
/// Whether some directory of `below` may hold the module `name`, and a lower step states a hash for it: in a check that could hold a part, the
/// Whether the file with this head is a marker that took the place of a file which failed part-way through loading, or made the loader panic.
/// Whether the read `r` reads now as it did, by `shows`, which is what its owner's file shows.
/// Whether the unfolding help of one of `decls` has no line yet ([`DepGraph::hold_the_advised_use_lines`]).
/// Whether this session opens an import's record pack, to install groups from it and write it
/// with what that module reaches through its imports, less what is left for late: nothing else can be asked about on its account. So modules do
/// Writes the cached file `bytes` of a module that holds, and that reaches other libraries than its file says, again at
/// written leaves the old file as it was.
const LOADER_PANICKED: &str = "the loader panicked";
const PLACE_BITS: u32 = 64;
fn given_tactic_site(text: &ModuleText, n: usize, file: FileId) -> Site {
fn marker_text(source_hash: &str, why: &str) -> String {
impl Elaborating {
impl InPart {
impl Loading {
impl SoFar<'_> {
impl UnfoldRanks {
impl<'s> ReadsInTurn<'s> {
pub(crate) enum Retired {
pub(crate) fn enter_given_tactics(
pub(crate) fn numbered(rank: u64) -> antt_text::binary::Numbering {
pub(crate) fn removal_words(path: &std::path::Path, removed: &std::io::Result<()>) -> String {
pub(crate) fn retire_artifact(
pub(crate) fn retired_words(retired: &Retired) -> String {
pub(crate) fn signatures_of(m: &ModuleReport, guests: token::Guests<'_>) -> Map<Site, String> {
pub(crate) fn taken_from(
pub(crate) fn write_marker(
pub(crate) struct Loading {
pub(super) const ABOVE_EVERY_MODULE: u64 = 63;
pub(super) const HEIGHT_AT: u32 = 46;
pub(super) const HIGHEST: u64 = (1 << (LAYER_AT - HEIGHT_AT)) - 1;
pub(super) const LAYER_AT: u32 = 58;
pub(super) const LOAD_REFUSED: &str = "load refused part-way";
pub(super) fn a_file_was_written_since(
pub(super) fn a_lower_step_answers_for(below: &Lower, name: &str) -> bool {
pub(super) fn added_natives(natives: antt_terms::native::NativeSet) -> String {
pub(super) fn enter_given_tactic(
pub(super) fn given_tactics_shown<'m>(
pub(super) fn held_by(shows: &crate::artifact::Shown, r: crate::artifact::ReadRef<'_>) -> bool {
pub(super) fn held_under<'s>(
pub(super) fn import_recorder_for(opts: &CheckOptions) -> crate::incr::Recorder {
pub(super) fn key_prefix(opts: &CheckOptions) -> Vec<u8> {
pub(super) fn key_prefix_under(opts: &CheckOptions, allow_holes: bool) -> Vec<u8> {
pub(super) fn load_on_trust(
pub(super) fn open_unopened(
pub(super) fn pack_for(
pub(super) fn read_for_the_visit(
pub(super) fn record_source_only(
pub(super) fn recorder_for(opts: &CheckOptions, gather: Gather) -> crate::incr::Recorder {
pub(super) fn refresh_reaches(
pub(super) fn retires_a_file_that_failed_to_load(h: crate::artifact::Head<'_>) -> bool {
pub(super) fn signatures_led_into(
pub(super) fn to_be_elaborated(
pub(super) fn uses_record_packs(opts: &CheckOptions, road: Road<'_>, m: &DepModule) -> bool {
pub(super) fn wants_a_line(decls: &[DeclReport]) -> bool {
pub(super) fn written_over_a_part<'l>(
pub(super) struct ReadsInTurn<'s>(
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
}
}
}
