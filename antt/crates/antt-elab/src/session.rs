




























































































                                out.insert(site(n), under(sig(n, *ty), &around, &of));
                            for &n in names {
                            out.insert(site(*name), under(sig(*name, *ty), &around, &of));
                            }
                        crate::cst::ConDecl::Con { names, ty, .. } => {
                        crate::cst::ConDecl::Fixity(_) => {}
                        crate::cst::FieldDecl::Field { name, ty, .. } => {
                        crate::cst::FieldDecl::Fixity(_) => {}
                        format!("{around}; {HEADS_LEFT_OUT}").into()
                        }
                        }
                    // (a head that binds nothing explains nothing)
                    _ if !binds => around,
                    _ if around.ends_with(HEADS_LEFT_OUT) => around,
                    applied => format!("use {applied}"),
                    applied if applied.is_empty() => applied,
                    false => String::new(),
                    false => String::new(),
                    head => format!("{around}; {head}").into(),
                    head if around.is_empty() => head.into(),
                    head if around.len() + head.len() > HEADS_SHOWN => {
                    it => it.and_then(|it| firsts.get(&it).copied()).unwrap_or(own),
                    let span = Span::new(0, 0);
                    match c {
                    match f {
                    out.insert(Site { file, span }, line);
                    self.walked[place] = walked;
                    site(*name),
                    Some(it) if again.is_empty() => *firsts.entry(it).or_insert(own),
                    text(toks.span(*kw).join(cst.expr_span(toks, *list))),
                    true => from_to(dd.kw, dd.cons.kw),
                    true => from_to(rd.kw, rd.fields.kw),
                    }
                    }
                    }
                 `antt` command's `--arena-nodes N`; \
                 `ArenaCapacity::with_nodes(0)` gives, and one that opens a session deep in its own \
                 is reserved, not used; where no size is asked for, each arena is a quarter of a \
                 it; the default is {})",
                 kernel items, held 35 million nodes; the default is {})",
                 limit below about 77 GiB, so at most three fit), or ask for a smaller arena (the \
                 or memory limit the check would say why it stopped"
                 per session open at once (the space \
                 sizes the arena's tables by hand must give each at least what \
                 smaller arena (the `antt` command's `--arena-nodes N`; the indexes are sized from \
                 stack must leave more of its stack free"
                 that does not parse), and this is the small fixed-size session antt opens then; \
                 the `antt` command's `--arena-nodes` does not size it. Under a higher address-space limit (ulimit -v) \
                 the largest library session measured, about 25 thousand \
                "Ask for a smaller arena (the `antt` command's `--arena-nodes N`)"
                "Either raise the process's address-space limit (ulimit -v) above {:.0} GiB \
                "Free memory on the machine or raise the process's memory limit, or ask for a \
                "Free memory on the machine or raise the process's memory limit. A program that \
                "The check stopped before elaborating anything (a library with no modules, a file \
                );
                ..
                ..
                // (a module's name leads to the file's start, and shows this line; one that a host states has no text)
                // (blocks nested without end would else cost the square of their depth: past the bound the inner heads are left out, and a mark says so)
                // (the first opening of a named block has the types)
                again,
                applied: Some(it),
                ArenaCapacity::LARGE.nodes
                ArenaCapacity::LARGE.nodes
                body,
                Err(place) => self.walked.insert(place, walked),
                f,
                f,
                f,
                f,
                f,
                for c in &dd.cons.items {
                for f in &rd.fields.items {
                gib(total).ceil() + 1.0,
                if let Some(line) = line.filter(|it| !it.is_empty()) {
                kw,
                kw,
                let (kw, wh, binds) = match name.map(|it| (within, toks.text(src, it))) {
                let (start, end) = (toks.span(*kw).end, toks.span(it.close).end);
                let inside: Around = match from_to(kw, wh) {
                let line = underscore.is_none().then(|| from_to(*kw, body.kw));
                let line = || match text(Span { start, end }) {
                let of = match dd.levels.is_some() || !dd.params.is_empty() {
                let of = match rd.levels.is_some() || !rd.params.is_empty() {
                let own = (*kw, body.kw, levels.is_some() || !params.is_empty());
                let span = Span::new(0, 0);
                levels,
                name,
                Ok(_) => {}
                Ok(place) if (self.walked[place].by, walked.by) == (Led::ByAnItem, Led::ByName) => {
                out.entry(Site { file, span }).or_insert_with(line);
                out.insert(
                out.insert(site(*name), text(toks.span(*kw).join(toks.span(*last))));
                out.insert(site(*name), under(head(*name, *ty), &around, ""));
                out.insert(site(dd.name), under(head(dd.name, dd.ty), &around, ""));
                out.insert(site(rd.name), under(head(rd.name, rd.ty), &around, ""));
                params,
                underscore,
                work.extend(below(&b.items, &around, within));
                work.extend(below(&body.items, &inside, Some(kw)));
                }
                }
                }
                }
                };
                };
                };
                };
                };
            "{} : {}",
            ),
            ),
            ),
            ),
            );
            .collect()
            .map(std::mem::take)
            .map(|d| (*d, Around::clone(around), within))
            .set(self.a_cycle.get() || graph.has_met_a_cycle());
            // (asked of the file that the report is of, and of nothing that it imports)
            // (it stands for the `mod … where` line)
            // (the prelude has no holes)
            // (the prelude is fixed per build: its keys matter to nobody)
            // (what hovering a set's name shows: its declaration as written)
            ahead: Default::default(),
            allow_holes: false,
            arena,
            asked_outside: Default::default(),
            at += len;
            block_uses: None,
            brought_as_path: Vec::new(),
            came_upon: None,
            caught: &self.caught,
            caught: Default::default(),
            checks: None,
            continue;
            counts_goals: false,
            counts_goals: self.counts_goals,
            covered: Vec::new(),
            crate::cst::Decl::Bundle { kw, name, last, .. } => {
            crate::cst::Decl::Data(dd) => {
            crate::cst::Decl::Def { .. }
            crate::cst::Decl::Def { wh: Some(b), .. } if where_blocks => {
            crate::cst::Decl::Marked { inner, .. } => work.push((*inner, around, within)),
            crate::cst::Decl::Module {
            crate::cst::Decl::Mutual(b) => work.extend(below(&b.items, &around, within)),
            crate::cst::Decl::Record(rd) => {
            crate::cst::Decl::Ruleset { kw, name, list, .. } => {
            crate::cst::Decl::Sig { name, ty, .. } => {
            crate::cst::Decl::Use(crate::cst::UseDecl {
            decls: Vec::new(),
            door: Default::default(),
            encode: crate::artifact::ItemEncoder::default(),
            end: toks.span(wh).start,
            false => line.push(c),
            fault: &self.fault,
            fault: TestFault::default(),
            felt_as_stated: None,
            fields_opened: None,
            file,
            filled: Vec::new(),
            for_a_print: false,
            free_names: Vec::new(),
            gather: Gather::Nothing,
            globals,
            globals: &self.globals,
            group_is_built: false,
            group_reads: Vec::new(),
            groups: Vec::new(),
            header_warnings: Vec::new(),
            in_a_trial: None,
            in_a_trial: self.in_a_trial,
            info: Vec::new(),
            instances: Vec::new(),
            instances_brought: 0,
            instances_pass: Vec::new(),
            instances_read: Default::default(),
            judging_a_probe: None,
            judging_a_probe: self.judging_a_probe,
            kept: Default::default(),
            kernel_prefix: &self.kernel_prefix,
            kernel_prefix: PRIM_PREFIX.to_string(),
            key_prefix: Vec::new(),
            limit_felt: None,
            line.push_str(&kept[at..at + len]);
            lists: Default::default(),
            loader: None,
            looked_at: Default::default(),
            match (self.walked).binary_search_by(|w| w.module.cmp(&walked.module)) {
            may_cite: None,
            most_levels: 0,
            names_pass: Default::default(),
            next_binds: Default::default(),
            next_blocks_bind: Vec::new(),
            next_patterns_read: Vec::new(),
            next_rebinds: Vec::new(),
            next_walked: None,
            no_advice: false,
            no_advice: self.no_advice,
            not_entered: None,
            not_read_back: 0,
            note_types: false,
            note_types: self.note_types,
            open_refused: false,
            opened_here: std::sync::Arc::new([]),
            opened_late: Default::default(),
            pack: None,
            placeholder: true,
            prim: None,
            privacy: None,
            qualifiers_like_modules: Default::default(),
            question_met: None,
            reads_missing: None,
            recorder: &self.recorder,
            recorder: crate::incr::Recorder::default(),
            reported: Set::default(),
            ReserveError::CommitRefused { .. } => write!(
            ReserveError::NoRoom => write!(
            ReserveError::Refused { .. } => write!(
            ReserveError::TooLarge => write!(
            rests_on: RestsOn::default(),
            return write!(
            row_index: crate::incr::NameIndex::default(),
            sealed_as: None,
            SessionRefused::Arena(refused) => panic!("cannot open a session: {}", refused.why),
            SessionRefused::Arena(refused) => refused.fmt(f),
            SessionRefused::NotApart(words) => f.write_str(words),
            SessionRefused::NotApart(words) => panic!("cannot open a session: {words}"),
            shares: Default::default(),
            signatures: Map::default(),
            skipped_on_reads_unknown: Default::default(),
            stands_here: Default::default(),
            start: toks.span(kw).start,
            table,
            table: &self.table,
            tactic_calls: None,
            text(cst.expr_span(toks, ty))
            toks.written(src, name),
            Trivium::Blank(_) => None,
            Trivium::Comment(c) => Some(*c),
            true => line.push(' '),
            true if line.ends_with(' ') => {}
            units: Vec::new(),
            unscoped_instances: Vec::new(),
            walked: Vec::new(),
            whole_types: &self.whole_types,
            whole_types: None,
            why,
            | crate::cst::Decl::Fixity(_)
            | crate::cst::Decl::Mod { .. }
            | crate::cst::Decl::Open(_) => {}
            | crate::cst::Decl::Unfolding { .. }
            | crate::cst::Decl::Use(_)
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
            }) if it.rest.is_some() => {
        ("", "") => shown,
        ("", heads) | (heads, "") => format!("{shown} -- under {heads}"),
        (items.iter().rev())
        (self.more.as_ref()).is_some_and(held::More::has_handed_over)
        )
        .chain(comments.map(|c| (c.start, c.end, " ")))
        .collect()
        .collect();
        .filter_map(|t| match t {
        .iter()
        // (what is a quoted text goes by the lexer's own rule)
        /// whether `prints` keeps no places or types ([`print_texts`])
        _ => format!("{shown} -- under {around}; {of}"),
        antt_terms::syntax::TmId,
        at += c.len_utf8();
        const { std::cell::RefCell::new(Vec::new()) };
        Elaborating {
        file,
        for walked in more {
        format!(
        home.or(listed.as_mut().map(|it| &mut it.0))
        if let Some(len) = byte().or(quoted.flatten()) {
        if self.placeholder {
        kept.push_str(&src[pos as usize..from as usize]);
        kept.push_str(put);
        let byte = || Some(crate::token::byte_at(kept, at)?.0 - at);
        let gib = |b: usize| b as f64 / (1u64 << 30) as f64;
        let home = seen.as_mut().map(|it| &mut it.home);
        let mut listed = self.listed.borrow_mut();
        let mut seen = self.for_the_editor.borrow_mut();
        let quoted = (c == '"').then(|| antt_text::quoted::extent(&kept[at..]));
        let total = ArenaCapacity::reserved_bytes(self.arena);
        match c.is_whitespace() {
        match cst.decl(d) {
        match self {
        match self {
        match self.why {
        modules: &'c [String],
        pos = to;
        PreludeError::Refused(r)
        prints: &'c PrintsSoFar,
        Result<Forms, antt_terms::Error>,
        return String::new();
        self.a_cycle
        self.a_cycle.get()
        SessionRefused::Arena(ArenaRefused {
        span: toks.span(t),
        std::thread::JoinHandle<std::io::Result<crate::incr::reuse::PackStats>>,
        String,
        TaskCx {
        text(Span {
        texts_alone: bool,
        use antt_terms::ReserveError;
        use antt_terms::syntax::ArenaCapacity;
        use crate::scope::Led;
        usize,
        usize,
        write!(f, "{}. ", antt_text::arena_refused(self.arena, &self.why))?;
        }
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
        })
        })
    #[allow(clippy::type_complexity)]
    #[cfg_attr(not(test), expect(dead_code))]
    )>,
    )>,
    // (a worklist: blocks nest as deep as the text likes. With each declaration: the heads of the blocks around it, and where the innermost
    // (what a host built stands in no text)
    // a head, from its keyword up to its `where`
    // was first opened)
    /// ([`Admit::announce`]): empty between files ([`Elaborating::nothing_kept`])
    /// ([`crate::matter::at_a_limit::WhereATaskStopped`]'s `phases`)
    /// ([`declared_signatures`], and the kernel builtins' printed types), to which the entry
    /// ([`DepGraph::begun_with`]); empty for an entry whose import lines are given as data
    /// ([`DepGraph::behind`]). Or, of a module that did not stop, why it gets no checked file in this run, on the same condition
    /// ([`DepGraph::keep_a_node`])
    /// ([`DepGraph::lies_over`])
    /// ([`DepGraph::view`])
    /// ([`EntryText`]); `None`: there is no such text, or that reading was cut short
    /// ([`key_prefix`]); [`Elaborating::key_context`] adds what the Elaborating itself holds
    /// ([`notes_on_what_is_shown`]), and the rest are dropped. Whoever makes a report of this and does not deal them out drops all
    /// ([`NotTheTexts::leaves_no_file`]).
    /// ([`readings_do_not_settle`]), with that refusal.
    /// ([`Scoper::looked_at`]), in a group or outside one: what the module's checked file holds reads of
    /// ([`Self::admit_recorded`]): a group admitted with no key, one that read a table row without
    /// ([`Self::begin_unit`]): one for each group that the kernel has open
    /// ([`SoFar::shows`]); `None` if its file's list cannot be read
    /// ([`SourceFacts::paths`], [`DepGraph::settle_the_mentions`]), by name
    /// ([`SourceFacts::unused`]). The edge stays, since the line must still resolve: the module is loaded and has its turn first, and a cycle
    /// ([`Table::items_so_far`]), the innermost last
    /// ([`TaskCx::caught`]). Nothing is ever taken off it, not even a trial run's: it answers "did a check of antt's own
    /// (`Elab::keep_comparison_in`)
    /// (`MetaCxt::keep_waiting_in`)
    /// (by name, the first of a name, as [`crate::project::Project::library`] finds it, which walks them all: too slow for each module)
    /// (test hook) How many tasks have begun a normal form on this thread.
    /// (test hook) The steps that the computed forms of goals have taken on this thread.
    /// (the scope checker locates an import's errors from its own syntax tree)
    /// (Tokens and tree take tens of bytes for each byte of source.)
    /// (whether types are recorded, the module)
    /// [`Admit::binds`] of the group
    /// [`Admit::binds`] of the group that is offered next
    /// [`Admit::blocks_bind`] of the group
    /// [`Admit::blocks_bind`] of the group that is offered next
    /// [`Admit::brought`] asked of the session, which is no group's read either
    /// [`Admit::fields_of_the_open`], of the group admitted last
    /// [`Admit::names_pass`], until [`Admit::brought`] takes it
    /// [`Admit::patterns_read`] of the group
    /// [`Admit::patterns_read`] of the group that is offered next; [`Elaborating::begin`] takes it
    /// [`Admit::rebinds`] of the group
    /// [`Admit::rebinds`] of the group that is offered next; [`Elaborating::begin`] takes it
    /// [`below::Stated::natives`]
    /// [`ByNamesAlone::unused`] of that reading
    /// [`CheckOptions::cache_below`]
    /// [`CheckOptions::no_advice`] holds for this module
    /// [`CheckOptions::session_wanted`] as the caller gave it: an attempt after the first sets the option for itself
    /// [`crate::artifact::MadeUnder::bytes_alone`] of what this run takes or hands on of it
    /// [`crate::artifact::seal_of`] each checked file that this run wrote
    /// [`crate::artifact::Stated::intact`]'s verdict on `artifact` — computed once, when the file
    /// [`crate::by_need::Loader::looks_up_late`], where modules are opened late
    /// [`crate::by_need::Loader::sets_wait`], likewise
    /// [`crate::plugin::Supplied::keeps_its_imports`]
    /// [`crate::scope::Scoped::opened`] of the group that is being admitted
    /// [`DepGraph::available`]
    /// [`DepGraph::begun_with`]'s marks, with the built-in modules that the text names by a path
    /// [`DepGraph::is_laid_out`]
    /// [`DepGraph::is_laid_out`]; `None` while it is being laid out
    /// [`DepGraph::let_go_of_the_list`]
    /// [`DepGraph::mentioned_by`]
    /// [`DepGraph::note_what_files_it_reaches`]
    /// [`DepGraph::take_what_is_shown`]
    /// [`elaborate_graph`]'s progress, kept with the graph so that a second call can go on
    /// [`Elaborating::next_walked`] of the group
    /// [`FaultAt::Once`] has fired
    /// [`files::added_natives`]
    /// [`FirstAttempt::came_upon`]
    /// [`GivenUp`]
    /// [`ModuleReport::header_warnings`]
    /// [`ModuleReport::tactic_calls`]
    /// [`Scoper::asked_outside`]
    /// [`Scoper::has_passed_over`]
    /// [`Scoper::missed`]: if any, the text is to be read again
    /// [`Scoper::paths`], each spelling once
    /// [`Scoper::sought`]
    /// [`Scoper::unused_leaves`], if `whole`. Else none: behind a refusal names go unread
    /// [`standing::Front::rests_as_said`]
    /// [`tree::Tree::heads`]
    /// [`tree::Tree::mod_lines`]
    /// [`what_the_calls_wait_for`]
    /// `check_group`: two passes over the group's terms, no kernel task), and in whose name a
    /// `CheckOptions::allow_holes`: admit a holed definition by its signature alone
    /// `coe` under a name, which `rw` and `simp` write
    /// `group_reads` — what the reuse rule's records are made from, also handed out in `Checked`/`ModuleReport`
    /// `None` without a cache, when the file is absent, or when its header does not parse (why,
    /// `None`: no header of a text was read, as for a host's groups. (Each with its row, and not with the kernel's id: the header is read before
    /// `Prim.Axiom`'s names ([`AXIOM_SRC`]): importable, not open
    /// `Result`.
    /// `Some` if a module that was left unopened could not be loaded when it was wanted ([`open_unopened`]): the loop
    /// `Some` under [`CheckOptions::for_a_report`], for the checked file: what is known so far of which block parameters the run's definitions use
    /// `Unit {ℓ}`, the record with no fields (its element is `record {}`; `Prim.tt` names it)
    /// a limit was met ([`ElabError::at_a_limit`])
    /// a mention has led to a module that has not had its turn
    /// A module that the header brings in under a name already stands here with no name: it can have no second one
    /// a module's prefix, and names of other modules' items that rest on no hole, and of their sets of such items
    /// a module's prefix, and the names that its reports give each list that holds axioms alone
    /// a plain check
    /// a test's fault, if any (`check_with_fault`)
    /// admitted by its signature under `--allow-holes`: its entry in [`crate::elab::Shared::assumed`]
    /// after a limit in the kernel's check: the clause on what it had unfolded
    /// antt met a bug of its own ([`ElabError::blames_antt`])
    /// artifacts record for it, and how much of `order` has been admitted
    /// As `Alone`, for [`print_modules`]. Each of `modules` that a plug-in fills is filled, with a printer, also where its checked file
    /// as `Alone`, for [`try_check_path_gathering`]: the entry file gathers what its [`Gather`] names, and the imports' record
    /// As `Alone`, for the text that [`try_check_path`] or [`try_check_with`] is given: the module of this name is made from its text, and its checked file is left as it is. So is the record of what was judged, whose lines
    /// As for the prelude.
    /// as long as the file is elaborated
    /// asks.
    /// been parsed, so its signatures are not among `signatures`. Whoever wants them has it parsed ([`signatures_led_into`]).
    /// bug in antt which stops the module.
    /// by [`SpentOn`]: how long, and how many times begun
    /// by [`standing::Unread::source`], and by the number of a name in that record: the module, once it is in the graph, and the link to it ([`DepGraph::enters_unread`])
    /// by `module _` block, or for the group in hand: [`Elaborating::instances_written_in`]
    /// by library of the project: its layer
    /// by module, once the loop has come to it; a height of 0 says that it has not
    /// by module: the bytes of its file, from its turn until it is opened ([`DepGraph::keep_whole`])
    /// by module: whether [`DepGraph::to_open_for`] has met it
    /// by unopened module: at most two places that wait for its table (the whole view, the outside view), each with one importer that has that view
    /// dropped once the checking loop is done with the module
    /// each lower module that [`DepGraph::take_what_is_shown`] met, with the modules that are shown through it; under the empty name, those that must be shown
    /// each member's arenas: its own, and those of the `where` functions below it
    /// each module's place in `order`
    /// each normal form as it is SHOWN, as a term: the same value, with the own arguments of each stuck eliminator as they were written, by which the
    /// each that is long is shown computed in its quote's place
    /// each way of telling of the two calls that the comparison had gone on to compute, the fullest first, marked `true` where it
    /// elaborated as imports or by a library check, whose groups are antt's own scope checker's
    /// elaborator tables keep the written spelling
    /// ended there, and the caller starts over ([`check_modules_on`]). The module's name, and why
    /// every declaration was read, and nothing in one was refused, as far as it was not `passed_over`
    /// every loaded module once, dependencies before dependents (post-order)
    /// every panic that was caught while this `Elaborating` elaborated, and gone on from, in order
    /// extended per group, saved when the file is done — `None` otherwise
    /// fail in this run at all?"
    /// file (`crate::by_need`)
    /// file's check adds its imports' and its own
    /// file's digest)
    /// fills. `None` for an entry that a host opens, which states no module that it stands in
    /// first member — also for an error of the block as a whole; for the error of a hole's broken
    /// first: read it only right after that call
    /// for [`DepGraph::supplied`]
    /// for `ANTT_CACHE_DEBUG`, in `artifact_unusable`)
    /// for each ticket at which something of the block stands: the first member that has a node there, or its name. Made when first asked for.
    /// For tests: after each group that was kept on this thread, how many were then waiting.
    /// for the record of what was judged: the checksum of each file of the cache's own directory that this run wrote or took ([`crate::judged::Line::sum`])
    /// for want of room
    /// for whoever may ask about more texts of the module
    /// function that it was compiled from is known again
    /// hold each group to the session entry's checks before admitting it (session/entry.rs
    /// hold no more, or take no more steps
    /// holds; that file is left as it is; and its print is left in `prints`, with its name.
    /// how a record's items are encoded (`CheckOptions::item_encoder`)
    /// how each implicit of the skeleton is determined
    /// how each shown goal's normal form is to be computed after the task (`Elab::nf_jobs`,
    /// how many bodies were left in their files, and how many came after all
    /// how many MB were resident at the last line on the process's growth
    /// how many modules and how many `dropped` there were when `order` was last what [`DepGraph::put_in_order`] makes of it
    /// how many modules the graph had when they were numbered
    /// how many of `edges`, from the first, its `use` lines wrote. The rest are for the modules that the paths of its text lead to
    /// how many of the file's records were refused by their read-back (reported up to a few)
    /// how many of the kernel's definitions [`RestsOn::with_no_body`] has looked at
    /// how many of them the header brings
    /// how many of them, from the first, the entry's `use` lines gave. The rest are what the paths of its text lead to ([`DepGraph::go_by_the_entrys_paths`])
    /// how many of those have no body
    /// how many of those, from the first, its `use` lines wrote ([`DepModule::written`])
    /// If some of what the module read is on no group's record, the first such group's reason, worded
    /// in a check that loads cached modules by need: the way in for their kernel items (`crate::by_need`). Lent by the checking loop for
    /// in a run that allows holes: the modules that have a declaration which stands in by its signature, and those that reach one
    /// in a run that has only a part of the step limit: the limit, and the steps after which it was met
    /// incorrectly. The words say which.
    /// indexing `goals` as the task left them — before `dedup_goals`)
    /// is read (`None`: no artifact, or a source-only marker, which has no digest). In a graph that may leave modules
    /// is said whatever else the message holds ([`Compared::ways`])
    /// it is a function cut off for [`Admit::fields_ahead`], which declares nothing
    /// It still does so for a plug-in's module and for a module of another library that passes a definition on. The older tests of those lines are
    /// it was known by an item alone and a name has now led into it.
    /// its edges are not settled anew any more
    /// its export set once elaborated or loaded (or why it has none), the hashes its importers'
    /// its items that are holes, or rest on one, by the names that a directory has for them, each with a sum of those holes' names
    /// its number among [`DepGraph::nodes`], once it has one
    /// its own imports, resolved as the file's are; the span is the import's in the module's
    /// its row's implicit skeleton
    /// its scoping, its elaboration tasks and its items' kernel checks; sealed per group into
    /// itself is elaborated (its own data types get nothing derived)
    /// kernel items, and the nodes of the term arena that they took
    /// links that lead to no file, and what is named `X.antt` and is no file
    /// made (or dropped) records: the first such failure (the directory and the operating
    /// mentions that were edges have been settled anew, so what has not had its turn may stand in another order ([`DepGraph::settle_the_mentions`])
    /// message shows it.
    /// metavariables created (holes apart) and solved
    /// modules that roots outside the graph reach, and that cannot be had: the check is to start over
    /// name and was refused there as a cycle. Set only by [`DepGraph::add_imports`], which clears it
    /// name stand together ([`DepGraph::under`])
    /// name → node, for every module loaded; in the order of the names, in which the modules under one
    /// names that a new `use … as` line of the file could take ([`Admit::free_for_a_use_line`]), each with the module that a note of the
    /// names that cannot be read by eye
    /// natives, allow_holes, the resource limits — serialized once by the caller
    /// neither half, as it reads with no call shown, is longer than [`crate::report::UNLIKE_CAP`]
    /// nobody is shown the module's goals ([`CheckOptions::shows_goals`])
    /// node lists of the file's items: made when a group's record is encoded, reused for the module's file
    /// normal form, the member the hole lies in); meaningless otherwise
    /// Notes a cycle of `graph`, and says whether one has been noted. It stays noted where its edge is dropped later.
    /// nothing goes by its list. With the limit's refusal, if it was a limit: this reading's frames are deeper than the check's. Or the text has been read too often
    /// of a file that was taken: [`crate::judged::Line::writes_names`]
    /// of a hashed file that was read and holds: [`below::Stated::sum`], for its line
    /// Of a lower step's module, in a check over parts: the modules of other libraries on its file's `saw` lines, and those of the axioms that it rests on. The parts that it imports need not lead there. (After [`DepGraph::the_loop_is_over`]: all its imports.)
    /// of a module left unopened: the places of the modules on its file's `saw` lines, once the head has let go of them
    /// of a module that its plug-in fills with groups ([`entry::fill`]): which globals its groups may cite
    /// of a module that stands as judged and is not read: then `artifact` is `None`, `facts` has at most a text's header, and `text` has a source only if it is a text's
    /// of a refusal's side whose normal form is not shown as it is (an eliminator is shown as a call; a stuck eliminator's cases are read back as
    /// Of a refusal's side: its term and what computing it gave. A caller that has the sides printed again hands these on.
    /// of a refusal's side: the copy itself, of which the side's text was made. A clause that quotes the side whole holds it as a term
    /// of each module that the loop is done with, and that has a table or was left unopened: what the display may ask of it
    /// of each top-level group of the file that has brought the kernel more than one item: those items, for the directory of the module's checked
    /// Of the modules that its `use` lines name, as written, those that nothing uses: every leaf whose path begins with the module is unused
    /// of those, what came as a module was opened
    /// of those: [`MayRest`]
    /// on, and 0 until then
    /// once asked: [`below::Stated::is_there`]
    /// once loaded or written — what the `--@ import` and `--@ saw` lines of the modules that look at it
    /// once the checking loop has come to the module: `Prim`, and the first segments of the names of those modules that it
    /// only — the only positions the editor shows — under `CheckOptions::record_info`
    /// or for what else the graph holds ([`walks::Turn::for_other_limits`]), and those that it printed and has no file of. Where the
    /// or, if it is to be told beside a short quote, no longer than [`MOST_TOLD_BESIDE`].
    /// output by construction
    /// over the modules that are admitted: per module
    /// packs are left alone, as an editor's session leaves them
    /// Panic with the text of [`Globals::with_limits`]'s panic: for the front doors that return no
    /// per admitted group, in order: its name, KEY (crate::incr::key) and sealed reads
    /// per module, its CONTENT hash ([`crate::artifact::content_hash`]: of what its readers can see of it)
    /// per module, its table as a module sees it that is neither that one nor below it, once somebody asked
    /// per module, once written, left unopened (but see `lists_gone`) or asked for: its content hash, and what it shows its readers under that hash
    /// per module, the content hash of the file that this run wrote or found valid
    /// per module, the hashes of its table's two views ([`SoFar::table_hash`]) once admitted and asked for —
    /// prepended to every name the KERNEL is given (the prelude's `Prim.`): the scope and
    /// reaches through its imports, itself left out, and that brought the kernel an item ([`DepGraph::come_to`])
    /// record and are validated against (named `artifact_hash` from the formats before 12, when it was the
    /// record the elaborated type at each name occurrence ([`Checked::info`]): the entry file
    /// recording the read, or one of which a run stopped on a caught panic.
    /// records, is not an editor's, keeps records and has a cache; consulted and
    /// refusal speaks: set for a checked FILE's own groups, and for those of any module that imports
    /// run has no file of one, an importer's artifact is unusable, or cannot be written, for no fault of its own. It is left too, and joins them
    /// serve the checks of folders.
    /// session about it after the loop ([`check_modules`] and its kin, which report and are done)
    /// set by [`DepGraph::ensure_parsed`]: the header that the graph was built from is not the parsed
    /// Set by the caller, with `computed_alone`: the copy is wanted whatever its length.
    /// Set by the caller: a side that is written in full has no fold ([`CheckOptions::folds`]).
    /// Set by the caller: of each job only the computed form is wanted, and its copy goes into `copies` if it is whole and at most three quarters as long as the type as it is stated;
    /// Set by the caller: of each job only the normal form is wanted, copied as a hole's is, in `copies`. No text is made of it.
    /// Set by the caller: the sides are printed further than a message quotes, for the question where they part.
    /// sha256 of `text.src`, computed once when the module is read
    /// shared with whoever opens modules late
    /// some declaration could not be checked because the run had too little memory, or stack; or because a task may
    /// some declaration has an error, hole or undetermined implicit that may be the user's
    /// some declaration was rejected by a bug in antt ([`DeclReport::antt_bug`]), or one stopped a file or module
    /// source when the list was read from the text, else `Span::default()` — nothing reads it today
    /// spans of scope errors already reported through `unscoped`
    /// syntax, parts of which a plug-in built; `None` for the prelude and for other modules
    /// system's error); a module's artifact failing likewise is its report's origin
    /// take after [`PackSaver::finish`]
    /// Test hook: `on` of each [`WhyNot::Cycle`] that a mention in a term has closed on this thread ([`DepGraph::take_in_order`]). Such a reason is told in words alone so far, so no
    /// Test hook: a module whose own mark holds stands, whatever has become of what it reaches.
    /// Test hook: a planted fault in the writer's caller. A checked file's axioms line is made empty, whatever the module declares.
    /// Test hook: how often the checking loop has gone through all that is left of the graph because an edge came or went.
    /// Test hook: the module of this name counts as one whose header, read by itself, is not that of its parsed text. That is a
    /// Test hook: the unfolding help takes no whole path for a name ([`DepGraph::whole_path_for_a_line`]), and spells out `use` lines as it once did.
    /// text's — the module is reported, not elaborated over a wrong graph. It would be a fault of antt's
    /// the `mod` lines read so far ([`tree`])
    /// The `open` that was checked last was refused for an error that may be the user's,
    /// the calls that stand for parts of those terms ([`crate::values::calls::WrittenCalls`])
    /// the checking loop is done with the module, and with all that stands before it in the order
    /// the declarations of groups that were plainly skipped and looked at a row that none of their reads holds: the module's checked file lists them as refused ([`InPart`])
    /// the definitions marked `instance` that are in scope: those that the header brings, by their whole names, then the module's own so far
    /// the definitions that were admitted beside the declaration's own
    /// the directories below that are no step's output
    /// the dotted names that were read as paths in the entry file's text when it was read with nothing elaborated, by which its edges stand
    /// the entry file's module, if the graph has an entry ([`DepGraph::add_edges`])
    /// the file is no module of a library, and was not checked
    /// the file's own imports: name, where written, and what they resolved to
    /// the first segment of each qualifier of the header, with whether a module that this one reaches is named so: what
    /// the first segments of the modules' names, numbered ([`DepGraph::come_to`])
    /// the first thing that the task had asked for and that was not admitted (`Elab::keep_what_was_not_admitted_in`)
    /// the globals and extent that the entry's check found of the group that is offered next; [`Elaborating::begin`] takes it
    /// the goals of the holes that the task had met (`Elab::keep_goals_in`; [`GiveupSink::goals_met`])
    /// the group in hand is printed while its types are recorded ([`crate::elab::shows::Elab::for_a_print`]): an entry sets it for each group
    /// the groups announced and kept, their names declared, in the order they came
    /// The home of the text, if something is to be printed for it after the check.
    /// the items of other modules have entered.)
    /// The limit that [`Admit::fields_ahead`] met for the group that is being scoped, or admitted ([`Declared::question_met`]): what that left unparsed is refused with it.
    /// the limit that [`Admit::fields_ahead`] met for this group
    /// the limit that a group felt among those that a file states, bytes before steps: the module gets a whole file, and none in part
    /// the limit that cut that reading short, if one did ([`ByNamesAlone::cut_short`])
    /// the loading thread's: [`DepGraph::visit`] goes as deep as imports chain
    /// the mentions that are not yet edges ([`DepGraph::settle_the_mentions`])
    /// the mentions that would close a cycle, and those that came with them, until nothing else can be done ([`DepGraph::cut_the_cycles`])
    /// The module stands as judged, and its refusals are kept with `artifact`: so that file is judged and taken like one that states none.
    /// the module that the text is
    /// the module whose checked file the visit does not take ([`Road::Named`])
    /// the module whose text has just been read, while the mentions that it led to are settled: they are parked if one would close a cycle
    /// the module's artifact file as read while the graph was built, kept for the checking loop;
    /// the module's lexed and parsed text, held only while the checking loop is at the module: built
    /// The modules of which this thread has compared the scope check that elaborates nothing with the real one ([`elaborate_graph`]).
    /// the modules that a name led into ([`crate::scope::Led::ByName`]), in the order of their names
    /// the modules that came with a marker which retires a file ([`DepGraph::take_lower_files_from_below`])
    /// the modules that have had their turns and reach a part
    /// the modules that stopped as they were read, before anything of them came in, each with the other modules that its check looked at, if all are known
    /// the modules that the edges for paths which were dropped led to ([`DepGraph::go_by_the_paths_read`]), or which failed as a cycle. The loop wakes by it what waits for an import, so whoever removes an edge adds its module here
    /// the modules that the loop has come to and left unopened, in the order in which it came to them
    /// the modules that the paths of the file's own `use` lines begin with, as written, the built-in ones too
    /// the modules that the reading of the text's names has led into ([`ModuleReport::walked`]), sorted by name
    /// the modules that were loaded whole: how many, their kernel items, and the nodes of the term arena that those took
    /// the modules to which it got edges while the loop ran, in the order of the readings that found them; also where the edge went again; and before them those of [`DepModule::keeps_its_place`]
    /// the modules whose artifact a run over this graph left unused only for its own options' sake,
    /// the modules whose files a lower step wrote, and this check over parts could not read
    /// the modules whose pack was not read back, each with [`PackLost::NotReadBack`]'s words: for whoever holds the modules' reports, to
    /// the most level parameters that a declaration of the group in hand has
    /// the name of [`CheckOptions::kernel`]
    /// the names of the modules that the check was asked for: whole, or as written where a root names nothing
    /// the native extensions' modules ([`Builtins::natives`])
    /// the numbers that the checking loop gave the modules' definitions ([`UnfoldRanks`]), once it has begun: each from the turn of its module
    /// the one link to each module that is imported by its whole name ([`DepGraph::link_to`])
    /// The options name directories below the cache that do not lie apart from it ([`Below::dir`]), or an interface cannot be used: the session was called
    /// the others, by their declared names: every run checks them anew
    /// the pack could not be put in the cache directory: the directory and the operating system's error
    /// the pack's own read-back refused it, which is a fault of antt's own: how the cache's writer and reader disagree
    /// the place of the module that is visited next, if it has one ([`DepGraph::takes_another_text`])
    /// the prelude's ids, for what is derived per data type (§6.7); `None` while the prelude
    /// the probe whose contents stand in its place in the run under way ([`Self::judge_the_probes`]), and whether the run is made for notes alone
    /// The reading of names has led to `more` too ([`ModuleReport::walked`]). Of a module that is there already the first place stays, unless
    /// The reading stopped before the end of the text, or met a limit in a declaration: the check that elaborates may read more than it has, so
    /// the roots of the libraries that are not at hand ([`crate::plugin::Plugin::at_hand`])
    /// the roots that were to enter late and could not be loaded, each with why
    /// The session as an elaboration task sees it.
    /// the session was the small one of fixed size given to a result that holds no declarations,
    /// the session's own library
    /// the spellings that an `unfolding` line of the file may write for the abstract definitions of other modules, an item's `as` name
    /// the table's rows by stable name, for the reuse rule's validity test
    /// the tables of the modules that were opened on the way
    /// the task outgrew one of its resource limits: the limit's sentence as a refusal, and the limit with its figures
    /// the task unwound for another reason, an internal invariant of antt's: the panic's sentence
    /// the task's steps by phase: for the report, and for the message
    /// the text
    /// the texts `Q.x` that a member covers ([`Scoper::covered_for_good`])
    /// the threads for that, until the loop takes them
    /// The two that follow are the loop's too, as far as it has come. What rests on which holes.
    /// the two types, and what is said of them. Empty if no comparison is shown
    /// the way in for what the loop has left out of the kernel, where it loads by need (`crate::by_need`)
    /// then, once its text has been walked: its home, and what its last `ruleset` lists
    /// they were written): the normal form as it is, printed with no call shown
    /// this file's RECORD PACK (crate::records; crate::incr::reuse): loaded when the session
    /// Those files' whole heads, for a check that carries: it may share its cache directory with checks that write other files there.
    /// those that could not take their quotes' places, and are still to be told in front
    /// those that stand where a type is SYNTHESIZED. There the contents are part of the text, and a bare hole has nothing to go on
    /// those that the scope check has refused: it runs ahead, so each joins `instances` when a group below it is admitted
    /// those that were plainly skipped ([`crate::incr::reuse::is_plainly_skipped`]): their reports are kept, and a later run says them again
    /// through the line is refused. It counts for nothing in the unfolding order ([`DepGraph::imports_used`])
    /// to explain why the module gets no artifact. All causes are bugs in antt
    /// too, in the order told ([`Admit::can_stand_on_a_line`]): what a line that antt advises writes (`session/words/unfolding_help.rs`).
    /// under [`CheckOptions::record_info`], once its text has been walked
    /// under [`CheckOptions::whole_types`]: its bounds, and the room that is left
    /// Under `record_info`: the modules that were loaded from the cache and have a text, by graph index. Such a module's text has not
    /// unfolding help has given it to: one name for a module in the whole file, so that what two notes spell out can be written together.
    /// unopened it is `head_intact`'s, and the whole file is held to its digest when it is opened
    /// until the scope checker asks: [`Admit::refused_the_open`] takes it. For a group that a host hands over nobody
    /// what enters the kernel before the next group, named there or not: what the header brings under the word `Path` ([`Admit::brought`]), its patterns and its instances
    /// what has been worked out for `depends_on_holes` so far
    /// what holds the parts of its groups that no scope check of antt's made to privacy: set wherever `checks` is, and for a module that its plug-in
    /// what hover shows by declaring site, for an editor's session: the prelude's
    /// what is fetched for the turns, while the loop runs
    /// what is fetched for the visits, from [`DepGraph::load_roots`] to the end of the loop, in a check on several threads
    /// what is to be printed after the check, of what is listed
    /// what is to be said of the terms that wait or waited (`Elab::waiting`): those that the report shows become notes
    /// what its importers' `--@ import` lines record, each that of the view it went through
    /// what its row refers to: what the kernel admitted for it
    /// what its text gathers, as on [`Road::Gathering`]
    /// what passes to each of the first `instances_brought` entries of `instances`, and the names and sets that bring it
    /// what the group being admitted READS of other declarations (crate::incr), collected from
    /// what the import graph needs of the module's source
    /// what the kernel has already of each member
    /// what the libraries pass on, for the display
    /// what the module's scope check, and the plug-in that fills it, looked at in the scope checker's table of globals
    /// what the record says, until the loop is over; and whether modules are opened late, without which none is left unread
    /// what the run left open (spec §5.7)
    /// what the session's OPTIONS fix for every group's key (crate::incr): kernel build,
    /// what the task was deciding when it stopped (`elab::Deciding`, `Elab::keep_question_in`)
    /// what to gather: the entry file only ([`EntryFile::gather`])
    /// what was asked for
    /// what was fetched with `artifact`, from [`DepGraph::read_whole`] until the module's turn is over
    /// what would fit the blanks that are left open
    /// when it turns out to need elaborating ([`DepGraph::ensure_parsed`]) and dropped after it.
    /// where each member's name stands
    /// where each open UNIT began, in the table's rows, in the reports and in the kernel's tables
    /// where that file lies, or where it was looked for in vain ([`below::read_first`]); `None` without a cache
    /// where that is a group's coming upon an item that had not entered: the kernel's name for the item ([`FirstAttempt::came_upon`])
    /// where the group at hand stands ([`Self::place_here`]). Set while [`Self::admit_group_here`] runs, as `opened_here` is
    /// where they stand
    /// where this run has written a file for it
    /// whether a module could come as a part ([`crate::carried`], "which check that is"), or the check carries: settled before the first module is visited
    /// whether a module whose cached file holds with nothing asked of the session may be left UNOPENED: nobody will ask the
    /// whether an import of the entry, directly or through other modules, reached the entry's own
    /// whether imports go round in a cycle
    /// whether its own check met the byte budget in this run
    /// whether one earlier run has compared the lists of all the parts and hashed files that are in the graph or stand ([`DepGraph::bring_the_lists_together`])
    /// whether that file is in part
    /// whether the caller makes the lines of the record of what was judged when the loop is over ([`standing::Front::close`])
    /// whether the editor keeps the session
    /// whether the file that this run takes or writes for it lies at [`Cache::second_place_of`]; settled at its turn
    /// whether the group in hand was handed over by a front end, and not read from a text
    /// whether the kernel got an item when the checking loop took the module in
    /// whether the module's line in the record said so ([`MayRest::as_said`]), and with which mark
    /// whether the run is under `--allow-holes`: no other goes into a cached file that states holes
    /// whether the run takes files from the modules' second places, and puts its own there ([`Cache::second_place_of`]): it is not under `--allow-holes`, and carries nothing
    /// whether this run has lexed and parsed the text ([`DepGraph::ensure_parsed`]); `parsed` itself is
    /// which member the elaboration error arose in, when `built.result` is an error (0 — the
    /// which module each file is
    /// which no flag sizes: the text then says so
    /// while a trial run of the unfolding help is under way (`session/words/unfolding_help.rs`): how many steps each of its elaboration tasks may take
    /// why an item that was needed did not come in, if one did not, and of which module it is: the loop ends, and the check starts over
    /// why some module's RECORD PACK could not be put in the cache directory although its check
    /// why the check cannot be made again: a file that this attempt wrote could not be removed
    /// why the module gets no file, if a limit is the reason: a group felt one that no file states, has no key for want of stack ([`Self::admit_recorded`]), or the look for an `open`'s fields ended at one
    /// Why the module stopped when the checking loop came to it, if it did and that says nothing against its text
    /// written over one plain library, and run under this hook.
    a_cycle: std::cell::Cell<bool>,
    added_natives: String,
    Admit, Announced, FileId, GlobalKind, GlobalTable, Resolution, ScopeError, Scoped, ScopedKind,
    admitted: Vec<KernelRef>,
    admitted_upto: usize,
    again: Option<usize>,
    ahead: ahead::Ahead,
    ahead: bool,
    all: [(std::time::Duration, usize); 7],
    allow_holes: bool,
    allow_holes: bool,
    Alone,
    Antt,
    antt: bool,
    antt_terms::syntax::TmId,
    any: std::cell::Cell<bool>,
    Arena(ArenaRefused),
    arenas: Vec<Vec<&'g crate::ast::Ast>>,
    artifact: Option<CachedFile>,
    artifact_hash: Vec<Option<String>>,
    artifact_intact: Option<Result<(), String>>,
    artifact_unusable: Option<String>,
    asked_for: crate::hash::TextSet<String>,
    asked_for: Vec<String>,
    asked_outside: std::collections::BTreeSet<AskedOutside>,
    asker: Option<usize>,
    assumed: Option<AssumedEntry>,
    at: std::rc::Rc<std::cell::Cell<Option<Span>>>,
    at: Vec<Span>,
    at_its_second_place: std::cell::Cell<bool>,
    at_openings: (usize, usize),
    at_tickets: std::cell::OnceCell<Map<Span, usize>>,
    auxiliary: Vec<AuxReport>,
    available: std::sync::Arc<crate::scope::LoadedModules>,
    axiom_exports: std::sync::Arc<crate::scope::ModuleExports>,
    back_to_entry: bool,
    Beginning,
    begins: &'s [(Link, bool)],
    below: Lower,
    binds: crate::elab::Binds,
    block_use: Option<Box<crate::elab::modules::BlockUse>>,
    block_uses: Option<std::cell::RefCell<crate::elab::modules::BlockUses>>,
    blocks_bind: Vec<String>,
    bodies: (usize, usize),
    both: Vec<crate::elab::NfSide>,
    bottom: std::sync::Arc<crate::message::Bottom>,
    brought_as_path: Vec<GlobalId>,
    brought_items: bool,
    budget: antt_terms::StackBudget,
    Bug(ElabError),
    Bug(String),
    built: Built<Vec<MemberOut>>,
    by: crate::message::StoppedBy,
    by_number: Vec<Vec<Option<(usize, Link)>>>,
    bytes_alone: std::cell::Cell<bool>,
    cached_at: Option<ReadFrom>,
    calls: Vec<(bool, Parts)>,
    came_late: Vec<usize>,
    came_upon: Option<String>,
    came_upon: Option<String>,
    caught: &'s std::cell::RefCell<Vec<crate::report::Caught>>,
    caught: std::cell::RefCell<Vec<crate::report::Caught>>,
    cells: &'a [ViewHashes],
    checks: Option<entry::Maker>,
    Choosing,
    Closing,
    comparison: std::rc::Rc<crate::elab::ComparisonSink>,
    computed_alone: bool,
    const fn send<T: Send>() {}
    const fn shared<T: Send + Sync>() {}
    content: &'a [Option<String>],
    copies: Vec<(usize, antt_text::show::Term)>,
    counters: DeclCounters,
    counts_goals: bool,
    counts_goals: bool,
    covered: Vec<String>,
    crate::elab::BodiesRead,
    cst: &Cst,
    cst: Cst,
    cut_short: Option<Option<ElabError>>,
    cuts.sort_by_key(|cut| cut.0);
    decls: Vec<DeclReport>,
    determined: Vec<Option<crate::elab::determined::How>>,
    determined: Vec<Option<crate::elab::determined::How>>,
    done: &'a [Option<crate::scope::Loaded>],
    done: Vec<Option<crate::scope::Loaded>>,
    done: Vec<Option<crate::scope::Loaded>>,
    door: refining::Door,
    dropped: Vec<usize>,
    edges: Vec<Edge>,
    encode: crate::artifact::ItemEncoder,
    entered: (usize, usize),
    entry: Option<String>,
    entry_begins: Vec<(Link, bool)>,
    entry_begins_by_lines: usize,
    entry_edges: Vec<Edge>,
    entry_limit: Option<ElabError>,
    entry_paths: Option<Vec<crate::scope::PathRead>>,
    entry_unused: Vec<Span>,
    entry_written: usize,
    export_hash: Vec<[Option<String>; 2]>,
    exports: std::sync::Arc<crate::scope::ModuleExports>,
    facts: SourceFacts,
    facts_forged: bool,
    failed: usize,
    fault: &'s TestFault,
    fault: TestFault,
    felt_as_stated: Option<Limit>,
    fields_opened: Option<crate::scope::FieldsOpened>,
    figs: Figures,
    file: FileId,
    file: FileId,
    filed_in_part: std::cell::Cell<bool>,
    Filing,
    filled: Vec<crate::elab::Filled>,
    filled: Vec<Filled>,
    filled: Vec<Filled>,
    filled: Vec<Filled>,
    fn cx(&self) -> TaskCx<'_> {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
    fn from(r: SessionRefused) -> Self {
    fn has_handed_over(&self) -> bool {
    fn home(&self) -> Option<Home> {
    fn led_into(&mut self, more: Vec<crate::scope::Walked>) {
    fn notes_a_cycle(&self, graph: &DepGraph) -> bool {
    fn over(file: FileId, globals: Globals, table: Table) -> Elaborating {
    fn panic(self) -> ! {
    for (from, to, put) in cuts {
    for_a_print: bool,
    for_its_turn: std::cell::RefCell<Option<Box<fetched::WithTheFile>>>,
    for_the_editor: std::cell::RefCell<Option<ForTheEditor>>,
    for_turns: Option<fetched::ForTurns>,
    for_visits: Option<fetched::ForVisits>,
    free_names: Vec<(String, Option<String>)>,
    front: Option<(standing::Front, bool)>,
    further: bool,
    gather: Gather,
    gather: std::cell::Cell<Gather>,
    Gathering(Gather),
    globals: &'a Globals,
    globals: &'s Globals,
    globals: Globals,
    globals: Globals,
    globals: Globals,
    globals: Globals,
    Globals::try_with_limits(limits).map_err(|why| {
    globs: Vec<crate::scope::GlobRead>,
    goals: crate::elab::GoalSink,
    goals: Vec<Goal>,
    goes_by_the_record: bool,
    graph: &'a DepGraph,
    group_is_built: bool,
    group_reads: Vec<crate::incr::GroupRecord>,
    groups: Vec<Vec<antt_terms::globals::ItemRef>>,
    grown_to: std::cell::Cell<usize>,
    has_second_places: bool,
    hashed: crate::hash::TextMap<String, usize>,
    hashes_stated: std::cell::OnceCell<bool>,
    header: &'s tree::Header,
    header: &'s tree::Header,
    header_warnings: Vec<crate::scope::HeaderWarning>,
    headers: Vec<tree::HeaderRead>,
    heads: Option<crate::elab::reached::Numbers>,
    heads: std::sync::Arc<crate::elab::reached::Heads>,
    heads: std::sync::Arc<tree::Heads>,
    heads_for_an_interface: std::cell::RefCell<Map<usize, Vec<u8>>>,
    heads_of: usize,
    heads_written: std::cell::RefCell<Map<usize, Vec<u8>>>,
    height: Vec<u64>,
    held: usize,
    home: Home,
    homes: std::sync::Arc<Map<FileId, String>>,
    however_long: bool,
    idle: crate::hash::TextSet<String>,
    if !span.holds_in(src) {
    in_a_trial: Option<u64>,
    in_a_trial: Option<u64>,
    in_flight: Option<(
    in_front: Vec<(crate::elab::NfSide, crate::matter::ShownTerm)>,
    in_order: (usize, usize),
    in_place: bool,
    index: ByName,
    info: Vec<Info>,
    info: Vec<Info>,
    info: Vec<Info>,
    info: Vec<Info>,
    instances: Vec<GlobalId>,
    instances_brought: usize,
    instances_pass: Vec<(crate::ast::Passes, Vec<(GlobalId, crate::ast::Passes)>)>,
    instances_read: Map<Option<crate::scope::ModuleId>, (InstancesSoFar, crate::records::Read)>,
    is_begun: bool,
    items: std::collections::BTreeMap<String, u128>,
    Judging,
    judging_a_probe: Option<(Span, bool)>,
    judging_a_probe: Option<(Span, bool)>,
    keeps_its_imports: bool,
    kept.push_str(&src[pos as usize..span.end as usize]);
    kept: Option<Box<KeptRefusals>>,
    kept: std::cell::Cell<bool>,
    kept: std::collections::VecDeque<(Scoped, Declared)>,
    kept_whole: std::cell::RefCell<Map<usize, Vec<u8>>>,
    kernel: KernelRef,
    kernel: Option<&'static str>,
    kernel_prefix: &'s str,
    kernel_prefix: String,
    key_prefix: Vec<u8>,
    kind: crate::report::DeclKind,
    known: Known,
    known: Vec<(
    kref: KernelRef,
    laid_out_at: u32,
    laid_out_from: Option<usize>,
    layer: Vec<u64>,
    layers: Vec<u64>,
    leave_unopened: bool,
    led_into: Vec<String>,
    left_behind: Option<String>,
    left_for_other_limits: crate::hash::Set<usize>,
    let (kept, mut line, mut at) = (kept.trim(), String::new(), 0);
    let arena = antt_terms::syntax::ArenaCapacity::with_nodes(1 << 16);
    let below = |items: &[crate::cst::DeclId], around: &Around, within| -> Vec<_> {
    let comments = comments(toks);
    let comments = comments[first..].iter().take_while(|c| c.end <= span.end);
    let first = comments.partition_point(|c| c.start < span.start);
    let from_to = |kw: TokIx, wh: TokIx| {
    let head = |name: TokIx, ty| text(toks.span(name).join(cst.expr_span(toks, ty)));
    let limits = antt_terms::store::Limits::on(stack).with_arena(arena);
    let marks = marks.iter().map(|(at, mark)| (*at, *at, *mark));
    let mut cuts: Vec<_> = marks
    let mut firsts = crate::hash::TextMap::default();
    let mut kept = String::new();
    let mut out = Map::default();
    let mut pos = span.start;
    let mut work = below(&cst.file, &"".into(), None);
    let sig = |name: TokIx, ty| {
    let site = |t: TokIx| Site {
    let text = |span: Span| one_line(src, &comments, &toks.layout_on_one_line(span), span);
    let under = |shown: String, around: &str, of: &str| match (around, of) {
    library_named: crate::hash::TextMap<String, usize>,
    Limit(Limit),
    Limit(Refusal, crate::elab::error::LimitMet),
    limit_felt: Option<Limit>,
    line
    Lines,
    links: crate::hash::TextMap<String, Link>,
    list: std::cell::Cell<u128>,
    listed: std::cell::RefCell<Option<(Home, LastListed, SealedAs)>>,
    lists: antt_text::binary::NodeLists,
    lists_gone: std::cell::RefCell<ListsGone>,
    lists_were_held: bool,
    loaded_texts: Vec<usize>,
    loader: Option<crate::by_need::Loader>,
    loader: Option<walks::Lent>,
    looked_at: crate::scope::LookedAt,
    looked_at: usize,
    looked_at: Vec<usize>,
    looks_up_late: bool,
    lost_beneath: Vec<String>,
    lost_files: Vec<usize>,
    may_cite: Option<entry::MayCite>,
    may_rest_on_a_hole: std::collections::BTreeMap<usize, MayRest>,
    memory: bool,
    memory: DeclMemory,
    memory_limit: bool,
    mentioned: Vec<String>,
    mentions: Vec<Mention<()>>,
    met_for_opening: std::cell::RefCell<Vec<bool>>,
    met_the_budget: std::cell::Cell<bool>,
    metas: (u32, u32),
    micros: u64,
    missed: Vec<crate::scope::Missed>,
    mod_lines: std::sync::Arc<tree::ModLines>,
    mods: Vec<DepModule>,
    Module(usize),
    module: &'s str,
    module: &'s str,
    modules: Vec<ModuleReport>,
    more: Option<held::More>,
    most_levels: usize,
    name: TokIx,
    Named(&'c str, &'c OfTheNamed),
    named: (String, Map<Vec<u32>, Vec<String>>),
    named: Option<String>,
    names: Vec<Span>,
    names: Vec<String>,
    names_of_the_header: Vec<crate::scope::Brought>,
    names_pass: admit::NamesPass,
    native_exports: Vec<NativeModuleEntry>,
    natives_beneath: Vec<String>,
    next_binds: crate::elab::Binds,
    next_blocks_bind: Vec<String>,
    next_patterns_read: Vec<crate::scope::PatternRead>,
    next_rebinds: Vec<String>,
    next_walked: Option<crate::incr::key::KeyParts>,
    nf_jobs: Vec<crate::elab::NfJob>,
    no_advice: bool,
    no_advice: bool,
    no_body: bool,
    no_files: Vec<(std::path::PathBuf, String)>,
    no_fold: bool,
    no_module: bool,
    Nobodys,
    node: std::cell::Cell<Option<u32>>,
    nodes: std::sync::Arc<crate::elab::around::Nodes>,
    normal_alone: bool,
    not_admitted: crate::elab::NotAdmittedSink,
    not_at_hand: Vec<String>,
    not_entered: Option<crate::by_need::NotEntered>,
    not_read_back: u32,
    not_read_back: Vec<(String, String)>,
    NotApart(String),
    note_types: bool,
    note_types: bool,
    notes: Vec<Note>,
    NotReadBack(String),
    on: SpentOn,
    one: crate::message::Part,
    open_refused: bool,
    opened: usize,
    opened_here: std::sync::Arc<[crate::scope::OpenedHere]>,
    opened_late: crate::by_need::OpenedLate,
    Option<antt_terms::syntax::TmId>,
    order: Vec<usize>,
    order_made_anew: bool,
    other: crate::message::Part,
    out
    outside: std::cell::RefCell<Map<usize, std::sync::Arc<crate::scope::ModuleExports>>>,
    over_a_part: std::cell::RefCell<Set<usize>>,
    over_files: std::cell::Cell<[bool; 2]>,
    over_parts: bool,
    pack: Option<crate::incr::reuse::PackFile>,
    packs_unwritten: Option<String>,
    parked: Vec<Mention<usize>>,
    parsed: Option<Box<Result<(Tokens, Cst), ElabError>>>,
    passed_over: bool,
    passed_over: Vec<(String, crate::artifact::Refused)>,
    passes: std::sync::Arc<crate::passes::Tables>,
    paths: Vec<crate::scope::PathRead>,
    patterns_read: Vec<crate::scope::PatternRead>,
    pending: Pending,
    phases: std::cell::Cell<crate::elab::PhaseSteps>,
    place: Vec<usize>,
    places: crate::hash::TextMap<String, usize>,
    places: usize,
    plain: Vec<(usize, String)>,
    plain_below: Vec<std::path::PathBuf>,
    prim: Option<Prim>,
    prim: Prim,
    prim: Prim,
    prim_exports: &'s std::sync::Arc<crate::scope::ModuleExports>,
    Printing {
    privacy: Option<entry::Privacy>,
    Project(ElabError),
    pub arena: antt_terms::syntax::ArenaCapacity,
    pub coerced: antt_terms::syntax::DefId,
    pub dec: antt_terms::syntax::SortRef,
    pub id: antt_terms::syntax::SortRef,
    pub j: antt_terms::syntax::DefId,
    pub j_sym: antt_terms::syntax::DefId,
    pub placeholder: bool,
    pub refl: antt_terms::syntax::ConRef,
    pub tr: antt_terms::syntax::DefId,
    pub unit: antt_terms::syntax::RecordId,
    pub why: antt_terms::ReserveError,
    pub(crate) static ALL_WAS_GONE_THROUGH: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
    pub(crate) static COMPARED: std::cell::RefCell<Vec<String>> = const { std::cell::RefCell::new(Vec::new()) };
    pub(crate) static COMPUTED_FORMS_TOOK: std::cell::Cell<u64> = const { std::cell::Cell::new(0) };
    pub(crate) static CYCLES_THAT_MENTIONS_CLOSE: std::cell::RefCell<Vec<Vec<String>>> = const { std::cell::RefCell::new(Vec::new()) };
    pub(crate) static EVERY_LINE_HOLDS: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
    pub(crate) static HEADER_TAKEN_FOR_ANOTHER: std::cell::RefCell<Option<String>> = const { std::cell::RefCell::new(None) };
    pub(crate) static KEPT_AT_ONCE: std::cell::RefCell<Vec<usize>> =
    pub(crate) static NORMAL_FORMS_BEGUN: std::cell::Cell<u32> = const { std::cell::Cell::new(0) };
    pub(crate) static THE_AXIOMS_LINE_IS_DROPPED: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
    pub(crate) static THE_HELP_TAKES_NO_WHOLE_PATH: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
    qualifiers_like_modules: std::collections::BTreeMap<String, bool>,
    question: crate::elab::QuestionSink,
    question_met: Option<ElabError>,
    question_met: Option<ElabError>,
    rank: Vec<u64>,
    ranks: Option<Vec<u64>>,
    reach_a_hole: crate::hash::Set<usize>,
    reach_pieces: std::cell::RefCell<crate::scope::ReachPieces>,
    reads_missing: Option<String>,
    rebinds: Vec<String>,
    recorder: &'s crate::incr::Recorder,
    recorder: crate::incr::Recorder,
    Refused(SessionRefused),
    refused: Vec<String>,
    refused_late: Vec<(String, WhyNot)>,
    report: DeclReport,
    reported: Set<Span>,
    resolutions: Vec<Resolution>,
    rests_as_said: crate::hash::TextMap<String, String>,
    rests_on: RestsOn,
    rests_on_holes: RestsOn,
    result: Result<T, ElabError>,
    root: Option<usize>,
    row_index: crate::incr::NameIndex,
    said: Option<u128>,
    saw: Box<[u32]>,
    Scoper, Site, Toks,
    sealed_as: SealedAs,
    self, AHolesNormalForm, ASidesNormalForm, ItsOwnRun, Recording, ShowingAComparison,
    send::<crate::incr::Recorder>();
    send::<Declared>();
    send::<FunctionOutcome>();
    send::<Table>();
    session_wanted: bool,
    sets_to_come: std::cell::RefCell<Map<usize, Vec<Waits>>>,
    sets_wait: bool,
    settled_anew: bool,
    shared::<crate::elab::hand::Stand>();
    shared::<crate::elab::Place>();
    shared::<crate::elab::Shared>();
    shared::<crate::incr::GroupRecord>();
    shared::<crate::records::Record>();
    shared::<crate::report::Caught>();
    shared::<DeclReport>();
    shared::<Filled>();
    shared::<GlobalTable>();
    shared::<Info>();
    shared::<Keyed>();
    shared::<Scoped>();
    shared::<Toks<'static>>();
    shares: antt_text::door::parts::Shares,
    short: bool,
    shown: std::cell::RefCell<Map<usize, (String, Option<std::sync::Arc<crate::artifact::Shown>>)>>,
    shown: Vec<(usize, antt_terms::syntax::TmId)>,
    shown_above: Result<std::collections::BTreeMap<usize, crate::carried::Shows>, String>,
    shown_through: std::collections::BTreeMap<String, Vec<String>>,
    signature: crate::report::Signature,
    signatures: Map<Site, String>,
    signatures: Map<Site, String>,
    signatures: Map<Site, String>,
    signatures: Map<Site, String>,
    signatures: Map<Site, String>,
    since: std::time::Instant,
    skeleton: Vec<Option<ImplicitBinder>>,
    skeleton: Vec<Option<ImplicitBinder>>,
    skipped: Vec<DeclReport>,
    skipped_on_reads_unknown: crate::hash::TextSet<String>,
    some_waited: bool,
    sorted: std::collections::BTreeMap<String, usize>,
    source_hash: String,
    spans: crate::elab::Spans,
    specs: Vec<MemberSpec<'g>>,
    spent: Option<Box<crate::elab::Spent>>,
    src: &'s str,
    src: &str,
    stack: bool,
    stands_here: crate::elab::Place,
    start_over: Option<(String, crate::artifact::Refused)>,
    stated: graph::OfStatedImports,
    static FIRED: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
    static PLANTED: std::cell::RefCell<Option<Fault>> = const { std::cell::RefCell::new(None) };
    step_limit: bool,
    steps: DeclSteps,
    stopped_by_its_text: Map<usize, Vec<usize>>,
    stopped_for: std::cell::Cell<Option<NotTheTexts>>,
    sums: std::cell::RefCell<Map<usize, String>>,
    synthesized: Vec<Span>,
    table: &'a Table,
    table: &'s Table,
    table: Table,
    table: Table,
    table: Table,
    table: Table,
    tactic_calls: Option<Vec<TacticCall>>,
    text: ModuleText,
    text: std::cell::RefCell<std::sync::Arc<str>>,
    TheBuilds,
    toks.trivia
    toks: &Tokens,
    toks: Tokens,
    told: Told,
    took: Took,
    tree: tree::Tree,
    turn_over: bool,
    type Around = std::rc::Rc<str>;
    types: Parts,
    unfolded: std::cell::RefCell<String>,
    units: Vec<(crate::elab::RowMark, usize, usize)>,
    unopened: Vec<usize>,
    unread: Option<Box<standing::Unread>>,
    unreadable: Vec<(std::path::PathBuf, String)>,
    unscoped_instances: Vec<GlobalId>,
    unsolved: Vec<crate::elab::meta::Unsolved>,
    unused: Vec<Span>,
    Unwritten(String),
    user: bool,
    Vec<antt_text::readback::WrittenCall>,
    views: crate::by_need::SharedViews,
    waited: crate::elab::meta::StillWaiting,
    Waiting,
    waiting: std::cell::RefCell<std::collections::VecDeque<(TokIx, crate::elab::Unfilled)>>,
    waiting: Vec<crate::report::Waits>,
    waits: Vec<(usize, String)>,
    walked: std::cell::Cell<Option<crate::incr::key::KeyParts>>,
    walked: Vec<crate::scope::Walked>,
    wanted: Option<Wanted>,
    was_parsed: bool,
    where_blocks: bool,
    while let Some((d, around, within)) = work.pop() {
    while let Some(c) = kept[at..].chars().next() {
    whole: (String, crate::hash::TextSet<std::sync::Arc<str>>),
    whole: bool,
    whole: std::cell::Cell<(usize, usize, usize)>,
    whole_limit: std::cell::Cell<Option<(u64, u64)>>,
    whole_types: &'s Option<crate::elab::HoverRoom>,
    whole_types: Option<crate::elab::HoverRoom>,
    with_markers: Vec<usize>,
    with_no_body: usize,
    workers: Option<walks::Employed>,
    writes_names: std::cell::Cell<bool>,
    written: usize,
    written: Vec<antt_text::readback::WrittenCall>,
    written_at: std::cell::OnceCell<ReadFrom>,
    }
    }
    }
    }
    }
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
    };
#[allow(unused_imports)]
#[cfg(test)]
#[cfg(test)]
#[cfg(test)]
#[cfg(test)]
#[cfg(test)]
#[cfg(test)]
#[cfg(test)]
#[cfg(test)]
#[cfg(test)]
#[cfg(test)]
#[derive(Clone)]
#[derive(Clone, Copy)]
#[derive(Clone, Copy)]
#[derive(Clone, Copy)]
#[derive(Clone, Copy)]
#[derive(Clone, Copy, Debug)]
#[derive(Clone, Copy, Debug)]
#[derive(Clone, Copy, Default)]
#[derive(Clone, Copy, Default)]
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[derive(Clone, Debug, Default)]
#[derive(Clone, Default)]
#[derive(Clone, PartialEq, Eq, Debug)]
#[derive(Default)]
#[derive(Default)]
#[derive(Default)]
#[derive(Default)]
#[derive(Default)]
#[derive(Default)]
#[derive(Default)]
#[derive(Default)]
#[derive(Default)]
#[derive(Default)]
#[derive(Default)]
#[derive(Default)]
#[derive(Default)]
) -> Map<Site, String> {
);
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
// What goes to a thread that checks a body, or comes back from it.
//! `Elaborating`, elaborates each group against the kernel (spec §4) and submits it through the
//! and a declaration group's scope error rejects that group the same way, while a lexical,
//! declaration keeps its name in scope and its dependents are rejected as such (spec §1.2),
//! error, from one pass ([`check_with`]): its admitter,
//! go-to-definition and coloring), the table of declared names with their signatures as
//! kernel's front door, recording a status per declaration — a rejected or hole-bearing
//! layout or parse error still stops the file where it is.
//! lexing, layout, parsing, then scope checking group by group with each group's names entering
//! scope as they are declared, ahead of its admission where its syntax gives them — and keeps what the later consumers read: the laid-out tokens and
//! the concrete syntax (the formatter, the editor's tokens), the resolution table (spec §3.3:
//! The session (spec §1.2): drives one surface file through the phases in declaration order —
//! written (hover; read off the syntax after the pass, `declared_signatures`), and the first
///
///
/// (`antt_terms::globals::Def::unfold_rank`; [`numbered`]): where conversion meets two different definitions, it unfolds first the one whose module has the
/// (spec §4.7).
/// (which goes on to the module's artifact and the next module), when the cache was given extra
/// [`antt_text::show::ROOT_WORD`]: `package.lib.M.x` reads `lib` among the libraries alone, whatever the file binds.
/// [`PackSaver::finish`] after the module loop; a drop waits too, so no save outlives the graph's
/// [`SessionRefused::Arena`]: the reservation of the session's term arena was refused — an
/// `antt_terms::native::NativeExtension::module`). Such a module's text ships with its extension.
/// `Prim.Axiom`, the derivation library, a native extension's module); or nobody's, as an entry file's is.
/// `stack` is the budget of the check that stopped.
/// `use Prim.Axiom.{lem}`. No file on disk, like `Prim`.
/// `use` line or by its path.
/// `use` lines. So the checking loop reads it with nothing elaborated when it has come to the end of the order, fetches what the paths lead
/// A [`crate::by_need::Loader`]'s counts.
/// A module's number is worked out when the checking loop comes to it ([`UnfoldRanks::come_to`]), and not for the whole graph beforehand:
/// A normal form, if there is one; what is shown of it, with the calls that stand for parts of that; and the bodies that count as read.
/// A session for a result that holds no declarations (a library or module that stopped before
/// address-space limit such as `ulimit -v`, the system's commit limit, or sizes that do not fit —
/// All of it is read off the syntax alone, whether or not the file was scope-checked here.
/// and the rest ([`Pending`]: kind, signature state, counters), gathered as the group is
/// anything was elaborated): the kernel's prelude over the smallest arena a session takes, a few
/// as `c : T`. Behind it stands, in a comment, each head around it that binds what it may mention, as written, the outermost first, so that
/// between them resolved (or not, with the reason), and a dependencies-first order.
/// bits of a hash of its name, which tell two modules of one height apart. The layer is its library's over the
/// budget all but spent).
/// bug, reported as an internal error), or native extensions named by the project file that cannot be had (the
/// By which road a session goes: who elaborates the imports ([`elaborate_graph`]), whether the
/// declaration, and for a constructor or a field that of its `data` or `record`, if that has parameters.
/// elaborated and admitted and read when its reports are built ([`Figures::report`]). One per
/// elaborated, and every module's tactics.
/// elaboration.
/// entry file gathers, and whether modules are printed.
/// entry's own `Elaborating` takes over ([`Elaborating::for_entry`]).
/// environment's doing, reported as such), or the prelude failing to elaborate (the elaborator's
/// every file from `prelude/Prim.antt`, visible unqualified (shadowable) and as `Prim.…` in the
/// exiting 3 (2 for a size that can never fit); see `placeholder`.
/// file is checked.
/// file then extends), the elaborator's table, its ids, its names as imports, and its written
/// For each module of the graph the number that its definitions carry in the kernel, each before its own place in the module
/// greater number. The number is a function of the import graph beneath the module,
/// group, made when its admission starts and carried in its `Elaborated*` value — never session
/// half of its [`Figures`]).
/// hovers as one. A quoted text keeps its blanks: it would else be another text. `marks`: [`Tokens::layout_on_one_line`].
/// How many bytes of the heads of `module _` blocks [`declared_signatures`] puts behind a declaration, at most. The outermost head is shown whatever
/// How many instances stand above a place, and the innermost named block around it.
/// How the session under the built-in prelude can fail to come up: its arena refused (the
/// implicit skeleton and §4.11's verdicts.
/// In a run that allows holes: which kernel items of a module MAY REST ON A HOLE. It is kept for each module that has a hole or reaches one by its imports, for the
/// index, and what hover shows of the modules' names, marked with the module's name: the written signatures of the modules that were
/// inside `where` blocks too when `where_blocks`), by the declaring token's site: a signature,
/// into every session, under the kernel prefix `Prim.Axiom.`, but NOT open: a file writes
/// It is a reserved word like any other: a thing so named is written `«package»`.
/// It is elaborated after `Prim.Axiom` into a session that enables the extension. A file names it by a
/// Its `Display` is the text, remedies included, that `antt check` and its kin print before
/// its length.
/// its name: so a cycle is seen without a walk of the way at every visit. No name stands on it twice.
/// kernel. The compiler of matches builds its index equations from these (matches §7, §6.7).
/// libraries that it depends on, and at least that of every module that it imports (under a resolver that goes by no project
/// MiB of address space, so that it is almost never refused, even on an error path. `Err` if it is.
/// module's artifact line, among the lines of the next module that hands over a pack; and the
/// modules above to ask ([`crate::by_need::Directory::may_rest`]): a cached module none of whose items may rest on a hole is left unopened, and has no row to tell.
/// Of an import whose check had stopped: by what, and where it began ([`WhyNot::Stopped`]).
/// of the process goes on from them.
/// of whitespace, line breaks included, a single space — a signature written over several lines
/// only then is it known which modules its text names by a path ([`DepGraph::go_by_the_paths_read`]).
/// or a data or record head, from its name through the end of its type; a constructor or field
/// or the kernel's built-in definitions could not be admitted (no room in the arena, or a stack
/// outcome is reported, in the modules' order, when the next pack is handed over or by
/// outside the task (whose own state is lost when it unwinds). One per declaration, handed to each run of its task.
/// principles, their statements and the axioms `lem` and `ac`. Elaborated right after the prelude
/// project file's fault, in [`natives_of`]'s words).
/// report per module in elaboration order, each module's export set (or why it has none) by graph
/// row for them: [`axioms_rested_on`] names them where something rests on them.
/// signatures.
/// stands above all whose items its own can mention ([`DepGraph::no_two_tie`]), and a file checked alone and its directory take the same steps.
/// state, so no group's figures can reach another group's report.
/// table, from module to module too.
/// The axioms of [`AXIOM_MODULE_NAME`], by their whole names. The kernel of every session of this crate holds them with no body, and no module's report has a
/// The built-in module `Prim.Axiom` (prelude/Axiom.antt; docs/elaborator/s1 §1.4): the classical
/// The built-in prelude's declarations as the kernel knows them (spec §1.4): elaborated before
/// The built-in prelude's module name: open in every file, importable as itself, never a library's.
/// The built-in prelude, elaborated ([`prelude`]): the session it was checked into (which the
/// The comment spans among a file's trivia, in source order.
/// The definitions of one `mutual` block, elaborated.
/// The elaborating admitter: owns the kernel session and the elaborator's global table while a
/// The entry file's text, for [`elaborate_graph`]. What it names by a path is known once it is read, which takes the tables of the modules on its
/// the kernel-side prefix of every prelude name
/// The modules a file reaches through its `import`s, each read once and parsed only when it is elaborated (or the library has a sub-module of it), with the edges
/// The modules on the way from a root of the graph to the module that is being visited, in order, and each one's place by
/// The modules' record packs, saved one at a time on a thread of their own beside the driver
/// The names a group has declared and not yet filled, oldest first ([`declare_rows`]).
/// The places of the graph's modules: hashed for a look-up, which it derefs to, and in the order of the names.
/// The prefix of every native extension's module name (`Prim.Native.Nat`;
/// The prelude's source, and the file id its sites carry (no file on disk).
/// The probes `{! e !}` of a function's declaration, or of a `mutual` block of functions, and what its runs have found out about them
/// The source under `span` on one line: comments (given in source order) left out and each run
/// The tables a session holds once the prelude and an entry's imports are admitted, which the
/// the text explains its variables, and a signature's line is still text inside its block: `keep : A → A -- under module _ (A : Type 0)`. The heads are those of the `module _` blocks around the
/// there are no libraries). "Imports" leaves out a module that only `use` lines which nothing uses name ([`DepGraph::imports_used`]). So a module
/// there, borrowed or copied. The methods that run a task are methods of this.
/// threads ([`Cache::threads`]); on the calling thread otherwise, or when the pack has nothing
/// time it gives is no longer time the driver waited.
/// to write, or when the system refuses the thread. A save reads nothing the driver writes. Its
/// to, and goes on if modules have entered.
/// Under `ANTT_CACHE_DEBUG` the line of a pack saved this way comes later than it did: after its
/// What [`elaborate_graph`] hands back: the session with every module of the graph in it, one
/// What [`TaskCx::the_one_unlike_pair`] gives: the two halves, and at how many places the two sides have them.
/// What [`walk_antt`] will not pass over, each with the directory it stands in.
/// What `ANTT_CACHE_DEBUG`'s lines on a whole check go by (docs/packaging.md): counts that nothing else reads. They are the graph's, so that a copy
/// What a `mutual` function block's task hands over per member: its
/// What a check on [`Road::Named`] tells beside its reports.
/// What a declaration group will report besides its steps, gathered as it goes (the `pending`
/// What a declaration's task leaves for a refusal at a resource limit, most of it for the message, kept
/// What a refusal at a limit says of the comparison that it stopped in ([`limit_built`]).
/// What a scope check of one text is given, whoever admits its groups ([`with_what_it_is_given`]).
/// What a session keeps for [`settle_depends_on_holes`] from one call to the next. It goes with that session's globals and
/// What admitting a holed declaration by its signature alone came to.
/// What fills the fields of these names of [`Checked`], and of its table.
/// What has come of [`long_sides`]' jobs.
/// What hover shows for each name a file declares (through `module _`, `mutual` and `private`;
/// What is to be told of a record pack's save that failed ([`pack_saved`]).
/// What is told of a run: its refusal, goals, notes and hovers.
/// What one declaration group will report besides its goals, errors and notes: its kernel steps
/// What running an elaboration task needs of the session: fields of [`Elaborating`], described
/// What stands for the heads that it leaves out.
/// What the admission of one function declaration leaves in the session besides the kernel's items:
/// What the checked file of a module that was not admitted whole says of the declarations that were not.
/// What the checking loop knows of the modules that it has come to, for whoever judges or writes a cached file.
/// What the copy of a normal form tells beside its text ([`TaskCx::normal_forms`]), each with its job's `goal`.
/// What the last `ruleset` of a text lists, if that is one name.
/// whatever else the session holds and in whatever order that came in: the module's layer (6 bits), its height over the modules that it imports (12), and
/// Where the names of a text lead ([`read_by_names_alone`]).
/// Where the time of the thread that chooses goes, for a line under `ANTT_CACHE_DEBUG`. Nothing else goes by it.
/// Which member of a `mutual` block of functions a thing belongs to.
/// Whose a row or a kernel item is ([`DepGraph::owners`]): a module's, by its number; the build's own (the prelude,
/// Why a declaration's elaboration task ended with no result.
/// Why a module stopped, or was not stopped and yet gets no checked file, where that says nothing against its text.
/// Why a session could not be opened. Nothing was read, checked or written.
/// Why the declarations of a module, or of several together, are not all admitted.
/// written by `Elaborating::commit_function`.
const _: () = {
const AXIOM_FILE: FileId = FileId(u32::MAX - 3);
const AXIOM_PREFIX: &str = "Prim.Axiom.";
const HEADS_LEFT_OUT: &str = "…";
const HEADS_SHOWN: usize = 4096;
enum NotTheTexts {
enum PackLost {
enum PreludeError {
enum Road<'c> {
enum SpentOn {
enum TaskStopped {
enum Whose {
fn declared_signatures(
fn placeholder_globals(stack: antt_terms::StackBudget) -> Result<Globals, SessionRefused> {
impl Elaborating {
impl Elaborating {
impl From<SessionRefused> for PreludeError {
impl OfTheNamed {
impl SessionRefused {
impl std::error::Error for SessionRefused {}
impl std::fmt::Display for ArenaRefused {
impl std::fmt::Display for SessionRefused {
mod admit;
mod below;
mod checked;
mod checking;
mod checks;
mod declarations;
mod fetched;
mod files;
mod functions;
mod graph;
mod groups;
mod held;
mod imported;
mod options;
mod prelude;
mod record_use;
mod recorded;
mod reports;
mod rests;
mod standing;
mod tactics;
mod task;
mod texts;
mod to_come;
mod walks;
mod words;
pub const AXIOM_MODULE_NAME: &str = "Prim.Axiom";
pub const AXIOM_SRC: &str = include_str!("../prelude/Axiom.antt");
pub const BUILT_IN_AXIOMS: [&str; 2] = ["Prim.Axiom.lem", "Prim.Axiom.ac"];
pub const NATIVE_MODULE_PREFIX: &str = "Prim.Native.";
pub const PRIM_FILE: FileId = FileId(u32::MAX);
pub const PRIM_MODULE_NAME: &str = "Prim";
pub const PRIM_SRC: &str = include_str!("../prelude/Prim.antt");
pub const ROOT_WORD: &str = antt_text::show::ROOT_WORD;
pub enum SessionRefused {
pub fn one_line(src: &str, comments: &[Span], marks: &[(u32, &str)], span: Span) -> String {
pub mod entry;
pub mod kernel;
pub mod native_walk;
pub mod operators;
pub struct ArenaRefused {
pub struct Prim {
pub use below::{Archive, Below, FileBelow, HandedBack, Lent, Own};
pub use checked::*;
pub use checks::*;
pub use held::Held;
pub use imported::{Imported, Imports};
pub use options::*;
pub use prelude::*;
pub use record_use::{NotUsed, RecordFrom, RecordUse};
pub use reports::*;
pub use rests::*;
pub use standing::have_moved;
pub use texts::*;
pub use tree::afar::homes::{Reported, misses_a_name, tell_where_names_are};
pub use tree::{Child, Kept, afar::passed_on_below};
pub(crate) const PRIM_PREFIX: &str = "Prim.";
pub(crate) fn comments(toks: &Tokens) -> Vec<Span> {
pub(crate) mod ahead;
pub(crate) mod hooks;
pub(crate) mod host;
pub(crate) mod instances;
pub(crate) mod refining;
pub(crate) mod tree;
pub(crate) use below::Stated;
pub(crate) use below::{lines_not_pub, part_names, parts_of};
pub(crate) use below::{Lower, ReadFrom};
pub(crate) use checking::ListAhead;
pub(crate) use fetched::ForLoads;
pub(crate) use files::*;
pub(crate) use found::{as_it_calls_itself, module as module_as_it_is_named};
pub(crate) use functions::*;
pub(crate) use graph::*;
pub(crate) use standing::KeptRefusals;
pub(crate) use standing::MET_EARLIER;
pub(crate) use standing::room_for_terms;
pub(crate) use stops::*;
pub(crate) use tree::afar::passed_on_beside;
pub(crate) use walks::{Drawn, GIVEN};
struct Assumed {
struct Beside {
struct Built<T> {
struct ByName {
struct ByNamesAlone {
struct ByNeedTold {
struct Compared {
struct Declared {
struct DepGraph {
struct DepModule {
struct Elaborated {
struct ElaboratedFunctionGroup<'g> {
struct Elaborating {
struct EntryTables {
struct EntryText<'s> {
struct Figures {
struct ForTheEditor {
struct FunctionOutcome {
struct Given<'s> {
struct GiveupSink {
struct InPart {
struct LongSides {
struct MayRest {
struct MemberOut {
struct OfTheNamed {
struct Owners<'g> {
struct PackSaver {
struct Pending {
struct Prelude {
struct Probes {
struct Refused {
struct RestsOn {
struct SoFar<'a> {
struct StoppedBelow {
struct TaskCx<'s> {
struct TimeSpent {
struct Told {
struct Unadmitted {
struct UnfoldRanks {
struct UnlikePair {
struct Way {
thread_local! {
thread_local! {
thread_local! {
thread_local! {
thread_local! {
type Forms = (
type InstancesSoFar = (usize, Option<crate::scope::ModuleId>);
type LastListed = Option<(Span, crate::ast::Head)>;
type SealedAs = Option<std::sync::Arc<[(String, crate::scope::OnALine)]>>;
use admit::*;
use antt_terms::globals::TaskCost;
use antt_terms::Globals;
use antt_terms::store::Tables;
use antt_text::atoms::Unmarked;
use antt_text::names::Made as MadeSegment;
use antt_text::refusal::Refusal;
use antt_text::show::Home;
use checking::elaborate_graph;
use crate::artifact::AskedOutside;
use crate::ast::{GlobalId, ImplicitBinder};
use crate::cst::Cst;
use crate::elab::around::Covered;
use crate::elab::error::{CutShort, ElabError, ElabErrorKind, Limit};
use crate::elab::OfTheHeader;
use crate::elab::{Filled, Gather, Global, Goal, Info, KernelRef, Table, Took};
use crate::hash::{Map, Set};
use crate::message::{Parts, WhyNot};
use crate::report::CaughtDuring::{
use crate::report::{Note, NoteKind};
use crate::scope::ResKind;
use crate::scope::{
use crate::span::Span;
use crate::token::{self, TokIx, Tokens, Trivium};
use crate::{layout, parse};
use groups::*;
use recorded::*;
use std::ops::ControlFlow;
use std::sync::atomic::{AtomicU64, Ordering::SeqCst};
use tree::Link;
use words::{found, stops, telling, unfolding_help};
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
};
};
};
