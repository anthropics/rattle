

















                                        .is_some_and(|(own, run)| own.ends_with(&run))
                                    && (advice(&own_said).zip(advice(&run_said)))
                                && [&own.kind, &run.kind] == [&ElabErrorKind::NoProofFound; 2]
                                .to_string(),
                                .to_string(),
                                blanks_bare(&own).starts_with(&blanks_bare(&run))
                                found.push(asked);
                                let mut said = said.clone();
                                more.push((g, asked));
                                named.push(g)
                                named.push(g);
                                return Vec::new();
                                said.advice().map(crate::message::antt_syntax::parts)
                                said.drop_the_hints_on_unfolding();
                                said.to_string()
                                | ElabErrorKind::KernelRejected(antt_terms::ErrorKind::Internal)
                                || begins(own_said.finding(), run_said.finding())
                                || blanks_bare(&bare(&own_said)) == blanks_bare(&bare(&run_said))
                            "it got past the `open` line, but the text that uses the line's operators had not been parsed"
                            "it stopped at a resource limit: a trial run gets a fifth of the steps that one task may take, or what the runs before it have left of that, so with this line written the declaration may still be admitted"
                            "{}: {}",
                            (Some(_), asked) if asked.may_unfold && found.len() == MOST_LED_TO => {
                            (Some(g), _) if self.table.whether_it_waits_or_not(g).private => {
                            (Some(g), asked) if asked.may_unfold => {
                            // (another module's private definition stands in a body that this one may see only if that body's own line unfolds it)
                            // (or both go on with such hints, which differ)
                            // (or the hint stands between what was found and what both advise last)
                            // (plain: the two were printed under different symbols)
                            _ => {}
                            begins(own.plain_words(), run.plain_words())
                            crate::report::abridged(&bug.words())
                            crate::report::HELP_MET_A_BUG,
                            crate::report::one_place_apart(&own.plain_words(), &run.plain_words())
                            ElabErrorKind::Internal
                            if !on_the_line.chain(asked_for).any(|it| *it == g) {
                            k,
                            let (own_said, run_said) = (own.message.plain(), run.message.plain());
                            let advice = |said: &crate::message::Message| {
                            let asked_for = more.iter().map(|(again, _)| again);
                            let bare = |said: &crate::message::Message| {
                            let begins = |own: String, run: String| {
                            let on_the_line = line.iter().map(|(_, on_it)| on_it);
                            more.push(list);
                            own.span == run.span
                            own.span == run.span && matches!(run.kind, NoProofFound | TacticRefused)
                            return Vec::new();
                            self.a_body_was_missed(group);
                            use ElabErrorKind::{NoProofFound, TacticRefused};
                            }
                            }
                            }
                            }
                            };
                            };
                            };
                        "it mentions a declaration that was not admitted".to_string(),
                        "it was not refused, and something in it stays undetermined".to_string(),
                        (refused.errors.first().zip(first)).is_some_and(|(own, run)| {
                        (refused.errors.first().zip(first)).is_some_and(|(own, run)| {
                        (refused.errors.first().zip(first)).is_some_and(|(own, run)| {
                        )
                        ));
                        );
                        );
                        .and_then(|(own, run)| {
                        .filter(|_| !help.refused_alike)
                        _ => todo.push(next),
                        break HelpOutcome::NotKnown(
                        break HelpOutcome::NotKnown(
                        break HelpOutcome::NotKnown("it stopped at a resource limit".to_string());
                        break HelpOutcome::NotKnown(format!(
                        continue;
                        DefBody::Sealed => match self.asked(&def.name) {
                        DefBody::Withheld => {
                        for (g, asked) in its {
                        help.leads_to = self.led_to_from(&refused.name, named, scope);
                        if !had.clone().any(|it| it == list.0) {
                        let had = (line.iter().map(|it| it.1)).chain(more.iter().map(|it| it.0));
                        let named = line.iter().map(|(_, g)| *g).collect();
                        matches!(
                        }
                        }
                        }
                        });
                        });
                        });
                        });
                        },
                    && !row.private
                    && row.unfoldable
                    && seen.passed_on_by(definition).is_none() =>
                    (!asked.behind_package).then(|| crate::names::shown(path).into());
                    (0, false) => HelpOutcome::MayNot,
                    (0, true) => return None,
                    (_, asked) => help.shut.push(asked),
                    (_, asked) if help.shut.contains(&asked) => {}
                    (Some(_), _) if let Some(its) = self.asked_by_its_line(&definition) => {
                    (Some(_), _) if let Some(list) = self.asked_by_a_bundle(&definition, scope) => {
                    (Some(g), _) if line.iter().any(|(_, on_it)| *on_it == g) => {}
                    (Some(g), _) if more.iter().any(|(again, _)| *again == g) => {}
                    (Some(g), asked) if asked.may_unfold => more.push((g, asked)),
                    );
                    );
                    // (a run has fewer steps than the declaration's own would: its stop there says nothing of the text with the line written)
                    // (the declaration's own may go on with a hint on what does not unfold, which this run has unfolded)
                    // (the text was parsed before this run's unfolding showed the record)
                    // (what is on the line already, or was asked for twice, is not added again)
                    _ => HelpOutcome::StillRefused,
                    asks = asked_by(&report);
                    break HelpOutcome::NotKnown(
                    break HelpOutcome::NotKnown(
                    by_its_tactic =
                    e.kind,
                    ElabErrorKind::NoProofFound | ElabErrorKind::TacticRefused
                    Err(whole) => whole == definition,
                    false => crate::names::shown(&path).into_owned(),
                    help.apart_at = (refused.errors.first().zip(first))
                    help.found_no_proof =
                    help.refusal = first.map(|e| e.words().into_owned());
                    help.refused_alike =
                    if first.is_some_and(|e| crate::scope::left_unparsed(&e.message)) {
                    if first.is_some_and(|e| e.limit == Some(crate::elab::error::Limit::Steps)) {
                    if first.is_some_and(|e| e.limit.is_some()) {
                    if let Some(bug) = first.filter(|e| own(&e.kind)) {
                    let &ItemRef::Def(next) = item else { continue };
                    let own = |k: &ElabErrorKind| {
                    let Some(def) = self.globals.def(next).filter(|_| met.insert(next.0)) else {
                    match def.body {
                    Ok(row) => self.table.whether_it_waits_or_not(*row).opens_by() == Some(c),
                    return (Some(g), none);
                    self.table.whether_it_waits_or_not(g).private || self.no_path_leads_to(it);
                    true => crate::names::written_behind_package(&path),
                    || matches!(e.kind, NoProofFound | TacticRefused)
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    };
                    };
                !asks && named(definition).map(|it| definitions.push(it)).is_some()
                && report.errors.first().is_some_and(of_another)
                && spent + SHORT_TRIALS.1 < share
                (!hidden || asked.written_as.is_some()).then_some((g, asked))
                ) && refused.errors.first().is_some_and(|own| own.span != e.span)
                .chain(help.added.iter().map(|a| a.written_as.clone()))
                .chain(spared.iter().map(|s| !s));
                .collect();
                .collect();
                .collect();
                .expect("counted above");
                .filter(|(_, row)| match row {
                .filter_map(|(name, stays)| stays.then_some(*name))
                .filter_map(|g| sealed(&self.table, &g))
                .find(|it| !ways.a_block_takes(antt_text::show::first_name(&it.0)))
                .is_some_and(|(first, _)| seen.hides_a_library(&self.place_here(), first)),
                .is_some_and(|first| first.kind == ElabErrorKind::TypeMismatch),
                .map(|(spelling, _)| spelling.as_str()),
                .map(|_| true)
                .or_else(|| free.iter().position(|(_, of)| of.is_none()))
                // (an axiom has no body that could wait on a definition, so none is run here)
                // (the text has holes, so no line can get it admitted: with this one it is refused no more)
                _ => definition,
                asked.written_as =
                asks = asked_by(&report);
                break HelpOutcome::StillRefused;
                break match (help.runs, help.shut.is_empty()) {
                continue;
                declared: a.declared_as.clone()?,
                e.limit == Some(crate::elab::error::Limit::Steps)
                for item in self.globals.mentions_of(ItemRef::Def(d)) {
                help.added.push(asked);
                help.added.retain(|_| spared.next() == Some(false));
                help.asks_still = more.into_iter().map(|(_, asked)| asked).collect();
                help.leads_to = self.led_to_from(&refused.name, named.collect(), scope);
                help.steps = spent;
                help.with_use_lines = with_use_lines(&written, &help.added, &mut self.free_names);
                if self.sealed_as.is_some()
                let declared = || crate::names::shown(&self.table.get(*g).name).into_owned();
                let first = path.split('.').next()?;
                let hidden =
                let mut spared = spared.into_iter();
                let named = (line.iter().map(|(_, g)| *g)).chain(more.iter().map(|(g, _)| *g));
                let path = asked.mounted.as_deref().unwrap_or(whole);
                let path = seen.by_the_mounts(&path);
                let read = on_a_line(*at).map(str::to_string);
                let whole = || (!declared_as.contains('.')).then_some(definition);
                line.push((at, g));
                match self.asked(&definition) {
                matches!(
                None => Some(crate::names::shown(whole).into_owned()),
                None if kept || way.as_ref().is_some_and(|it| it.is_out_of_reach()) => {
                None if none.behind_package => Some(crate::names::written_behind_package(whole)),
                of: modules.iter().position(|m| Some(*m) == a.module())?,
                out.pop();
                out.push_str(&from[..name]);
                out.push_str(&from[..name]);
                read.or_else(|| (!a_text).then(declared))
                report = self.run_and_withdraw(tk, &copy, share - spent);
                rest = &from[name + stars + 1..];
                rest = &from[name..];
                self.a_body_was_missed(&report.name);
                self.table.home.texts(definition).find(free).or_else(whole)
                short = false;
                Some(antt_text::show::Spelling::Through(path)) => path,
                Some(match seen.hides_a_library(&self.place_here(), first) {
                Some(name) => Some(crate::names::shown(&name).into_owned()),
                Status::Admitted | Status::Axiom => break HelpOutcome::Admitted,
                Status::HasHoles => break HelpOutcome::HolesLeft,
                Status::Rejected => {
                Status::Skipped => {
                Status::Unsolved => {
                struck.get_or_insert((had, help.added.len()));
                use ElabErrorKind::{NoProofFound, TacticRefused};
                || (shown.print()).contains(name.trim_matches(antt_text::atoms::HOLE))
                }
                }
                }
                }
                }
                }
                })
                })
                };
            && (help.shut.iter()).all(|it| crate::report::omega_reads(&it.definition))
            && help.steps < share
            && names_omega(refused)
            && spared.contains(&false)
            && spared.contains(&true)
            (asked.may_unfold && asked.written_as.is_some()).then_some((g, asked))
            (false, Some(passed)) => (passed.iter())
            (help.asks_still, help.shut) = (help.added.split_off(added), shut);
            (help.refusal, help.refused_alike, help.apart_at) = (None, false, None);
            (help.runs, struck) = (help.runs + 1, None);
            (it.message).adding(|| Some(added.clone()), |message| added.apply(message));
            (named && (a_text || line.trim_start().starts_with("unfolding "))).then_some(text)
            (self.table.by_need_if_any()).is_some_and(|it| it.left_out(&self.globals, c));
            (Some(g), asked) if asked.may_unfold => {
            (true, _) if ways.has_blocks() => {
            (true, _) | (false, None) => Some(declared_as),
            (true, true) => {
            ..none
            .collect();
            .collect();
            .filter(|(place, _)| !a_text || at.start < place.start)
            .filter_map(|g| Some(sealed(&self.table, g)?.0))
            .map(|(at, g)| {
            // (a limit or a tactic's no in a short run says nothing of the line: it is not told, and what it asks for is tried)
            // (a line's name may come by a row that has no right to unfold; the item's own path has it, if that leads there)
            // (a short run that comes to the no of another call is made again in full, if the share has room)
            // (in a text the place is that of the very token that the scope checker read as the name, on whichever line of the text)
            // (its own path serves with no `use` line)
            // (of what a block keeps out of reach, only a spelling that the scope checker has passed is known to have the right)
            // (the last line was run, and refused: what is not tried is the next)
            // (the row mark is taken anew: the unit has filled no row yet, and the rows that just came must outlast an undo)
            // (what stands as its author wrote it is text alone)
            // what the last refusal asked for: what can be added, and what cannot
            _ => None,
            _ => None,
            _ => None,
            _ => true,
            _ => {
            added: Vec::new(),
            antt_text::show::items_shown(term).any(|item| item == it.definition)
            antt_text::show::Spelling::Through(path)
            apart_at: None,
            as_declared: self.sealed_as.is_none(),
            asks_still: Vec::new(),
            behind_package: (mounted.split_once('.'))
            copy.sealing.unfolding = (line.iter().zip(stays))
            copy.sealing.unfolding.clone_from(&line);
            crate::by_need::opens(&self.globals, list, sealed).then_some(())?;
            declared_as: None,
            declared_as: Some(row.name.to_string()),
            definition: definition.to_string(),
            first == *text || !self.table.bound_in_the_group(first)
            for (g, asked) in more {
            for definition in std::mem::take(&mut asks) {
            found_no_proof: false,
            free[at].0.clone()
            free[at].1 = Some(m.to_string());
            help.added.truncate(asked);
            help.leads_to = self.led_to_from(&refused.name, named, scope);
            help.line = names.map(|names| format!("unfolding {}", names.join(" ")));
            help.runs += 1;
            help.shut.clear();
            help.steps += report.steps.elaboration + report.steps.kernel;
            help.steps += report.steps.elaboration + report.steps.kernel;
            if (report.errors.iter()).any(|e| e.limit == Some(crate::elab::error::Limit::Body)) {
            if asked.written_as.is_none() && !self.no_path_leads_to(whole) {
            if help.line.is_none() && !help.as_declared {
            if help.runs == TRIAL_RUNS || help.steps >= share || in_vain {
            if more.is_empty() {
            if reason.0.iter().any(|said| matches!(said, Clause::OfTheseKinds { kinds: Kinds::AFactAboutNumbers { .. } }))))
            if report.status == Status::Admitted {
            if short
            if short && report.status == Status::Rejected && first.is_some_and(for_want_of_steps) {
            leads_to: Vec::new(),
            left_out: !at_home && row.unfoldable && left_out,
            left_out: false,
            let (_, asked) = self.asked(&self.globals.def(list)?.name);
            let (name, c) = (asked.declared_as.as_ref()?, self.table.get(row?).opens_by());
            let (row, mut asked) = self.asked(whole);
            let added = crate::matter::Added::SealedHere { definitions };
            let at = (free.iter().position(|(_, of)| of.as_deref() == Some(*m)))
            let before = src.get(..at.start as usize)?;
            let by_a_line = by_a_line.filter(|_| at_home || way.is_some());
            let by_a_line = seen.by_a_line_that_passes(&place, (c, definition), &none_passed);
            let first = antt_text::show::first_name(text);
            let first = report.errors.first();
            let for_want_of_steps = |e: &crate::elab::error::ElabError| {
            let had = (help.added.len(), help.shut.clone());
            let in_vain = short && short_runs == SHORT_TRIALS.0;
            let kept = name.contains('.') && self.no_path_leads_to(whole);
            let kept = row.private && self.table.keeps_from_here(definition, &row.name, row.kind);
            let left = share - help.steps;
            let line = &before[before.rfind('\n').map_or(0, |nl| nl + 1)..];
            let list = self.table.whether_it_waits_or_not(g).opens_by()?;
            let may = sure && asked.may_unfold && asked.written_as.is_some();
            let most = if short { SHORT_TRIALS.1 } else { u64::MAX };
            let mut copy = group.clone();
            let mut copy = group.clone();
            let mut more = Vec::new();
            let mut report = self.run_and_withdraw(tk, &copy, most.min(share - help.steps));
            let mut short = by_its_tactic && help.steps >= TRIALS_OF_A_TACTIC;
            let mut todo: Vec<_> = (named.drain(..))
            let name = it.declared_as.as_deref().unwrap_or_default();
            let named = !text.is_empty() && !text.contains(char::is_whitespace);
            let named = line.iter().map(|(_, g)| *g).collect();
            let names: Option<Vec<String>> = (written.iter().cloned())
            let none_passed = Default::default();
            let of_another = |e: &crate::elab::error::ElabError| {
            let place = self.place_here();
            let report = self.run_and_withdraw(tk, &copy, left);
            let reports = self.units[0].1;
            let spent = help.steps + report.steps.elaboration + report.steps.kernel;
            let stays = (group.sealing.unfolding.iter())
            let sure = !kept || self.written_here(whole, name, c?).is_some();
            let text = src.get(at.start as usize..at.end as usize)?;
            let way = seen.out_of_reach(definition);
            let whole = &*seen.by_the_mounts(match &way {
            line.truncate(group.sealing.unfolding.len() + asked);
            line: None,
            load(self);
            match report.status {
            may.then(|| super::found::asked_for(&asked))
            may_unfold: at_home || row.unfoldable && !left_out,
            may_unfold: false,
            modules.push(module);
            mounted: Some(mounted).filter(|it| it != definition),
            no_use_line: Vec::new(),
            None => LineName::Behind {
            of_a_mismatch: (refused.errors.first())
            of_an_abbreviation: !group.sealing.opaque,
            on_the_line: written.iter().cloned().collect(),
            outcome: HelpOutcome::MayNot,
            refusal: None,
            refused_alike: false,
            Related::Abstract { definition } => Some(definition.clone()),
            Related::Guessed { definition } => {
            return (None, none);
            return (None, none);
            return None;
            return None;
            return None;
            return None;
            runs: 0,
            self.begin_unit();
            self.close_unit(true);
            self.globals.limits().max_steps / TRIAL_SHARE,
            self.open_for_a_line(&line.iter().map(|(_, g)| *g).collect::<Vec<_>>(), scope);
            self.open_for_a_line(&named, scope);
            self.units[0].1 = reports;
            short_runs += u32::from(short);
            shut: Vec::new(),
            Some(here) => LineName::Here(here.clone()),
            steps: 0,
            tk.span(*name),
            under_what_is_shown: false,
            while let Some(d) = todo.pop() {
            whole.set_left(room);
            with_use_lines: None,
            written_as = match by_a_line {
            written_as,
            written_as: None,
            {
            {
            |table: &crate::elab::Table, g: &GlobalId| table.whether_it_waits_or_not(*g).opens_by();
            || group.sealing.no_help
            || refused.signature != crate::report::Signature::Admitted
            || self.judging_a_probe.is_some()
            || self.no_advice
            || self.table.anything_came_since(&self.globals, items)
            }
            }
            }
            }
            }
            }
            }
            }
            }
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
            },
            };
            };
            };
        &mut self,
        &mut self,
        &mut self,
        &self,
        (modules.iter().zip(under)).map(|(m, under)| (m.to_string(), under)),
        (refused, scope): (&DeclReport, &mut GlobalTable),
        (self.globals).set_limits(limits.with_max_steps(limits.max_steps.min(most)));
        (self.recorder, self.note_types, self.gather) = (recorder, note_types, gather);
        (Some(g), asked)
        );
        .collect()
        .collect();
        .collect();
        .filter(|(name, _)| name.is_empty())
        .filter_map(|(_, of)| of.clone())
        .filter_map(|r| match r {
        .map(|m| {
        // (`None`: a text's name that could not be read off the text. Then no line is given)
        // (a lower build step drops a body that no `unfoldable pub use` passes on, so no trial run could open it)
        // (at the group's place; listed nowhere, for the reason above)
        // (no line is given that the file cannot write)
        // (of a named block: by the name that a line gives it, or its whole path; no `use` line is made up for it)
        // (only what is all stars: `(?0 * x)` stays)
        // (such a refusal gets no record, so what is looked at here is no read of anybody's)
        // (through a row for its module it is named in that module's own table, and unfolds as it was declared to)
        // (what stands before the definition's name is of a block's line, and stays there)
        // (what the run leaves to the kernel is under its share too)
        // A definition to whose module no path leads may cost the help its line. One more run says whether the others suffice.
        // its line is read off the text. A host's group gives each name a place "where an error is reported", which need
        // not hold the name; there, what does not stand on a line that begins `unfolding` is given as it was declared.
        // The names on the line as they are written: a text may have a definition under another name (`use M.{f as g}`), so
        c: antt_terms::syntax::DefId,
        clippy::disallowed_fields,
        clippy::disallowed_methods,
        clippy::disallowed_methods,
        clippy::disallowed_methods,
        clippy::disallowed_methods,
        crate::elab::unfold::unfolds_with_its_line(ts, it, &|_| false, &symbol, &may_be_named)
        declared_as: &str,
        definition: &str,
        definition: &str,
        found
        found.sort_by(|a, b| a.definition.cmp(&b.definition));
        group: &Scoped,
        group: &str,
        help.outcome = loop {
        help.under_what_is_shown = the_types_show_no_operation(refused, &help.shut);
        if !definitions.is_empty() {
        if !modules.contains(&module) {
        if asks.is_empty() {
        if help.outcome == HelpOutcome::Admitted
        if help.outcome == HelpOutcome::MayNot
        if help.runs > 0 {
        if let (Some(whole), Some(room)) = (&self.whole_types, room) {
        if let Some(((added, shut), asked)) = struck {
        if matches!(&**found, Finding::OfATerm { expected, actual, .. } if !shows(expected) && !shows(actual)))
        if matches!(&**found, Finding::OfATerm { reason, .. }
        if refused.status != Status::Rejected
        if row.name.contains('.') && written_as.is_none() && (at_home || row.unfoldable) {
        if self.loader.is_some() && self.units.len() == 1 {
        it.related.retain(|it| match it {
        let &(_, _, items) = self.units.last().expect("a group's unit is open");
        let (at, share) = (
        let (before, from) = rest.split_at(at);
        let (mut by_its_tactic, mut short_runs, mut struck) = (false, 0, None);
        let (ts, it) = (self.globals.terms(), (definition, ty));
        let a_text = self.sealed_as.is_some();
        let asked = Asked {
        let asks = (it.related.iter()).any(|it| matches!(it, Related::Abstract { .. }));
        let at_home = crate::elab::at_home(definition, &row.name, &self.kernel_prefix);
        let closed = out.ends_with('(') && from[name + stars..].starts_with(')');
        let for_prints = self.table.in_a_trial.replace(true);
        let free = |text: &&str| {
        let gather = std::mem::take(&mut self.gather);
        let in_a_trial = self.in_a_trial.replace(most);
        let kind = |g: &GlobalId| self.table.whether_it_waits_or_not(*g).kind;
        let left_out =
        let limits = self.globals.limits();
        let lists = Vec::from_iter(rows.filter(|g| kind(g) == crate::scope::GlobalKind::Bundle));
        let may_be_named = |it: &str| match self.asked(it) {
        let module = a.module()?;
        let mounted = seen.whole_by_the_mounts(definition);
        let mut asks = asked_by(refused);
        let mut definitions = Vec::new();
        let mut found = Vec::new();
        let mut help = UnfoldingHelp {
        let mut line = group.sealing.unfolding.clone();
        let mut met: crate::hash::Set<u32> = (named.iter())
        let mut written_as = (self.written_here(definition, &row.name, c)).or_else(through_a_row);
        let name = 1 + from[1..].bytes().take_while(u8::is_ascii_digit).count();
        let named = |whole: &String| {
        let nameless = |a: &Asked| a.written_as.is_none() && self.no_path_leads_to(&a.definition);
        let names = self.sealed_as.iter().flat_map(|it| it.iter());
        let none = Asked {
        let note_types = std::mem::replace(&mut self.note_types, false);
        let on_a_line = |at: crate::span::Span| {
        let own = definition.strip_suffix(declared_as) == Some(&*self.kernel_prefix);
        let recorder = std::mem::take(&mut self.recorder);
        let report = self.function_by_the_core(tk, copy).report;
        let room = self.whole_types.as_ref().map(|room| room.left());
        let row = (self.table).row_that_is(&[KernelRef::Sealed(c), KernelRef::Def(c)]);
        let rows = (names.filter(|it| !it.0.contains('.'))).filter_map(|it| it.1.clone().ok());
        let ScopedKind::Function { name, .. } = &group.kind else {
        let sealed =
        let sealed = self.globals.lookup(definition)?;
        let seen = crate::elab::seen::Seen::new(&self.table, &self.globals, &unlisted);
        let seen = crate::elab::seen::Seen::new(&self.table, &self.globals, &unlisted);
        let Some((g, row)) = row.filter(|it| it.1.opens_by().is_some()) else {
        let Some(c) = self.globals.lookup(definition) else {
        let spared: Vec<bool> = help.added.iter().map(nameless).collect();
        let src = tk.src();
        let stars = from[name..].len() - from[name..].trim_start_matches(" *").len();
        let symbol = |s| Some(self.globals.def(s)?.name.clone());
        let through_a_row = || match seen.out_of_reach(definition)? {
        let ty = self.globals.def(self.globals.lookup(definition)?)?.ty;
        let unlisted = crate::incr::Recorder::default();
        let unlisted = crate::incr::Recorder::default();
        let ways = &self.table.home.ways;
        let written = match (own, &self.sealed_as) {
        let written: Vec<Option<String>> = (line.iter())
        lists.first()?;
        lists.into_iter().find_map(|g| {
        match (name > 1 && stars > 0, closed) {
        mut named: Vec<GlobalId>,
        names,
        names.push(match &a.written_as {
        of_the_header,
        out.push_str(before);
        reason = "asked in a run of a group that is refused, as in `asked`: the answer goes into no cache"
        reason = "asked in a run of a group that is refused, as in `asked`: the answer goes into no cache"
        reason = "asked in a run of a group that is refused, as in `asked`: the answer goes into no cache"
        reason = "asked in a run of a group that is refused. If a later run admits the group, the answer is dropped; the answer goes into no record, and a module's kept refusals, which hold it, rest on all that lies below"
        report
        return None;
        return None;
        return Vec::new();
        scope: &mut GlobalTable,
        scope: &mut GlobalTable,
        seen.out_of_reach(definition).is_some()
        self.begin_unit();
        self.between_units(|it| it.enter_the_rows(&lists, Some(scope)));
        self.between_units(|it| it.open_under((rows, &[]), Some(scope)));
        self.close_unit(false);
        self.globals.set_limits(limits);
        self.in_a_trial = in_a_trial;
        self.table.in_a_trial.set(for_prints);
        ShownTerm::NotWritten(_) => true,
        ShownTerm::Term(term) | ShownTerm::Clipped(term, _) => operations().any(|it| {
        Some(Box::new(help))
        tk: Toks<'_>,
        use antt_terms::globals::{DefBody, ItemRef};
        while !named.is_empty() {
        written.map(|name| crate::names::shown(name).into_owned())
        {
        {
        {
        |m: &&str| (free.iter()).any(|(name, of)| name.is_empty() && of.as_deref() == Some(*m));
        }
        }
        }
        }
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
        }),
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
    #[expect(
    #[expect(
    #[expect(
    #[expect(
    #[inline(never)]
    (first.related.iter())
    ) -> Option<(GlobalId, Asked)> {
    ) -> Option<Box<UnfoldingHelp>> {
    ) -> Option<String> {
    ) -> Vec<Asked> {
    ))
    )]
    )]
    )]
    )]
    // the modules of what has no name here, in the order in which they are met
    ///
    /// (`Elaborating::caught`): a check of antt's own that fails in a trial run has failed. `most`: how many steps each elaboration task of the run may take.
    /// [`Self::asked`] of the first bundle that the header brings by name and that opens `definition`.
    /// [`UnfoldingHelp::leads_to`] for the refused `group`, from the definitions `named`. It goes by the kernel's lists of mentions, through every body that would
    /// `copy`, a function's group, run through the elaboration and the kernel's check; what the kernel took is withdrawn, and
    /// `definition` and which was declared as `declared_as`. Its own module's definition: by that name, less the named blocks around the group. Another's: by the first of the
    /// `refused` is what the run of `group`, a function's, came to. If it was refused after its signature stood, and its first
    /// added to its line; refused again, with what that refusal asks for added too; [`TRIAL_RUNS`] times at most. Together the runs have a share of the steps
    /// asked for that is not on the line already, or, by a refusal that names `omega`, only operations that it reads; for a group whose host wants no such help; and in a run that judges a probe. (Only the elaboration's refusals ask for anything, and of a declaration
    /// error waited on abstract definitions, the declaration is run again with those that its module may unfold
    /// gathered for another command, and no count of the internal errors that stopped a task. The LIST of those stays
    /// host's group has no header: there the declared name is all that is known ([`UnfoldingHelp::as_declared`]).
    /// How the file can write, on an `unfolding` line of the group that is being admitted, the abstract definition `c`, whose whole name is
    /// If `definition` is an `abbrev` with an `unfolding` line, and this module may unfold and can name all that the line opens: [`Self::asked`] of those.
    /// its own name, `Q.x`, `Q.AA.x` behind a module that was passed on, and last its path, whole or as the file's mounts write it, where a `use` line names its module. A
    /// Kept out of line: `admit_group`'s frame lies under every task.
    /// Loads the bodies that a run with `rows` on its line can look through. (The kernel holds nothing of the group, so its unit can be closed meanwhile. Within another unit nothing is loaded, and a miss starts the check over.)
    /// nothing else of the run is kept but its report: no read, no hover type, no room for types printed whole, nothing
    /// qualifier that a parameter of a `module _` block around the group hides (`Elaborating::admit_declared`). The shortest kind comes first:
    /// so it is asked, and then nothing is run.)
    /// spellings that the scope checker has passed for such a line ([`crate::scope::Admit::can_stand_on_a_line`]), except those behind a
    /// that one task may take ([`TRIAL_SHARE`]): no run is begun once it is spent, and no elaboration task of a run may take more than is left of it. `None`: there is nothing to say. That is so where nothing was
    /// that the elaboration refused the kernel has taken nothing. Were that ever otherwise a run would meet its names taken:
    /// The row of the abstract definition whose kernel name is `definition`, if the table has one, and what is said of it to
    /// the user. The body must be here: a lower step may have left it out.
    /// unfold with all of them on the line.
    /// What a refusal asks for is untouched. Only if it asks for nothing, a line tells what it guesses and the text can name on an `unfolding` line.
    /// Whether the module that declares `definition` is out of the text's reach. (No read is recorded, as in [`Self::asked`].)
    added: &[Asked],
    Asked, HelpOutcome, LineName, MOST_LED_TO, SHORT_TRIALS, TRIAL_RUNS, TRIAL_SHARE,
    fn asked(&self, definition: &str) -> (Option<GlobalId>, Asked) {
    fn asked_by_a_bundle(
    fn asked_by_its_line(&self, definition: &str) -> Option<Vec<(GlobalId, Asked)>> {
    fn between_units(&mut self, load: impl FnOnce(&mut Self)) {
    fn led_to_from(
    fn no_path_leads_to(&self, definition: &str) -> bool {
    fn open_for_a_line(&mut self, rows: &[GlobalId], scope: &mut GlobalTable) {
    fn run_and_withdraw(&mut self, tk: Toks<'_>, copy: &Scoped, most: u64) -> DeclReport {
    fn written_here(
    for a in added {
    for a in added.iter().filter(|a| a.written_as.is_none()) {
    free: &mut [(String, Option<String>)],
    if left < modules.iter().filter(|m| !has_one(m)).count() {
    if modules.iter().any(of_the_header) {
    let found = refused.errors.first().and_then(|e| e.message.matter());
    let found = refused.errors.first().and_then(|e| e.message.matter());
    let has_one = |m: &&str| free.iter().any(|(_, of)| of.as_deref() == Some(*m));
    let left = free.iter().filter(|(_, of)| of.is_none()).count();
    let mut modules: Vec<&str> = Vec::new();
    let mut names: Vec<LineName> = written.into_iter().map(LineName::Here).collect();
    let mut out = String::with_capacity(words.len());
    let mut rest = words;
    let of_the_header =
    let of_the_header = (free.iter())
    let operations = || (shut.iter()).filter(|it| may_be_a_native_operation(&it.definition));
    let shows = |shown: &ShownTerm| match shown {
    let Some(first) = refused.errors.first() else {
    let under: Vec<String> = (modules.iter())
    let written: Vec<String> = written.iter().cloned().collect::<Option<_>>()?;
    matches!(found, Some(Matter::TypeMismatch(found))
    matches!(found, Some(Matter::TypeMismatch(found))
    out
    out.push_str(rest);
    pub(in crate::session) fn tell_the_guess(&self, it: &mut ElabError) {
    pub(in crate::session) fn try_what_was_asked_for(
    Some(WithUseLines::new(
    TRIALS_OF_A_TACTIC, UnfoldingHelp, WithUseLines, may_be_a_native_operation,
    use crate::matter::reason::{Clause, Kinds};
    use crate::matter::{Matter, ShownTerm, type_mismatch::Finding};
    use crate::matter::{Matter, type_mismatch::Finding};
    while let Some(at) = rest.find('?') {
    written: &[Option<String>],
    }
    }
    }
    }
    }
    }
    }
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
) -> Option<WithUseLines> {
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//!
//! A refusal holds, as data, the abstract definitions that it waited on ([`Related::Abstract`]). The session tries them: it
//! a unit that does not stay ([`Elaborating::begin_unit`]), which is how a probe is judged ([`Elaborating::judge_the_probes`]).
//! runs the declaration again with those names added to its `unfolding` line, through the elaboration and the kernel's check, as
//! The verdict is that of the text as written. What the runs find is a report.
//! Which `unfolding` line does this declaration need? (spec §4.14, "What a refusal asked for".)
/// [`UnfoldingHelp::under_what_is_shown`]
/// [`WithUseLines`] for a line that has `written` already and to which the last run added `added`. `None`: a name of `written` could not be read
/// `words` with each metavariable bare: `?0` for `(?0 * *)`. A metavariable is shown applied to a `*` for each proposition symbol that was
/// assumed where it was made, which is one more for each definition that a trial run adds to the line. So two refusals that differ in
/// brings in under a name already (which is hidden where the line stands, or antt would have written it), or the names have run
/// of the header's stands there with an empty name. A module that has none is given the first that is left, and keeps it.
/// off the text, something that was added has neither a name here nor a row to tell its module by, its module is one that the header
/// out. `free`: the names that the new lines can take ([`crate::scope::Admit::free_for_a_use_line`]), each with the module that has it; a module
/// that alone say the same.
/// The kernel names of the abstract definitions that `refused`'s first error waited on.
/// Whether `refused`'s first error names `omega` for a fact about numbers.
fn blanks_bare(words: &str) -> String {
fn names_omega(refused: &DeclReport) -> bool {
fn the_types_show_no_operation(refused: &DeclReport, shut: &[Asked]) -> bool {
fn with_use_lines(
impl Elaborating {
pub(in crate::session) fn asked_by(refused: &DeclReport) -> Vec<String> {
use crate::ast::GlobalId;
use crate::elab::error::{ElabError, ElabErrorKind, Related};
use crate::elab::KernelRef;
use crate::report::{
use crate::scope::GlobalTable;
use crate::scope::Scoped;
use super::{DeclReport, Elaborating, ScopedKind, Status, Toks};
}
}
}
}
}
}
};
