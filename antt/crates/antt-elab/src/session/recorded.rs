






















                                let fixity = f.fixity.as_ref().map(crate::artifact::fixity_json);
                                serde_json::json!([f.row.map(named), f.labels, fixity])
                            "antt used `{row}` without recording that `{}{name}` depends on it (at {place} in antt's own source)",
                            "antt: {prefix}{name}: checked as usual, but NOT cached: antt's cache writer and reader disagree about it ({why}). It will be elaborated again next run. This is a bug in antt, not in the file: please report this line."
                            "antt: {prefix}{name}: NOT cached for the same kind of reason, and further declarations of this file like it are not listed."
                            false => "its refusal",
                            fields.iter().map(one).collect()
                            let one = |f: &crate::scope::FieldOpened| {
                            pf.pack.remove(&own_key);
                            self.kernel_prefix
                            true => "items admitted on trust",
                            true if declared.ahead => "the fields that it opens",
                            };
                        "{name}: reused ({})",
                        (self.decls[reports..].iter()).all(|d| d.status != Status::Rejected);
                        )
                        )),
                        )),
                        // (a group that felt the limit gets no record to install)
                        // (an older one under the run's own key would be found first)
                        1..=3 => crate::report::say(format_args!(
                        4 => crate::report::say(format_args!(
                        _ => {}
                        admitted,
                        d.record = record_use.clone();
                        declaration: name.clone(),
                        during: CaughtDuring::ReadingBackWhatTheCacheWrote,
                        felt_the_limit: false,
                        format!(
                        if plain.is_some() {
                        installed: true,
                        key,
                        let named = |g| self.table.stable_name(&self.globals, g).to_string();
                        let names = |fields: &crate::scope::FieldsOpened| -> serde_json::Value {
                        match admitted {
                        name,
                        None => r.name.to_string(),
                        pf.dirty = true;
                        pf.dirty |= pf.pack.keep_as(&rkey, own_key);
                        pf.pack.put(record);
                        pf.stats.made += 1;
                        reads,
                        record.report.0 = self.fields_opened.as_ref().map(names).into();
                        self.table.rhash(&self.globals, id),
                        self.table.stable_name(&self.globals, id),
                        Some((a, b)) => format!("{a} {b}"),
                        what: why.to_string(),
                        }
                        }
                        };
                    "a test's fault".into(),
                    "an internal check failed while `{}` was elaborated",
                    "antt: `{}{name}` was checked and accepted, but it is NOT cached because of a bug in antt: {fault}. Until the bug is fixed, this module and the modules that import it are checked from source on every run. Your files are not at fault. Please report this line to antt's owners. Other declarations in this module with the same fault are not listed.",
                    "the name at {} is bound again inside its own binder's scope",
                    "the variable at {} refers to a binder of another kind",
                    "the variable at {} refers to a binder that is not among the binders around it: the binder {}",
                    "{}: no record, and no artifact for its module or the modules that import it: it is nested too deep for the stack left where its cache key is taken; it was checked as usual (a run with more stack left records it)",
                    && members.iter().all(|it| whole.contains(it))
                    ));
                    );
                    .and_then(|place| crate::incr::out_of_order(&r.name, place));
                    .and_then(|row| self.table.filled(row)))
                    .cloned(),
                    .expect("a thread that never started took nothing");
                    .expect("the pack is in the slot until this thread takes it");
                    .get(&name)
                    .iter()
                    .iter()
                    .lock()
                    .lock()
                    .map(|c| std::sync::Arc::from(format!("{} {}", x.sorts[0].name, c.name))),
                    .row_index
                    .seal(&own, &self.table, &self.globals)
                    .take()
                    .take()
                    .then(|| crate::incr::standing_in(&self.globals))
                    .unwrap_or_else(std::sync::PoisonError::into_inner)
                    .unwrap_or_else(std::sync::PoisonError::into_inner)
                    // (whatever of it went into the kernel comes out again, and the group
                    // is elaborated as if it had no record)
                    at.in_words()
                    at.in_words(),
                    continue;
                    crate::names::shown(&name)
                    for d in &mut self.decls[reports..] {
                    group_name(tk, group)
                    if declared.ahead {
                    if let Some(pf) = self.pack.as_mut() {
                    if let Some(pf) = self.pack.as_mut() {
                    let admitted =
                    let prefix = &self.kernel_prefix;
                    let why = NotUsed::Declined(why);
                    match self.not_read_back {
                    members.flat_map(|it| each(&self.table.stable_name(&self.globals, it.member))),
                    name.in_words()
                    name: match out {
                    read.scope(
                    read: r.kind,
                    record_use = not_used(self, RecordUse::NotInstalled { from, why });
                    return Ok(entered);
                    self.cache_note(format_args!(
                    self.cache_note(format_args!("{name}: no record — {why}"))
                    self.caught.borrow_mut().push(crate::report::Caught {
                    self.group_reads.push(crate::incr::GroupRecord {
                    self.kernel_prefix
                    self.next_unit(false);
                    self.not_read_back += 1;
                    tk.described(id)
                    unrecorded.get_or_insert_with(|| {
                    whole.insert(name);
                    || crate::incr::reuse::is_an_axiom(d)
                    || crate::incr::reuse::is_an_axiom(d)
                    || crate::incr::reuse::is_plainly_skipped(d)
                    || crate::incr::reuse::stands_by_its_signature(d)
                    }
                    }
                    }
                    }
                    }
                    });
                    });
                    });
                    },
                "`{}` has no cache key (a bug in antt, please report it: one of its variables is wrongly scoped)",
                "antt: cache: {module}: record pack not written: {e}"
                "internal error: {fault}. Read that row through `Seen::row` at that place instead."
                "{name}: no record, and no artifact for its module or the modules that import it: close to a limit that no file states (the stack that was left, say), part of it or of its report was cut short or left out, so the result holds for this run's limits only (a run with more room makes it whole, and cacheable)"
                "{name}: no record, and no artifact for its module: an internal check failed in a run of it, and what that run read is lost"
                "{name}: no record: the limit `{}` was met or nearly met in its check, so the result holds for this run's value of that limit alone",
                && (for_words.felt_the_limit()).is_none_or(|limit| limit == Limit::Steps)
                && (group.sealing.no_help || unfolding_help::asked_by(d).is_empty()))
                && self.caught.borrow().len() == caught_before
                &bf,
                &self.decls[before.4..],
                &self.globals,
                &self.kernel_prefix,
                &self.table,
                (d.status == Status::Admitted && !d.assumed)
                (d.status == Status::Admitted && !d.assumed)
                (pf.pack.peek(&own).is_none() && pf.pack.peek(&plain).is_some()).then_some(plain);
                (self.encode, &self.lists),
                (self.globals.lookup(&r.name)).is_some_and(|d| self.table.assumed_as(d.0).is_some())
                )
                )),
                ));
                ));
                );
                );
                );
                );
                .and_then(|pf| pf.key_without_the_flag)
                .and_then(|pf| pf.pack.lend(&rkey))
                .any(|it| it.starts_with(&*self.kernel_prefix))
                .as_mut()
                .chain(promised.iter().map(|it| it.0))
                .collect();
                .collect();
                .expect("found above");
                .filter(|_| !self.decls[before.4..].iter().any(DeclReport::stands_in))
                .filter(|_| !self.has_read_a_hole(&reads));
                .filter(|r| r.kind == crate::incr::ReadKind::Scope)
                .flat_map(|row| row.set.iter());
                .get_or_insert_with(|| format!("{fault} (a bug in antt, please report it)"));
                .into_iter()
                .join()
                .map(|r| &*r.name)
                .pack
                .unwrap_or_else(|panic| std::panic::resume_unwind(panic));
                // (its reads are in no record, and a run with more stack would give it a key: so
                // (of a read of an order: the first two that no longer stand so, not the whole list)
                // the module gets no artifact, as when the stack was felt)
                antt_text::hash::Digest(plain.unwrap_or(own_key).0),
                context.extend_from_slice(b" goals counted");
                continue;
                continue;
                crate::incr::key::NoKey::UsesABlank(at)
                crate::names::shown(&group_name(tk, group))
                crate::report::say(format_args!(
                decls: before.4,
                Err(crate::incr::key::NoKey::TooDeep(tk.span(*t)))
                Err(crate::incr::reuse::Declined(why)) => {
                Err(crate::incr::reuse::NoRecord::NotReadBack(why)) => {
                Err(crate::incr::reuse::NoRecord::Unrecordable(why)) => {
                extent,
                false => made,
                false => RecordFrom::CacheDirectory,
                for_words
                format!(
                hash: self.table.rhash(&self.globals, g),
                if !(members.is_empty() || name.starts_with(own))
                if !own_rows.contains(&id) && file != PRIM_FILE && file != DERIVE_LIB_FILE {
                if !recorded.contains(&*row) {
                if own_rows.contains(&id) || file == PRIM_FILE || file == DERIVE_LIB_FILE {
                items: came,
                kind: ReadKind::Scope,
                let fault = format_args!(
                let fault = format_args!(
                let fault = format_args!(
                let file = self.table.whether_it_waits_or_not(id).site.file;
                let file = self.table.whether_it_waits_or_not(id).site.file;
                let given = pf.pack.given();
                let had = names.len();
                let id = GlobalId(id);
                let members = &names[had..];
                let members = (self
                let out = (r.kind == crate::records::ReadKind::Standing)
                let pf = slot
                let pf = theirs
                let row = self.table.stable_name(&self.globals, id);
                let why = NotUsed::Stale {
                name: self.table.stable_name(&self.globals, g),
                names.extend(
                not_used(self, RecordUse::NotFound { given })
                Ok(entered) => {
                Ok(mut record) => {
                pf.pack.take_back(record);
                pf.save()
                pf.stats.lookup_micros += t.elapsed().as_micros() as u64;
                planted,
                promised,
                reads.clone(),
                record_use = not_used(self, RecordUse::NotInstalled { from, why });
                refused_at,
                return self.admit_group(tk, scope, group, declared);
                return self.admit_unkeyed(tk, scope, group, declared, fault);
                return self.admit_unkeyed(tk, scope, group, declared, fault);
                return self.admit_unkeyed(tk, scope, group, declared, fault);
                return true;
                rows: before.3,
                scope,
                self.cache_note(format_args!(
                self.feels(Limit::Stack);
                self.file,
                self.keep(module, save_pack(module, pf, cache), unwritten);
                self.not_read_back.push((module.to_string(), what))
                self.table.rhash(&self.globals, gid),
                self.table.stable_name(&self.globals, gid),
                true => Err(crate::incr::reuse::NoRecord::NotReadBack(
                true => RecordFrom::ThisRun,
                unwritten.get_or_insert(why);
                which.name()
                whole.insert(name);
                x.cons
                {
                | crate::incr::key::NoKey::NoListOfArguments(at),
                |d: &u32| self.table.assumed_as(*d).is_some() && !self.table.is_an_axiom(*d);
                || (rests_on(&self.globals, &self.rests_on.known, item).iter()).any(is_a_hole)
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
            "antt: the verdicts on {of} stand, but its declaration records were NOT cached: antt's cache writer and reader disagree about them ({e}). Its declarations will be elaborated again next run. This is a bug in antt, not in the file: please report this line."
            "pack of {} record(s) encoded and written in {:.1} ms ({} bytes)",
            "the file".to_string()
            "{}: not cached, because of a bug in antt (please report it): {fault}, so this declaration has no cache key. It was checked as usual. Neither it nor its module's checked form is cached, so the module is elaborated from source on every run until the bug is fixed.",
            #[cfg(not(test))]
            #[cfg(test)]
            #[cfg(test)]
            && !a_run_stopped
            && !declared.ahead;
            && felt.is_none()
            && matches!(group.kind, ScopedKind::Function { .. })
            && pf.prefix_without_the_flag.is_some()
            && result.is_ok()
            && self.decls[before.4..].iter().all(|d| {
            && self.decls[before.4..].iter().all(|d| {
            && self.pack.is_some()
            && unrecorded.is_none()
            (),
            (),
            (*of, *whole) = (own.to_string(), Default::default());
            (None, _) => RecordUse::NotAsked,
            (self.table.entered_since(before.3).iter().copied())
            (Some(_), Some(from)) => RecordUse::Installed { from },
            (Some(pf), None) => {
            )
            ) => {
            ));
            ));
            ));
            ));
            );
            );
            );
            );
            );
            *key = h.finish();
            .and_then(|pf| pf.found_without_the_flag.take())
            .cx()
            .faulted(FaultAt::UnrecordedRead, &group_name(tk, group));
            .map_or(Default::default(), |it| std::mem::take(&mut it.watched));
            .map_or(String::new(), |name| tk.text(name).to_string()),
            .name("antt-pack-save".to_string())
            .of_limits_alone(limits_alone);
            .or(*defines)
            .spawn(move || {
            .unwrap_or(crate::records::RecordKey(key.0));
            // (a name that was found free can be that of a declaration further down)
            // (another record may stand under the key now)
            // (it is elaborated all the same, and refused there if it is too deep for that too)
            // (its report and its reads differ where goals are only counted)
            // (said once a module: one place in antt that forgets a read can touch every group)
            // (settled below)
            // (The words tell a hole, a refused body and an axiom apart, and no read of a body does. An axiom's row says what it is.)
            // (what no hole has touched is what a run without `--allow-holes` would record, and goes under its key)
            // its constructors, by the qualified stable name crate::incr gives them
            // the record is to be used: move its mark and take it out to install from
            // validity: every recorded read must read the same in THIS session
            _ = self.recorder.kernel(hashes, &d.trace);
            _ = self.recorder.kernel(hashes, &r.trace);
            _ = self.recorder.kernel(hashes, &x.trace);
            _ => keyed,
            admitted,
            all.extend(
            all.extend(rows.into_iter().flatten().map(|g| Read {
            all.retain(|r| listed.insert(r.clone()));
            aside.extend(aside_there);
            assert!(self.pack.is_none(), "{KEYED}");
            crate::incr::first_stale_read(one, &lookup, &self.table, &self.globals).is_some()
            crate::incr::key::GroupKey::begin(tk, &name_of, &context, budget).finish_checked(group)
            crate::incr::key::is_as_hashed(&walked, tk, group, budget);
            crate::report::say(format_args!(
            d.record = record_use.clone();
            debug_assert!(
            Err(
            Err(_) => {
            Err(crate::incr::key::NoKey::BoundUnderItself(name)) => {
            Err(crate::incr::key::NoKey::TooDeep(_)) => {
            Err(crate::incr::key::NoKey::Unbound(id, at)) => {
            false => group_name(tk, group),
            false => group_name(tk, group),
            felt_the_limit: felt.is_some(),
            for (id, place) in looked_at {
            for id in read.rows_looked_at().into_iter().chain(of_a_refusal) {
            format!(
            group_name(tk, group)
            h.bytes(&key.0);
            h.bytes(b"with holes");
            if !name.starts_with(own) {
            if let (Some(pf), Some(t)) = (self.pack.as_mut(), bookkeeping.take()) {
            if let Some(pf) = self.pack.as_mut() {
            if let Some(r) = stale {
            if matches!(item, ItemRef::Def(d) if is_a_hole(&d.0))
            if self.counts_goals && !group.holes(tk).is_empty() {
            if self.reads_missing.is_none() {
            if whole.contains(&name) || !seen.insert(std::sync::Arc::clone(&name)) {
            in_flight: None,
            installed: false,
            judged.unwrap_or_else(|| (own_key, resumed.expect("judged").record_use.clone()));
            kept = (rows.iter()).all(|row| row.is_some_and(|g| self.table.get(g).axiom));
            key,
            let (rkey, own_key) = rkey.zip(own_key).expect(KEYED);
            let _ = saving.join();
            let _ = self.table.find_row(|row| row.name == "unread");
            let bf = crate::incr::reuse::Before {
            let bodies = all.iter().filter(|r| r.kind == ReadKind::Body);
            let both = self.felt_as_stated.into_iter().chain([which]);
            let for_words = for_words.iter().flat_map(|it| it.rows_looked_at());
            let installed = self.install(tk, scope, group, &record, &extent, declared);
            let is_a_hole =
            let item = item_named(&self.globals, &name).filter(|it| self.table.had_come(*it));
            let lost = pack_saved(&module, at_stake, saved, cache);
            let made = crate::incr::reuse::make_record(
            let made = match self.cx().faulted(FaultAt::RecordNotReadBack, &name) {
            let mut all: Vec<Read> = reads.to_vec();
            let mut aside = self.table.rows_watched_aside();
            let mut context = self.key_context(prefix);
            let mut h = antt_text::hash::Sha256::new();
            let mut listed = Set::new();
            let names = self.decls[before.4..].iter().map(|d| d.name.clone());
            let none = |r: &&Read| {
            let of_a_refusal = watched.chain(for_words).filter(|_| kept);
            let one = std::slice::from_ref(*r);
            let own = crate::records::RecordKey(key.0);
            let own_key = own_key.expect(KEYED);
            let plain = (self.pack.as_ref())
            let plain = crate::records::RecordKey(key.0);
            let planted = false;
            let reads = record.reads.clone();
            let record = self
            let recorded: crate::hash::Set<&str> = (reads.iter())
            let refused_at = kept.then(|| begins_at(tk, &extent));
            let reports = self.decls.len();
            let rows: Vec<_> = (bodies.filter(none).map(|r| self.row_index.get(&r.name))).collect();
            let saved = saving
            let Some(item) = item else {
            let stale = stale_elsewhere.or_else(|| self.first_stale_read(&rkey, true));
            let walk = || crate::incr::key::GroupKey::unhashed(tk, &name_of, budget);
            let walked = walked.map_or_else(|| walk().finish_checked(group), Ok);
            let watched = looked_at.iter().chain(&aside).map(|(id, _)| GlobalId(*id));
            match installed {
            match made {
            matches!(&self.decls[before.4..], [d] if crate::incr::reuse::is_refused_by_tactics(d)
            module.to_string()
            name,
            name.split(' ')
            None => {}
            not_read_back: Vec::new(),
            Ok(parts) => parts,
            Ok(saving) => self.in_flight = Some((module.to_string(), at_stake, saving)),
            own.extend(
            own.extend(x.sorts.iter().map(|s| std::sync::Arc::clone(&s.name)));
            own.push(std::sync::Arc::clone(&d.name));
            own.push(std::sync::Arc::clone(&r.name));
            pf.found_without_the_flag =
            pf.key_without_the_flag = Some(plain);
            pf.pack.peek(&rkey)?;
            pf.stats.lookup_micros += t.elapsed().as_micros() as u64;
            pf.stats.make_micros += bookkeeping.elapsed().as_micros() as u64;
            read.nothing_is_refused();
            reads = all.into();
            reads,
            record
            record
            referenced
            return (None, RecordUse::NotAsked);
            return false;
            return result;
            return;
            return;
            s.cache_note(format_args!("{}: not reused — {}", name, record.said()));
            s.cache_note(format_args!("{}: not reused — {}", name, record.said()));
            self.cache_note(format_args!(
            self.cache_note(format_args!(
            self.cache_note(format_args!(
            self.decls.len(),
            self.feels(which);
            self.felt_as_stated = both.min_by_key(|limit| limit.rank());
            self.keep(&module, lost, unwritten);
            self.keep(module, save_pack(module, pf, cache), unwritten);
            self.limit_felt = Some(which);
            self.reads_missing
            self.reads_missing.get_or_insert_with(|| {
            self.recorder = ran;
            self.recorder.scope(
            self.row_index.catch_up(&self.table, &self.globals);
            self.skipped_on_reads_unknown.extend(names);
            self.table.items_so_far(&self.globals),
            self.table.mark(),
            self.table.watch_rows();
            Some(match pf.pack.made_now(&rkey) {
            Some(PackLost::NotReadBack(e.to_string()))
            Some(PackLost::NotReadBack(what)) => {
            Some(PackLost::Unwritten(format!("{}: {e}", cache.dir.display())))
            Some(PackLost::Unwritten(why)) => {
            Some(t) if self.cx().faulted(FaultAt::KeyOutOfStack, tk.text(*t)) => {
            stale_elsewhere = self.first_stale_read(&rkey, false);
            stats.bytes
            stats.records,
            stats.save_micros as f64 / 1000.0,
            true => tk.text(the_line_ahead(group)).to_string(),
            true => tk.text(the_line_ahead(group)).to_string(),
            use crate::records::{Read, ReadKind};
            Vec::new()
            walked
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
            })
            }));
            });
            });
            });
            });
            };
            };
            };
            };
        "antt: cache: {module}: {} group(s) reused from records, {} new record(s) made; pack read in {:.1} ms, {:.1} ms finding and validating records, {:.1} ms making them; {pack}",
        "pack unchanged".to_string()
        #[cfg(test)]
        #[cfg(test)]
        #[cfg(test)]
        && e.kind() == std::io::ErrorKind::InvalidData
        &mut self,
        &mut self,
        &mut self,
        &mut self,
        &mut self,
        &mut self,
        &mut self,
        &self,
        (broke.iter()).for_each(|it| self.cx().caught(CaughtDuring::PrintingWhatWasBuilt, it));
        (Err(e), _) if e.kind() == std::io::ErrorKind::InvalidData => {
        (Err(e), Some(cache)) if at_stake > 0 => {
        (group, declared): (&Scoped, &Declared),
        (group, walked): (&Scoped, Option<crate::incr::key::KeyParts>),
        (Some(rkey), record_use)
        )
        ));
        ));
        );
        .map_or(0, |line| line.chars().count());
        .next()
        .rsplit('\n')
        // (a constructor's name, and a read of an order, have several names with blanks between)
        // (a function that is cut off at an `open` line goes by the line's name, as a line of a block does)
        // (a pack that is not to be written: no thread for it)
        // (a run that stopped on a bug of antt's handed its reads to nobody)
        // (an unwind past the module loop: the file is written whole or not at all, unreported)
        // (First the reads that name nothing of this module. No promise moves them, so if one is stale nothing need be settled.)
        // (handed over through a slot, so that a thread the system refuses leaves the pack here:
        // (On the way to a refusal antt has never been held to this. So it is no fault there: the group's skips count as refusals, which every run makes anew.)
        // (only a pack is searched or filled by keys)
        // (the group's reads are taken out whole; what is read between groups goes into a value
        // (what another module has made stays as it is while this one is read)
        // (what it reads goes into no group's record: the module is written no artifact)
        // a group whose elaboration depended on how much was left before a limit gets no record, so
        // and its items' checks read of OTHER declarations, sealed under the group's name
        // each row handed out must be the group's own, the build's (prelude, derivation library) or a
        // either way, for the equivalence test's coverage checks
        // every row that the elaboration looked at is a read, with the exceptions that the watch below
        // filtered from the reads
        // generated for them): their admission traces are reads; their names are "own",
        // hash; constructor spellings with their candidate sets
        // helper threads are speed, not meaning, as for the checking pool)
        // here to the install or the elaboration. (The key's walk came before: [`Self::key_of`].)
        // holds is installed in place of elaborating the group
        // its scope-level reads: every global it refers to, with that global's interface-record
        // names. Hashed now, when every other group's row is whole.
        // Or whether it is a refusal that a record keeps. On the way to a refusal not every look at a row is recorded, so each row that was looked at counts as read.
        // Or whether what was not admitted of it was plainly skipped. Such a group has no record either, but its module's checked file keeps its report, and is held by its reads:
        // recorded read; a refused group is not held to this. Any other row is a read
        // rejected one is elaborated afresh every run, but for `kept` below); kept here
        // signature under `--allow-holes`: only such a group will ever be written as a record (a
        // so they are to be whole, as an admitted group's are.
        // that every run that would write the module's artifact elaborates it and is told again
        // that nobody recorded, a bug in antt: what is saved would not go stale when that row changes.
        // that the next group replaces)
        // the group's RECORD, for the runs after this one (crate::incr::reuse)
        // the items this group admitted (its declarations', and the derived and auxiliary items
        // the read recorder brackets the group (crate::incr): everything its elaboration
        // the record under the key, if there is one: where it came from
        // THE REUSE RULE (crate::incr::reuse): a record under this key whose every read still
        // timed for the cache-debug line (crate::incr::reuse::PackStats::lookup_micros): from
        // used, the cache-debug line says why in the same words
        // what becomes of the record, for the group's reports ([`DeclReport::record`]); where none is
        // whether everything the group declared was ADMITTED by the kernel, is an axiom, or stands in by its
        _ => None,
        cache: Option<&Cache>,
        came.retain(|it| !self.table.is_anothers(*it));
        clippy::disallowed_fields,
        clippy::disallowed_methods,
        clippy::disallowed_methods,
        clippy::disallowed_methods,
        crate::report::say(format_args!(
        debug_assert!(false, "{}: {fault}", group_name(tk, group));
        declaration: "(module)".to_string(),
        declared: &Declared,
        declared: &Declared,
        during: CaughtDuring::ReadingBackWhatTheCacheWrote,
        Err(e) => {
        false
        fault: std::fmt::Arguments<'_>,
        for d in &mut self.decls[before.4..] {
        for d in came_with_it.chain(in_place) {
        for gid in referenced {
        for r in held.records(g) {
        for x in held.datas(g) {
        format!(
        group: &Scoped,
        group: &Scoped,
        group: &Scoped,
        if !limits_alone {
        if (admitted || kept)
        if (admitted || skipped) && !limits_alone {
        if (self.limit_felt).is_none_or(|felt| which.rank() < felt.rank()) {
        if a_run_stopped {
        if admitted || skipped || kept {
        if cache.is_none_or(|c| c.threads == 0) || !pf.to_be_written() {
        if let (Some(pf), Ok((Some(key), ..))) = (self.pack.as_mut(), &mut keyed)
        if let (Some(pf), Some(t)) = (self.pack.as_mut(), bookkeeping.take()) {
        if let RecordUse::Installed { from } = record_use {
        if let RecordUse::Installed { from } = record_use {
        if let Some((_, _, saving)) = self.in_flight.take() {
        if let Some((module, at_stake, saving)) = self.in_flight.take() {
        if let Some(fault) = &unrecorded {
        if let Some(for_words) = for_words {
        if let Some(pf) = self.pack.as_mut() {
        if let Some(ran) = ran {
        if let Some(which) = felt.filter(|it| it.is_stated_in_a_file()) {
        if matches!(self.table.with_no_body(), [all, axioms] if all == axioms) {
        if of != own {
        if planted {
        if self.decls[before.4..].iter().all(|d| d.errors.is_empty()) {
        if self.ran_past_a_promise(before.4) {
        if skipped && unrecorded.take().is_some() {
        if stale_elsewhere.is_none() && self.settle_what_its_record_reads(tk, scope, rkey) {
        judged: Option<(Option<crate::records::RecordKey>, RecordUse)>,
        key: &crate::records::RecordKey,
        key: Option<antt_text::hash::Digest>,
        keyed
        keyed
        keyed: Keyed,
        let ((of, whole), own) = (&mut self.rests_on.whole, &*self.kernel_prefix);
        let (g, hashes) = (&self.globals, self.table.hashes(&self.globals));
        let (key, referenced, extent) = match keyed {
        let (rkey, mut record_use) =
        let [there, aside_there] = (self.ahead.resumed.as_mut())
        let a_run_stopped = admitted && self.caught.borrow().len() > caught_before;
        let admitted = result.is_ok()
        let at_stake = pf.stats.made + pf.stats.dropped;
        let before = (
        let bookkeeping = std::time::Instant::now();
        let broke = self.recorder.take_what_broke();
        let budget = self.globals.limits().stack;
        let came_with_it = (promised.iter().flat_map(|it| &it.1)).filter_map(|d| g.def(*d));
        let caught_before = self.caught.borrow().len();
        let each = |names: &str| Vec::from_iter(names.split(' ').map(std::sync::Arc::<str>::from));
        let felt = read.felt_the_limit();
        let for_words = read.take_for_words().filter(|for_words| {
        let from = self.pack.as_ref().and_then(|pf| {
        let held = crate::artifact::Own::of(came.iter().copied());
        let in_place = crate::elab::parts::definitions(&came).filter_map(|d| g.def(d));
        let is_own = |name: &str| {
        let keyed = if self.pack.is_none() {
        let keyed = match group.declared_names().first() {
        let limits_alone = self.recorder.keeps_limits_alone();
        let lookup = |n: &str| self.row_index.get(n);
        let may_keep_a_refusal = self.pack.is_some()
        let mut bookkeeping = Some(std::time::Instant::now());
        let mut came = self.table.came_since(g, before.0);
        let mut kept = for_words.is_some();
        let mut keyed = self.key_of(tk, (group, walked), without.unwrap_or(&self.key_prefix));
        let mut looked_at = self.table.rows_watched();
        let mut names = Vec::from_iter(new.flat_map(|read| each(&read.name)));
        let mut own: Vec<std::sync::Arc<str>> = Vec::new();
        let mut read = std::mem::replace(&mut self.recorder, next);
        let mut reads = read.seal_so(&own, (&self.table, &self.globals), key.is_some());
        let mut record_use = match (&self.pack, from) {
        let mut seen = Set::new();
        let mut stale_elsewhere = self.first_stale_read(&rkey, false);
        let mut these = record.reads.iter().filter(|r| is_own(&r.name) == own);
        let mut unrecorded = None;
        let name = match declared.ahead {
        let name = match declared.ahead {
        let name_of = |gid: GlobalId| self.table.stable_name(&self.globals, gid);
        let new = reads.iter().filter(|read| !whole.contains(&read.name));
        let next = crate::incr::Recorder::enabled().of_limits_alone(limits_alone);
        let not_used = |s: &Self, record: RecordUse| {
        let not_used = |s: &Self, record: RecordUse| {
        let of = if module.is_empty() {
        let own_key = key.map(|key| crate::records::RecordKey(key.0));
        let own_rows: std::collections::BTreeSet<GlobalId> =
        let planted = self
        let promised = (resumed.as_ref()).map(|it| (it.row, it.items.clone()));
        let ran = (self.ahead.resumed.as_mut()).and_then(|it| it.recorder.take());
        let record = self.pack.as_ref()?.pack.peek(key)?;
        let referenced = if ran.is_some() || limits_alone {
        let result = self.admit_group(tk, scope, group, declared);
        let resumed = self.ahead.resumed.as_mut();
        let rkey = (self.pack.as_mut())
        let skipped = !admitted
        let slot = std::sync::Arc::new(std::sync::Mutex::new(Some(pf)));
        let Some(key) = key else {
        let spawned = std::thread::Builder::new()
        let stale = |r: &&crate::records::Read| {
        let theirs = std::sync::Arc::clone(&slot);
        let without = (self.pack.as_ref()).and_then(|pf| pf.prefix_without_the_flag.as_ref());
        looked_at.extend(there);
        lost: Option<PackLost>,
        match lost {
        match spawned {
        module: &str,
        module: &str,
        Ok(stats) => stats,
        own.extend(read.take_lifted());
        own: bool,
        PackSaver {
        pf: crate::incr::reuse::PackFile,
        prefix: &[u8],
        reason = "the cache's own code: it says under which key a record is kept"
        reason = "the cache's own code: the names of what a group refers to go into its key, and each of those rows becomes a read of the group's"
        reason = "the cache's own code: the recorder's bracket round a group: it gathers the traces of what the group has just admitted and the hashes of its reads"
        result
        return;
        return;
        scope: &mut GlobalTable,
        scope: &mut GlobalTable,
        scope: &mut GlobalTable,
        ScopedKind::Data(d) => tk.text(d.name).to_string(),
        ScopedKind::Function { name, .. } => tk.text(*name).to_string(),
        ScopedKind::Mutual(_) => "(mutual)".to_string(),
        ScopedKind::Open { names, defines, .. } => (names.first().map(|first| first.name))
        ScopedKind::Record(r) => tk.text(r.name).to_string(),
        ScopedKind::Ruleset { name, .. } => tk.text(*name).to_string(),
        self.admit_group(tk, scope, group, declared)
        self.cache_note(format_args!(
        self.finish(cache, unwritten);
        self.group_reads.push(crate::incr::GroupRecord {
        self.reads_missing.get_or_insert_with(|| {
        self.recorder = crate::incr::Recorder::keeping_a_refusal(may_keep_a_refusal)
        self.row_index.catch_up(&self.table, &self.globals);
        self.row_index.catch_up(&self.table, &self.globals);
        stats.installed,
        stats.lookup_micros as f64 / 1000.0,
        stats.made,
        stats.make_micros as f64 / 1000.0,
        stats.open_micros as f64 / 1000.0,
        these.find(stale).cloned()
        tk: Toks<'_>,
        tk: Toks<'_>,
        tk: Toks<'_>,
        tk: Toks<'_>,
        tk: Toks<'_>,
        unwritten: &mut Option<String>,
        unwritten: &mut Option<String>,
        use antt_terms::globals::ItemRef;
        walked: Option<crate::incr::key::KeyParts>,
        what,
        while let Some(name) = names.pop() {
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
        } else if let Some(which) = felt {
        } else {
        } else {
        } else {
        });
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
        };
        };
        };
        };
        };
    #[expect(
    #[expect(
    #[expect(
    #[inline(never)]
    #[inline(never)]
    #[inline(never)]
    (caught.borrow().iter()).any(|it| it.during != CaughtDuring::ReadingBackWhatTheCacheWrote)
    ) -> (Option<crate::records::RecordKey>, RecordUse) {
    ) -> Keyed {
    ) -> Keyed {
    ) -> Option<crate::records::Read> {
    ) -> Result<Vec<(TokIx, GlobalId)>, ScopeError> {
    ) -> Result<Vec<(TokIx, GlobalId)>, ScopeError> {
    ) {
    ) {
    ));
    )]
    )]
    )]
    /// (`NoKey::Unbound`, `NoKey::UsesABlank`, `NoKey::BoundUnderItself`) has no key: it is a bug in antt (a checked
    /// [`PackSaver::not_read_back`].
    /// [`Self::admit_recording`] for a session that records.
    /// A group whose scoping `fault` leaves it no cache key, which is a bug in antt, is admitted
    /// and such a group is admitted without a record rather than under a made-up key.
    /// file's groups are refused for it before this, `entry::check_group`; a module elaborated as an import is not checked),
    /// flag. That one is noted in the pack, with whether the group's record is to be found under it.
    /// Keeps what is to be told of the save of `module`'s pack: the first failure to write in `unwritten`, and every pack that was not read back in
    /// Save `pf`. What is to be told of a save that failed is kept ([`PackSaver::keep`]).
    /// session exactly as the reuse rule will find it. A group with a scoping fault
    /// The first stale read of the record under `key`: among those that name something under this module's name if `own`, else among the others.
    /// The group's KEY over its scoped form, with the rows that it refers to and its extent: taken BEFORE the group is admitted, against the
    /// The key that this run gives `group` ([`Self::key_of`]). Under `--allow-holes`, over a pack of the cache directory, it is made of the key that the group has in a run without the
    /// The module gets no file for the limit `which` ([`Self::limit_felt`]). Of several the one is kept that a verdict goes by.
    /// Under which key the group's record is looked for, and whether it is to be installed. No key where the module has no pack.
    /// Wait for the save in flight, if any, and report it.
    /// Whether one of `reads` names a definition that stands by its signature, something that rests on one, or a set with such a member.
    /// Without a pack nothing is hashed, and `walked`, the entry's walk of this same group, is used if there is one.
    /// without a record.
    [before.len(), before.matches('\n').count(), column]
    at_stake: usize,
    cache: Option<&Cache>,
    cache: Option<&Cache>,
    crate::report::Caught {
    crate::report::say(format_args!(
    fn admit_unkeyed(
    fn drop(&mut self) {
    fn first_stale_read(
    fn has_read_a_hole(&mut self, reads: &[crate::records::Read]) -> bool {
    if let Err(e) = saved
    if std::env::var_os("ANTT_CACHE_DEBUG").is_none() {
    let at_stake = pf.stats.made + pf.stats.dropped;
    let before = tk.src().get(..extent.bytes.0 as usize).unwrap_or_default();
    let column = before
    let pack = if stats.written {
    let stats = match saved {
    match &group.kind {
    match (&saved, cache) {
    module: &str,
    module: &str,
    pack_note(module, &saved);
    pack_saved(module, at_stake, pf.save(), cache)
    pf: crate::incr::reuse::PackFile,
    pub(super) fn admit_recorded(
    pub(super) fn feels(&mut self, which: Limit) {
    pub(super) fn finish(&mut self, cache: Option<&Cache>, unwritten: &mut Option<String>) {
    pub(super) fn judge_the_record(
    pub(super) fn keep(
    pub(super) fn key_and_look(
    pub(super) fn key_of(
    pub(super) fn new() -> PackSaver {
    pub(super) fn save(
    saved: std::io::Result<crate::incr::reuse::PackStats>,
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
    } else {
    };
    };
) -> Option<PackLost> {
) -> Option<PackLost> {
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! A group with a record: judging it, installing it, making it, and saving packs.
/// [`PackLost::Unwritten`] when the save failed and the check had
/// A line on stderr under `ANTT_CACHE_DEBUG`, once per file whose record pack was in use: how
/// block as "(mutual)", an `open` by its first opened name.
/// its own read-back refused is reported whatever the environment.
/// made or dropped records (`at_stake`), and `None` when it had not. A pack that was only to renew marks or
/// many groups were installed from records and how many recorded, the time spent finding,
/// refused is an antt bug, which `pack_note` says, whatever was at stake: [`PackLost::NotReadBack`].
/// rewrites of this use (`crate::records::REFRESH_AFTER`), and is then made again. One that its own read-back
/// Save a record pack (the checked file's or a module's) and report it ([`pack_saved`]).
/// The entry on a report's list of what was caught for [`PackLost::NotReadBack`].
/// The name a group is reported under in records and cache notes: its declared name, a mutual
/// Then nothing of the module is cached. (What was not read back is left out already.)
/// to age its dead records loses little: a record whose mark was due may be dropped within ten
/// validating and making records, and the pack's write time and size (or why it was not
/// What a record pack's save came to: [`pack_note`] reports it under `ANTT_CACHE_DEBUG`. Returns
/// Where a group begins in its text: the byte, and how many lines and characters of its line stand before it.
/// written); crate::incr::reuse::PackStats says exactly what is and is not counted. A pack that
const KEYED: &str = "a fault in antt, not in your text: please report it. A group of a module that has a record pack has no key";
fn pack_note(module: &str, saved: &std::io::Result<crate::incr::reuse::PackStats>) {
fn pack_saved(
impl Drop for PackSaver {
impl Elaborating {
impl PackSaver {
pub(super) fn a_check_failed(caught: &std::cell::RefCell<Vec<crate::report::Caught>>) -> bool {
pub(super) fn begins_at(tk: Toks<'_>, extent: &crate::incr::key::Extent) -> [usize; 3] {
pub(super) fn group_name(tk: Toks<'_>, group: &Scoped) -> String {
pub(super) fn records_not_read_back(what: String) -> crate::report::Caught {
pub(super) fn save_pack(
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
