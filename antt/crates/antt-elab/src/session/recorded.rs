// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A group with a record: judging it, installing it, making it, and saving packs.

use super::*;

const KEYED: &str = "a fault in antt, not in your text: please report it. A group of a module that has a record pack has no key";

impl Elaborating {
    /// Under which key the group's record is looked for, and whether it is to be installed. No key where the module has no pack.
    pub(super) fn judge_the_record(
        &mut self,
        tk: Toks<'_>,
        scope: &mut GlobalTable,
        (group, declared): (&Scoped, &Declared),
        key: Option<antt_text::hash::Digest>,
    ) -> (Option<crate::records::RecordKey>, RecordUse) {
        let Some(key) = key else {
            assert!(self.pack.is_none(), "{KEYED}");
            return (None, RecordUse::NotAsked);
        };
        let name = match declared.ahead {
            true => tk.text(the_line_ahead(group)).to_string(),
            false => group_name(tk, group),
        };
        // THE REUSE RULE (crate::incr::reuse): a record under this key whose every read still
        // holds is installed in place of elaborating the group
        let rkey = (self.pack.as_mut())
            .and_then(|pf| pf.found_without_the_flag.take())
            .unwrap_or(crate::records::RecordKey(key.0));
        // (First the reads that name nothing of this module. No promise moves them, so if one is stale nothing need be settled.)
        let mut stale_elsewhere = self.first_stale_read(&rkey, false);
        if stale_elsewhere.is_none() && self.settle_what_its_record_reads(tk, scope, rkey) {
            // (another record may stand under the key now)
            stale_elsewhere = self.first_stale_read(&rkey, false);
        }
        // what becomes of the record, for the group's reports ([`DeclReport::record`]); where none is
        // used, the cache-debug line says why in the same words
        let not_used = |s: &Self, record: RecordUse| {
            s.cache_note(format_args!("{}: not reused — {}", name, record.said()));
            record
        };
        // the record under the key, if there is one: where it came from
        let from = self.pack.as_ref().and_then(|pf| {
            pf.pack.peek(&rkey)?;
            Some(match pf.pack.made_now(&rkey) {
                true => RecordFrom::ThisRun,
                false => RecordFrom::CacheDirectory,
            })
        });
        let mut record_use = match (&self.pack, from) {
            (None, _) => RecordUse::NotAsked,
            (Some(pf), None) => {
                let given = pf.pack.given();
                not_used(self, RecordUse::NotFound { given })
            }
            // (settled below)
            (Some(_), Some(from)) => RecordUse::Installed { from },
        };
        if let RecordUse::Installed { from } = record_use {
            // validity: every recorded read must read the same in THIS session
            let stale = stale_elsewhere.or_else(|| self.first_stale_read(&rkey, true));
            if let Some(r) = stale {
                // (of a read of an order: the first two that no longer stand so, not the whole list)
                let out = (r.kind == crate::records::ReadKind::Standing)
                    .then(|| crate::incr::standing_in(&self.globals))
                    .and_then(|place| crate::incr::out_of_order(&r.name, place));
                let why = NotUsed::Stale {
                    read: r.kind,
                    name: match out {
                        Some((a, b)) => format!("{a} {b}"),
                        None => r.name.to_string(),
                    },
                };
                record_use = not_used(self, RecordUse::NotInstalled { from, why });
            }
        }
        (Some(rkey), record_use)
    }

    /// The first stale read of the record under `key`: among those that name something under this module's name if `own`, else among the others.
    fn first_stale_read(
        &mut self,
        key: &crate::records::RecordKey,
        own: bool,
    ) -> Option<crate::records::Read> {
        let record = self.pack.as_ref()?.pack.peek(key)?;
        self.row_index.catch_up(&self.table, &self.globals);
        let lookup = |n: &str| self.row_index.get(n);
        let is_own = |name: &str| {
            name.split(' ')
                .any(|it| it.starts_with(&*self.kernel_prefix))
        };
        let stale = |r: &&crate::records::Read| {
            let one = std::slice::from_ref(*r);
            crate::incr::first_stale_read(one, &lookup, &self.table, &self.globals).is_some()
        };
        let mut these = record.reads.iter().filter(|r| is_own(&r.name) == own);
        these.find(stale).cloned()
    }

    /// The key that this run gives `group` ([`Self::key_of`]). Under `--allow-holes`, over a pack of the cache directory, it is made of the key that the group has in a run without the
    /// flag. That one is noted in the pack, with whether the group's record is to be found under it.
    #[inline(never)]
    pub(super) fn key_and_look(
        &mut self,
        tk: Toks<'_>,
        group: &Scoped,
        walked: Option<crate::incr::key::KeyParts>,
    ) -> Keyed {
        let without = (self.pack.as_ref()).and_then(|pf| pf.prefix_without_the_flag.as_ref());
        let mut keyed = self.key_of(tk, (group, walked), without.unwrap_or(&self.key_prefix));
        if let (Some(pf), Ok((Some(key), ..))) = (self.pack.as_mut(), &mut keyed)
            && pf.prefix_without_the_flag.is_some()
        {
            let plain = crate::records::RecordKey(key.0);
            let mut h = antt_text::hash::Sha256::new();
            h.bytes(b"with holes");
            h.bytes(&key.0);
            *key = h.finish();
            let own = crate::records::RecordKey(key.0);
            pf.key_without_the_flag = Some(plain);
            pf.found_without_the_flag =
                (pf.pack.peek(&own).is_none() && pf.pack.peek(&plain).is_some()).then_some(plain);
        }
        keyed
    }

    /// Whether one of `reads` names a definition that stands by its signature, something that rests on one, or a set with such a member.
    #[expect(
        clippy::disallowed_methods,
        reason = "the cache's own code: it says under which key a record is kept"
    )]
    fn has_read_a_hole(&mut self, reads: &[crate::records::Read]) -> bool {
        use antt_terms::globals::ItemRef;
        if matches!(self.table.with_no_body(), [all, axioms] if all == axioms) {
            return false;
        }
        self.row_index.catch_up(&self.table, &self.globals);
        // (a constructor's name, and a read of an order, have several names with blanks between)
        let each = |names: &str| Vec::from_iter(names.split(' ').map(std::sync::Arc::<str>::from));
        // (what another module has made stays as it is while this one is read)
        let ((of, whole), own) = (&mut self.rests_on.whole, &*self.kernel_prefix);
        if of != own {
            (*of, *whole) = (own.to_string(), Default::default());
        }
        let new = reads.iter().filter(|read| !whole.contains(&read.name));
        let mut names = Vec::from_iter(new.flat_map(|read| each(&read.name)));
        let mut seen = Set::new();
        while let Some(name) = names.pop() {
            if whole.contains(&name) || !seen.insert(std::sync::Arc::clone(&name)) {
                continue;
            }
            // (a name that was found free can be that of a declaration further down)
            let item = item_named(&self.globals, &name).filter(|it| self.table.had_come(*it));
            let Some(item) = item else {
                let members = (self
                    .row_index
                    .get(&name)
                    .and_then(|row| self.table.filled(row)))
                .into_iter()
                .flat_map(|row| row.set.iter());
                let had = names.len();
                names.extend(
                    members.flat_map(|it| each(&self.table.stable_name(&self.globals, it.member))),
                );
                let members = &names[had..];
                if !(members.is_empty() || name.starts_with(own))
                    && members.iter().all(|it| whole.contains(it))
                {
                    whole.insert(name);
                }
                continue;
            };
            let is_a_hole =
                |d: &u32| self.table.assumed_as(*d).is_some() && !self.table.is_an_axiom(*d);
            if matches!(item, ItemRef::Def(d) if is_a_hole(&d.0))
                || (rests_on(&self.globals, &self.rests_on.known, item).iter()).any(is_a_hole)
            {
                return true;
            }
            if !name.starts_with(own) {
                whole.insert(name);
            }
        }
        false
    }

    /// The group's KEY over its scoped form, with the rows that it refers to and its extent: taken BEFORE the group is admitted, against the
    /// session exactly as the reuse rule will find it. A group with a scoping fault
    /// (`NoKey::Unbound`, `NoKey::UsesABlank`, `NoKey::BoundUnderItself`) has no key: it is a bug in antt (a checked
    /// file's groups are refused for it before this, `entry::check_group`; a module elaborated as an import is not checked),
    /// and such a group is admitted without a record rather than under a made-up key.
    /// Without a pack nothing is hashed, and `walked`, the entry's walk of this same group, is used if there is one.
    #[inline(never)]
    #[expect(
        clippy::disallowed_methods,
        reason = "the cache's own code: the names of what a group refers to go into its key, and each of those rows becomes a read of the group's"
    )]
    pub(super) fn key_of(
        &self,
        tk: Toks<'_>,
        (group, walked): (&Scoped, Option<crate::incr::key::KeyParts>),
        prefix: &[u8],
    ) -> Keyed {
        let name_of = |gid: GlobalId| self.table.stable_name(&self.globals, gid);
        let budget = self.globals.limits().stack;
        // (only a pack is searched or filled by keys)
        let keyed = if self.pack.is_none() {
            let walk = || crate::incr::key::GroupKey::unhashed(tk, &name_of, budget);
            let walked = walked.map_or_else(|| walk().finish_checked(group), Ok);
            #[cfg(test)]
            crate::incr::key::is_as_hashed(&walked, tk, group, budget);
            walked
        } else {
            let mut context = self.key_context(prefix);
            // (its report and its reads differ where goals are only counted)
            if self.counts_goals && !group.holes(tk).is_empty() {
                context.extend_from_slice(b" goals counted");
            }
            crate::incr::key::GroupKey::begin(tk, &name_of, &context, budget).finish_checked(group)
        };
        #[cfg(test)]
        let keyed = match group.declared_names().first() {
            Some(t) if self.cx().faulted(FaultAt::KeyOutOfStack, tk.text(*t)) => {
                Err(crate::incr::key::NoKey::TooDeep(tk.span(*t)))
            }
            _ => keyed,
        };
        keyed
    }

    /// A group whose scoping `fault` leaves it no cache key, which is a bug in antt, is admitted
    /// without a record.
    fn admit_unkeyed(
        &mut self,
        tk: Toks<'_>,
        scope: &mut GlobalTable,
        group: &Scoped,
        declared: &Declared,
        fault: std::fmt::Arguments<'_>,
    ) -> Result<Vec<(TokIx, GlobalId)>, ScopeError> {
        debug_assert!(false, "{}: {fault}", group_name(tk, group));
        self.cache_note(format_args!(
            "{}: not cached, because of a bug in antt (please report it): {fault}, so this declaration has no cache key. It was checked as usual. Neither it nor its module's checked form is cached, so the module is elaborated from source on every run until the bug is fixed.",
            group_name(tk, group)
        ));
        // (what it reads goes into no group's record: the module is written no artifact)
        self.reads_missing.get_or_insert_with(|| {
            format!(
                "`{}` has no cache key (a bug in antt, please report it: one of its variables is wrongly scoped)",
                crate::names::shown(&group_name(tk, group))
            )
        });
        self.admit_group(tk, scope, group, declared)
    }

    /// The module gets no file for the limit `which` ([`Self::limit_felt`]). Of several the one is kept that a verdict goes by.
    pub(super) fn feels(&mut self, which: Limit) {
        if (self.limit_felt).is_none_or(|felt| which.rank() < felt.rank()) {
            self.limit_felt = Some(which);
        }
    }

    /// [`Self::admit_recording`] for a session that records.
    #[inline(never)]
    #[expect(
        clippy::disallowed_methods,
        clippy::disallowed_fields,
        reason = "the cache's own code: the recorder's bracket round a group: it gathers the traces of what the group has just admitted and the hashes of its reads"
    )]
    pub(super) fn admit_recorded(
        &mut self,
        tk: Toks<'_>,
        scope: &mut GlobalTable,
        group: &Scoped,
        declared: &Declared,
        keyed: Keyed,
        judged: Option<(Option<crate::records::RecordKey>, RecordUse)>,
    ) -> Result<Vec<(TokIx, GlobalId)>, ScopeError> {
        // timed for the cache-debug line (crate::incr::reuse::PackStats::lookup_micros): from
        // here to the install or the elaboration. (The key's walk came before: [`Self::key_of`].)
        let mut bookkeeping = Some(std::time::Instant::now());
        let (key, referenced, extent) = match keyed {
            Ok(parts) => parts,
            // (it is elaborated all the same, and refused there if it is too deep for that too)
            Err(crate::incr::key::NoKey::TooDeep(_)) => {
                self.cache_note(format_args!(
                    "{}: no record, and no artifact for its module or the modules that import it: it is nested too deep for the stack left where its cache key is taken; it was checked as usual (a run with more stack left records it)",
                    group_name(tk, group)
                ));
                // (its reads are in no record, and a run with more stack would give it a key: so
                // the module gets no artifact, as when the stack was felt)
                self.feels(Limit::Stack);
                return self.admit_group(tk, scope, group, declared);
            }
            Err(crate::incr::key::NoKey::Unbound(id, at)) => {
                let fault = format_args!(
                    "the variable at {} refers to a binder that is not among the binders around it: the binder {}",
                    at.in_words(),
                    tk.described(id)
                );
                return self.admit_unkeyed(tk, scope, group, declared, fault);
            }
            Err(
                crate::incr::key::NoKey::UsesABlank(at)
                | crate::incr::key::NoKey::NoListOfArguments(at),
            ) => {
                let fault = format_args!(
                    "the variable at {} refers to a binder of another kind",
                    at.in_words()
                );
                return self.admit_unkeyed(tk, scope, group, declared, fault);
            }
            Err(crate::incr::key::NoKey::BoundUnderItself(name)) => {
                let fault = format_args!(
                    "the name at {} is bound again inside its own binder's scope",
                    name.in_words()
                );
                return self.admit_unkeyed(tk, scope, group, declared, fault);
            }
        };
        // (a function that is cut off at an `open` line goes by the line's name, as a line of a block does)
        let name = match declared.ahead {
            true => tk.text(the_line_ahead(group)).to_string(),
            false => group_name(tk, group),
        };
        // the read recorder brackets the group (crate::incr): everything its elaboration
        // and its items' checks read of OTHER declarations, sealed under the group's name
        let may_keep_a_refusal = self.pack.is_some()
            && matches!(group.kind, ScopedKind::Function { .. })
            && !declared.ahead;
        let limits_alone = self.recorder.keeps_limits_alone();
        self.recorder = crate::incr::Recorder::keeping_a_refusal(may_keep_a_refusal)
            .of_limits_alone(limits_alone);
        let ran = (self.ahead.resumed.as_mut()).and_then(|it| it.recorder.take());
        let referenced = if ran.is_some() || limits_alone {
            Vec::new()
        } else {
            referenced
        };
        if let Some(ran) = ran {
            self.recorder = ran;
        }
        // its scope-level reads: every global it refers to, with that global's interface-record
        // hash; constructor spellings with their candidate sets
        for gid in referenced {
            self.recorder.scope(
                self.table.stable_name(&self.globals, gid),
                self.table.rhash(&self.globals, gid),
            );
        }
        let own_key = key.map(|key| crate::records::RecordKey(key.0));
        let resumed = self.ahead.resumed.as_mut();
        let promised = (resumed.as_ref()).map(|it| (it.row, it.items.clone()));
        let (rkey, mut record_use) =
            judged.unwrap_or_else(|| (own_key, resumed.expect("judged").record_use.clone()));
        let not_used = |s: &Self, record: RecordUse| {
            s.cache_note(format_args!("{}: not reused — {}", name, record.said()));
            record
        };
        if let RecordUse::Installed { from } = record_use {
            // the record is to be used: move its mark and take it out to install from
            let (rkey, own_key) = rkey.zip(own_key).expect(KEYED);
            let record = self
                .pack
                .as_mut()
                .and_then(|pf| pf.pack.lend(&rkey))
                .expect("found above");
            if let (Some(pf), Some(t)) = (self.pack.as_mut(), bookkeeping.take()) {
                pf.stats.lookup_micros += t.elapsed().as_micros() as u64;
            }
            let reports = self.decls.len();
            let installed = self.install(tk, scope, group, &record, &extent, declared);
            let reads = record.reads.clone();
            if let Some(pf) = self.pack.as_mut() {
                pf.pack.take_back(record);
            }
            match installed {
                Ok(entered) => {
                    if let Some(pf) = self.pack.as_mut() {
                        pf.dirty |= pf.pack.keep_as(&rkey, own_key);
                    }
                    for d in &mut self.decls[reports..] {
                        d.record = record_use.clone();
                    }
                    let admitted =
                        (self.decls[reports..].iter()).all(|d| d.status != Status::Rejected);
                    self.cache_note(format_args!(
                        "{name}: reused ({})",
                        match admitted {
                            true if declared.ahead => "the fields that it opens",
                            true => "items admitted on trust",
                            false => "its refusal",
                        }
                    ));
                    self.group_reads.push(crate::incr::GroupRecord {
                        name,
                        key,
                        admitted,
                        // (a group that felt the limit gets no record to install)
                        felt_the_limit: false,
                        installed: true,
                        reads,
                    });
                    return Ok(entered);
                }
                Err(crate::incr::reuse::Declined(why)) => {
                    // (whatever of it went into the kernel comes out again, and the group
                    // is elaborated as if it had no record)
                    self.next_unit(false);
                    let why = NotUsed::Declined(why);
                    record_use = not_used(self, RecordUse::NotInstalled { from, why });
                }
            }
        }
        let before = (
            self.table.items_so_far(&self.globals),
            (),
            (),
            self.table.mark(),
            self.decls.len(),
        );
        let caught_before = self.caught.borrow().len();
        if let (Some(pf), Some(t)) = (self.pack.as_mut(), bookkeeping.take()) {
            pf.stats.lookup_micros += t.elapsed().as_micros() as u64;
        }
        if !limits_alone {
            self.table.watch_rows();
        }
        #[cfg(test)]
        let planted = self
            .cx()
            .faulted(FaultAt::UnrecordedRead, &group_name(tk, group));
        #[cfg(test)]
        if planted {
            let _ = self.table.find_row(|row| row.name == "unread");
        }
        let result = self.admit_group(tk, scope, group, declared);
        let broke = self.recorder.take_what_broke();
        (broke.iter()).for_each(|it| self.cx().caught(CaughtDuring::PrintingWhatWasBuilt, it));
        let mut looked_at = self.table.rows_watched();
        let [there, aside_there] = (self.ahead.resumed.as_mut())
            .map_or(Default::default(), |it| std::mem::take(&mut it.watched));
        looked_at.extend(there);
        if self.ran_past_a_promise(before.4) {
            return result;
        }
        for d in &mut self.decls[before.4..] {
            d.record = record_use.clone();
        }
        let bookkeeping = std::time::Instant::now();
        // the items this group admitted (its declarations', and the derived and auxiliary items
        // generated for them): their admission traces are reads; their names are "own",
        // filtered from the reads
        let (g, hashes) = (&self.globals, self.table.hashes(&self.globals));
        let mut own: Vec<std::sync::Arc<str>> = Vec::new();
        let came_with_it = (promised.iter().flat_map(|it| &it.1)).filter_map(|d| g.def(*d));
        let mut came = self.table.came_since(g, before.0);
        came.retain(|it| !self.table.is_anothers(*it));
        let held = crate::artifact::Own::of(came.iter().copied());
        let in_place = crate::elab::parts::definitions(&came).filter_map(|d| g.def(d));
        for d in came_with_it.chain(in_place) {
            _ = self.recorder.kernel(hashes, &d.trace);
            own.push(std::sync::Arc::clone(&d.name));
        }
        for x in held.datas(g) {
            _ = self.recorder.kernel(hashes, &x.trace);
            own.extend(x.sorts.iter().map(|s| std::sync::Arc::clone(&s.name)));
            // its constructors, by the qualified stable name crate::incr gives them
            own.extend(
                x.cons
                    .iter()
                    .map(|c| std::sync::Arc::from(format!("{} {}", x.sorts[0].name, c.name))),
            );
        }
        for r in held.records(g) {
            _ = self.recorder.kernel(hashes, &r.trace);
