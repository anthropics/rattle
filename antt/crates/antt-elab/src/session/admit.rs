
















































































                                most: SET_ENTRIES_MAX,
                                set: Box::new(found::row(self.table.get(set))),
                            "`←` marks one equation, and `{}` is a set; mark its members where it is declared",
                            .at((u32::MAX, 0), &crate::ast::Passes::new(shared.collect())),
                            .replace(name, crate::ast::Tm::Refused(Box::new(refusal)));
                            constructor: found::row(row),
                            crate::matter::resource_limit::Finding::SetStandsForTooManyEntries {
                            crate::names::shown(&self.table.get(set).name)
                            data_type: found::row(table.get(sort)),
                            item: found::row(row),
                            kind: crate::scope::ScopeErrorKind::ResourceLimit,
                            message: crate::message::Message::of(finding),
                            one_of_several: false,
                            span: g.ast.span(name),
                            };
                        && it.2 == passes(k)
                        && k < self.instances_brought
                        &row.name,
                        &table.get(sort).name,
                        )
                        .into(),
                        .into();
                        .replace(name, crate::ast::Tm::Refused(Box::new(refusal)));
                        back,
                        data_types: found::data_types_of(table, sharing),
                        entry: Box::new(found::row(table.whether_it_waits_or_not(sharing[0]))),
                        false => crate::ast::Passes::new(levels.cloned().collect()),
                        g.ast
                        kind: Default::default(),
                        kind: Default::default(),
                        let finding =
                        let refusal = ScopeError {
                        message: crate::message::Message::of(finding),
                        message: format!(
                        None => (entry.passes)
                        Rests::DataTypeOfAConstructorNotAdmitted {
                        Rests::NotAdmitted {
                        Some(_) => entry.passes.clone(),
                        Some(Level::param(LevelParam(k), 0))
                        span: g.ast.span(name),
                        span: g.ast.span(name),
                        true => passes.clone(),
                        use antt_terms::level::{Level, LevelParam};
                        | K::ConstructorArity
                        | K::ConstructorOfWrongType
                        | K::ExpectedRecord
                        || !spelling.contains(antt_text::atoms::HOLE)
                        || blocks.contains(before) && !own.contains(antt_text::atoms::HOLE))
                        || operators_names(*g) < 2)
                        || own.is_none_or(|it| it.starts_with(&row.name[..path(&row.name)])))
                        },
                        },
                        };
                    !p.there_only || errors.iter().any(|e| e.span == p.at && does_not_fit(e))
                    "{} asked for {n} item(s) that had not been loaded, the first {name}",
                    && (row.kernel != KernelRef::Unadmitted
                    && (whole.ends_with(&format!(".{own}"))
                    && (whole.ends_with(&format!(".{spelling}"))
                    && here.blocks.starts_with(around) =>
                    && passes.is_empty()
                    &figs,
                    (clauses.iter_mut()).for_each(|c| todo.extend(&mut c.where_));
                    (e.message).adding(|| Some(added.clone()), |message| added.apply(message));
                    (g.ast).replace(name, crate::ast::Tm::Refused(Box::new(refusal)));
                    (it.0, it.1) == (at, self.instances[k])
                    ),
                    ),
                    *kept = read();
                    .all(|new| new.declaration != it.declaration)
                    .collect(),
                    .filter(|it| it.1 <= at as usize && !hidden.iter().any(|h| hides(h, it.0)));
                    .iter()
                    .map(|(k, it)| in_scope(it, k, &[]))
                    // (a member from outside the set's named block may take less than that is given)
                    // (levels over the blocks that the set shares with the place mean what they meant)
                    _ => (
                    _ => None,
                    all.extend(std::iter::from_fn(before).map(|it| it.2));
                    all.push((self.instances[k], name));
                    axiom: false,
                    clauses.iter().flat_map(|c| c.where_.iter()).collect()
                    continue;
                    continue;
                    crate::ast::Tm::Head(crate::ast::Head::Global(g, _)) => Some(*g),
                    determined: Vec::new(),
                    e.kind,
                    ElabError::from(err.clone()),
                    entry.passes.at(shared(around), &passes)
                    err.message.finding(),
                    err.span,
                    extent.bytes.0 <= within.end && within.start <= extent.bytes.1
                    false => whole_name(&self.table, &self.globals, g)?,
                    figs.sibling_report(tk.text(tok).to_string(), tk.span(tok), Status::Rejected);
                    Found::RulesetEntryIsNoBareName { back },
                    Found::RulesetEntryOfAKindThatNoRulesetLists { entry, back },
                    g.ast
                    GlobalKind::Con { sort } => (
                    group_name(tk, group)
                    home: Some(std::sync::Arc::from(&*self.kernel_prefix)),
                    instance,
                    K::ExpectedDataType
                    kernel: KernelRef::Unadmitted,
                    kind: e.kind,
                    lends: Vec::new(),
                    let (all, both) = taken_of(&its.module, &of.module);
                    let [its, of] = [e.0, root].map(|g| self.table.whether_it_waits_or_not(g));
                    let added = crate::matter::Added::TheNameIsAConstructor { name };
                    let before = || told.next_if(|it| it.1 <= k);
                    let finding = crate::matter::scope::Finding::InstancesInAList { set };
                    let finding = Found::RulesetEntrySharedByConstructors {
                    let goes_on = entry.passes.is_empty() && file(e.0) == file(at);
                    let its = &self.table.whether_it_waits_or_not(at).module.blocks;
                    let levels = passes.levels().iter().take(both.0 as usize);
                    let refusal = ScopeError {
                    let refusal = ScopeError {
                    let set = found::row(self.table.get(set));
                    let shared = (0..shared.map(|it| it.0.1).sum()).map(|k| {
                    let shared = (its.iter().zip(&*here.blocks)).take_while(|(a, b)| a == b);
                    level_bounds: Default::default(),
                    level_names: Vec::new(),
                    loader.give_what_is_due(&mut self.globals, &mut self.table)
                    match its.kernel == KernelRef::Set || both.0 >= all.0 && both.1 >= all.1 {
                    match line {
                    met.extend(instances.then(|| (e.0, its.clone())));
                    module: crate::elab::ModulePrefix::default(),
                    name: e.name.clone(),
                    names: (yes.iter().map(|it| &it.1).chain(own).copied()).collect(),
                    None => {
                    not_admitted: no.iter().map(|it| it.1).collect(),
                    NoteKind::NotChecked,
                    open.push((e.0, 0, its, if goes_on { root } else { e.0 }));
                    pattern,
                    private: false,
                    read: read.clone(),
                    return "(not printed: it has more than 4,096 nodes; `antt print` shows it)"
                    return Err(ElabError::of(span, finding));
                    self.came_upon = Some(name.to_string());
                    self.not_entered = Some((first.0, crate::artifact::Refused::PartWay(why)));
                    self.table.this_load_is_whole();
                    set: Default::default(),
                    set: found::row(row),
                    site: e.site,
                    Some((ItemRef::Def(d), 0))
                    Some(members) => g.ast.bring(name, &members),
                    span,
                    span,
                    telescope: Default::default(),
                    text => format!("{} {text}", table.stable_name(globals, all[k])).into(),
                    text if text.is_empty() => table.stable_name(globals, all[k]),
                    tk,
                    tok,
                    true => format!("{}{}", self.kernel_prefix, row.name),
                    unfoldable: false,
                    unreachable!("a set is named by a global's head")
                    Vec::new(),
                    Vec::new(),
                    }
                    }
                    }
                    });
                    };
                    };
                    };
                !like_a_whole_name(spelling)
                "internal error: admitting the group of `{}` entered other names (left) than were declared for it beforehand (right); this is a bug in antt, not in the file being checked: please report this",
                #[cfg(test)]
                && let Some(with) = &mut help.with_use_lines
                && members.iter().all(|m| levels(m) == levels(&members[0]))
                (block, *l, bs.len() as u32)
                (it.0, *after, (it.1, name(Head::Global(it.1, it.2.clone()))))
                (k, least, name(head))
                (kept.0.0, kept.1.clone())
                (row.module.blocks.iter()).all(|it| !it.0.module.is_named() || open(&it.0))
                (row.module.take(it) || !it.all_given()) && !matches!(row.kernel, KernelRef::Con(_))
                (self.table).has_loaded_apart(&self.globals, scope, own);
                (self.table).has_loaded_apart(for_all, scope, own);
                )
                ));
                ));
                ));
                );
                );
                *sealed_as = sealed_as.iter().filter(free).cloned().collect();
                ..
                .all(|m| matches!(m.kind, ScopedKind::Data(_)))
                .collect()
                .declared_names()
                .filter(|p| !p.always)
                .filter(|p| p.always && p.of_a_constant.is_none_or(a_constant));
                .filter(|p| {
                .first()
                .for_each(|e| *e = limit.clone());
                .instances_named((*g, passes.clone()), &here)
                .into_iter();
                .iter()
                .looks_up_the_members(&self.globals, &sets, &self.row_index);
                .map(|it| tk.text(*it).to_string());
                .map(|p| matches!(p, Place::List))
                .map(|p| Note::new(p.at, NoteKind::PatternRead, &p.said));
                .table
                // (a constructor rests on its data type, which is the declaration that was not admitted)
                // (a module's names get their ids in the order declared)
                // (a promised definition is not in view here, so its name is read off its row)
                // (a text names a constructor by the constructors that share its name: here, that one)
                // (a written list has no such form; whichever tactic comes to the entry gets this as its refusal)
                // (and then by its own name: two refused data types can have one name)
                // (it did not come, and the check starts over)
                // (its blocks have no parameter)
                // never checked, for an error reported elsewhere: rejected, with the reason as a
                // note and no error of its own — as a member of a refused `mutual` block is
                [.., last] if last.0.module.0 >= Block::NAMED => {
                [] => entry.passes.at((0, 0), &passes),
                [] if line.is_none() && !over_the_first(at, &entry.passes) => Default::default(),
                [one] => (one, Default::default()),
                _ = self.table.name_taken(&self.globals, name);
                _ => (Some([of, name(*c)]), 0),
                _ => Default::default(),
                _ => group,
                _ => None,
                _ => None,
                _ => out.push((Head::Global(e.0, its), e.1)),
                _ => true,
                _ => {
                _ if entry.passes.is_empty() && file(e.0) == file(at) => {
                _ if file(at) == self.file
                _ if instances => entry.passes.at((0, 0), &passes),
                _ if out.len() == SET_ENTRIES_MAX && !instances => return None,
                above_blocks: ((0..).zip(above).take(g.modules.len()))
                all[from..]
                Announced::Taken(names)
                at,
                binders: binders.clone(),
                both.fold((0, 0), |it, b| (it.0 + b.0.1, it.1 + b.0.2))
                came
                came
                came
                caught.declaration = group_name(tk, group);
                clippy::disallowed_methods,
                clippy::disallowed_methods,
                clippy::disallowed_methods,
                continue;
                continue;
                ControlFlow::Break(entered) => return entered,
                ControlFlow::Continue(again) => keyed = again,
                crate::ast::InScope {
                d.errors.extend(all.iter().map(|it| it.1.clone().into()));
                d.says_instead(NoteKind::UnfoldingHelp, &after);
                declaration,
                e.message.spell_the_imports(scope);
                else {
                entered
                entered,
                false => stack,
                for &(k, _, name) in shown {
                g,
                g.ast.set_instances_told(told.clone());
                Global {
                helpers.extend(g.declared_names());
                here: in_scope(here, u32::MAX, &own),
                if back {
                if block.is_none() && kept.0 != so_far {
                if crate::elab::termmap::size_at_most(globals.terms(), t, most).is_none() {
                if let Some(name) = here.find_map(|p| p.constructor.clone()) {
                if levels.iter().flatten().any(|l| !l.params_below(first)))
                if row.kind != GlobalKind::Bundle => {}
                if self.not_entered.is_none() {
                if self.table.get(set).instance {
                in_an_abstract_body,
                in_hand,
                in_hand,
                it.body = line(body);
                it.ty = "(not printed: its declaration was refused)".into();
                KEPT_AT_ONCE.with_borrow_mut(|log| log.push(self.kept.len()));
                KernelRef::Con(_) => out.push((Head::Con(vec![e.0]), e.1)),
                KernelRef::Con(c) => Some((ItemRef::Data(c.data), 0)),
                KernelRef::Def(d) | KernelRef::Sealed(d) | KernelRef::Field(d) => {
                KernelRef::Record(r) => Some((ItemRef::Record(r), 0)),
                KernelRef::Set => {
                KernelRef::Set if met.contains(&(e.0, its.clone())) => {}
                KernelRef::Set | KernelRef::Tactic(_) | KernelRef::Unadmitted => None,
                KernelRef::Sort(s) => Some((ItemRef::Data(s.data), s.sort as usize)),
                KernelRef::Waiting(_) => None,
                KernelRef::Waiting(n) => Some(table.waiting(n).item),
                let ((loader, for_all), mut scope) = (&mut **lent, scope);
                let (declared, finding) = match row.kind {
                let (mut loader, mut opened) = rack.take();
                let (n, name) = (missed.len(), self.table.by_need().name(*first));
                let (yes, no): (Vec<_>, Vec<_>) = all.partition(|it| admitted(it.0));
                let _held = walks::WhileItIsHeld(rack);
                let after = crate::report::unfolding_help_text(help);
                let all = all.into_iter().chain(told.map(|it| it.2));
                let block = crate::elab::BlockId { file, module: *id };
                let blocks = row.module.blocks.iter().map(|b| b.2 as usize).sum();
                let both = (blocks.iter().zip(&*set.module.blocks)).take_while(|(a, b)| a == b);
                let came = load(&mut loader, &mut self.globals, &mut self.table, rows);
                let came = load(loader, &mut self.globals, &mut self.table, rows);
                let came = load(loader, for_all, &mut self.table, rows);
                let came = loader.given_up.take().map_or(came, Err).and_then(|()| {
                let crate::ast::Tm::Head(crate::ast::Head::Global(_, passes)) = g.ast.get(name)
                let entered = self.admit_group(tk, scope, group, declared);
                let entry = Box::new(found::row(row));
                let finding = crate::matter::scope::Finding::InstancesInAList {
                let head = Head::Global(self.instances[k], here(k).unwrap_or_default());
                let held = || (0..all.len()).filter(|k| holds(*k, depth));
                let hides = |it: &&crate::ast::InstanceTold, k| {
                let kept = self.instances_read.entry(block).or_insert_with(read);
                let levels = def.level_names.to_vec();
                let most = crate::report::SHOWN_CAP;
                let mut all = Vec::new();
                let mut here = declared.patterns_read.iter().filter(|p| p.at == e.span);
                let mut index = crate::incr::NameIndex::default();
                let mut index = crate::incr::NameIndex::default();
                let mut rep =
                let mut scope = scope;
                let mut told = used.iter().filter(|it| it.0 == at).peekable();
                let name = |k: usize| match table.passes_said(globals, &passes(k)) {
                let names = declared.names();
                let names = || held().map(|k| (name(k), table.rhash(globals, all[k])));
                let new = !warned_at.contains(&note.at);
                let opened = &mut self.opened_late;
                let own = (self.table).loads_apart(&self.globals, scope.as_deref_mut());
                let own = (self.table).loads_apart(for_all, scope.as_deref_mut());
                let print = || printed_line(globals, stack, reader, levels, t);
                let read = || (so_far, crate::incr::instances_read(block, names()));
                let reports = self.decls.len();
                let row = self.table.whether_it_waits_or_not(g);
                let row = self.table.whether_it_waits_or_not(g);
                let rows = (scope.as_deref_mut()).map(|scope| (scope, &mut index, &mut opened));
                let rows = (scope.as_deref_mut()).map(|scope| (scope, &mut index, opened));
                let rows = scope.map(|scope| (scope, &mut self.row_index, &mut self.opened_late));
                let set = Box::new(found::row(row));
                let shown = (all.iter().take_while(|it| it.0 < *len))
                let told = ElabError::of(span, finding);
                let whole = match row.site.file == self.file {
                let why = format!(
                loader.enter(g, table, wanted, rows)
                loader.enter_and_open(g, table, (Vec::new(), late), rows)
                loader.given_up = (loader.given_up.take()).or_else(|| came.clone().err());
                loader.given_up = (loader.given_up.take()).or_else(|| came.clone().err());
                loader.given_up = came.clone().err();
                loader.in_hand(Some(in_hand.0), in_hand.1);
                loader.none_to_be_had = no_attempt_brings_more[1];
                loader.open_under_symbols(g, table, (symbols, &named), rows)
                match self.members_written_out(set, (passes.clone(), &here)) {
                matches!(
                module: false,
                module: false,
                module: true,
                named.extend(g.ast.instances_told().iter().map(|it| it.1));
                named.extend(g.ast.terms().filter_map(|it| match it {
                names,
                names.first().map_or("?", |(tok, _)| tk.text(*tok))
                new
                no_attempt_brings_more,
                no_attempt_brings_more,
                no_attempt_brings_more[1] = loader.none_to_be_had;
                node: module.as_str().into(),
                node: node.into(),
                node: whole.into(),
                None => starts.push(start),
                None => true,
                public,
                qualifier_like_a_module(kept, table, globals, first)
                rack,
                rack.put(loader, opened);
                reason = "of the rows that were just entered for a group that did not scope: the module's own, and the group is refused"
                reason = "the cache's own code: it finds the sets whose members it looks up"
                reason = "the row that the text's name was resolved to, which the module's file is held to"
                rep.note(Note::new(
                report.number_the_goals(&self.table.holes_of_the_group);
                return Err(ElabError::depends_on(span, declared, told.message));
                return Err(ElabError::of(
                return Err(ElabError::of(
                return Err(ElabError::of(span, finding));
                return Err(ElabError::of(span, Found::BackOnASetInARuleset { set }));
                return Vec::new();
                return;
                row.telescope.iter().skip(blocks).all(Option::is_some)
                ScopedKind::Data(_)
                ScopedKind::Data(_)
                ScopedKind::Function { clauses, .. } => {
                ScopedKind::Function { clauses, .. } => {
                ScopedKind::Mutual(members) => members.iter().collect(),
                ScopedKind::Mutual(members) => todo.extend(members),
                ScopedKind::Mutual(members) if !members.is_empty() => &members[0],
                self.a_body_was_missed(&group_name(tk, group));
                self.decls.push(rep);
                self.groups.push(came);
                self.kept.push_back((group, declared));
                self.looked_at.row(e.0);
                self.ran_past_a_promise(reports);
                self.reject(
                self.reported.insert(err.span);
                self.table.all_is_published(&loader);
                self.table.all_is_published(loader);
                self.table.begins_to_load();
                self.table.has_loaded();
                self.table.whether_it_waits_or_not(*g).kernel == KernelRef::Set
                self.table.with_the_watch_set_aside(print).into()
                Some((first, _)) => !(declared.blocks_bind.iter()).any(|s| **s == *first),
                Some((whole.into(), o.fixity?.for_the_printer()))
                Some(antt_text::show::Step::Terms(line)) => Some(GlobalId(*line)),
                Some(at) => applied.push((start, passes[at].1.clone())),
                Some(Ok((.., extent))) => {
                Some(own) if own == scope.get(sort).name => (None, c.0),
                Some(self.judge_the_record(tk, scope, (group, declared), parts.0))
                tactic,
                text: qualifier.as_str().into(),
                text: spelling.as_str().into(),
                text: text.into(),
                todo.extend(g.below());
                true => antt_terms::StackBudget::at_thread_entry(2 << 20),
                unreachable!("the scope checker and the session's check list constructors alone");
                use crate::matter::depends_on_unadmitted::Finding as Rests;
                use ElabErrorKind as K;
                warned_at.extend(note.kind.is_a_warning().then_some(note.at));
                whole != *spelling
                with.in_the_scope(scope().clone());
                {
                | ScopedKind::Open { .. }
                | ScopedKind::Open { .. }
                | ScopedKind::Record(_)
                | ScopedKind::Record(_)
                | ScopedKind::Ruleset { .. } => Vec::new(),
                | ScopedKind::Ruleset { .. } => {}
                || (members.iter()).all(|m| matches!(m.kind, ScopedKind::Function { .. })))
                }
                }
                }
                }
                }
                }
                }
                }
                }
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
                },
                };
                };
                };
                };
                };
                };
            !matches!(passes.steps().first(), Some(antt_text::show::Step::Levels(levels))
            "internal error: `{}` was declared, and its group's admission ended without filling its row in the elaborator's table ({} such name(s)); this is a bug in antt, not in the file being checked: please report this",
            "internal error: {} declaration group(s) were still waiting to be elaborated when their file had been read to its end; this is a bug in antt, not in the file being checked: please report this",
            #[cfg(test)]
            #[cfg(test)]
            #[expect(
            #[expect(
            #[expect(
            #[expect(clippy::disallowed_methods, reason = "a fault that a test plants")]
            #[expect(clippy::disallowed_methods, reason = "as above")]
            && !self.table.home.ways.has_blocks()
            && (public || in_a_section)
            && let in_a_section = at + 1 < blocks.len()
            && let Some(minted) = entry::refused(self, tk, scope, group, maker)
            && let Some(Ok((key, cited, extent))) = &keyed
            && self.loader.is_some()
            && self.units.is_empty()
            &mut crate::by_need::Loader,
            &mut Globals,
            &mut self.qualifiers_like_modules,
            &mut Table,
            &self.globals,
            &self.table,
            (!(it.holds_all_it_can || it.none_to_be_had)).then(|| it.at_turn())
            (all.into_iter()).map(move |(g, passes)| (g, (passes, vec![named.clone()])))
            (errors.filter(|e| crate::scope::left_unparsed(&e.message)))
            (first.into_iter()).map(|it| (self.place_among_instances(it.1, &it.2), it)),
            (globals.data(c.data)).map(|d| d.cons[c.con as usize].name.to_string())
            (members
            (noted.filter(|n| n.kind.is_a_warning()).map(|n| n.at)).collect();
            (own.and_its_blocks().flat_map(|it| it.modules.iter())).filter(|row| row.public);
            (places.iter().filter(|p| !matches!(p, Place::Word(_))))
            (self.brought_as_path).extend(passes.rows().map(GlobalId).chain([*g]));
            (self.members_written_out(g, (passes, here))).expect("each set is gone through once");
            (self.place_among_instances(*g, passes), said)
            (self.sealed_as.as_mut()).filter(|_| !declared.blocks_bind.is_empty())
            (self.table.home.a_block_keeps(&node)).then(|| antt_text::show::Start {
            (Some(Ok(parts)), None) => {
            (table.whether_it_waits_or_not(g).module).levels_of_the_line(),
            (used.into_iter()).partition(|it| self.is_of_the_file(it.1));
            (words.filter_map(|name| self.table.by_need().late_owner(name))).collect();
            );
            );
            )]
            )]
            )]
            *of == g && !spelling.contains('.') && spelling.contains(antt_text::atoms::HOLE)
            *self.table.supposed() = so_far.unwrap_or_default();
            ..Declared::default()
            ..Declared::default()
            .but_not(covered.iter().map(|text| text.as_str().into()).collect());
            .chain((under_a_name.iter()).map(|module| (String::new(), Some(module.clone()))))
            .chain(d.cons.iter().flat_map(|c| c.names.iter().copied()))
            .collect(),
            .collect(),
            .collect(),
            .collect();
            .collect();
            .collect();
            .collect();
            .collect();
            .collect();
            .collect();
            .collect();
            .collect();
            .expect("the bounds have been checked"),
            .filter(|(_, kind, _)| !matches!(kind, GlobalKind::Field { .. }));
            .filter(|g| self.table.whether_it_waits_or_not(*g).site.file != self.file)
            .filter(|item| !by_need.has_entered(*item))
            .filter_map(|g| match self.table.whether_it_waits_or_not(*g).kernel {
            .filter_map(|g| match table.whether_it_waits_or_not(*g).kernel {
            .filter_map(|g| self.table.whether_it_waits_or_not(*g).opens_by())
            .filter_map(|g| Some(stays(*g)?.name.clone()))
            .filter_map(|name| by_need.named(name))
            .iter()
            .iter()
            .iter()
            .map(|(_, g)| *g)
            .map(|(depth, block)| {
            .map(|(id, bs, l)| (block(*id), *l, bs.len() as u32))
            .map(|(id, bs, l)| {
            .map(|r| r.name.clone())
            .map_or(0, |before| before + 1);
            .rposition(|it| {
            .unzip();
            // (a host's group may stand outside the line over which a stated line passes levels)
            // (A name that a line of the header itself brings, the item's own or an `as` name. Not its whole name, as of an item of `Prim`. And of
            // (a name that lacks a module's arguments fits no term, but a constructor can stand behind it)
            // (A pattern that was read as a constructor, or a path that was read as a record, is told of only where the refusal is that it does not fit its place.
            // (a print reads the arguments of each line in force, to see whether its name fits)
            // (as on a `use` line)
            // (asked at a place, the others go as in a check also where nothing is recorded)
            // (Behind a name for its module, or for one that passes it on, and under its own name there. A row's `as` name in another module's
            // (by its name and not by its file: the modules of a host's entry are one file)
            // (levels over parameters for which nothing is given are the tactic's to find)
            // (one warning for each place: the first)
            // (the blocks in which the nearest line stands, if it gives terms)
            // (the help's lines are written anew when a module comes to stand for another: [`DepGraph::hold_the_advised_use_lines`])
            // (the key of a group cites what stands in a tactic's list)
            // (the members of a set of the file's own are in scope by their names)
            // (the scope check has looked at the definition's row, so the module's file has a read of it)
            // but a file that prints is held to the whole table of a named block, so its `as` names are written, operators' apart.)
            // item by item.)
            // Others stand there too, and are about something else: a clause that is not wanted, a label that the function lacks.)
            // several operators' names for one item only its own: whether a name can be used in operator form is judged name by name, and kept
            // table is not written: the checked file has a read of the item's own name in that table, and none of a spelling that may come:
            _ => &group.modules,
            _ => (item, false),
            _ => crate::elab::where_names(|name| tk.text(name), functions),
            _ => crate::report::DeclKind::Definition,
            _ => group,
            _ => None,
            _ => None,
            _ => None,
            _ => None,
            _ => self.table.types_within,
            _ => Vec::new(),
            _ => {
            _ => {
            ahead: true,
            all.push(TacticCall {
            any |= !sets_named(&g.ast).is_empty();
            assert_eq!(
            back,
            binders.extend(names.into_iter().map(|x| tk.binder_id(x)));
            binds |= g.sealing.instance || !names.is_empty() || matches_one;
            binds,
            blocks_bind,
            by.is_none_or(|it| it.1.1.iter().all(gone))
            clippy::disallowed_methods,
            continue;
            crate::ast::Head::Global(g, passes) => Some((g, passes)),
            crate::by_need::Rows<'_>,
            crate::scope::OpenedFrom::Global(g) if o.operator && !o.by_an_open() => {
            cs.sort_by_cached_key(rank);
            declare_rows(group, scope, &mut self.table, &entry_of, &declared);
            Err(minted) => Announced::Taken(minted),
            Err(minted) => Ok(minted),
            false => "".into(),
            false => it,
            file,
            first.note_each(always.map(crate::scope::PatternRead::as_a_note).filter(new));
            for (name, set, back) in sets_named(&g.ast) {
            for e in &mut d.errors {
            for e in refused.errors.iter_mut().filter(|e| does_not_fit(e)) {
            for report in &mut self.decls[reports_before..] {
            g.ast.made_for_no_text(from);
            g.ast.set_instances(instances);
            g.name_the_fields_passed_over(tk, &fields);
            g.name_the_instances_passed_over(tk);
            Gather::Fillings(at) if self.pack.is_some() => Some(at),
            Gather::Types(at) => Some(at),
            if !g.ast.instances_told().is_empty() {
            if !sealed_as.iter().all(|it| free(&it)) {
            if (errors.map(|e| e.limit).chain([self.limit_felt])).any(|at| at == Some(Limit::Body))
            if (instances || kernel == KernelRef::Set) && file(e.0) != self.file {
            if a_helper && g.sealing.instance {
            if came.len() > 1 {
            if caught.declaration.is_empty() {
            if err.kind == crate::scope::ScopeErrorKind::NotChecked {
            if let (true, DefBody::Checked(body)) = (it.body.is_empty(), def.body) {
            if let Some(d) = self.decls.iter_mut().find(its) {
            if let Some(first) = missed.first() {
            if let Some(help) = d.unfolding_help.as_deref_mut()
            if let Some(name) = crate::by_need::LOOKS_UP.get() {
            if sets.is_empty() {
            Iface | Body | Entails => vec![&*r.name],
            is_sealed(table, g),
            it.ty = line(def.ty);
            k < brought || !any || own_holds(table.whether_it_waits_or_not(all[k]))
            kept.1.extend(it.1.iter().filter(|_| same).cloned());
            KernelRef::Def(_) | KernelRef::Sealed(_) | KernelRef::Con(_)
            KernelRef::Set => {
            KernelRef::Set if !back => {}
            KernelRef::Set if row.instance && !instances => {
            KernelRef::Unadmitted => {
            KernelRef::Unadmitted if instances => {}
            KernelRef::Waiting(n) => Some(self.table.waiting(n)),
            left.first().map_or("?", |tok| tk.text(*tok)),
            left.is_empty(),
            left.len()
            let (from, ast) = (g.ast.len(), &mut g.ast);
            let (here, above) = scopes.split_last().expect("one for the group");
            let (mut todo, mut named) = (vec![group], Vec::new());
            let (names, _) = g.instance_binders(g.terms_in_use(), &fields);
            let (names, matches_one) = g.instance_binders(g.ast.terms(), &fields);
            let (pattern, instance) = (scope.is_a_pattern(g), scope.is_an_instance(g));
            let (sets, homes) = self.table.sets_that_wait(rows);
            let a_constant = |g| {
            let all = self
            let all = self.instances_named(named.clone(), &Default::default());
            let all: Vec<_> = held.iter().map(head).collect();
            let always = (declared.patterns_read.iter())
            let around = around.map_or(&[][..], |blocks| blocks);
            let around = line.map(|line| &self.table.whether_it_waits_or_not(line).module.blocks);
            let blocks = &self.table.whether_it_waits_or_not(set).module.blocks;
            let bodies = bodies.unwrap_or_default();
            let bodies = key.map(|key| self.enter_what_its_record_read(key, scope));
            let by = all.find(|it| *hidden && (it.0, &it.1.0) == (g, passes));
            let came = self.table.came_since(&self.globals, from);
            let declaration = declared.unwrap_or_else(|| group_name(tk, of));
            let declared = of
            let does_not_fit = |e: &ElabError| {
            let e = (entry.member, entry.back);
            let e = scope.get(g);
            let entered = self.admit_declared(tk, scope, &group, &declared)?;
            let entry_of = |tok, kind| entry_of(tk, file, tok, kind);
            let errors = &refused.errors;
            let errors = (self.decls[reports_before..].iter_mut()).flat_map(|d| &mut d.errors);
            let errors = self.decls[reports_before..].iter().flat_map(|d| &d.errors);
            let file = self.file;
            let finding = crate::matter::scope::Finding::EntryOfInstancesIsGivenArguments;
            let finding = crate::matter::scope::Finding::EntryOfInstancesIsNoInstance;
            let finding = crate::matter::scope::Finding::SetUnderParameters { in_a_section };
            let first = Block::to_the_last_named(&crate::trees::rows::blocks(blocks)).0;
            let found = (self.pack.as_ref()).and_then(|pf| pf.found_without_the_flag);
            let found = self
            let free = |(spelling, _): &&(String, _)| match spelling.split_once('.') {
            let GlobalKind::Con { sort } = scope.get(*c).kind else {
            let GlobalKind::Tactic(shapes, _) = scope.get(tactic).kind else {
            let gone = |(by, its): &(_, _)| named.contains(&(*at, *by, Clone::clone(its), true));
            let head = |&(k, least): &(usize, usize)| {
            let head = |(it, after): &(&crate::ast::InstanceTold, usize)| {
            let here = |k| Some(passes(k)).filter(|it| it.begins_below(levels_around));
            let in_a_section = !public;
            let in_scope = |(len, read): &(usize, crate::records::Read), at: u32, own: &[_]| {
            let instances = crate::ast::Instances {
            let its = its.unwrap_or_default();
            let its = match around {
            let its = passes.binary_search_by(|it| it.0.cmp(spelling));
            let its = Some(its).filter(|it| instances || it.all_given());
            let its = |d: &&mut DeclReport| d.span == all[0].0 && !d.errors.is_empty();
            let kept = &mut self.qualifiers_like_modules;
            let kernel = self.table.whether_it_waits_or_not(e.0).kernel;
            let key = found.or(key.map(|key| crate::records::RecordKey(key.0)));
            let keyed = self.undo_and_settle(tk, scope, declared, (again, caught_before));
            let levels = |m: &Scoped| m.levels.iter().map(|t| tk.text(*t)).collect::<Vec<_>>();
            let line = match entry.passes.steps().first() {
            let line = |t| -> Words {
            let lines = Vec::from_iter(told.opened.iter().flat_map(|it| it.head.lines()));
            let marked = |g: &GlobalId| row(g).instance && row(g).kernel != KernelRef::Set;
            let mut all = self.instances.iter().zip(passing);
            let mut missed = self.table.end_the_run();
            let mut name = |head| ast.push(Span::default(), Tm::Head(head));
            let mut named = ast.named_in_lists(&lists);
            let names = declared.names();
            let new = |note: &Note| {
            let node = whole_name(&self.table, &self.globals, g)?;
            let of = name(sort);
            let of_clauses = matches!(g.kind, ScopedKind::Function { .. });
            let open = |it: &crate::elab::BlockId| blocks[..depth].iter().any(|b| b.0 == it.module);
            let own: Vec<_> = helpers.iter().map(|it| name(Head::Where(*it))).collect();
            let own: Vec<GlobalId> = entered.iter().map(|it| it.1).filter(marked).collect();
            let own_holds = |row: &crate::elab::Global| {
            let path = std::mem::take(&mut self.brought_as_path);
            let places = shapes.get(shape as usize).map_or(&[][..], |s| s.places);
            let rebound = |first: &str| (declared.rebinds.iter()).any(|s| **s == *first);
            let row = table.whether_it_waits_or_not(*g);
            let row = |g: &GlobalId| self.table.whether_it_waits_or_not(*g);
            let said = self.table.passes_said(&self.globals, passes);
            let same = (*g, &it.0) == (*first, &kept.0);
            let set = self.table.whether_it_waits_or_not(at);
            let shared = |blocks: &[(crate::elab::BlockId, u32, u32)]| {
            let so_far = (self.ahead.resumed.as_mut()).map(|it| std::mem::take(&mut it.supposed));
            let Some(def) = globals.lookup(&it.name).and_then(|d| globals.def(d)) else {
            let Some(entry) = self.table.get(at).set.get(done) else {
            let stack = globals.limits().stack;
            let stack = match self.cx().faulted(FaultAt::AuxiliaryLines, &it.name) {
            let start = Start {
            let symbols = crate::by_need::entailed_by(&self.globals, &sealed, &self.table);
            let tactic = self.table.stable_name(&self.globals, tactic).to_string();
            let takes = |it: &crate::ast::Passes| {
            let told = (declared.patterns_read.iter())
            let told = match &group.kind {
            let told: Vec<Note> = told.collect();
            let unkeyed = keyed.is_none() && matches!(self.gather, Gather::Types(_));
            let unkeyed = unkeyed.then(|| self.key_of(tk, (group, None), &[]));
            let used: Vec<_> = used.iter().map(head).collect();
            let why = format!("{group} asked for a body that had not been loaded");
            loader.enter_and_open(g, table, (Vec::new(), modules), rows)
            match &g.kind {
            match &mut g.kind {
            match its.ok().filter(|at| takes(&passes[*at].1)) {
            match kernel {
            match of.strip_prefix(&*self.kernel_prefix) {
            match self.admit_once(tk, scope, group, declared, keyed) {
            matches!(ast.get(item), Tm::Head(Head::Global(g, _)) if table.get(*g).instance);
            member: *g,
            missed.dedup();
            missed.extend(self.ahead.resumed.iter().flat_map(|it| &it.missed));
            missed.sort_unstable();
            named
            named.retain(|(_, g, _)| {
            named.retain(|g| scope.get(*g).kind == GlobalKind::Set);
            None => self.table.passes_said(&self.globals, passes),
            None => Vec::new(),
            None => {
            None => {
            Ok(declared) => self.admit_declared(tk, scope, group, &declared),
            Ok(declared) => {
            open.push((at, done + 1, passes, root));
            pack_aside = self.pack.take_if(|_| self.note_types);
            passes,
            patterns_read,
            qualifier_like_a_module(kept, &self.table, &self.globals, first);
            question_met,
            reason = "the tactic stands in the group's tree, so it has a read, and its row's hash holds its shapes"
            rebinds,
            refused.note_each(told);
            reports.find(|d| d.status == Status::Rejected && !d.errors.is_empty())
            return Announced::Now(group);
            return ControlFlow::Break(Ok(entered));
            return ControlFlow::Continue(keyed);
            return Err(ElabError::of(span, finding));
            return Err(ElabError::of(span, finding));
            return Err(ElabError::of(span, finding));
            return Err(minted);
            return None;
            return None;
            return None;
            return vec![(g, passes)];
            return Vec::new();
            return;
            return;
            return;
            rows = sets;
            same
            ScopedKind::Mutual(members) if !members.is_empty() => &members[0],
            ScopedKind::Mutual(members) if !members.is_empty() => &members[0].modules,
            ScopedKind::Record(r) => r.listed().map(|n| tk.text(n.name).into()).collect(),
            self.ahead.one_took(began.elapsed());
            self.came_upon = Some(group.to_string());
            self.enter_the_rows(&lines, Some(&mut *scope));
            self.enter_the_rows(&path, Some(&mut *scope));
            self.enter_the_rows(cited, Some(&mut *scope));
            self.find_the_fields_opened(tk, scope, (group, entered), declared, reports_before);
            self.instances.extend(own);
            self.instances_brought,
            self.kept.is_empty() && self.nothing_is_promised(),
            self.kept.len()
            self.list_the_tactics(tk, group);
            self.load(scope, |loader, g, table, rows| {
            self.load(scope, |loader, g, table, rows| {
            self.load(Some(&mut *scope), |loader, g, table, rows| {
            self.looked_at.row(g);
            self.not_entered = self.not_entered.take().or(found.err());
            self.not_entered = Some((at_turn, crate::artifact::Refused::PartWay(why)));
            self.not_entered.get_or_insert(why);
            self.note_types = match keyed.as_ref().or(unkeyed.as_ref()) {
            self.note_types = true;
            self.open_late(homes, scope);
            self.open_under((&extent.unfolds, &bodies), Some(&mut *scope));
            self.pack = self.pack.take().or(pack_aside);
            self.question_met = waiting;
            self.reads_the_operators_around(group);
            self.row_index.catch_up(&self.table, &self.globals);
            self.table.begin_a_run();
            self.table.has_blocks(all);
            self.table.holes_of_the_group = group.holes(tk);
            self.table.home.ways = ways.less(&rebound);
            self.table.next_place(&self.globals);
            self.table.push_aligned(
            self.takes_the_sets(named, scope);
            self.unscoped_instances.extend(instance.then_some(g));
            Some((before, own)) => {
            Some(_) => self.waiting_on_no_axiom(&mut rows),
            Some(_) => String::new(),
            Some(GlobalKind::Record | GlobalKind::Field { .. }) => crate::report::DeclKind::Record,
            Some(GlobalKind::Set) => crate::report::DeclKind::Set,
            Some(GlobalKind::Sort | GlobalKind::Con { .. }) => crate::report::DeclKind::Data,
            Some(keyed) => self.admit_recorded(tk, scope, group, declared, keyed, judged),
            span: tk.span(tok),
            Standing => r.name.split(' ').collect(),
            starts.push(Start {
            tk.tokens().in_blocks.get().is_some(),
            Tm::Back(e) => (*e, true),
            Tm::Head(Head::Con(sharing)) => match &sharing[..] {
            Tm::Head(Head::Global(g, passes)) => (g, crate::ast::over_bounds(passes, &bounds)),
            todo.extend(g.below().rev().map(|below| (below, of_clauses)));
            todo.extend(g.below_mut());
            todo.extend(g.below_mut());
            todo.extend(inner(g));
            true => antt_text::show::first_name(it),
            true => AuxReport::BUILT.into(),
            Vec::from_iter(all.map(|(g, passes)| (*at, g, passes, *hidden)))
            walked,
            walks::Lent::Alone(it) => alone(it),
            walks::Lent::Alone(loader) => {
            walks::Lent::Apart(it) => alone(&it.0),
            walks::Lent::Apart(lent) => {
            walks::Lent::InTurn {
            walks::Lent::InTurn {
            ways_by_the_header(table, globals, names, passes, qualifiers, &mut |first| {
            while let Some(g) = todo.pop() {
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
            } => (*no_attempt_brings_more == [false; 2]).then_some(in_hand.0),
            } => {
            } else {
            })
            })
            })
            })
            })
            })
            })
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
        #[cfg(not(test))]
        #[cfg(test)]
        #[expect(
        &mut self,
        &mut self,
        &mut self,
        &mut self,
        &mut self,
        &mut self,
        &mut self,
        &mut self,
        &mut self,
        &mut self,
        &mut self,
        &mut self,
        &mut self,
        &mut self,
        &mut self,
        &mut self,
        &self,
        &self,
        &self,
        &self,
        (entered, left, sorts)
        (g, passes): (GlobalId, crate::ast::Passes),
        (home.operators, home.fixities) = (names.into(), all.into());
        (instances, self.instances_pass) = brought.into_iter().unzip();
        (limits.iter().flat_map(|e| e.limit)).for_each(|limit| self.feels(limit));
        (others.iter()).filter_map(|(g, fixity)| Some((whole_name(table, globals, *g)?, *fixity)));
        (passes, here): (crate::ast::Passes, &crate::elab::ModulePrefix),
        (rows, named): (&[GlobalId], &[std::sync::Arc<str>]),
        (self.instances).extend(self.unscoped_instances.extract_if(.., above));
        (self.table).group_declares(bare.map(|(name, ..)| tk.bare(*name)));
        (self.table.home.operators, self.table.home.fixities) = operators;
        (self.table.stable_name(&self.globals, g), said)
        ) -> Result<(), crate::by_need::NotEntered>,
        ),
        );
        );
        );
        );
        );
        )]
        ..Default::default()
        ..o.clone()
        .collect();
        .filter_map(|(name, fixity)| Some((name.clone(), (*fixity)?.for_the_printer())))
        .map(listed))
        // (A `where` function's holes are its function's goals, and a boundary in one member of a `mutual` block can show another member's hole: so the top-level group has one numbering.)
        // (a group that touches the stretch is elaborated with its types: no record is installed or made)
        // (An instance holds in its named blocks alone: whether number `k` does under the first `depth` blocks. One that was refused has no blocks, and goes by its name.)
        // (an instance is hidden if all that bring it are)
        // (an interface may be older than what its set lists)
        // (and the set to which `passes` were given)
        // (another is named only inside its block, but outlives a `mod _` there)
        // (BY NEED. How a type of paths is written goes by what the header brings under the bare word `Path`. antt looks that up by its
        // (each set that is being written out, with how many of its entries are done)
        // (each with how many blocks must be open for it)
        // (first the unopened modules in which a name that was read can lie)
        // (For the line that the unfolding help advises: where an `unfolding` line stands, only the parameters of the `module _` blocks
        // (how many of `instances` stand above, and the read of those in scope: above each block, which its first group tells, and here)
        // (in no record, since every run's scope check says it anew)
        // (in no record: spelling and right are looked up at each telling)
        // (its names stay bound for the text below, and count for what is printed there: [`Table::group_declares`]. Not a record's fields, which no
        // (of a top-level group: where the kernel's tables stand before it)
        // (other files' in the header's order, each with how many of the header's go before it; this file's last, as written)
        // (the entry's walk holds only if the group was not rewritten above)
        // (the groups inside a group, each with an arena of its own)
        // (the key holds `note_types`, and must be a check's)
        // (The key is made of the copy, so it shows these fields' names.)
        // (the key of a group that gets a record: [`Self::admit_recording`])
        // (the rest is said of a refused declaration alone, once for a `mutual` block)
        // (the words for a missing case read them, in a group that names none)
        // (their items enter the kernel before the first group, as `Path` does)
        // (those that are told with the group, and so stand in its key: above each block, and here)
        // (What is read up to an `open` line comes again, right after.)
        // (What was caught in this admission is this group's)
        // (where no other attempt can bring the body, the group's error stands)
        // (whether the levels of the nearest line name no parameter but those that a line may give to the set)
        // (whichever road the group took)
        // (whichever road the group took: a report from a record is numbered like one that was just made)
        // `OfTheHeader::InAPattern`.
        // a definition there whatever is bound.)
        // a group that did not scope runs no kernel task
        // a session that records nothing: plain admission
        // an entry's own group is held to the entry's checks first; one that fails is entered unadmitted and
        // around the group are in scope. Behind a qualifier that one of them hides nothing can be written there. A bare name means
        // bare name means)
        // BY NEED: what a top-level group refers to enters before the group begins, while no group of the kernel's is open; and
        // elaborated or installed: they have their ids and their scope checker's entries from
        // elaboration starts.
        // every definition is compiled inside some group's admission: whatever rows came in
        // group's key is taken and its record judged.
        // groups are declared ahead, several at a time, and are admitted one by one in the order of the text, on either road, before the
        // here on, and whichever road the group takes fills their rows
        // name, in a group that does not say the word too: `Seen::another_path_is_meant`. So it enters before the first group, where what it needs can be opened.)
        // or where the group is too deep for it.)
        // reported there, and nothing further runs for it. The call has returned before any
        // since the last one (a group's, a loaded module's) are indexed before this one starts
        // Somewhere in this group a spelling that it binds means the variable. So while the group is admitted, which is while the
        // texts of its report are printed and its record is judged, the header counts as not bringing that spelling, but for
        // the elaborator's halves, Unadmitted, at the ids `enter_unscoped` gave the scope checker's
        // the group's names are DECLARED here, before its key is taken or anything of it is
        // The names that the group binds count for what is printed from here on, admitted or not. Said here and not where the names are declared:
        // what the reads of its record name, by which the record is judged. (A session with a cache records. The walk fails only by a fault of antt's own,
        [bool; 2],
        _ => &[],
        _ => &group.modules,
        _ => &group.modules,
        _ => &group.opened,
        _ => group.opened.as_slice(),
        _ => None,
        _ => row.opens_by().is_some(),
        _ => std::slice::from_ref(group),
        _ => true,
        _ => vec![list],
        _ => Vec::new(),
        all.append(&mut new);
        all.extend(home.fixities.iter().cloned());
        all.into_iter().filter_map(each).filter(marked).collect()
        all.sort_by(|a, b| a.0.cmp(&b.0));
        all: impl Iterator<Item = &'r mut AuxReport>,
        assert!(
        assert!(
        ast.levels_at_least(usize::MAX).unwrap_or_default(),
        blocks: (blocks.iter())
        blocks: group_modules
        blocks: module_prefix,
        bodies
        bound_in_the_group: bound(o),
        brought.dedup_by(|(g, it), (first, kept)| {
        brought.sort_by_cached_key(|(g, (passes, _))| {
        brought: Vec<(GlobalId, crate::ast::Passes)>,
        clippy::disallowed_fields,
        clippy::disallowed_fields,
        clippy::disallowed_fields,
        clippy::disallowed_methods,
        clippy::disallowed_methods,
        clippy::disallowed_methods,
        clippy::disallowed_methods,
        clippy::disallowed_methods,
        clippy::disallowed_methods,
        clippy::disallowed_methods,
        ControlFlow::Break(entered)
        covered: &[String],
        crate::ast::TmRef,
        debug_assert_eq!(self.table.len(), rows_of_the_scope_checker);
        declared: &Declared,
        declared: &Declared,
        declared: &Declared,
        declared: &Declared,
        declared: names.map(|name| tk.bare(name).into()).collect(),
        drop(by_need);
        entered
        entered
        err: &ScopeError,
        errors.for_each(|e| self.tell_the_guess(e));
        figs.pending.kind = match names.first().map(|(_, k, _)| *k) {
        file: FileId,
        first.sort_by(|a, b| a.0.cmp(&b.0));
        fixity: *fixity,
        fn inner(g: &Scoped) -> Vec<&Scoped> {
        for &(_, g) in &entered {
        for (_, g, passes, _) in &used {
        for (of, tactic, in_an_abstract_body, at) in group.tactic_calls() {
        for all in more.chunk_by(|a, b| a.0 == b.0) {
        for caught in &mut self.caught.borrow_mut()[caught_before..] {
        for cs in copy.shared_names_mut() {
        for d in &mut self.decls {
        for first in heads {
        for it in all.filter(|it| it.ty.is_empty()) {
        g: GlobalId,
        group: &Scoped,
        group: &Scoped,
        group: &Scoped,
        group: &Scoped,
        group: &Scoped,
        group: &Scoped,
        group: Option<TokIx>,
        held_as(&self.table, &self.globals, g)
        here: &crate::elab::ModulePrefix,
        if !(sealed.is_empty() && named.is_empty()) && self.loader.is_some() {
        if !any {
        if !declared.binds.within.is_empty() {
        if !declared.rebinds.is_empty() {
        if !declares_ahead(tk, &group) || matches!(group.kind, ScopedKind::Open { .. }) {
        if !late.is_empty() || self.table.a_load_is_unpublished() {
        if !like_a_whole_name(qualifier) {
        if !wanted.is_empty() || self.table.a_load_is_unpublished() {
        if (group.shared_names().iter()).all(|cs| cs.is_sorted_by_key(rank)) {
        if ahead
        if came_from.is_some() && self.loader.is_some() {
        if came_from.is_some() && self.loader.is_some() {
        if came_from.is_some() {
        if came_from.is_some() {
        if declares_ahead(tk, group) {
        if group.sealing.opaque && !installed && !self.has_just_promised() {
        if held.is_empty() && helpers.is_empty() && !binds && used.is_empty() {
        if instances && !marked {
        if instances && parameters.is_some() && !passes.is_empty() {
        if let (None, Some(at_turn)) = (&self.not_entered, at_turn) {
        if let Err(why) = came {
        if let Ok(entered) = &entered {
        if let Some(again) = again.filter(|_| std::mem::take(&mut self.ahead.again)) {
        if let Some(all) = tk.tokens().in_blocks.get()
        if let Some(at) = blocks.iter().rposition(|it| it.0.module.is_named())
        if let Some(entered) = self.promise(tk, scope, (group, declared), &keyed, judged_so) {
        if let Some(first) = self.decls[reports_before..].first_mut() {
        if let Some(from) = came_from {
        if let Some(limit) = std::mem::replace(&mut self.question_met, waiting) {
        if let Some(maker) = self.checks
        if let Some(refused) =
        if let Some(sealed_as) =
        if let Some(tok) = group {
        if let Some(within) = within {
        if row.kernel != KernelRef::Set || !row.instance {
        if row.site.file != self.file {
        if self.block_uses.is_none() {
        if self.units.is_empty() && self.table.some_sets_wait() {
        if self.units.is_empty() {
        if self.units.is_empty() {
        if self.units.is_empty() {
        if stands_for_it {
        if within.is_some() {
        is_sealed(&self.table, g)
        judged: Option<(Option<crate::records::RecordKey>, RecordUse)>,
        KernelRef::Con(c) => {
        KernelRef::Def(_)
        KernelRef::Set | KernelRef::Tactic(_) | KernelRef::Unadmitted => None,
        KernelRef::Waiting(n) => table.waiting(n).sealed || row.kind == GlobalKind::Bundle,
        key: crate::records::RecordKey,
        keyed: Option<Keyed>,
        keyed: Option<Keyed>,
        kind,
        let (at, back) = match ast.get(item) {
        let (began, groups) = (std::time::Instant::now(), self.group_reads.len());
        let (brought, any) = (
        let (entered, sorts) = (rows.iter())
        let (g, passes) = match ast.get(at) {
        let (globals, place, unlisted) = (&self.globals, place(), Default::default());
        let (hidden, used): (Vec<_>, Vec<_>) = told.iter().partition(|it| it.3);
        let (instances, mut met) = (self.table.get(set).instance, Vec::new());
        let (last, first): (Vec<_>, Vec<_>) =
        let (mut copy, mut binders) = (group.clone(), Set::default());
        let (mut todo, mut any) = (vec![group], false);
        let (mut todo, mut helpers, mut binds) = (vec![(group, false)], Vec::new(), false);
        let (table, globals, all) = (&self.table, &self.globals, &self.instances);
        let (table, globals, kept) = (
        let above = |g: &mut GlobalId| first.is_none_or(|first| *g < first);
        let admitted = |g| self.table.whether_it_waits_or_not(g).kernel != KernelRef::Unadmitted;
        let after = |its| held[..brought].partition_point(|(k, _)| place(*k) <= its);
        let again = self.may_run_again(declared, &keyed);
        let ahead = !crate::by_need::NOTHING_ENTERS_AHEAD.get();
        let ahead = true;
        let all =
        let all = all.into_iter().filter_map(start).collect();
        let all_sealed_as = self.sealed_as.clone();
        let alone = |it: &crate::by_need::Loader| {
        let as_it_came = group;
        let at_turn = self.loader.as_ref().and_then(|it| match it {
        let auxiliary = (decls[reports_before..].iter_mut()).flat_map(|d| &mut d.auxiliary);
        let bare = names
        let bare = |(spelling, of): &&(String, GlobalId)| {
        let binders = std::sync::Arc::new(binders);
        let binds = std::mem::take(&mut self.next_binds);
        let blocks = match &group.kind {
        let blocks = parameters.map_or(&[][..], |it| &it.blocks);
        let blocks_bind = std::mem::take(&mut self.next_blocks_bind);
        let bodies = (record.reads.iter().filter(|r| r.kind == Body))
        let bound_before = self.table.group_binds(&declared.rebinds, &declared.binds);
        let by_need = self.table.by_need();
        let came = match lent {
        let came_from = (self.units.is_empty()).then(|| self.table.items_so_far(&self.globals));
        let caught_before = self.caught.borrow().len();
        let declared = Declared {
        let declared = Declared {
        let each = |(at, g, passes, hidden): &crate::ast::InstanceTold| {
        let each = |it: (_, _)| match it.0 {
        let each = |named: (GlobalId, crate::ast::Passes)| {
        let entered = crate::scope::enter_unscoped(tk, scope, file, names);
        let entered = self.admit_entered(tk, scope, group, declared, keyed);
        let entered = self.admit_recording(tk, scope, group, declared, keyed, judged);
        let errors = (decls[reports_before..].iter_mut()).flat_map(|d| &mut d.errors);
        let errors = self.decls.drain(reports..).flat_map(|d| d.errors);
        let fields = |c| (self.table.filled(c)).map_or(&[][..], |row| &row.telescope);
        let file = |g| self.table.whether_it_waits_or_not(g).site.file;
        let first = antt_text::show::first_name(spelling);
        let first = declared.names().first().map(|it| it.1);
        let first = first.into_iter().map(|(its, it)| (it, after(its)));
        let from = (all[..from].iter())
        let from = all.len();
        let group = in_one_order.as_ref().unwrap_or(group);
        let group = with_instances.as_ref().unwrap_or(group);
        let group = written_out.as_ref().unwrap_or(group);
        let held = Vec::from_iter((0..all.len()).filter_map(least));
        let here = blocks_of(self.file, group);
        let here = blocks_of(self.file, group);
        let holds = |k: usize, depth: usize| {
        let home = &mut self.table.home;
        let home = &self.table.home;
        let in_one_order = self.shared_names_in_one_order(scope, group);
        let installed = self.group_reads[groups..].iter().any(|g| g.installed);
        let instances: Vec<_>;
        let judged = match (&keyed, &self.ahead.resumed) {
        let judged_so = judged.as_ref().map(|it| &it.1);
        let key = |it: &TacticCall| (it.declaration.clone(), it.tactic.clone());
        let keyed = (self.recorder.is_enabled()).then(|| self.key_and_look(tk, group, walked));
        let late: Vec<usize> =
        let least = |k| Some((k, (0..=blocks.len()).find(|depth| holds(k, *depth))?));
        let left = declared.left();
        let left = match scope {
        let levels_around = blocks.iter().map(|it| it.2).sum();
        let limits: Vec<ElabError> = errors.filter(|e| e.limit.is_some()).collect();
        let lines = passes.flat_map(|it| it.rows().map(GlobalId));
        let lines = self.instances_pass.iter().flat_map(|it| it.0.rows());
        let lists = |tactic: GlobalId, shape: u32| -> Vec<bool> {
        let marked =
        let marked = |it: &(_, _)| self.table.whether_it_waits_or_not(it.0).instance;
        let modules =
        let mut all = Vec::from_iter(opened.flat_map(|it| &it.opened).filter_map(own));
        let mut brought = Vec::from_iter(brought.into_iter().flat_map(each));
        let mut copy = group.clone();
        let mut copy = group.clone();
        let mut decls = std::mem::take(&mut self.decls);
        let mut figs = Figures::default();
        let mut first = Vec::from_iter(
        let mut names = Vec::from_iter(all.iter().map(|it| &it.0).chain(&*home.operators).cloned());
        let mut new = all.split_off(from);
        let mut open = vec![(set, 0, passes, set)];
        let mut out = Vec::new();
        let mut pack_aside = None;
        let mut reports = self.decls[reports_before..].iter_mut();
        let mut rows: Vec<GlobalId> = (names().map(|i| i.global).chain(lines))
        let mut todo = vec![&mut copy];
        let mut todo = vec![&mut copy];
        let mut todo = vec![&mut copy];
        let mut told = Vec::from_iter(named.iter().flat_map(each));
        let mut warned_at: Vec<Span> =
        let name = |g| self.table.stable_name(&self.globals, g);
        let named = (blocks.iter().map(|it| it.0)).rfind(|it| it.is_named());
        let named = (record.reads.iter()).flat_map(|r| match r.kind {
        let named = like_a_module(first);
        let named = told.ast.instances_told();
        let named: Vec<_> = (named.iter().filter_map(|n| self.globals.lookup(n))).collect();
        let names = rows
        let names = || (own.and_its_blocks().flat_map(|it| it.names.iter())).filter(|i| i.public);
        let noted = self.decls[reports_before..].iter().flat_map(|d| &d.noted);
        let opened = [group].into_iter().chain(group.below().next());
        let operators = (home.operators.clone(), home.fixities.clone());
        let over_the_first = |set, passes: &crate::ast::Passes| {
        let own = group.declared_names().first().map(|it| tk.text(*it));
        let own = own.filter(|it| antt_text::names::made_for(it) == *it);
        let own = |o: &crate::scope::OpenedHere| match o.head {
        let passes = (names().map(|i| &i.passes)).chain(modules.map(|row| &row.table.taken_at));
        let passes = std::mem::take(&mut self.names_pass);
        let passes = |k: usize| passing.get(k).map(|it| it.0.clone()).unwrap_or_default();
        let passing = &self.instances_pass;
        let path = |name: &str| name.len() - antt_text::names::bare(name).len();
        let patterns_read = std::mem::take(&mut self.next_patterns_read);
        let place = |k: usize| self.place_among_instances(self.instances[k], &passes(k));
        let places = blocks.iter().map(|b| Some(b.0)).chain([None]);
        let public = group.declares_something_public(tk);
        let question_met = self.question_met.take();
        let rank = |c: &GlobalId| {
        let reader = Reader::Of(&self.table, Some((&unlisted, &place)));
        let rebinds = std::mem::take(&mut self.next_rebinds);
        let record = (self.pack.as_ref().and_then(|pf| pf.pack.peek(&key))).expect("just seen");
        let reports = self.decls.len();
        let reports_before = self.decls.len();
        let row = self.table.whether_it_waits_or_not(g);
        let row = table.get(*g);
        let rows_of_the_scope_checker = scope.len();
        let said = match passes.rows().next() {
        let scopes: Vec<(usize, crate::records::Read)> = (places.enumerate())
        let sealed: Vec<_> = (rows.iter())
        let sets_named = |ast: &crate::ast::Ast| -> Vec<(crate::ast::TmRef, GlobalId, bool)> {
        let so_far = (all.len(), named);
        let Some(all) = &mut self.tactic_calls else {
        let Some(lent) = self.loader.as_mut() else {
        let Some(record) = self.pack.as_ref().and_then(|pf| pf.pack.peek(&key)) else {
        let Some(whole) = whole_name(table, globals, *g) else {
        let span = ast.span(at);
        let stands_for_it = match spelling.rsplit_once('.') {
        let start = |(g, text): (GlobalId, String)| {
        let stays = |g| waits(g).filter(|it| self.table.by_need().rests_on_nothing(it.item.0));
        let table = &self.table;
        let told = match &group.kind {
        let used = Vec::from_iter(first.chain(last.into_iter().map(|it| (it, usize::MAX))));
        let waiting = std::mem::replace(&mut self.question_met, declared.question_met.clone());
        let waits = |g: GlobalId| match self.table.whether_it_waits_or_not(g).kernel {
        let walked = (declared.walked.take()).filter(|_| std::ptr::eq(group, as_it_came));
        let walked = self.next_walked.take().into();
        let wanted = (rows.iter())
        let wanted = named
        let ways = self.table.home.ways.clone();
        let with_instances = self.instances_written_in(tk, group);
        let within = match self.gather {
        let within = within.filter(|_| self.note_types && self.units.is_empty());
        let words = (record.reads.iter()).flat_map(|r| r.name.split(' '));
        let written_out = self.sets_written_out(scope, group);
        level_bounds: (first.ast.levels_at_least(first.levels.len()))
        levels,
        load: impl FnOnce(
        loop {
        match keyed {
        match row.kernel {
        match self.begin(tk, scope, &group) {
        match self.begin(tk, scope, group) {
        match self.group_is_built {
        mut keyed: Option<Keyed>,
        name: text(&n.name),
        name: tk.text(tok).to_string(),
        named || table.home.prefix.split('.').next() == Some(first)
        names
        names.iter().filter(bare).count()
        names.sort();
        names: &[(String, GlobalId)],
        names: &[(TokIx, GlobalKind, Option<Span>)],
        names: Vec<(String, crate::ast::Passes)>,
        names_by_the_group(&mut self.table, tk, group);
        new.dedup_by_key(|it| key(it));
        new.sort_by_cached_key(|it| (key(it), it.in_an_abstract_body, it.at.start));
        new.sort_by_key(|it| it.at.start);
        None => (
        o.spellings().map(|it| match o.labels.is_empty() {
        Ok(())
        Ok(declared)
        opened: opened.iter().map(marked).collect(),
        operators.entry(name.into()).or_insert(fixity);
        operators_by_the_header(&mut self.table, &self.globals, own, others);
        Option<&crate::elab::ModulePrefix>,
        others: &[(GlobalId, Option<crate::ast::Fixity>)],
        out.push(crate::elab::SetEntry {
        own: &[(String, Option<crate::ast::Fixity>)],
        own: &crate::scope::ModuleExports,
        passes: &crate::ast::Passes,
        place: impl FnOnce() -> crate::elab::Place,
        qualifiers: &[(String, String)],
        reason = "all that is learned is the order, which the group's key holds; each constructor stands in the group's tree, so it has a read, and its row's hash holds its data type's name"
        reason = "asked outside any group: the answer is kept just below, and becomes a read of the module's checked file"
        reason = "for lines that are shown: nothing that is saved goes by them"
        reason = "the cache's own code: it finds the items whose bodies it loads"
        reason = "the names go into the read that a look-up makes"
        reason = "the names go into the read that a look-up makes, or into the group's key"
        reason = "the names go into the reads that a look-up makes, which are written here"
        reason = "the table is the module's own, and its file has a read of what each of these items rests on"
        return named;
        return r.fields[r.fields.len() - 2].0;
        return Some(shelf.whole_name(g));
        return Vec::new();
        rows.retain(|g| stays(*g).is_none());
        scope: &mut GlobalTable,
        scope: &mut GlobalTable,
        scope: &mut GlobalTable,
        scope: &mut GlobalTable,
        scope: &mut GlobalTable,
        scope: &mut GlobalTable,
        scope: &mut GlobalTable,
        scope: &mut GlobalTable,
        scope: &mut GlobalTable,
        scope: &mut GlobalTable,
        scope: Option<&mut GlobalTable>,
        scope: Option<&mut GlobalTable>,
        scope: Option<&mut GlobalTable>,
        ScopedKind::Data(d) => std::iter::once(d.name)
        ScopedKind::Function { clauses, .. } => Some(clauses.as_slice()),
        ScopedKind::Function { name, .. } => vec![*name],
        ScopedKind::Mutual(members) => members.as_slice(),
        ScopedKind::Mutual(members) => {
        ScopedKind::Mutual(members) if !members.is_empty() => &members[0].modules,
        ScopedKind::Mutual(members) if !members.is_empty() => &members[0].modules,
        ScopedKind::Mutual(members) if !members.is_empty() => &members[0].opened,
        ScopedKind::Mutual(members) if !members.is_empty() => members[0].opened.as_slice(),
        ScopedKind::Open { defines, .. } => defines.is_some(),
        ScopedKind::Open { names, .. } => names,
        ScopedKind::Record(r) => vec![r.name],
        sealed,
        self.admit_declared(tk, scope, so_far, &declared).ok()?;
        self.admit_kept(tk, scope).ok()?;
        self.allow_holes && !self.group_is_built && self.question_met.is_none()
        self.begin_unit();
        self.brought_as_path = (names.iter().filter(|(spelling, _)| spelling == "Path"))
        self.brought_as_path.extend(&instances);
        self.brought_as_path.extend(lines.map(GlobalId));
        self.brought_as_path.extend(names.iter().map(|it| it.1));
        self.covered = covered.to_vec();
        self.decls = decls;
        self.end_unit(entered.is_ok());
        self.enter(wanted, scope);
        self.enter(wanted, Some(scope));
        self.enter_the_rows(&rows, scope);
        self.fields_opened = None;
        self.fields_opened.take()
        self.fields_opened.take()
        self.free_names = (names.iter().map(|name| (name.clone(), None)))
        self.instances = instances;
        self.instances_brought = instances.len();
        self.instances_read.clear();
        self.lists_all_that_was_caught();
        self.load(Some(scope), |loader, g, table, rows| {
        self.names_pass = (names, unlisted);
        self.next_binds = all;
        self.next_blocks_bind = spellings;
        self.next_patterns_read = said;
        self.next_rebinds = spellings;
        self.note_types &= within.is_none();
        self.print_the_auxiliaries(auxiliary, || place_of(tk, self.file, group, declared));
        self.question_met = None;
        self.question_met = self.question_met.take().or(limits.into_iter().next());
        self.sealed_as = all_sealed_as;
        self.sealed_as = Some(names.into());
        self.settle(tk, scope);
        self.settle_what_it_needs(tk, scope, (group, declared), keyed.as_ref());
        self.table.group_done(bound_before);
        self.table.header_patterns_read(names);
        self.table.header_qualifiers_read(heads);
        self.table.header_read(says);
        self.table.home.ways =
        self.table.home.ways = std::mem::take(&mut self.table.home.ways).and(all);
        self.table.home.ways = ways;
        self.table.index_data(&self.globals);
        self.table.index_data(&self.globals);
        self.table.instances_in_scope = scopes.iter().map(|it| it.1.clone()).collect();
        self.table.number_the_next(&mut self.globals);
        self.table.opens_brought(names.iter().copied());
        self.table.others_came(&self.globals);
        self.table.stands_in(&declared.binds);
        self.table.stands_in(&std::mem::take(&mut self.next_binds));
        self.table.what_came_stays(&self.globals);
        self.table.whether_it_waits_or_not(g).site.file == self.file
        self.takes_the_sets(brought.iter().map(|it| it.0).collect(), scope);
        set: GlobalId,
        site: Site {
        so_far: &Scoped,
        Some(copy)
        Some(copy)
        Some(copy)
        Some(out)
        Some(shelf) => (shelf.levels_of_the_line(g), shelf.is_sealed(g)),
        std::mem::take(&mut self.open_refused)
        table.opens_brought(names.iter().map(|o| tk.text(o.name)));
        tk: Toks<'_>,
        tk: Toks<'_>,
        tk: Toks<'_>,
        tk: Toks<'_>,
        tk: Toks<'_>,
        tk: Toks<'_>,
        tk: Toks<'_>,
        tk: Toks<'_>,
        Tm::Tuple(items) => items.clone(),
        told.retain(|(at, g, passes, hidden)| {
        true
        unlisted: Vec<antt_text::show::Behind>,
        use antt_terms::globals::DefBody;
        use antt_terms::globals::ItemRef;
        use antt_tree::rows::Block;
        use crate::ast::Head;
        use crate::ast::{Head, Tm};
        use crate::records::ReadKind::{Body, Entails, Iface, Standing};
        use crate::tactic::Place;
        Vec::new(),
        way: n.under.iter().chain([&n.field]).map(text).collect(),
        where_names: match &group.kind {
        while let Some((at, done, passes, root)) = open.pop() {
        while let Some((g, a_helper)) = todo.pop() {
        while let Some((group, declared)) = self.kept.pop_front() {
        while let Some(g) = todo.pop() {
        while let Some(g) = todo.pop() {
        while let Some(g) = todo.pop() {
        while let Some(g) = todo.pop() {
        while self.not_entered.is_none() {
        whole_name(&self.table, &self.globals, g)
        whole_name,
        {
        {
        {
        {
        {
        {
        | KernelRef::Field(_)
        | KernelRef::Record(_)
        | KernelRef::Sealed(_)
        | KernelRef::Sort(_)
        | KernelRef::Waiting(_) => Some(crate::incr::stable_name(table, globals, g)),
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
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
        });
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
    #[expect(
    #[expect(
    #[expect(
    #[expect(
    #[expect(
    #[expect(
    #[expect(
    #[expect(
    #[inline(never)]
    (all, both.fold((0, 0), |it, b| (it.0 + b.0.1, it.1 + b.0.2)))
    (antt_text::show::Ways::new(starts).and_at_levels(applied)).and_behind(unlisted)
    (list, [instances, public], parameters): (
    (own.flat_map(|line| line.names.iter().zip(&line.fixities))
    (passes, mut unlisted): NamesPass,
    ) -> (std::sync::Arc<str>, String) {
    ) -> ControlFlow<Entered, Option<Keyed>> {
    ) -> Option<crate::scope::FieldsOpened> {
    ) -> Option<Vec<(crate::ast::Head, bool)>> {
    ) -> PassedOn {
    ) -> Result<Declared, Vec<(TokIx, GlobalId)>> {
    ) -> Result<Vec<(TokIx, GlobalId)>, ScopeError> {
    ) -> Result<Vec<(TokIx, GlobalId)>, ScopeError> {
    ) -> Result<Vec<(TokIx, GlobalId)>, ScopeError> {
    ) -> Result<Vec<(TokIx, GlobalId)>, ScopeError> {
    ) -> Vec<(GlobalId, crate::ast::Passes)> {
    ) -> Vec<(TokIx, GlobalId)> {
    ) -> Vec<std::sync::Arc<str>> {
    ) {
    ) {
    ) {
    ) {
    ) {
    ) {
    ) {
    ),
    );
    )]
    )]
    )]
    )]
    )]
    )]
    )]
    )]
    .collect()
    // (A `mutual` block's members each carry the names that `open` lines brought, the same for all of them.)
    // (a `mutual` block's members each carry the names, which are the same for all of them)
    // (A line binds its names after its group is made, so that group's own list lacks them.)
    // (for [`Elab::declared`], [`Elab::where_names`])
    // (not the blocks' own operators, which stand in the list too: no `open` line brought those)
    // (Somewhere in this group a spelling that it binds means the variable: such a name is written in none of its texts, as
    // (sorted by name; of two entries for a name, the first stays)
    // A qualifier stands for its module, and behind it an item of a module below that one is written too. (The rows of the
    // A whole name begins as its module's name does, and what is not brought is printed whole. Behind a qualifier that is
    // first —, the binders are read per member
    // members each carry the blocks, with the telescopes scoped into their own arenas (the
    // module itself have starts of their own below, for whoever asks with a name alone: `Home::written`.)
    // signature it declares, their level parameters its level parameters. A `mutual` block's
    // spelled so (`use lib.Low as lib`), `lib.x` could be another item's whole name: such a qualifier is passed over.
    // the `module _` blocks the group stands in (spec §4.12): their parameters lead every
    // with what the header brings. Marked, not dropped: see `OpenedHere::bound_in_the_group`.)
    // wrapper has no arena of its own): the blocks are the same for all of them — read off the
    /// (`crate::by_need::Loader::enter`). To be called where no group of the kernel's is open. If something does not come, that is
    /// [`Admit::admit`]'s work around [`Elaborating::admit_group`]: the group's key, the reuse
    /// [`Self::admit_recorded`]'s, a function of its own.)
    /// [`Self::enter_the_rows`], of the definitions that the reads of the record under `key` name, if the session has such a record. It is judged by what the
    /// [`Self::tactic_calls`] gains those of `group`.
    /// `Continue`: the group ran past a promise, and is to be admitted again.
    /// `None`: no instance is in scope, and the group marks and binds none. It serves every front end's groups alike.
    /// `None`: they are more than [`SET_ENTRIES_MAX`]. (By a work list: sets nest as deep as a text likes. A set that is listed twice
    /// `passes`: what the set's name passes. It goes on to the members of the set's own module, and into what the others' names pass there.
    /// A copy of `group` in which each arena holds what a look-up goes by ([`crate::ast::Instances`]), and each clause names the `⦃x⦄` that it passes over.
    /// a declaration that the kernel has refused.
    /// A group whose names are all read off its syntax is kept: they are declared, the scope
    /// A SET IS A NAMED LIST (spec §4.13, "Named sets"): a copy of `group` in which each set's bare name that is an entry of a
    /// among them. (`← S` is refused there.) `None`: no list of the group names a set. Nothing else puts a set's members in its place. It comes before the
    /// and a deep term is refused where the stack runs out; a recording session keeps
    /// checker goes on with them, and the group is admitted at [`Admit::admit_kept`]. Not kept: a
    /// decides anything in elaboration, and the print of a built module is held to the set alone (`crate::print::net`). It comes before the group's key is taken, so the key holds this order.
    /// declares them; then the others, by the whole names of their data types. `None`: they stand so already. So neither the order of `use` lines nor a front end's
    /// Each is asked about whether or not anything stands behind it, so that the checked file's reads go by the header's text: a file
    /// group that is not declared ahead ([`declares_ahead`]); an `open`, whose fields the scope checker waits for.
    /// group's key is taken, so the key holds the members' names, and before anything is elaborated, so neither the elaborator
    /// In a check that loads by need: the kernel items that these rows wait for enter, with all that they need, and the rows are settled
    /// is written out twice, as its list would be, so thirty sets that each list the one before twice stand for 2³⁰ entries: hence the bound.)
    /// It returns the names of those whose bodies were read.
    /// kernel holds of them (`crate::incr::first_stale_read`), and its items mention them.
    /// No group is waiting to be admitted. Asserted wherever a file has been scoped to its end: a group left behind would have no
    /// nor a tactic meets a set. It serves every front end's groups alike.
    /// noted, and the loop ends ([`Elaborating::not_entered`]).
    /// report, and the verdict is read off the reports, so its file could be accepted over text
    /// reported there; these are the ids for the scope checker to bind.
    /// rule, the read recorder. (Small on purpose: a session that records nothing, every check
    /// tactic's list has the names of the set's members in its place ([`crate::ast::Tm::Brought`]), those of the sets that it lists
    /// tactic, what was not admitted.
    /// that is kept while a module behind a qualifier gets its first `pub` row is the file that a fresh check writes.
    /// that nobody elaborated; drained later, it would be read with another file's tokens.
    /// The bodies come that a group can look through which unfolds `rows`, and those of the definitions `named` (`crate::by_need::Loader::open_under`). As [`Self::enter_the_rows`].
    /// THE CONSTRUCTORS THAT SHARE A NAME HAVE ONE ORDER (spec §4.5): a copy of `group` in which they stand so at each use of such a name. First those that the module declares, as it
    /// the declaring of its names. `Err`: the checks refused it, and it was entered unadmitted and
    /// The first part of a group's admission, which takes its syntax alone: the entry's checks, and
    /// The instance, or the members of a set of instances. The module's checked file holds a read of each row of another module on the way.
    /// The items of other modules that the `pub` rows of `own`, the module's own table, pass on, and those that list the arguments which such rows pass. They have entered.
    /// The members are looked up of the sets among `rows`, and among their members. As [`Self::enter_the_rows`].
    /// The members of `set` in order, each as a text names it and with whether it is marked `←`; where it lists a set, that set's.
    /// The name by which the kernel holds what the row `g` stands for. `None` for a row that stands for nothing in the kernel: a set, a
    /// The names of the definitions among `rows` that wait, and of which their file says that they rest on no axiom. They are taken out of `rows`.
    /// The operators of the blocks around `group` are printed in operator form.
    /// The rest of a group's admission, its names declared ([`Elaborating::begin`]).
    /// The run of `group` asked for a body that had not been loaded, so it counts for nothing, and the check starts over.
    /// The same, when all that it names has entered.
    /// Those of `modules` are opened that were left for late. Their tables are among `opened_late` then.
    /// Under [`CheckOptions::for_a_report`]: prints the empty lines of `all`, for a reader at `place`. Called where no record takes them: after the group's record is made, or of
    /// What orders the instances that lines bring from other files: the whole name, then what is passed. That does not count where terms are passed,
    /// What stands for a line on an auxiliary definition until it is printed ([`AuxReport`]).
    /// whose names are made up: such lines keep their order.
    /// With a `scope`, those of [`Self::waiting_on_no_axiom`] have not, and are given apart, by their names. Last, for each item the index of the sort that its row names, or 0.
    /// without the cache among them, keeps only this frame on the stack while the group is elaborated,
    ast: &crate::ast::Ast,
    bare_names_declared(group, &mut names);
    clippy::disallowed_methods,
    crate::elab::ModulePrefix {
    crate::elab::Place {
    crate::scope::GlobalEntry {
    declared: &Declared,
    file: FileId,
    file: FileId,
    first: &str,
    fn a_refused_open_binds(&mut self, names: &[&str]) {
    fn admit(
    fn admit_declared(
    fn admit_kept(&mut self, tk: Toks<'_>, scope: &mut GlobalTable) -> Result<(), ScopeError> {
    fn admit_once(
    fn admit_recording(
    fn announce(&mut self, tk: Toks<'_>, scope: &mut GlobalTable, group: Scoped) -> Announced {
    fn begin(
    fn binds(&mut self, all: crate::elab::Binds) {
    fn blocks_bind(&mut self, spellings: Vec<String>) {
    fn blocks_pass_on(&mut self, all: Vec<(GlobalId, String)>) {
    fn brought(
    fn can_stand_on_a_line(&mut self, names: Vec<(String, crate::scope::OnALine)>) {
    fn ends(&mut self, tk: Toks<'_>, scope: &mut GlobalTable) {
    fn enter_what_its_record_read(
    fn fields_ahead(
    fn fields_of_the_open(&mut self) -> Option<crate::scope::FieldsOpened> {
    fn free_for_a_use_line(&mut self, names: &[String], under_a_name: &[String]) {
    fn header_brings(&mut self, says: crate::elab::HeaderSays) {
    fn held_as(&self, g: GlobalId) -> Option<HeldAs> {
    fn instances_brought(
    fn instances_named(
    fn instances_written_in(&mut self, tk: Toks<'_>, group: &Scoped) -> Option<Scoped> {
    fn is_of_the_file(&self, g: GlobalId) -> bool {
    fn is_sealed(&self, g: GlobalId) -> bool {
    fn list_the_tactics(&mut self, tk: Toks<'_>, group: &Scoped) {
    fn load(
    fn members_written_out(
    fn names_pass(
    fn operators(
    fn patterns_brought(&mut self, names: Vec<(String, GlobalId)>) {
    fn patterns_read(&mut self, said: Vec<crate::scope::PatternRead>) {
    fn place_among_instances(
    fn qualifiers_begin_with(&mut self, heads: &[String]) {
    fn reads_the_operators_around(&mut self, group: &Scoped) {
    fn rebinds(&mut self, spellings: Vec<String>) {
    fn refused_bodies_stand(&self) -> bool {
    fn refused_the_open(&mut self) -> bool {
    fn refused_too(&mut self, more: Vec<(Span, ScopeError)>) {
    fn sets_written_out(&self, scope: &GlobalTable, group: &Scoped) -> Option<Scoped> {
    fn shared_names_in_one_order(&self, scope: &GlobalTable, group: &Scoped) -> Option<Scoped> {
    fn takes_names_unlisted(&self) -> bool {
    fn takes_the_sets(&mut self, mut rows: Vec<GlobalId>, scope: &mut GlobalTable) {
    fn the_advised_lines_go_by<'s>(&mut self, scope: &dyn Fn() -> &'s crate::message::OwnScope) {
    fn unscoped(
    fn waiting_on_no_axiom(&self, rows: &mut Vec<GlobalId>) -> Vec<std::sync::Arc<str>> {
    for (name, fixity) in own.chain(others) {
    for (qualifier, module) in qualifiers {
    for (spelling, g) in names {
    for item in items {
    globals: &Globals,
    globals: &Globals,
    globals: &Globals,
    group: &Scoped,
    if let ScopedKind::Open { names, .. } = &group.kind {
    if let ScopedKind::Record(r) = &so_far.kind {
    if let Some(&named) = kept.get(first) {
    if let Some(shelf) = table.common.shelf(g) {
    its: &crate::elab::ModulePrefix,
    kept.insert(first.to_string(), named);
    kept: &mut std::collections::BTreeMap<String, bool>,
    kind: GlobalKind,
    let (levels, sealed) = match table.common.shelf(g) {
    let (mut out, bounds) = (
    let all = antt_tree::rows::Block::to_the_last_named(&crate::trees::rows::blocks(&of.blocks));
    let block = |module| crate::elab::BlockId { file, module };
    let blocks = (qualifiers.iter()).filter(|it| table.is_a_block(&it.1));
    let blocks = match &group.kind {
    let blocks: crate::hash::TextSet<&str> = blocks.map(|it| &*it.0).collect();
    let both = (its.blocks.iter().zip(&*of.blocks)).take_while(|(a, b)| a == b);
    let bound = |o: &crate::scope::OpenedHere| declared.rebinds.iter().any(|s| **s == *o.name);
    let brought = opened.iter().filter(|o| o.by_an_open());
    let first = members.first().unwrap_or(group);
    let functions = members.iter().filter_map(|m| match &m.kind {
    let group_modules: &[(crate::scope::ModuleId, Vec<crate::ast::Binder>, u32)] = match &group.kind
    let items: Vec<crate::ast::TmRef> = match ast.get(list) {
    let line = std::iter::successors(Some(so_far), |g| g.below().next_back()).last();
    let lines = r.fields.iter().zip(&r.field_opened);
    let listed = |(n, fixity): (&crate::scope::OpenedName, &_)| crate::elab::Listed {
    let marked = |o: &crate::scope::OpenedHere| crate::scope::OpenedHere {
    let members = match &group.kind {
    let module_prefix = crate::elab::ModulePrefix {
    let mut applied = Vec::new();
    let mut like_a_whole_name = |spelling: &str| {
    let mut names = Vec::new();
    let mut operators: std::collections::BTreeMap<std::sync::Arc<str>, _> = Default::default();
    let mut starts: Vec<Start> = Vec::new();
    let named = table.module_named(globals, first);
    let names = members.iter().flat_map(|m| match &m.kind {
    let opened = match &group.kind {
    let opened = match &group.kind {
    let operators_names = |g: GlobalId| {
    let others =
    let own = (own.iter()).map(|(spelling, fixity)| (format!("{prefix}{spelling}"), *fixity));
    let own = lines.filter_map(|((field, _), line)| line.as_ref().filter(|_| *field == tok));
    let prefix = table.home.prefix.clone();
    let row = table.whether_it_waits_or_not(g);
    let ScopedKind::Record(r) = &group.kind else {
    let text = |tok: &TokIx| tk.text(*tok).to_string();
    let whole_name = whole_name(table, globals, g)?;
    like_a_module: &mut dyn FnMut(&str) -> bool,
    match &group.kind {
    match &group.kind {
    match row.kernel {
    match table.whether_it_waits_or_not(g).kernel {
    named
    names: &[(String, GlobalId)],
    names_opened(line.expect("the line"))[0].name
    of: &crate::elab::ModulePrefix,
    Ok(out)
    others: &[(GlobalId, Option<crate::ast::Fixity>)],
    own: &[(String, Option<crate::ast::Fixity>)],
    pub(super) fn a_body_was_missed(&mut self, group: &str) {
    pub(super) fn admit_entered(
    pub(super) fn enter(&mut self, wanted: Vec<(usize, u32)>, scope: Option<&mut GlobalTable>) {
    pub(super) fn enter_the_rows(&mut self, rows: &[GlobalId], scope: Option<&mut GlobalTable>) {
    pub(super) fn items_passed_on(
    pub(super) fn nothing_kept(&self) {
    pub(super) fn open_late(&mut self, modules: Vec<usize>, scope: &mut GlobalTable) {
    pub(super) fn open_under(
    pub(super) fn print_the_auxiliaries<'r>(
    pub(super) fn unprinted(&self) -> Words {
    pub(super) fn whole_name(&self, g: GlobalId) -> Option<String> {
    qualifiers: &[(String, String)],
    reason = "the kernel's name of what a row denotes that the header brings, or that a module which this one reaches passes on, asked outside any group: it reaches a report only where the display asks how one item is written, which leaves a Brought read in the group's record and a Named read in the module's checked file"
    Some(HeldAs {
    table.group_declares(names.into_iter().map(|name| tk.bare(name)));
    table.home.fixities = (operators.iter())
    table.home.operators = operators.into_keys().collect();
    table.opens_brought(brought.flat_map(|o| {
    table: &mut Table,
    table: &Table,
    table: &Table,
    table: &Table,
    tk: Toks<'_>,
    tk: Toks<'_>,
    tok: TokIx,
    unlisted.retain(|it| !like_a_whole_name(&it.text));
    use antt_text::show::Start;
    use crate::ast::{Head, Tm};
    use crate::matter::rewrite_needs_path::Finding as Found;
    Vec<(String, crate::ast::Passes)>,
    Vec<antt_terms::globals::ItemRef>,
    Vec<antt_text::show::Behind>,
    Vec<std::sync::Arc<str>>,
    Vec<usize>,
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
    })
    }));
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
#[expect(clippy::disallowed_methods, reason = "as for `whole_name`")]
) -> ((u32, u32), (u32, u32)) {
) -> antt_text::show::Ways {
) -> bool {
) -> crate::elab::Place {
) -> crate::scope::GlobalEntry {
) -> SetMembers {
) {
);
);
)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! Entering a group's rows and auxiliary definitions, and what the scope checker asks of the session.
///
/// ([`Table::group_declares`]), admitted or not, and what the `open` lines above it brought ([`Table::opens_brought`]). All of it is read off the scoped group.
/// ([`Table::module_named`]).
/// [`Admit::held_as`]. It decides how an item is written, which `Recorder::written` lists with its answer.
/// [`Admit::names_pass`]
/// [`Elaborating::items_passed_on`]
/// [`Elaborating::whole_name`].
/// [`Global::lends`] of the name `tok`, which `group` declares.
/// `table` is set for the module. `like_a_module`: whether the first segment of a qualifier is spelled as a module that this one reaches is named
/// A `ruleset`'s members, or why it is refused.
/// A group's key, the rows that it refers to and its extent, or why it has no key ([`Elaborating::key_of`]).
/// a name that several constructors share is refused. (Written out one by one they would not be the shared name: `rw` refuses a
/// A name's entry in the scope checker's table, under the name as written.
/// an `open` that declares none; and not a `mutual` block that [`Elaborating::admit_group`] refuses
/// answer is kept in `kept` ([`Elaborating::qualifiers_like_modules`]), and becomes a read of the module's checked file.
/// definition, of a constructor or of another set, a definition's or a constructor's perhaps under `←`. An entry names one item:
/// holds no name for stays whole. Of several ways to write one item, the best one that nothing hides at the place counts ([`antt_text::show::Ways`]).
/// on its syntax (its members are of two kinds, or do not spell one list of level parameters),
/// operator form.
/// shared name but takes each constructor alone.)
/// Tells `table` what `group`, a group of the module that it is set for, makes of bare names for whatever is printed from here on: the names that it declares
/// The blocks that `group`, of `file`, stands in.
/// The first name of the `open` line at which `so_far` is cut off ([`Admit::fields_ahead`]); of a record, the field above the line, its last but one.
/// The levels and terms that a line gives to a name in the blocks `of`, and those of them that one in `its` takes.
/// The list of an `open`.
/// The members of a `ruleset`, read off its list: one entry or a tuple of entries, each the bare name of an admitted
/// The most entries that a set's name in a list may stand for.
/// them under, their own or an `as` name, or behind their module's qualifier. An item that the kernel
/// What [`Admit::brought`] is told, made into the ways by which a text about the module writes those items ([`Home::ways`]): by the names that the header brings
/// What [`Admit::operators`] is told, put into the home of the module that `table` is set for: a text about the module writes an application of one of these in
/// Where `group`, of `file`, stands.
/// Whether `first`, the first segment of a qualifier of the header, is spelled as a module that this one reaches is named. The first
/// Whether `group`'s names are declared before anything else is done with it ([`declare_rows`]). Not
/// whose names are entered at once on that road.
const SET_ENTRIES_MAX: usize = 1 << 16;
fn is_sealed(table: &Table, g: GlobalId) -> bool {
fn names_by_the_group(table: &mut Table, tk: Toks<'_>, group: &Scoped) {
fn operators_by_the_header(
fn qualifier_like_a_module(
fn taken_of(
fn ways_by_the_header(
impl Admit for Elaborating {
impl Elaborating {
impl Elaborating {
impl Elaborating {
impl Elaborating {
impl Elaborating {
pub(super) fn blocks_of(file: FileId, group: &Scoped) -> crate::elab::ModulePrefix {
pub(super) fn declares_ahead(tk: Toks<'_>, group: &Scoped) -> bool {
pub(super) fn entry_of(
pub(super) fn held_as(table: &Table, globals: &Globals, g: GlobalId) -> Option<HeldAs> {
pub(super) fn lent_through(tk: Toks<'_>, group: &Scoped, tok: TokIx) -> Vec<crate::elab::Listed> {
pub(super) fn names_opened(group: &Scoped) -> &[crate::scope::OpenedName] {
pub(super) fn place_of(
pub(super) fn ruleset_members(
pub(super) fn the_line_ahead(so_far: &Scoped) -> TokIx {
pub(super) fn whole_name(table: &Table, globals: &Globals, g: GlobalId) -> Option<String> {
pub(super) type Keyed = Result<crate::incr::key::KeyParts, crate::incr::key::NoKey>;
pub(super) type NamesPass = (
pub(super) type PassedOn = (
type Entered = Result<Vec<(TokIx, GlobalId)>, ScopeError>;
type SetMembers = Result<Vec<crate::elab::SetEntry>, ElabError>;
use crate::scope::HeldAs;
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
