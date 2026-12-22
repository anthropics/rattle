






































































































































































































































































































































































































































































































                            .any(|(shown, unwritable)| !unwritable && shown == own);
                            .skip(level as usize + 1)
                            Err((lvl < depth).then_some(Lvl(lvl))?)
                            let lvl = u32::try_from(position.checked_sub(floor)?).ok()?;
                        && crate::artifact::may_be_listed(self, *g)
                        && declared(&self.declared_here.1, word))
                        && let Some(head) = head.checked_sub(open)
                        .binary_search_by_key(&id, |(node, _)| *node)
                        .ok()?;
                        .then(|| (l as u32, own.hint.to_string(), lost))
                        // (a position past the scope's binders is that of a binder of the term itself)
                        // (no node refers to one)
                        _ => work.push(dom),
                        Box::new((own.clone(), nearer || *lost))
                        held.push(Rc::clone(&tip));
                        let nearer = (self.names.iter().zip(&self.unwritable))
                        patterns.push((k, open, (shared - 1 - head, parts)));
                        Referent::Con(c) => Ok(Named::Item(KernelRef::Con(c))),
                        Referent::Def(d) => Ok(Named::Item(KernelRef::Def(d))),
                        Referent::Field(..) | Referent::ConOfParameters(_) => return None,
                        Referent::Record(r) => Ok(Named::Item(KernelRef::Record(r))),
                        Referent::Sort(s) => Ok(Named::Item(KernelRef::Sort(s))),
                        Referent::Variable(position) => {
                        Tm::CofType | Tm::PrfType(_) => found[2] = true,
                        Tm::IType => from_i = true,
                        || said.contains(&format!("`{}`", it.quoted))))
                        || self.other_instances.contains(&level),
                        }
                    " — `{shown_as}` is the `{binder}` that is bound further out, which a nearer `{binder}` hides here, so what is shown does not paste back as it stands: give one of the two another name"
                    "a member that has changed since the set's file was written",
                    "internal error: row {} of the elaborator's table was read before it was filled; this is a bug in antt, not in the file being checked: please report this",
                    && (!rebound() || (of == Of::InAPattern && !only_a_qualifier())))
                    && (it.part_of_the_goal.is_some()
                    && among(&header.says.spellings)
                    && slot.is_none()
                    ((own.written || lost) && *own.hint != *scope.name(l))
                    (0..all.len()).any(|k| *ts.name_str(ts.field(all, k).0) == *name)
                    (self.copier).term_under_with_referents(names, floor, hidden, written, t);
                    *slot = Some(self.moved_out_of(bound, node)?);
                    .binary_search_by(|m| (**m).cmp(&whole[..it.1])))
                    .collect();
                    .filter(|(_, telescope)| telescope.is_some()),
                    .filter_map(|(id, at)| Some((at.start as u32..at.end as u32, named(id)?)))
                    .find(|(l, ..)| *l == level)
                    .map(|(_, own, lost)| {
                    .map(|l| (Lvl(l as u32), scope.telescope_of(l)))
                    .ok_or_else(|| refused(&format!("{name}, which its module does not have")))?;
                    .taken_from
                    == self.printer.term_under(names, floor, t)
                    _ => false,
                    _ => return None,
                    _ => return true,
                    all.rows_of_definitions.forget(d);
                    all.rows_of_other_items.remove(&item);
                    antt_text::show::layout_noting_names(surface, &term, NAMES, LABELS);
                    blank: blank_at(Lvl(level)),
                    bound(symbol, &mut todo);
                    by_digest.entry(digest).or_default().push((k, open));
                    crate::artifact::home_of_row(self, *g, name) == *home
                    dimension: self.kinds.get(level as usize) == Some(&LevelKind::Dim),
                    g.0
                    globals.def(d).is_some()
                    h = f;
                    hidden.push(variable);
                    homes.extend((later.names.iter()).filter_map(|it| by_need.late_owner(&it.1)));
                    if k % every == 0 {
                    if let Some((head, parts)) = head_variable(ts, pair.value)
                    instance: self.instances.get(level as usize) == Some(&true)
                    KernelRef::Def(_) | KernelRef::Sealed(_) => DeclKind::Definition,
                    KernelRef::Record(_) => DeclKind::Record,
                    KernelRef::Sort(_) => DeclKind::Data,
                    left -= 1;
                    let (own, lost) = (scope.facts(l), scope.lost_its_name(l));
                    let all = g.record(r)?.fields;
                    let by_need = self.by_need();
                    let k = referents
                    let outer = i.0.checked_sub(under)?.checked_sub(1);
                    let value = self.at(self.list.pairs[k].value, open, &[], under)?;
                    let variable = |i| Tm::Var(antt_terms::syntax::Ix(i + under));
                    level,
                    made_for,
                    match ts.get(dom) {
                    name,
                    name: x.into(),
                    names.extend(opened.iter().map(|n| text(n.name).into()));
                    names.push(text(*name).into());
                    newest_first.push(l);
                    Node::Def(_, ls)
                    Node::Meta(_) => true,
                    Node::Type(l) => l.contains('?'),
                    return Ok(node);
                    self.list.digests.borrow_mut().insert(at, digest);
                    sets.push(g);
                    Some(match referents[k].1 {
                    Some(self.trees.term(value))
                    Some(ts.add(outer.map_or(Tm::Prf, variable)))
                    stack.push(a);
                    t = cod;
                    tip = Rc::new(over(Some(tip)));
                    Tm::Var(_) | Tm::DataTy(..) | Tm::RecordTy(..) | Tm::Con(..) => stack.push(h),
                    todo.push(clauses);
                    told_by: determined::told_by(row.determined.get(k).copied().flatten()),
                    written_as,
                    {
                    | Node::DataTy(_, ls)
                    | Node::Elim(_, ls) => open_in(ls),
                    | Node::PathCon(_, ls)
                    | Node::RecordTy(_, ls)
                    || (here && (told(of) || told(Of::AModule)))
                    || (word == crate::session::PRIM_MODULE_NAME
                    || declared(&self.declared_here.1, word)
                    || declared(&self.declared_parts, word)
                    || self.a_part_bound_in_the_group(word)
                    || self.home.ways.a_block_has(word, true)
                    || self.home.ways.a_block_has(word, true)
                    || self.home.ways.a_block_takes(word)
                    }
                    }
                    }
                    })
                    });
                "in-a-block",
                "internal error: `{}` was read at {place} while its kernel item had not been loaded, and outside the run of any group; this is a bug in antt, not in the file being checked: please report this",
                "internal error: a `ruleset` lists itself, through its members; this is a bug in antt, not in the file being checked: please report this"
                "internal error: row {} of the elaborator's table was read, and the table has {} rows; this is a bug in antt, not in the file being checked: please report this",
                "internal error: row {} of the elaborator's table was to be corrected and is not filled; this is a bug in antt, not in the file being checked: please report this",
                "the row `{}` and the kernel's item differ on whether it is a sealed constant",
                "the row `{}` says that it is an axiom, but the kernel holds a body for it",
                "under a context held by value"
                && !losing.contains(&shown.term())
                && (spellings.binary_search_by(|s| s.as_str().cmp(word))).is_ok())
                && let Some(it) = all.get_mut(l.0 as usize)
                && let Some(value) = self.at(pair.value, open, &given, under)
                && self.at(pair.written, open, &given, under).is_some()
                && self.trees.term(value) == digest
                && text(short) != text(full)
                &by_number::ByNumber,
                &crate::fillings::tree::unrenamed,
                &name,
                (0, d, _) => self.rows_of_definitions.forget(d),
                (0..depth)
                (a.term(), a.names(), a.level_names()) == (b.term(), b.names(), b.level_names())
                (all.rows[at], all.memo[at]) = (RowCell::new(), RowMemo::default());
                (here
                (here && header.parts.contains(word))
                (here && told(of))
                (key, what.join(" | "))
                (levels, path.len() - name.len() - 1)
                (module, crate::artifact::Refused::PartWay(why))
                (read.kind, read.item())
                (says
                (self.applied.get(path)).map_or_else(own, |it| (Some(&*it.0), it.1));
                (self.home.ways).a_block_has(word.trim_end_matches('.'), word.ends_with('.'))
                (self.noted_here.borrow_mut().insert(g, watch)).unwrap_or(0)
                (text, names, open)
                (tip, held)
                )
                )
                ));
                *innermost = (*innermost).max(id.place().map(|place| (nth, place)));
                *it = definition;
                .collect(),
                .collect(),
                .collect(),
                .collect(),
                .collect();
                .collect::<Vec<_>>()
                .collect::<Vec<_>>()
                .collect::<Vec<_>>()
                .filter(|&l| !scope.writable(l))
                .filter(|(_, part)| !scope.writable(part.0 as usize))
                .filter(|l| scope.instance(*l as usize) == Some(false))
                .filter_map(|l| Some((l as u32, scope.part_of(l)?)))
                .filter_map(|l| {
                .flat_map(|s| parts_of(s).map(str::to_string).chain(word(s)))
                .hidden_in_the_text(shown.names(), shown.term());
                .insert(format!("{module}.{}", row.spelling), fixity);
                .into(),
                .into(),
                .into(),
                .is_err()
                .map(str::to_string)
                .map(|(l, part)| (l, part.clone()))
                .map(|l| scope.instance(l) == Some(true))
                .map(|l| scope.written_by(l, scope.name(l)))
                .map(|part| part.map(|part| self.put(part, under)))
                .naming_the_levels_past_those(meta::spare_level_name)
                .naming_the_levels_past_those(meta::spare_level_name)
                .position(|((name, unwritable), written)| *unwritable && !written && name == shown)
                .term_of_a_context_leaving_out(names, known, term)
                .unwrap_or(MOST_NODES_MATCHED),
                .whose_hints_are_the_names_of_a_texts_binders()
                .with_level_names(shown.level_names().to_vec())
                .with_level_names(shown.level_names().to_vec())
                .with_output_cap(antt_text::print::SHOWN_BYTES)
                // (a branch entered at the empty context: it brings no entry)
                // (a context of the elaborator's names the declaration's own level parameters alone)
                // (A level is copied as its text, in which a level metavariable's name, `?ℓ0`, has a `?`. A declared
                // (A pattern begins with a variable that `t` has, the hypothesis: one that began with an open variable would fit any term.)
                // (a type that was read back with its sharing kept: what is bound is a part, and no type former of the whole)
                // (by a loop alone: no freeing inside a freeing, which a jump left alive would cause at each link that it names)
                // (so its stable name is `Prim.rw`, say, as the kernel's name of a builtin is `Prim.Fiber`)
                // (Whether a NEARER binder hides it is sought: one at a higher level that is shown by that very name, and that the text can write.)
                // level's name may have one too: such a type is kept, and printed again as it is.)
                1,
                [false, false] => whole.push((k, open)),
                [true, _] if pair.is_a_call => {
                _ => 0,
                _ => break,
                _ => drop(self.rows_of_other_items.remove(&item)),
                _ => self.put(a, under),
                _ => {}
                _ => {}
                _ => {}
                _ => {}
                _ if !met.insert(g) => {}
                _ if telescope.iter().all(Option::is_none) => return None,
                all.push(one);
                all.rows_of_other_items.entry(item).or_insert(g);
                antt_text::show::first_name(&self.home.prefix) == word
                antt_text::show::layout(&term.with_numerals_written_out(), NAMES, LABELS)
                assert!(settled.set((anew, self.this_load())).is_ok());
                assert_eq!(FREEING.get(), (0, 1), "{every}");
                assert_eq!(Rc::strong_count(&bottom), 1, "the tip first, {every}");
                assert_eq!(Rc::strong_count(&bottom), 1, "the tip last, {every}");
                assert_eq!(Rc::weak_count(&bottom), 0, "the tip first, {every}");
                assert_eq!(Rc::weak_count(&bottom), 0, "the tip last, {every}");
                axiom: false,
                cell.name
                cell.name
                clippy::disallowed_methods,
                continue;
                continue;
                continue;
                continue;
                continue;
                continue;
                continue;
                continue;
                continue;
                continue;
                crate::scope::ScopedKind::Function { name, clauses, .. } => {
                crate::scope::ScopedKind::Open { names: opened, .. } => {
                DataName::Record(r) => {
                DataName::Sort(_) => self.sort_that_derived(g, g.lookup(item)?).is_some(),
                debug_assert!(self.agree(&term, names, floor, t));
                Default::default(),
                Default::default(),
                derived::free_levels(terms, t, over, &mut named);
                determined: Vec::new(),
                drop(held);
                drop(held);
                drop(tip);
                drop(tip);
                emptied.push(Unfilled(g));
                Err(later) => {
                Err(lvl) => Named::Variable(places[&lvl.0]?.1),
                false => KernelRef::Def(d),
                false => to = half,
                for k in 0..LINKS {
                format!(
                g.0
                g.0,
                gone.insert(0, k as u32);
                had.copy != new.copy || (had.branch != new.branch && had.depth <= new.depth)
                held => *admitted = held,
                here.insert(g.name.clone(), (g.kernel, false));
                home: Some(home.into()),
                if all.insert(symbol) {
                if let Some(digest) = digest {
                if let Some(slot) = (i.0.checked_sub(bound)).and_then(|i| given.get_mut(i as usize))
                if written.iter().any(|name| **name == *variable.0) && !hidden.contains(&variable) {
                instance: false,
                kernel: KernelRef::Tactic(number),
                KernelRef::Con(c) => globals.data(c.data).is_some(),
                KernelRef::Con(c) => Referent::Con(c),
                KernelRef::Def(d) | KernelRef::Sealed(d) | KernelRef::Field(d) => Referent::Def(d),
                KernelRef::Def(d) | KernelRef::Sealed(d) | KernelRef::Field(d) => {
                KernelRef::Record(r) => globals.record(r).is_some(),
                KernelRef::Record(r) => Referent::Record(r),
                KernelRef::Set
                KernelRef::Sort(s) => globals.data(s.data).is_some(),
                KernelRef::Sort(s) => Referent::Sort(s),
                KernelRef::Unadmitted => *refused = true,
                KernelRef::Unadmitted | KernelRef::Set | KernelRef::Tactic(_) => true,
                KernelRef::Waiting(_) => unreachable!("a load that is undone so is a whole one"),
                kind,
                kind: row.kind,
                lends: Vec::new(),
                let (mut tip, mut held) = (Rc::clone(&bottom), Vec::new());
                let (term, referents) =
                let (text, noted) =
                let (tip, held) = chain(every);
                let (tip, held) = chain(every);
                let [shown_as, binder] = [shown_as, binder].map(|name| crate::names::written(name));
                let at = (k, self.shared, self.over + under);
                let at = at.ok_or(())? as u32;
                let at = levels.iter().position(|l| *l == self.depth - 1 - i);
                let brings = |start: &antt_text::show::Start| !start.module && *start.text == *word;
                let digest = known.or_else(|| {
                let fits = |g: &GlobalId| {
                let index = depth - 1 - at + open + bound;
                let its = &globals.data(sort.data)?.sorts.get(sort.sort as usize)?.name;
                let kind = match g.kernel {
                let known = self.list.digests.borrow().get(&at).copied();
                let level = level(&name)? as u32;
                let levels = levels.and_then(|it| it.1.as_deref());
                let levels = self.levels.iter().find(|it| it.0 == *path);
                let made_for = made_for(Lvl(level));
                let module = row.site.file.0 as usize - 1;
                let moved = there.note(ts, [value, written], pair.open, pair.is_a_call);
                let mut h = t;
                let named = |id| {
                let names = (noted.into_iter())
                let only_a_qualifier = || among(&header.qualifiers) && !told(Of::AsAName);
                let open = term.nodes().any(|node| match node {
                let open_in = |ls: &[antt_text::show::Level]| ls.iter().any(|l| l.contains('?'));
                let pair = this.fitting(a, under).map(|(k, ..)| this.list.pairs[k]);
                let parameters = globals.data(sort.data)?.nparams();
                let rebound = || self.header_rebound.iter().any(|s| s == word);
                let rhash = &self.memo_of(x).rhash;
                let row = self.row_mut(g);
                let row = self.row_of_item(Referent::Sort(sort))?;
                let settled = &self.common.waits(n).settled;
                let Some(i) = i.checked_sub(open) else {
                let sort = self.sort_that_derived(globals, d)?;
                let sort = self.sort_that_derived(globals, d)?;
                let surface = antt_text::show::Syntax::Surface;
                let was = std::mem::replace(&mut row.kernel, KernelRef::Unadmitted);
                let why = format!("the set {} lists {why}", row.name);
                let words = antt_text::words::in_words;
                let written_as = (self.written_elsewhere.iter())
                level_bounds: Default::default(),
                level_names: Vec::new(),
                LinEv::Bind { .. } | LinEv::Kernel { .. } => return None,
                LinEv::Bind { lvl, .. } if lvl.0 as usize + 1 == left => {
                LinEv::Kernel { depth: 0 } if left == 0 => {}
                list.1.insert(d);
                losing.push(shown.term());
                match ts.get(h) {
                module: ModulePrefix::default(),
                moved.stays_at_a_blank = pair.stays_at_a_blank;
                name: name.to_string(),
                name: row.name.clone(),
                names.map(str::to_string).collect(),
                no_call_shown: _,
                None => Position::Explicit,
                Ok(item) => item,
                Ok(members) => rows.extend(members.iter().map(|it| it.member)),
                Ok::<_, ()>(ts.add(Tm::Var(antt_terms::syntax::Ix(index))))
                opened.insert(x),
                or_none(self.row_in_a_block(row.kernel)),
                out[l.0 as usize] = Some((name, id));
                pair.is_some_and(|pair| pair.is_a_call || pair.stays_at_a_blank)
                panic!(
                parts.map(str::to_string).collect(),
                parts_of(name).for_each(|part| _ = all.opened.2.gets(part, now));
                pattern: false,
                private: false,
                Rc::strong_count(&bottom),
                reason = "the raw question, asked of a qualifier of the header, whose answer becomes a read of the checked file"
                Referent::ConOfParameters(c) => globals.data(c.data)?.nparams(),
                return "writing an error message".to_string();
                return Err(refused(
                return None;
                return None;
                return None;
                return Ok(ts.add(Tm::Var(antt_terms::syntax::Ix(i + further + bound))));
                return self.at(self.list.pairs[k].written, open, &given, under);
                return Some((k, open, given));
                return Some(call);
                return Some(guest.names[k].1);
                return Some(spine);
                rhash.get_or_init(|| self.unwatched(|| crate::incr::key::rhash(self, globals, x)));
                row.axiom = false;
                row.home = home.clone();
                rows_walked_by_place: _,
                said.push(antt_text::session::TOO_DEEP)
                said.push(antt_text::words::in_words(limit).to_string());
                said.push(words.clone());
                self.0.watch.set(self.1);
                self.axioms.insert(d.0);
                self.by_need().name(item)
                self.charge(self.list.pairs[k].written)?;
                self.cut_short |= self.list.pairs[k].is_a_call;
                self.home.prefix.clone(),
                self.home.ways.starts().any(brings)
                self.its_item_is_in_view(globals, x);
                self.len()
                self.list.calls.borrow_mut().insert(at, call);
                self.stands_no_more_for(g, was);
                set: Default::default(),
                site,
                site: row.site,
                Some((0, d, _)) if all.rows_of_definitions.get(d) == Some(g) => {
                Some((g.name.clone(), kind, g.site.span))
                Some((row, whole.get(..its.len())?))
                Some((self.row_of_item(Referent::Sort(sort))?, parameters))
                Some(item) if all.rows_of_other_items.get(&item) == Some(&g) => {
                Some(NotInScope {
                Some(self.written_by(id, slot.filter(|it| it.0 == level)?.1))
                Some(x) => Position::Implicit {
                stack.extend(ts.children(t));
                taken = true;
                telescope: Default::default(),
                termmap::level_if_free(depth, under, x).and_then(|l| weights.get(&l))
                termmap::map_vars_of_a_graph(ts, uncounted, t, &mut |_, under, i| {
                Tm::Let(.., body) => t = body,
                Tm::Pi(_, dom, cod) => {
                Tm::Var(_) if stays(self) => a,
                todo.pop();
                todo.pop();
                true => from = half + 1,
                true => KernelRef::Sealed(d),
                ts,
                unfoldable: false,
                use crate::message::antt_syntax::{LABELS, NAMES};
                use crate::message::antt_syntax::{LABELS, NAMES};
                what.sort();
                while let Tm::App(f, a) = ts.get(h) {
                whole = Some(of);
                whole.set.0[*at].member = (index.get(name).filter(fits))
                words(a).to_string() == words(b).to_string()
                {
                | KernelRef::Tactic(_)
                | KernelRef::Unadmitted
                | KernelRef::Waiting(_) => continue,
                || (it.at == e.span
                || opened(word)
                }
                }
                }
                }
                }
                }
                }
                }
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
                });
                });
                },
                };
                };
                };
                };
            !cell.module.blocks.is_empty(),
            !self.barred.contains(part) && !self.lines.keys().any(|n| atoms(n).any(|p| p == part))
            "; `(i : 𝕀) → A` is a pretype: the type of lines is the extension type with no faces, `(i : 𝕀) → A [ ]`, with the same `λ i. t` and `p i` (several dimensions share one binder, `(i j : 𝕀) → A [ ]`; an `A` made with `→`, `×` or an operator goes in parentheses)"
            "; the `[ ]` in that type makes a subtype with no faces of what stands just before it, and a function from `𝕀` into that is a pretype; the type of lines is the extension type with no faces, `(i : 𝕀) → A [ ]`: name the binder, and let the `[ ]` follow the whole of `A` (a function type in parentheses: `(i : 𝕀) → (B → C) [ ]`)"
            "internal error: row {} of the elaborator's table was filled twice; this is a bug in antt, not in the file being checked: please report this",
            "internal error: row {} of the elaborator's table was to be renamed `{name}` after the cache had asked for its name or its interface hash; this is a bug in antt, not in the file being checked: please report this",
            "internal error: the elaborator's table and the scope checker's are out of step; this is a bug in antt, not in the file being checked: please report this"
            "internal error: the elaborator's table does not hold one memo per row; this is a bug in antt, not in the file being checked: please report this"
            "internal error: the elaborator's table was cut back over the fill of a row that was declared earlier; this is a bug in antt, not in the file being checked: please report this"
            "internal error: the table is being cut back into rows that the directory of data declarations of the compiler of matches covers; this is a bug in antt, not in the file being checked: please report this"
            "its {what} begins `{reached} {mark}`: writing it out takes more than {steps} steps{why}"
            "the hash that a checked file states for a row is the hash of the row with its item"
            "{stands} {NEVER_HOLDS} ({why}), so it is not checked or used: {becomes}. To be rid of this note, {remedy}"
            #[cfg(test)]
            #[cfg(test)]
            #[expect(
            #[expect(clippy::disallowed_methods, reason = "the table's own code")]
            && !std::mem::replace(&mut met[l as usize], true)
            && !std::thread::panicking()
            && (0..bound).all(|k| !antt_text::print::occurs(ts, f, k))
            && (self.parts().iter().zip(other.parts())).all(|(a, b)| same(a, b))
            && let Some(KernelRef::Record(r)) = self.filled(record).map(|it| it.kernel)
            && let Some(weight) =
            && self.parts().len() == other.parts().len()
            &[]
            &self.copier,
            (*of == self.home.prefix
            (all.unwrap_or_else(std::sync::PoisonError::into_inner))
            (body, bound) = (under, bound + 1);
            (by_module.entry((&path[..ends], levels)).or_default()).push(path[ends + 1..].into());
            (d.below, Derived::Below),
            (d.below_ty, Derived::BelowTy),
            (d.diag, Derived::Diag),
            (d.discrete, Derived::Discrete),
            (d.is_set, Derived::IsSet),
            (d.no_confusion, Derived::NoConfusion),
            (d.no_confusion_fn, Derived::NoConfusionFn),
            (d.rec, Derived::RecBelow),
            (d.tails.iter()).flat_map(|(con, tails)| tails.iter().map(|(at, _)| (*con, *at)));
            (first.as_ref()).and_then(|j| j.jump.as_ref().and_then(std::rc::Weak::upgrade));
            (functions.iter()).filter(|(lvl, name, _)| names.get(lvl.0 as usize) == Some(name));
            (holds && self.whether_it_waits_or_not(g).pattern).then(|| (name.clone(), g))
            (later.missed).store(true, std::sync::atomic::Ordering::Relaxed);
            (None, _) => None,
            (None, _) => None,
            (None, None) => None,
            (None, Referent::Def(d)) => {
            (None, Referent::Def(d)) => {
            (None, Some(modules)) => modules.module_of(whole, None),
            (Said::Limit(a), Said::Limit(b)) => {
            (Said::Term(a), Said::Term(b)) => {
            (Said::Words(a), Said::Words(b)) => a == b,
            (seen.copier_of(&refused, self.place, self.lent))
            (self.hypotheses_of.iter().rev()).find(|(at, ..)| *at == level)?;
            (self.names.iter().zip(&self.unwritable).zip(&self.written))
            (self.names_by_now(&self.declared_here.1)).filter(|_| here(&self.declared_here.0));
            (Some(around), _) => around.module_of(whole),
            (Some(g), _) => Some((g, usize::MAX)),
            (Some(g), _) => Some((g, whole)),
            (whole.set.iter()).for_each(|it| _ = self.rhash(globals, it.member));
            )
            )
            ));
            ));
            ),
            ),
            ),
            );
            );
            );
            );
            )]
            *of == self.home.prefix && !of.is_empty() && self.has_by_now(among, word)
            *self = LevelList(Some(Rc::new((run, std::mem::take(self)))));
            *to += more;
            ..Default::default()
            ..Default::default()
            ..Header::default()
            ..n
            ..self.clone()
            .0
            .0
            .0
            .1
            .and_then(|g| self.listed_by_now(g))
            .came
            .catch_up((all.first, &all.rows), &all.entered, globals);
            .chain(d.ap.keys().filter_map(|con| row(*con).map(Derived::Ap)))
            .chain(own)
            .chain(tails.filter_map(|(con, at)| Some(Derived::Tail(row(con)?, at as u32))))
            .chars()
            .collect()
            .collect()
            .collect()
            .collect()
            .collect()
            .collect()
            .collect(),
            .collect();
            .collect();
            .collect();
            .common
            .common
            .expect("a set's members are hashed before the set: Table::rhash")
            .expect("entered")
            .expect("entered")
            .filter(|(_, (_, e))| crate::report::value_is_wide(e))
            .filter(|face| (shown.boundary.get(face.at)).is_some_and(crate::report::face_is_wide))
            .filter(|g| g.site.file == file)
            .filter_map(|&(id, name, _)| self.display.written_by(id, name))
            .filter_map(|(_, id, slot)| {
            .filter_map(|(at, (line, _))| Some((ValueOf::Line(at), line.value?, line.ty)));
            .filter_map(|(definition, which)| definition.map(|_| which))
            .filter_map(|(g, cell)| Some((g, self.as_it_stood(g, cell.get()?)?)));
            .filter_map(|at| Some((*at, self.lines.get(*at)?.ty?)))
            .filter_map(|g| self.as_it_is(*g))
            .filter_map(|g| {
            .filter_map(|name| {
            .get(number as usize)
            .get(number as usize)
            .get(whole)?
            .is_some_and(|c| c.is_alphanumeric() || matches!(c, '_' | '◌' | '\'' | '·' | '-'))
            .lock()
            .map(str::to_string)
            .map(|(key, mut what)| {
            .map(|(of, value, against)| WideValue { of, value, against })
            .map(|(shown_as, binder)| {
            .map(|face| (ValueOf::Face(face.at), (face.value, depth), self.goal));
            .next()
            .or_else(|| self.common.rows_of_definitions.get(d.0).map(GlobalId))
            .peekable();
            .push((holder, sealed));
            .retain(|_, g| stays(g.0.wrapping_sub(first) as usize));
            .shown_calls_to_write()
            .tactics
            .tactics
            .then(|| Box::new(self.set_aside_as(row).expect("filled").clone()));
            .unwrap_or("")
            .unwrap_or_else(std::sync::PoisonError::into_inner)
            .zip(in_full.as_slice())
            .zip(said.as_slice())
            // (a declaration that is named `Prim` hides the prelude's qualifier as a line's item does)
            // (a pair for which nothing is given is the same wherever it stands as deep)
            // (a refusal of the kernel's may be about the very thing that a print leaves out, such as a level)
            // (A set lists what was declared before it, so no set reaches itself: once its members are worked out, none is waiting.)
            // (a sort's entry is in the hash of the sort's row)
            // (but not one that a bound has cut short)
            // (for bodies that are checked on other threads, while they are)
            // (how many of the pair's variables, the innermost, `t` does not have)
            // (names and hashes that are worked out from the rows when they are asked for)
            // (not reached, as in [`Self::doing`])
            // (not reached: `session::limit_built` gives the refusal itself before it asks for these words)
            // (so no set reaches itself: its hash would be made of itself)
            // (switches and counters of antt-elab's own tests)
            // (The copier raises no other. `as_shown` may fill the term arena, at which the task ends, as it would at its next node. Whatever
            // (the names are decided as [`said_by_the_kernel`]'s copier decides them)
            // (the one value of its type)
            // (the same few names come with every group below their line)
            // (these three are asked below, item by item, as their readers ask them)
            // (What is printed after a check reads `around`, `home` and `opened`.)
            // (what stands for an open variable is a part of the node, and no part of the call's own text)
            // (what the row stood for is read before the row goes)
            // `Table::fill`. It is keyed by numbers of the run
            // a switch of the run
            // A tactic's code: its row's hash holds the identity that stands for it
            // an application spine: structural when its head is a type former, a constructor
            // an option of the session
            // by design not the same: a loaded declaration's signature is kept only in a run that writes it again. Only what writes saved files reads it
            // else is raised is not this function's to swallow.)
            // made when the session starts, from the built-in modules alone
            // NOT HELD YET: the index of functions by cases, which decides how a stuck eliminator is displayed. It is made from the kernel's items, and keeps what it
            // NOT HELD: the directory of data declarations. An entry goes by its row and the kernel's declaration alone, which are held, and every road fills rows by
            // NOT HELD: the order in which rows were filled. Across modules it goes by the order of loading; within a module it reaches the checked file, whose bytes
            // of the module in hand
            // of the module in hand: set again for the next. What it gives is in each definition, which the test compares
            // Of the module or the group in hand: each is set again for the next, or asked only under the module's own prefix, so no later module or group sees it.
            // of the module, the group or the run in hand: set again for the next
            // or a variable (its arguments may still reduce); anything else may unfold
            // read of a definition that was later withdrawn. By design not the same: which items this run did not check, and what a run by need has not entered.
            // says where the built-in modules came from
            // the bookkeeping of `Table::watch_rows`
            // the chain's tip, and every `every`-th link besides
            // the prelude's ids, set before any module is checked
            // the test compares
            // which modules a host's entry has: names alone, and only a datum of a refusal's message goes by them
            0 | 1 => said,
            [
            [true, false, false, false, true, false, false, false]
            ]
            _ = later.found.set(whole.set.0);
            _ => (id.nameable() || by_its_var).then_some(name),
            _ => (None, phi),
            _ => 0,
            _ => false,
            _ => in_full,
            _ => None,
            _ => return None,
            _ => return None,
            _ => return true,
            _ => ts.add(Tm::Pi(x, domain, t)),
            _ if watch == 0 => return,
            about: About::Place,
            admitted
            after: next,
            all
            all.declared_here.1.gets(name, now);
            all.in_blocks.entry(item).or_insert(g);
            all.promised -= usize::from(std::mem::take(&mut all.came[at]).promised);
            all: all.clone(),
            all[l.0 as usize].get_or_insert(whole);
            arguments.push(a);
            around,
            around: _,
            around: self.around.take(),
            asked_around: _,
            asked_of_the_unopened: _,
            assert!(
            assert!(waits.settled.set((copy, self.this_load())).is_ok());
            assert_eq!(
            assumed: _,
            at = &node.1;
            at = l.parent.as_deref();
            at.is_ok()
            axiom: false,
            axioms: _,
            binds: 0,
            boundary: Vec::new(),
            built_in_from_cache: _,
            call
            came: _,
            came_lately: _,
            cell.axiom,
            cell.name.clone(),
            clippy::disallowed_methods,
            closed: Default::default(),
            cofibration: None,
            common: _,
            computed_types: _,
            context: Vec::new(),
            continue;
            continue;
            continue;
            continue;
            continue;
            continue;
            continue;
            copier()
            copier: self.copier.with_output_cap(bytes),
            counted: 0,
            counted: 0,
            counted: if above { PROMISED + 3 } else { 0 },
            crate::message::Import::supposed(path, levels, behind_package, names)
            crate::scope::GlobalEntry {
            cut: _,
            cut_short: false,
            data_dir: _,
            data_sigs: _,
            Deciding::Finished(_) => return "adding to a finished refusal".to_string(),
            Deciding::Finished(e) => e.words().into_owned(),
            Deciding::Printing(_) | Deciding::PrintingTypes(_) => String::new(),
            Deciding::Printing(_) | Deciding::PrintingTypes(_) => {
            Deciding::Tactic(t) => t.about(),
            Deciding::Tactic(t) => t.what(),
            declared_here,
            declared_here: _,
            declared_here: std::mem::take(&mut self.declared_here),
            declared_parts,
            declared_parts: _,
            declared_parts: std::mem::take(&mut self.declared_parts),
            depth as usize,
            depth,
            derived: _,
            derived::free_levels(ts, t, self.depth + open, &mut |l| reach = reach.max(l + 1));
            determined: Default::default(),
            determined: Vec::new(),
            differing + u64::from(!agrees),
            drop(over(Some(chain(LINKS + 1).0)));
            elaborated: Default::default(),
            emptied.is_empty(),
            end -= 1;
            entered: _,
            entered: self.entered.len(),
            entered_as: _,
            entry.definitions().any(|x| x == d).then_some(s)
            Err(limit) => std::panic::resume_unwind(Box::new(limit)),
            Err(limit) if limit.resource == antt_terms::store::Resource::Stack => {
            ev: LinEv::Kernel { depth: 0 },
            faces_bear: scope.faces_bear,
            faces_bear: self.faces_bear,
            false => by_need.late_owner(whole),
            false => reached,
            false => self.as_it_stood(g, row).inspect(|_| self.looks_at(g)),
            false => Some(Rc::downgrade(p)),
            field_types: None,
            fields: _,
            filled.is_ok(),
            first: _,
            first: n.first,
            first: next,
            first: symbol - PROMISED,
            fn drop(&mut self) {
            folds: _,
            for (at, name, home) in &later.names {
            for (k, open) in self.whole.clone() {
            for (t, over) in shown {
            for every in [1, 3, 100_000, LINKS + 1] {
            for variable in named {
            format!("its {what} is not shown: writing it out takes more than {steps} steps{why}")
            found: Default::default(),
            found[if faceless { 1 } else { 2 }] = true;
            found_again: &self.found_again,
            found_again: scope.found_again.clone(),
            g.0
            g.0
            g.0 as usize,
            Global {
            GlobalKind::Field { record, .. } => self.whether_it_waits_or_not(record).name.len() + 1,
            globals.def(d).expect("it has just come in"),
            goal: Some(Shown::text(GOAL_NOT_SHOWN.to_string())),
            goal_tm: None,
            group_bound: _,
            has(&kept),
            head = f;
            header,
            header: _,
            header: std::mem::take(&mut self.header),
            header_rebound: _,
            heads: _,
            helpers: Default::default(),
            helpers: names.helpers[..].into(),
            holes_of_the_group: _,
            home,
            home: _,
            home: None,
            home: std::mem::take(&mut self.home),
            if !all.contains(&one) {
            if !held {
            if !here.contains_key(&g.name) {
            if !self.list.pairs[k].is_a_call || self.nested == MOST_CALLS_NESTED {
            if (g.0 as usize) < self.len() {
            if all.opened.1.gets(name, now) {
            if at < kept {
            if axiom {
            if guest.around.by_id(id).is_some() && !id.place().is_some_and(in_the_text) {
            if its_beginning != begins || self.inside.contains(&k) {
            if known(x).is_some() {
            if let (antt_terms::trace::ReadKind::Body, antt_terms::globals::ItemRef::Def(d)) =
            if let (Some(at), Some(call), false) = (at, call, self.cut_short) {
            if let [Some(value), Some(written)] = both {
            if let antt_terms::error::Part::Term(shown) = part
            if let Ok(k) = guest.names.binary_search_by_key(&id, |it| it.0) {
            if let Some((l, _, definition @ Some(_))) = slot
            if let Some(call) = at.and_then(|at| self.list.calls.borrow().get(&at).copied()) {
            if let Some(given) = self.given_in(pair.value, open, node)
            if let Some(i) = i.checked_sub(open) {
            if let Some(innermost) = slot.and_then(|(l, ..)| places.get_mut(&l.0)) {
            if let Some(spine) = self.a_metavariables_spine(node, under) {
            if let Tm::Var(i) = ts.get(value) {
            if out[l.0 as usize].is_none() && !display.hidden.has(l) {
            if pair.size > size {
            if parts.len() != theirs.len() {
            if self.nested > 0 {
            if self.unwatched(now) != self.rhash(globals, set) {
            if waiting.is_empty() {
            implicits_shown,
            implicits_shown: _,
            implicits_shown: std::mem::take(&mut self.implicits_shown),
            in_a_trial: _,
            in_blocks: _,
            inside: Vec::new(),
            instance: false,
            instances: &self.instances,
            instances: (0..depth)
            instances_in_scope: _,
            is_a_call,
            is_a_hand: _,
            is_a_part: _,
            is_a_walks: _,
            is_loading: _,
            it.of_a_later_refusal.is_some()
            its.any(|it| {
            jump: Lin::jump_of_a_step_after(parent.as_ref()),
            k += 1;
            keeps_loaded_signatures: _,
            kernel,
            KernelRef::Con(c) => Some((2, c.data.0, c.con)),
            KernelRef::Def(d) | KernelRef::Field(d) | KernelRef::Sealed(d) => Some((0, d.0, 0)),
            KernelRef::Record(r) => Some((3, r.0, 0)),
            KernelRef::Set
            KernelRef::Sort(s) => Some((1, s.data.0, s.sort)),
            KernelRef::Unadmitted
            kind,
            kind: refused.kind,
            kinds: (0..depth).map(|l| scope.kind_of(l)).collect(),
            largest: one.steps,
            largest: self.largest.max(more.largest),
            last: n.last,
            last: n.last,
            last: u128::MAX,
            left.entry(format!("{kind} {name}")).or_default().push(what);
            left: MOST_NODES_MATCHED,
            left: std::sync::Arc::new(bounds.room.into()),
            len: parent.as_ref().map_or(0, |p| p.len) + 1,
            lends: Vec::new(),
            let ((of, name), ts) = (item.rsplit_once('.')?, g.terms());
            let (admitted, refused) = here.get_mut(&g.name).expect("it has just been put there");
            let (antt_terms::error::Part::Term(shown), Part::Term(copy)) = (part, printed) else {
            let (g, length) = row_and_length(item)?;
            let (k, open, given) = self.fitting(node, under)?;
            let (k, open, its_beginning) = self.patterns[nth];
            let (kind, id) = parts::kind_and_id(*item);
            let (l, _, definition) = slot?;
            let (levels, ends) =
            let (mut todo, mut all) = (self.0.0.clone(), Set::default());
            let (parts, theirs) = (ts.children_under(value), ts.children_under(node));
            let a = match ts.get(a) {
            let all = parameters.chain(telescope.iter().enumerate());
            let all = self.0.get_or_insert_default();
            let all = self.common.fixities.write();
            let antt_terms::globals::DataName::Sort(s) = globals.lookup_data(&name[..dot])? else {
            let at = (g.0 - first) as usize;
            let at = (given.is_empty()).then_some((k, self.shared, self.over + under));
            let at = (header.says.words).binary_search_by(|it| (it.0, &*it.1).cmp(&(of, word)));
            let bare = || self.home.texts(&globals.def(d)?.name).find(|it| it == name);
            let behind_package = of.contains_key(library) || hidden(library);
            let both = [pair.value, pair.written].map(|t| moved(t, pair.open));
            let bottom = Rc::new(over(None));
            let call = call.map(|call| self.put(call, under));
            let call = self.at(self.list.pairs[k].written, open, &given, under);
            let chain = |every: usize| {
            let con = antt_terms::syntax::ConRef { data: s.data, con };
            let covered = covered.iter().map(|it| it.as_str().into()).collect();
            let d = self.home.ways.paths_around().find_map(under)?;
            let entry = self.derived_for_sort((s.data.0, s.sort))?;
            let Err(later) = row.set.if_found() else {
            let faceless = from_i && matches!(ts.get(phi), Tm::CofBot);
            let fixity = row.fixity.map(crate::ast::Fixity::for_the_printer);
            let from = wholes.partition_point(|it| *it.0 < *whole);
            let from = work.len();
            let g = self.entered[k];
            let g = self.row_of_definition(d)?;
            let given: Vec<Option<TmId>> = (given.into_iter())
            let gives = met.filter(|_| wanted).map(str::to_string);
            let half = (from + to) / 2;
            let held = match self.get(g).kernel {
            let here = at.entry(g.site.span).or_default();
            let holds = !self.home.ways.has_blocks() || bare().is_some();
            let i = i.checked_sub(bound).ok_or(())?;
            let in_the_text = |byte| guest.at.start <= byte && byte < guest.at.end;
            let item = all.rows[at].get().and_then(|row| row.kernel.key());
            let item = match row.kernel {
            let library = antt_text::show::first_name(path);
            let list = [&self.watched, &self.watched_aside][usize::from(watch & ASIDE != 0)];
            let members = self.unwatched(|| self.get(x).set.iter().map(|e| e.member));
            let mentioned = unnamed_mentioned(scope, ts, &[t], depth);
            let moved = ts.rebuild_free_vars(t, &mut |ts, node, i, bound| {
            let mut by_digest: Map<_, Vec<(usize, u32)>> = Map::default();
            let mut its = wholes[from..].iter().take_while(|it| *it.0 == *whole);
            let mut named = |it: u32| work.extend((!met[it as usize]).then_some((it, false)));
            let mut reach = 0;
            let mut whole = row.clone();
            let name = named(g);
            let named = copier()
            let names = wheres().chain(opened().map(antt_text::show::first_name));
            let now = || crate::incr::row::rhash_of(self, globals, (set, &whole));
            let of = &self.declared_here.0;
            let of = (definition?, l.0 as usize);
            let of = match of {
            let open = self.depth + pair.open - shared;
            let opened = || self.opened.iter().flat_map(|o| o.spellings());
            let or_none = |g: Option<GlobalId>| g.map_or("none".into(), |g| named(g).to_string());
            let own = || {
            let pair = self.list.pairs[k];
            let paired = parts.into_iter().zip(theirs);
            let parameters = (0..parameters).map(|k| (telescope.len() + k, &unnamed));
            let parameters = match item {
            let part = given.get(i as usize).copied().flatten().ok_or(())?;
            let parts = (opened().chain(wheres())).flat_map(|it| parts_of(it).chain([it]));
            let position = |(k, x): (usize, &Option<ImplicitBinder>)| match x {
            let prefix = def.name.strip_suffix(&*name).map(str::to_string);
            let record = (globals.record(*record)).map_or("?".into(), |r| r.name.to_string());
            let refused = |why: &str| {
            let row = self.as_it_is(g)?;
            let row = self.whether_it_waits_or_not(set);
            let Some(row) = self.filled(g).filter(|it| it.kernel == KernelRef::Set) else {
            let stays = |this: &mut Self| {
            let telescope = &row.telescope[..length.min(row.telescope.len())];
            let under = |path: &str| globals.lookup(&format!("{}{path}{name}", self.home.prefix));
            let unnamed = Some(ImplicitBinder::in_braces("_"));
            let waiting: Vec<GlobalId> = members.filter(|m| known(*m).is_none()).collect();
            let wheres = || self.where_names.iter().map(|w| &**w);
            let written = antt_text::show::variables_shown(antt_text::show::Syntax::Surface, copy);
            lets: Vec::new(),
            level_bounds: Default::default(),
            level_names: Vec::new(),
            limit: bounds.limit,
            limit: refused.limit,
            line_types: None,
            list.borrow_mut().push((g.0, at));
            list: self,
            log: _,
            mark.entered >= self.data_dir.covered(),
            match &g.kind {
            match g.kernel {
            match item {
            match item {
            match l.ev {
            match pair.reach.map(|reach| reach > shared) {
            match row.set.if_found() {
            match sealed {
            match self.claimed[half].told <= depth {
            match ts.get(t) {
            memo.name.get().is_none() && memo.rhash.get().is_none(),
            memo: _,
            mentioned,
            message: crate::message::antt_syntax::parts(said.as_slice()) + &hidden,
            missed: _,
            missed: missed.clone(),
            module: ModulePrefix::default(),
            modules_of_an_entry: _,
            moved.ok()
            n.counted += self.definitions_since(globals, n.upto) as u128;
            n.upto = self.items_so_far(globals);
            n.upto = self.items_so_far(globals);
            name.get_or_init(|| self.unwatched(|| crate::incr::row_name(self, globals, g))),
            name: name.to_string(),
            name: x.into(),
            names,
            names: (0..depth).map(|l| scope.name(l).to_string()).collect(),
            names: ContextNames::default(),
            native_children: _,
            native_warnings: _,
            nested: 0,
            next = before.0.take();
            next = Rc::get_mut(&mut link).and_then(|lin| lin.parent.take());
            node => matches!(node, Uncopied),
            None => format!("it reads `{shown}`"),
            None => globals.name_heads_an_item(name),
            None => Ok(&self.0),
            None => panic!(
            None => return,
            None => self.came[at].settled = Some((n, now)),
            None => self.row_mut(row),
            None => {}
            None if self.is_a_hand || self.is_a_part || self.common.shelf(g).is_some() => {
            normal_form_of: _,
            note(g);
            noted + 1,
            noted: _,
            noted_here: _,
            now: _,
            numbers: _,
            of: self.home.prefix.clone(),
            Of::AFixity => format!("{:?}", self.fixity_of(two.0)) == two.1,
            Of::AModule => (here && told(of)) || self.home.ways.a_block_has(word, true),
            Of::APart => {
            Of::AsAName => {
            Of::AsOneItem => {
            Of::AWord | Of::Declared | Of::AChild => here && told(of),
            Of::BeginsAPath => {
            Of::Brings | Of::InAPattern => {
            Of::InABlock => {
            Of::PassedOn => self.passes_on(two.0) == two.1,
            Ok(term) => said.push(Part::from(term).of_a_term_that_failed_its_check()),
            Ok::<_, ()>(termmap::shift_a_graph(ts, uncounted, part, bound))
            Ok::<_, ()>(ts.add(Tm::Var(antt_terms::syntax::Ix(i + under))))
            one_by_one: false,
            open,
            opened,
            opened: _,
            opened: Default::default(),
            opened: std::mem::take(&mut self.opened),
            order.push(l);
            other_instances: (0..depth as u32)
            out[k + 2] = format!("{lhs}{close}");
            out[k] = format!("{open}{rhs}");
            out[l.0 as usize] = Some((name, id));
            out_of_turn: _,
            over,
            panic!(
            panic!(
            parent,
            parts: &self.parts,
            parts: (0..depth)
            parts: (all.names.iter().flat_map(|s| parts_of(s)))
            parts: (says.spellings.iter())
            parts_of(name).for_each(|part| _ = all.declared_parts.gets(part, now));
            parts_of_the_goal: _,
            pattern: false,
            patterns,
            peak: one.peak_store_bytes,
            peak: self.peak.max(more.peak),
            peak_charged: one.peak_charged_bytes,
            peak_charged: self.peak_charged.max(more.peak_charged),
            Phase::Clauses => "clauses",
            Phase::Confirmation => "confirmation",
            Phase::Signature => "signature",
            Phase::Terms => "terms",
            Phase::Unification => "unification",
            Phase::Zonking => "zonking",
            place,
            place: 0,
            place: 0,
            prim: _,
            printer: self.printer.with_output_cap(bytes),
            private: false,
            promised: _,
            promised_looks: _,
            promised_names: _,
            put(
            put("assumed", &def_name(*d), format!("{module:?} {declared}"));
            put("axiom", &def_name(*d), String::new());
            put("field", &format!("{record} {k}"), named(*g).to_string());
            put("printed-by", &name, or_none(self.row_of_item(item)));
            put("row", &name, format!("{:?}", self.rhash(globals, g)));
            q.replace(self.enclosing.take());
            reach
            reach,
            reach: [reach(value), reach(written)],
            reach: _,
            reach: self.reach.take(),
            reaches_a_hole: _,
            reason = "the table's own code: the caller records the look at a row through `note`, and records the read of a data type's declaration, which says how many parameters it has (`Seen::telescopes_read`)"
            record_variables: None,
            records: &self.records,
            records: (0..depth).map(|l| scope.record(l)).collect(),
            records: Vec::new(),
            Referent::Con(c) | Referent::ConOfParameters(c) => other(KernelRef::Con(c)),
            Referent::Def(d) => self.row_of_definition(d),
            Referent::Field(r, k) => self.listed_by_now(*self.field((r, k))?),
            Referent::Record(r) => other(KernelRef::Record(r)),
            Referent::Sort(s) => other(KernelRef::Sort(s)),
            Referent::Variable(_) => None,
            return !as_a_part && !has_a_hole(word) && self.lines.contains_key(word);
            return &shelf.row(g).memo;
            return answer;
            return crate::session::builtin_module_of(whole, &self.native_children);
            return Err(format!(
            return Err(format!(
            return Err(format!("a field of {name} did not come with it"));
            return false;
            return false;
            return Few::default();
            return kept;
            return None;
            return None;
            return None;
            return None;
            return None;
            return Ok(());
            return self.set_aside_as(g);
            return self.settle_a_member(globals, n);
            return Some((k, open, Vec::new()));
            return Some(MadeFor::ASection);
            return Some(t);
            return t;
            return taken == path;
            row.module = last.module.clone();
            rows: _,
            rows: self.len(),
            rows_of_definitions: _,
            rows_of_other_items: _,
            run.zip(self.run).is_some_and(|(had, new)| {
            runs.push(&node.0);
            said.push_str(&format!(" `{}`", &*whole.print()));
            Said::Limit(limit) => {
            Said::Term(shown) => shown,
            Said::Words(words) => {
            says,
            scope,
            scope,
            seen.extend(no_entry.get(&id).map(|name| terms.name_str(*name)));
            seen.insert(l);
            self.0.push(0);
            self.asked_around.borrow_mut().insert(whole.to_string());
            self.asked_of_the_unopened.set(shut);
            self.asked_of_the_unopened.set(Some(module));
            self.assumed.insert(d.0, (prefix, name));
            self.barred.insert(word.to_string());
            self.came[at].settled = Some((n, now));
            self.common.load_that_brought[kind].set(id, number as u32);
            self.copy(names, floor, beside, t).into()
            self.data_dir = Default::default();
            self.declared_here = (self.home.prefix.clone(), Default::default());
            self.declared_parts = Default::default();
            self.derived_for_sort((s.data.0, s.sort))?,
            self.fields.insert((r, index), g);
            self.free_the_chain();
            self.get(g);
            self.home.ways = std::mem::take(&mut self.home.ways).but_not(covered);
            self.in_blocks.remove(&item);
            self.index_data(globals);
            self.inside.pop();
            self.inside.push(k);
            self.left = self.left.checked_sub(1)?;
            self.len(),
            self.levels.push((path.to_string(), gives, false));
            self.lines.insert(name.into(), path.into());
            self.looks_at(id);
            self.memo.len(),
            self.memo_of(g).rhash.get().copied(),
            self.misses(item, std::panic::Location::caller());
            self.misses(self.waiting(n).item, std::panic::Location::caller());
            self.nested += 1;
            self.nested -= 1;
            self.note(id, std::panic::Location::caller());
            self.numbers.set(Some(n));
            self.numbers.set(Some(n));
            self.opened = (
            self.push(one);
            self.row_mut(g).kernel = kernel;
            self.row_of_item(Referent::Con(con))
            self.row_of_item(Referent::Sort(s))?,
            self.rows.len(),
            self.whole_under.insert(under, by_digest);
            set: Default::default(),
            shared,
            shared,
            shown = self.text_and_names(scope, depth, t, &mentioned);
            shown_to_the_hand: _,
            side.of_a_later_refusal = Some(next + side.of_a_later_refusal.unwrap_or(0));
            site,
            size: termmap::size_at_most(ts, value, MOST_NODES_MATCHED)
            Some((0, d, _)) => all.rows_of_definitions.list(d, g),
            Some((l.0, antt_text::copy::as_a_part(terms, of, counts)?))
            Some(all.map(position).collect())
            Some(anew) => &mut **anew,
            Some(anew) => {
            Some(assumed) => format!("with `{assumed}` assumed it reads `{shown}`"),
            Some(item) => {
            Some(later) => later.found.get().map(|it| &it[..]).ok_or(later),
            Some(match g.lookup_data(of)? {
            Some(missed) => missed.push(item),
            Some(NameIn { at, of })
            Some(noted) => noted.replace(watch),
            Some(reach) => reach.contains(name),
            Some(self.unwatched(|| crate::incr::key::rhash(self, globals, g))),
            span,
            spine = ts.add(Tm::App(spine, a));
            stack,
            stays_at_a_blank: false,
            steps: one.steps,
            steps: self.steps.saturating_add(more.steps),
            sum = sum.saturating_add(*weight);
            supposed: _,
            t,
            telescope: vec![None; arguments].into(),
            telescopes: &self.telescopes,
            telescopes: &telescopes,
            telescopes: by_level(
            term: refused.term,
            terms: None,
            through_every_binder,
            Tm::App(..) => {
            Tm::App(f, x) if ts.get(x) == Tm::Var(antt_terms::syntax::Ix(k)) => Some(f),
            Tm::App(of, _) | Tm::Proj(of, _) => of,
            Tm::CofAnd(rest, last) => (Some(rest), last),
            Tm::ExtApp(run) => ts.arg(run, 0),
            Tm::Pi(..) | Tm::Lam(..) | Tm::RecTy(_) | Tm::Rec(_) | Tm::Con(..) => {
            Tm::PrfType(phi) if symbols_of(ts, phi).is_some() => {
            Tm::Proj(of, field) if field == label && whole.is_none_or(|it| same(s, it, of)) => {
            Tm::Rec(none) if none.is_empty() => {}
            Tm::Var(_)
            Tm::Var(i) => return Some((i.0, parts)),
            todo.extend(paired.map(|((part, binds), (theirs, _))| (part, theirs, bound + binds)));
            todo.extend(waiting);
            toil: one.toil,
            toil: self.toil.max(more.toil),
            told_by: told.get(k).copied().unwrap_or_default(),
            too_large: Default::default(),
            trees: crate::fillings::tree::Walk::over(
            true => by_need.late_owner_for_a_walk(whole),
            true => reached[..end].rfind(' ').map_or("", |end| &reached[..end]),
            true => second.as_ref().map(Rc::downgrade),
            true => Some(row),
            ts,
            types_within: _,
            under_a_face: &self.under_a_face,
            under_a_face: scope.under_a_face.clone(),
            unfoldable: false,
            unfolding: Vec::new(),
            unnameable: Default::default(),
            unnameable: names.unnameable[..].into(),
            unreachable!("a row without its memo")
            unwritable: &self.unwritable,
            unwritable: (0..depth).map(|l| !scope.writable(l)).collect(),
            upto => self.definitions_since(globals, upto),
            upto,
            upto: self.items_so_far(globals),
            upto: usize::MAX,
            usize::MAX => globals.tail().len(),
            value = (0..bound).fold(f, |f, _| termmap::subst0(ts, s, f, f));
            value,
            variables: (*over, variables[..].into()),
            variables: Default::default(),
            watch: _,
            watched: _,
            watched_aside: _,
            watches: _,
            while let Some(symbol) = todo.pop() {
            Who::AReader => display.written_by(id, name),
            whole,
            whole.set.1 = None;
            whole_under: Default::default(),
            work.push((l, true));
            work[from..].sort_unstable_by(|a, b| b.cmp(a));
            Written(text) => &**text == "_",
            written,
            written: &self.written,
            written: (0..depth)
            written_elsewhere: (0..depth)
            {
            {
            {
            {
            | KernelRef::Tactic(_)
            | KernelRef::Unadmitted
            | KernelRef::Waiting(_) => None,
            | Tm::DataTy(..)
            | Tm::I0
            | Tm::I1 => {}
            | Tm::Lit(_)
            | Tm::RecordTy(..)
            | Tm::Type(_)
            |it: &&(String, _)| here(&self.header.of) && !self.home.ways.a_block_takes(&it.0);
            |name: &String| (has_a_hole(name) || !as_a_part) && atoms(name).any(|it| it == word);
            |names, floor, (hidden, written)| {
            |pair: &&WrittenPair| pair.through(ts, self.depth).is_none_or(|name| name < end);
            |s: &LevelSet| [0, 1, 63, 64, 70, 71, 1_000_000, 1_000_001].map(|l| s.has(Lvl(l)));
            |s: &String| crate::plugin::shape(s).and_then(|shape| shape.word.map(str::to_string));
            || (in_its_block(name, kind).len() < name.len() && outside())
            || (self.by_need_if_any()).is_some_and(|it| it.named(name).is_some());
            || crate::tactic::is_the_preludes(word)
            || names.contains(word)
            || seen.the_prelude_has(word)
            || self.asked_of_the_unopened.get().is_some()
            || self.copier.is_inside_blocks()
            || term.nodes().any(uncopied)
            || {
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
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
            })
            })
            })
            })
            })
            });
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
        !at_home(whole, name, &self.home.prefix)
        !term.home().prefix.is_empty()
        !text[i + dotted.len()..]
        " — one of these types takes more than {SHOWN_STEPS} steps to write out, so it is quoted only as far as those steps reached. antt prints a top-level definition by its name, so moving a part that repeats into such a definition may make it small enough"
        #[cfg(test)]
        #[cfg(test)]
        #[cfg(test)]
        #[cfg(test)]
        #[expect(
        #[expect(clippy::disallowed_methods, reason = "the table's own code")]
        #[expect(clippy::disallowed_methods, reason = "the table's own code")]
        #[expect(clippy::disallowed_methods, reason = "the table's own code")]
        #[expect(clippy::disallowed_methods, reason = "the table's own code")]
        && lent.next().is_none()
        && let Some((t, under)) = todo.pop()
        &'a self,
        &mut self,
        &mut self,
        &mut self,
        &mut self,
        &mut self,
        &mut self,
        &mut self,
        &self
        &self
        &self,
        &self,
        &self,
        &self,
        &self,
        &self,
        &self,
        &self,
        &self,
        &self,
        &self,
        &self,
        &self,
        &self,
        &self,
        &self,
        &self,
        &self,
        &self,
        &self,
        &self.0
        &self.0
        &self.0.0
        &self.common.digests.0
        &self.common.waits(n).it
        &self.entered[mark.entered..]
        &self.native_warnings
        (!holders.is_empty()).then_some(())?;
        (&a.name, &a.head, &a.labels, a.through) == (&b.name, &b.head, &b.labels, b.through)
        (&self.entered, self.entered_as)
        (0..1_000_000).for_each(|k| l.extend(vec![Lvl(k)]));
        (0..from).rev().map(|k| self.claimed[k])
        (all.came[at].filled, all.came[at].loaded) = (now, loaded);
        (at.iter())
        (before && after).then(|| format!("◌{name}◌")),
        (depth + self.open).checked_sub(1 + index.0)
        (depth, t): (u32, TmId),
        (emptied.iter()).for_each(|it: &Unfilled| self.noted[(it.0.0 - first) as usize].set(0));
        (from as u32..self.waiting_so_far() as u32).map(|n| (n, self.waiting(n)))
        (GlobalKind::Field { .. }, Some((record, _))) => &name[record.len() - bare(record).len()..],
        (hidden, written): crate::live_scope::Beside<'_>,
        (its.peek().is_some() && its.all(|name| name.is_none())).then_some(MadeFor::AHostsOwn)
        (jobs.iter()).all(|job| job.side.as_ref().is_some_and(of_it))
        (kind != GlobalKind::Record).then(|| self.has_the_hash_that_was_stated(globals, g));
        (kind, kernel): (GlobalKind, KernelRef),
        (last.told == level && last.is == Some(level)).then_some(last.name)
        (left == 0).then_some(newest_first)
        (left.into_iter())
        (lines.chain(faces))
        (OfTheHeader::AChild, "a child: "),
        (OfTheHeader::AFixity, "a fixity: "),
        (OfTheHeader::AModule, "a module: "),
        (OfTheHeader::APart, "a part: "),
        (OfTheHeader::AsAName, "a name: "),
        (OfTheHeader::AsOneItem, "as one item: "),
        (OfTheHeader::AWord, "a word: "),
        (OfTheHeader::BeginsAPath, "begins a path: "),
        (OfTheHeader::Brings, ""),
        (OfTheHeader::Declared, "declared: "),
        (OfTheHeader::InABlock, "in a block: "),
        (OfTheHeader::InAPattern, "in a pattern: "),
        (OfTheHeader::PassedOn, "passed on: "),
        (opened.iter().filter(|o| !o.lent).cloned())
        (self.0.get(l.0 as usize / 64)).is_some_and(|bits| bits >> (l.0 % 64) & 1 == 1)
        (self.applied).extend(takes.then_some((path, gives)));
        (self.around.as_ref()).is_some_and(|it| it.block_in(module) > 0)
        (self.around.as_ref()).map_or_else(mounted, |it| it.begins_a_path(word))
        (self.as_it_is(g)).is_some_and(|row| row.private && kept(row))
        (self.assumed).retain(|d, _| globals.def(antt_terms::syntax::DefId(*d)).is_some());
        (self.at(g) >= self.rows.len()).then(|| self.watch.get())
        (self.axioms).retain(|d| globals.def(antt_terms::syntax::DefId(*d)).is_some());
        (self.by_hole.get(&Some((hole.start, hole.end)))).is_some_and(|it| it.left_blank)
        (self.common.loads).fetch_add(1, std::sync::atomic::Ordering::AcqRel);
        (self.derived).retain(|(x, _), _| globals.data(DataId(*x)).is_some());
        (self.display.made_for(level)).or_else(|| self.display.a_hosts_own(level))
        (self.display.no_entry.iter())
        (self.entered[mark.entered..].iter()).for_each(|g| self.common.for_the_core.a_row_goes(*g));
        (self.first, &self.rows, &self.entered)
        (self.group_bound.iter()).any(|group| group.parts.contains(part))
        (self.group_bound.iter()).any(|group| so(&group.all))
        (self.header, self.home) = was;
        (self.header.clone(), self.home.clone())
        (self.home.a_block_keeps(whole)).then(|| antt_text::show::Spelling::OutOfReach([].into()))
        (self.kept_by_a_block(whole)).or_else(|| self.around.as_ref()?.way_to(whole))
        (self.kept_by_a_block(whole)).or_else(|| self.around_for(whole)?.way_to(whole))
        (self.kind, self.term, self.limit) == (other.kind, other.term, other.limit)
        (self.missed.borrow().as_ref()).is_some_and(|missed| !missed.is_empty())
        (self.rec).refused(hashes, &refused, before, |it| own.contains(&it));
        (self.rows.get_mut(at).and_then(RowCell::get_mut)).unwrap_or_else(|| {
        (self.rows_of_definitions.get(d.0))
        (self.rows_set_aside().chain(self.rows_on_shelves(shelf))).chain(here)
        (self.rows_walked_by_place).set(self.rows_walked_by_place.get() + self.rows.len() as u64);
        (self.rows_walked_by_place).set(self.rows_walked_by_place.get() + since.len() as u64);
        (self.surface.innermost_first_by_id().into_iter()).map(|(id, _)| id)
        (Self::WORDS.iter().find_map(asked)).expect("the last fits")
        (sets, homes)
        (since.iter())
        (std::iter::once(name).filter(brought))
        (ts, stack): (&Terms, antt_terms::StackBudget),
        )
        )
        )
        )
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
        )]
        *(self.memo_of(g).rhash.get())
        *all.unwrap_or_else(std::sync::PoisonError::into_inner)
        *at_others |= !those;
        *of == self.home.prefix && self.has_by_now(declared, name)
        *self.missed.borrow_mut() = Some(Vec::new());
        ..o.clone()
        .collect()
        .collect()
        .collect();
        .collect();
        .filter(|&l| l < scope.depth() && !scope.shown(l))
        .filter(|(_, _, slot)| slot.is_some_and(|slot| slot.0 == lvl))
        .filter(|_| slot.is_some_and(|slot| slot.1 == terms.name("_")))?;
        .filter_map(|&(id, name, _)| Some((id, display.written_by(id, name)?)))
        .filter_map(|(_, of)| Some((of.err()?.0, None)))
        .filter_map(|(at, of)| {
        .map(|l| l as usize)
        .max_by_key(|(nth, ..)| *nth)?;
        .place()
        .take_while(|_| who == Who::AReader)
        .then(|| skeleton.iter().enumerate().map(position).collect())
        // (`Rc::get_mut` refuses a link while a weak pointer names it. Each link freed here drops its own jump before the loop reaches
        // (`row_answers` held the scope name when the row came)
        // (`λ x y. t.f x y` is `t.f`)
        // (a barred word is the part of no operator, and `takes` adds none; a plain line of that word may stand from before)
        // (a function that is shown by the name which the text calls it by is in scope, though it cannot stand alone: `LiveBinder::applied_only`)
        // (a link that this chain alone owns gives up its own parent before it is let go, in place)
        // (a module's groups come one by one, each from its record: those that come in a row make one entry)
        // (also where no row was turned: the rows of a record that did not enter are rolled back by
        // (an id that no name has: `get` says so in words)
        // (both are asked: a promise hides the group's own item)
        // (caught inside the task: these are passes over terms that evaluate nothing, so nothing is left half done)
        // (first: another thread may open the module meanwhile)
        // (how each constructor in it prints is a recorded read, as for every term that a message shows)
        // (in its own turn only the later levels wait)
        // (never both: an entry that a plug-in fills inside a file's check does not tell the table of its modules)
        // (no parent, or one that something else holds too: the drop glue goes no further)
        // (no text writes a generated name, and it hides no written one of its spelling)
        // (no watch running, or an id that no name has, which `get` then refuses with a message)
        // (rows of one block mostly follow each other, and share its list)
        // (So too under an operator that is a variable: a record's earlier field, a clause's variable. It is asked whether the group's text binds the operator anywhere, so
        // (Such a print leaves out what no text can write. Two terms may differ in just that: "`c (wi pk)` versus `c (wi pk)`". So where two different terms of the refusal
        // (the directory is made of the rows and the kernel's declarations alone)
        // (the kernel hands over the names of a term's context and no types, so a function is known by its level and its name)
        // (to the end of a word)
        // (two rows can have one stable name: which came first is a number of this run)
        // (uncounted, and as a graph: a term in which solutions have been filled in can unfold to a far larger tree)
        // (what `crate::artifact::enter_tables` asks of a row whose item is there when the row comes)
        // (what the kernel is handed after a declaration's elaboration has the names of the declaration's own binders)
        // (what the printer leaves out of a metavariable's arguments needs no name)
        // (Where nothing binds `◌+`, antt reads `◌+ z` under `◌+◌` as a section of that operator, and says nothing of the word's scope.)
        // (whoever built the tree cites it by its `Var`, so nothing hides it)
        // (with its jump, as `Cx::step_defining` gives it one: a weak pointer to a link keeps `Rc::get_mut` from it)
        // A variable that the declaration's own text hides has no name where the refusal stands, so a term that shows one does not paste back. The refusal says so, as one of
        // each lose something, every term of it is written in full.)
        // the answer may be yes where that binder is not in view, which costs a variable that no text can write a prime.)
        // the elaborator's does.
        // the link that the jump names; this step's jump would live until after the loop, so it goes first.)
        // then, and what they had written here is not)
        [true, false, false] => Some(OnlyLines::Lines),
        [true, true, false] => Some(OnlyLines::LinesIntoASubtypeWithNoFaces),
        [value, written]: [TmId; 2],
        ];
        _ => "",
        _ => bare(name),
        _ => None,
        _ => None,
        after.then(|| format!("{name}◌")),
        all
        all
        all
        all.came.push(Default::default());
        all.came.truncate(kept);
        all.data_dir
        all.entered.push(g);
        all.entered_as = list;
        all.in_blocks
        all.memo.push(RowMemo::default());
        all.memo.truncate(kept);
        all.reverse();
        all.rows.push(RowCell::new());
        all.rows.truncate(kept);
        all: Vec<SetEntry>,
        answer
        antt_text::copy::ByLevel {
        antt_tree::rows::Block::lines_may_give(blocks.iter().map(crate::trees::rows::block))
        arguments: usize,
        assert!(
        assert!(
        assert!(
        assert!(
        assert!(!s.has(Lvl(0)) && s.add(Lvl(70)) && !s.add(Lvl(70)) && s.add(Lvl(0)));
        assert!(kept.is_ok(), "said when the row comes, before anybody asks");
        assert!(s.add(Lvl(63)) && s.add(Lvl(64)) && s.add(Lvl(1_000_000)));
        assert!(size <= 136, "a step of a context is {size} bytes");
        assert_eq!(
        assert_eq!(
        assert_eq!(
        assert_eq!(cell.kernel, KernelRef::Waiting(n), "a row is settled once");
        assert_eq!(copy.kernel, KernelRef::Waiting(n), "a row is settled once");
        assert_eq!(def.name, self.waiting(n).name, "found by this name");
        assert_eq!(has(&s), [true, false, true, true, true, false, true, false]);
        assert_eq!(kept.in_order(), [Lvl(5), Lvl(2)]);
        assert_eq!(l.in_order(), [Lvl(5), Lvl(2), Lvl(1)]);
        assert_eq!(l.in_order().len(), 1_000_003);
        At {
        At::place(Span::at(0))
        at_sight: &TypesAtSight,
        before
        before.then(|| format!("◌{name}")),
        beside: &[],
        best.filter(|_| self.header.of == self.home.prefix)
        blank_at: &dyn Fn(Lvl) -> Option<Span>,
        blank_that_binds(&self.surface, &self.display, terms, lvl)
        blocks: &[(BlockId, u32, u32)],
        BodiesRead(std::sync::Arc::new(std::sync::Mutex::new(held)))
        both
        both.note(trace);
        bound: &[],
        bound_in_the_group: bound(&o.name),
        Box::new(move |item| {
        brought.cloned().chain(own).collect()
        by_module.into_iter().map(line).collect()
        ByPlace(at)
        ByPlace::of_rows(filled.filter(|g| g.site.file == file))
        ByPlace::of_rows(rows.filter(|g| g.site.file == file))
        cell.kernel = kernel;
        clippy::disallowed_fields,
        clippy::disallowed_fields,
        clippy::disallowed_fields,
        clippy::disallowed_fields,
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
        clippy::disallowed_methods,
        clippy::disallowed_methods,
        clippy::disallowed_methods,
        clippy::disallowed_methods,
        clippy::disallowed_methods,
        clippy::disallowed_methods,
        code: std::sync::Arc<dyn crate::tactic::Tactic>,
        cof = text.trim_end_matches(' ');
        const LINKS: usize = 1_000_000;
        ContextNames {
        copy.kernel = kernel;
        crate::hash::fit(&mut row.determined);
        crate::incr::row::Row::of(self).opens_by()
        crate::matter::Outstanding::WhatMeetsABoundary,
        d: DefId,
        d: Option<DefId>,
        debug_assert!(self.agree(&term, names, floor, t));
        debug_assert_eq!(
        Deciding::Printing(Box::new(f))
        Deciding::PrintingTypes(f)
        Denied(refused)
        depth: u32,
        depth: u32,
        derived::free_levels_once_shown(ts, &mut walked, t, depth, &left_out, &mut |l| {
        emptied
        end: start + 1,
        entry: crate::scope::GlobalEntry,
        f()
        f.write_str(&self.0)
        false => ", which is what a line gets once others have been too large",
        Few((!all.is_empty()).then(|| Box::new(all)))
        Few(None)
        fields.push(field);
        file: crate::scope::FileId,
        file: crate::scope::FileId,
        floor: usize,
        floor: usize,
        for &(l, whole) in self.display.wholes.iter().filter(|it| it.0.0 < depth) {
        for &set in sets {
        for ((part, short), full) in (refused.parts().iter())
        for ((record, k), g) in self.parts().flat_map(|part| part.fields.sorted()) {
        for (_, slot) in self.surface.innermost_first_by_id() {
        for (d, (module, declared)) in self.all_assumed() {
        for (d, _) in self.all_assumed().filter(|(d, _)| self.is_an_axiom(**d)) {
        for (g, row) in self.rows() {
        for (k, pair) in self.pairs.iter().enumerate() {
        for (module, row) in rows.filter(|it| antt_text::atoms::has_a_hole(&it.1.spelling)) {
        for (name, path) in of {
        for (nth, id, slot) in reach.surface.numbered() {
        for (part, printed) in refused.parts().iter().zip(said.as_slice()) {
        for (to, more) in self.0.iter_mut().zip(other.0) {
        for a in arguments.into_iter().rev() {
        for g in all.entered.drain(mark.entered..) {
        for g in clauses.iter().flat_map(|c| &c.where_) {
        for g in rows {
        for item in items {
        for k in mark.entered..self.entered.len() {
        for name in names {
        for name in names {
        for nth in 0..self.patterns.len() {
        for one in more.0.into_iter().flat_map(|all| *all) {
        for one in more.0.into_iter().flat_map(|all| *all) {
        for pair in &self.pairs {
        for read in &trace.reads[from..] {
        for side in jobs.iter_mut().filter_map(|job| job.side.as_mut()) {
        format!(
        format!("deciding {question}")
        format!("{}{word}", before.expect("each has its words").1)
        ForTheCache(antt_text::digest::Digests::with_bound_names())
        found
        found.into()
        found.push(d);
        found[0] |= from_i;
        free
        freed.expect("a thread").join().expect("no panic");
        FREEING.with(|f| f.set((f.get().0 + 1, f.get().1.max(f.get().0 + 1))));
        FREEING.with(|f| f.set((f.get().0 - 1, f.get().1)));
        g
        given > 0 && Self::lines_may_give(blocks).any(|it| it.0 as usize == given)
        Global {
        globals.set_unfold_rank(n.first + (u128::from(n.place) << 32) + PROMISED + which);
        globals.set_unfold_rank(next);
        globals: &'a Globals,
        globals: &Globals,
        globals: &Globals,
        globals: &Globals,
        globals: &Globals,
        globals: &Globals,
        globals: &Globals,
        globals: &Globals,
        globals: &mut Globals,
        globals: &mut Globals,
        has
        hidden: impl Fn(&str) -> bool,
        holders.iter().any(|it| it == holder).then_some(way)
        hole: Option<Span>,
        home == own_prefix || (!home.is_empty() && own_prefix.starts_with(home))
        home: &Option<std::sync::Arc<str>>,
        home: &str,
        HoverRoom {
        id.nameable().then_some(name)
        identity: String,
        if !has {
        if !met.insert(t) {
        if !run.is_empty() {
        if !seen.insert(t) {
        if !self.is_settled(path) {
        if !self.whole_under.contains_key(&under) {
        if !taken && shut.is_some() {
        if &*s == "_" || !seen.insert(s) {
        if (0..fields).any(|i| self.field((r, i)).is_none()) {
        if (self.parent.as_ref()).is_some_and(|parent| Rc::strong_count(parent) == 1) {
        if antt_text::show::first_name(whole) == crate::session::PRIM_MODULE_NAME {
        if arguments.is_empty() || !matches!(ts.get(head), Tm::Meta(_)) {
        if around.files_may_tell(whole) {
        if at >= self.rows.len() {
        if bound == 0 {
        if by_its_var {
        if cell.axiom && !def.body.is_assumed() {
        if def.body.is_assumed() {
        if free {
        if let (Part::Clipped(..), Some(whole)) = (part, part.quoted_whole()) {
        if let GlobalKind::Field { record, index, .. } = kind
        if let KernelRef::Waiting(n) = row.kernel {
        if let Some(&answer) = known.borrow().get(name) {
        if let Some((id, _)) = found {
        if let Some((k, open)) = whole {
        if let Some(covered) = &place.covered {
        if let Some(f) = function.filter(|f| matches!(ts.get(*f), Tm::Proj(..)) && may_be(ts, *f))
        if let Some(guest) = &self.guest {
        if let Some(item) = item {
        if let Some(item) = kernel.key().filter(|_| in_a_block) {
        if let Some(item) = was.key() {
        if let Some(kept) = known(g) {
        if let Some(last) = last.filter(|last| last.module == row.module) {
        if let Some(module) = self.shut_owner(whole) {
        if let Some(mut n) = self.numbers.get() {
        if let Some(mut n) = self.numbers.get() {
        if let Some(q) = &self.question
        if let Some(shelf) = self.common.shelf(g) {
        if let Some(taken) = self.lines.get(name) {
        if let Tm::SubTy(_, phi, _) = ts.get(t) {
        if let Tm::Var(x) = ts.get(t)
        if matches!(lhs, "0" | "1") && !matches!(rhs, "0" | "1") {
        if noted != watch {
        if out[l.0 as usize].is_none() && !display.hidden.has(l) {
        if ready {
        if sealed != (def.body == DefBody::Sealed) {
        if self.barred.contains(word) {
        if self.declared_here.0 != self.home.prefix {
        if self.has(l) {
        if self.is_a_call || matches!(ts.get(self.value), Tm::Var(_)) {
        if self.opened.0 != self.home.prefix {
        if self.patterns.is_empty() {
        if self.sections_places.has(level) {
        if shown.0.contains("‹hidden›") {
        if taken {
        if toks[k + 1] != "=" {
        impl Drop for PutBack<'_> {
        imports: impl Iterator<Item = &'m str>,
        in_parts.chain(self.rows_off_the_shelves()).copied()
        index: &crate::incr::NameIndex,
        is_a_call: bool,
        item: antt_text::copy::Referent,
        item: antt_text::copy::Referent,
        item: antt_text::copy::Referent,
        k += 3;
        KernelRef::Waiting(self.common.waiting.numbered(parts::Waits::new(waiting)) as u32)
        known(g).expect("worked out above")
        known.borrow_mut().insert(name.into(), answer);
        l.extend(vec![]);
        l.extend(vec![Lvl(1)]);
        l.extend(vec![Lvl(5), Lvl(2)]);
        let (_, field, nameable) =
        let (_, gives, at_others) = self.levels.iter_mut().find(|it| it.0 == path)?;
        let (_, plain) = globals.def(d)?.name.rsplit_once('.')?;
        let (admitted, refused) = *self.0.get(&place)?.get(name)?;
        let (d, sort) = (
        let (first, kept) = (all.first, mark.rows - all.first as usize);
        let (g, declared) = self.row_that_names(globals, item, whole)?;
        let (head, parts) = head_variable(self.ts, node)?;
        let (header, here) = (&*self.header, self.header.of == self.home.prefix);
        let (in_a_block, axiom, name) = (
        let (index, _) = path_from_a_variable(ts, self.written)?;
        let (kernel, def) = (
        let (kind, id) = parts::kind_and_id(item);
        let (mut body, mut bound) = (value, 0);
        let (mut from, mut to) = (0, self.claimed.len());
        let (mut met, mut sets, mut homes) = (Set::new(), Vec::new(), Vec::new());
        let (mut runs, mut at) = (Vec::new(), self);
        let (mut whole, mut patterns) = (Vec::new(), Vec::new());
        let (now, all): (_, &mut Shared) = (self.stamp(), self);
        let (now, all): (_, &mut Shared) = (self.stamp(), self);
        let (now, at) = (self.stamp(), self.at(g));
        let (now, at) = (self.stamp(), self.at(row));
        let (now, loaded) = (self.stamp(), self.is_loading);
        let (of, declared) = &self.declared_here;
        let (of, spellings) = (&self.header.of, &self.header.says.spellings);
        let (options, set) = (code.options(), code.its_own_set());
        let (over, variables) = &names.variables;
        let (part, at) = self.part(g);
        let (path, gives) = (format!("{module}.{rest}"), (levels.into(), module.len()));
        let (rest, last) = match ts.get(phi) {
        let (stands, becomes, remedy) = (self.stands, self.becomes, self.remedy);
        let (ts, mut head, mut arguments) = (self.ts, node, Vec::new());
        let _put_back = PutBack(self, self.watch.replace(watch));
        let a_member = |item: &str| {
        let all = &self.header.says.passed_on;
        let all = self.common.fixities.read();
        let all = std::sync::Arc::clone(&self.common);
        let all: &mut Shared = self;
        let all: &mut Shared = self;
        let all: &mut Shared = self;
        let all: &mut Shared = self;
        let all: &mut Shared = self;
        let all: Vec<Derived> = (plain.into_iter())
        let among = |sorted: &[String]| (sorted.binary_search_by(|s| s.as_str().cmp(word))).is_ok();
        let answer = ask(name);
        let antt_text::show::Spelling::Through(way) = self.around_for(whole)?.way_to(whole)? else {
        let around = self.around.as_ref()?;
        let around = self.guest.as_ref()?.around.numbered();
        let as_it_was = |it: &Claimed| it.is.is_none() && self.display.hidden.has(level);
        let asked = |&(of, before)| Some((of, read.strip_prefix(before)?));
        let asked = |it: &around::Around| it.as_asked(whole, |it| a_member(it) == Some(true));
        let at = all.binary_search_by(|it| it.0.as_str().cmp(whole)).ok();
        let at = self.at(g);
        let at = self.at(g);
        let at = self.at(g);
        let atoms = antt_text::atoms::atoms;
        let before = (self.header_rebound.len(), self.group_bound.len());
        let before = parts::definitions(own).filter_map(|d| Some(&globals.def(d)?.trace));
        let before = Self::WORDS.iter().find(|it| it.0 == self);
        let begins = ((self.over + under).checked_sub(1 + head)?, parts);
        let best = ways.min_by_key(|it| antt_text::show::Ways::rank(it));
        let both = self.and_what_comes();
        let brings =
        let brought = self.header.patterns.iter().filter(free);
        let brought = self.header.says.spellings.iter();
        let brought = |word: &&str| {
        let by_its_var = who == Who::ItsBuilder && id.is_generated();
        let by_need = self.by_need_if_any()?;
        let cell = match &mut anew {
        let close = &toks[k + 2][rhs.len()..];
        let copied = antt_terms::store::catch_resource_limit(|| {
        let copier = || {
        let counts = |l| unwritable.get(l) == Some(&true);
        let d = d.filter(|_| !matches!(kind, Field { .. } | Record));
        let decl = globals.data(sort.data)?;
        let declared =
        let declared = self.declare(
        let declared = self.declare_aligned(g);
        let declared = |among: &hand::Since, word: &str| {
        let def_name = |d: u32| (globals.def(DefId(d))).map_or("?".into(), |d| d.name.to_string());
        let depth = levels.len() as u32;
        let depth = self.names.names.len() as u32;
        let digest = self.trees.term(node);
        let dot = |block| if block { "." } else { "" };
        let emptied = self.roll_back(mark);
        let faces = (self.faces.iter())
        let fields = globals.record(r).expect("it has just come in").fields.len() as u32;
        let filled = self.rows[at].set(row);
        let filled = since.iter().filter_map(|g| self.as_it_is(*g));
        let first = imports.filter_map(|import| nodes.of(import)).collect();
        let first = p.jump.as_ref().and_then(std::rc::Weak::upgrade);
        let found = self.rows().find(|(_, g)| wanted(g));
        let found: Vec<NotInScope> = (shown.into_iter())
        let free =
        let free = atoms(name).all(|part| {
        let free = self.applied.get(&path).is_none_or(|it| *it == gives);
        let freed = on_a_small_stack.spawn(move || {
        let from = list.0;
        let function = (0..bound).try_fold(body, |applied, k| match ts.get(applied) {
        let further = self.over - self.shared + under;
        let g = declared.0;
        let g = scope.push(entry);
        let g = waits.it.row;
        let given = passes.levels().len();
        let had = all.rows.len();
        let has =
        let has = self.lines.keys().any(brings);
        let has = |wholes: &PassedOn| {
        let hashes = self.table.hashes(globals);
        let held = (0, self.list().1.clone());
        let here = ((self.first..).map(GlobalId).zip(&self.rows))
        let here = |of: &std::sync::Arc<str>| *of == self.home.prefix;
        let hidden: String = (hidden.iter())
        let holder = way.rsplit_once('.')?.0;
        let holders = self.around.as_ref()?.give_its_levels(whole);
        let hole = hole.map(|at| (at.start, at.end));
        let holed = has_a_hole(name);
        let in_full = said_by_the_kernel(&refused, &seen, written, |t| t, &[]);
        let in_hand =
        let in_parts = self.parts().flat_map(|part| &part.entered);
        let item = self.by_need_if_any().and_then(|it| it.named(whole));
        let kept = l.clone();
        let kept = s.clone();
        let kept = self.memo_of(g).rhash.set(hash);
        let kept = |row: &Global| self.keeps_from_here(declared, &row.name, row.kind);
        let kernel = crate::artifact::member_that_came(globals, self, row, module)?;
        let KernelRef::Record(r) = self.whether_it_waits_or_not(*row).kernel else {
        let kind = copy.kind;
        let kind = GlobalKind::Tactic(code.shapes(), crate::tactic::Besides { options, set });
        let kind = self.whether_it_waits_or_not(self.waiting(n).row).kind;
        let known = antt_text::copy::ByLevel {
        let known = |x: GlobalId| self.memo_of(x).rhash.get().copied();
        let l = lvl.0 as usize;
        let last = (self.entered.last()).and_then(|last| self.rows.get(self.at(*last))?.get());
        let last = (self.log.last_load).filter(|n| loads.get(*n).is_some_and(|it| **it == *module));
        let last = self.claims(level).next()?;
        let later = |names| Later {
        let left_out = |l: u32| !scope.writable(l as usize);
        let len = |l: &Option<Rc<Lin>>| l.as_ref().map_or(0, |l| l.len);
        let level = |shown: &str| {
        let lhs = toks[k].trim_start_matches(['(', '[']);
        let line = |((path, levels), names): ((&str, Option<&str>), _)| {
        let line = |it: &&(BlockId, u32, u32)| it.0.module == crate::scope::ModuleId::OF_THE_LINE;
        let lines = (self.lines.iter().zip(&shown.context).enumerate())
        let list = self.common.a_list_of_fills();
        let loads = &self.common.on_trust;
        let memo = self.memo_of(g);
        let module = (waits.it.name.strip_suffix(&*copy.name)).and_then(|it| it.strip_suffix('.'));
        let module = declared.strip_suffix(own)?.strip_suffix('.')?;
        let module = module.expect("held when the row came");
        let more = says.passed_on_by.iter().filter(|it| has(&it.1));
        let mounted = || self.home.mounts.first_names().contains(word);
        let moved = self.ts.rebuild_free_vars(t, &mut |ts, _, i, bound| {
        let moved = self.ts.rebuild_free_vars(t, &mut |ts, _, i, under| {
        let moved = |t: TmId, open: u32| {
        let mut all = self.definitions(depth);
        let mut all = vec![None; depth as usize];
        let mut all = Vec::from_iter(slots.into_iter().filter_map(part));
        let mut anew = (self.at(row) >= self.rows.len())
        let mut at = newest;
        let mut at: Map<Span, Map<String, (KernelRef, bool)>> = Map::default();
        let mut by_module = std::collections::BTreeMap::<_, Vec<String>>::new();
        let mut copy = Box::new(self.whether_it_waits_or_not(g).clone());
        let mut emptied = Vec::new();
        let mut end = reached.len().min(BEGINNING_SHOWN);
        let mut from_i = false;
        let mut given = vec![None; open as usize];
        let mut had = at_sight.clone();
        let mut hidden: Vec<(std::sync::Arc<str>, std::sync::Arc<str>)> = Vec::new();
        let mut its = (around.into_iter())
        let mut l = LevelList::default();
        let mut left = depth as usize;
        let mut left: std::collections::BTreeMap<String, Vec<String>> = Default::default();
        let mut list = self.list();
        let mut losing: Vec<TmId> = Vec::new();
        let mut missed = self.missed.borrow_mut().take().unwrap_or_default();
        let mut newest_first = Vec::with_capacity(left);
        let mut next = self.0.take();
        let mut next = self.parent.take();
        let mut opened: crate::hash::Set<GlobalId> = crate::hash::Set::new();
        let mut others = WrittenNow::over(self.depth);
        let mut put = |kind: &str, name: &str, what: String| {
        let mut putting = Putting {
        let mut s = LevelSet::default();
        let mut shown = self.text_and_names(scope, depth, t, &[]);
        let mut spine = head;
        let mut taken = false;
        let mut there = WrittenNow::over(depth);
        let mut todo = vec![(value, node, 0)];
        let mut todo = vec![g];
        let mut value = what_it_projects(ts, s, same, fill, may_be, value).unwrap_or(value);
        let n = self.numbers.get().expect("a module is in hand");
        let n = self.numbers.get()?;
        let name = &globals.def(d)?.name;
        let name = &self.memo_of(g).name;
        let name = path.rsplit('.').next().unwrap_or(path);
        let name = path.rsplit('.').next().unwrap_or(path);
        let named = |g: GlobalId| self.stable_name(globals, g);
        let names = own.chain(brought.map(|it| (it.clone(), false, false)));
        let names = shown.names();
        let names = Some(names).filter(|it| !it.is_empty());
        let newest = (self.display.claims(Lvl(u32::MAX))).find(|it| it.name == name);
        let newest = self.claims(depth).find(|it| it.name == name);
        let next = 1 + taken.max().unwrap_or(0);
        let next = n.first + (u128::from(n.place) << 32) + n.counted + since as u128;
        let nodes = std::sync::Arc::clone(self.modules_of_an_entry.as_ref()?);
        let noted = match self.noted.get(self.at(g)) {
        let number = last.unwrap_or_else(|| loads.numbered(module.into()));
        let number = self.common.load_that_brought[kind].get(id)?;
        let number = self.common.tactics.0.numbered((code, identity));
        let number = u32::try_from(number).expect("fewer tactics than that");
        let of = &self.by_hole.entry(hole).or_default().lines;
        let of_it = |it: &NfSide| {
        let on_a_small_stack = std::thread::Builder::new().stack_size(64 << 10);
        let open = &toks[k][..toks[k].len() - lhs.len()];
        let other = |item: KernelRef| self.listed_by_now(self.row_of_another_item(item.key()?)?);
        let outside = || self.home.short(whole) == whole || self.home.a_block_keeps(whole);
        let over = |parent: Option<Rc<Lin>>| Lin {
        let own = (all.iter()).map(|(_, it, of)| (format!("{it}{}", dot(of.0)), of.1, of.2));
        let own = declared.filter_map(|name| {
        let own = globals.tail();
        let own = in_its_block(&row.name, row.kind);
        let owner = match copy.kind {
        let p = parent?;
        let part = |(_, slot): (_, Option<(Lvl, Name, Option<TmId>)>)| {
        let Part::Term(copy) = text else {
        let plain = [
        let question = match self {
        let reach = |t: TmId| {
        let reached = text.split(mark).next().unwrap_or("").trim_end();
        let refused = Denied::from(refused);
        let reqs: Vec<(usize, TmId)> = terms.iter().map(|&t| (depth as usize, t)).collect();
        let rhs = toks[k + 2].trim_end_matches([')', ']']);
        let row = (&*copy, &copy.name[owner..]);
        let row = row.get()?;
        let row = self.as_it_is(g)?;
        let row = self.whether_it_waits_or_not(g);
        let row = |con: u32| {
        let row_and_length = move |item| match (self.row_of_item(item), item) {
        let rows = &all.rows;
        let rows = self.rows_with(Some(file)).map(|(_, g)| g);
        let rows = tables.flat_map(|t| t.names.not_on_a_shelf().iter().map(|it| (&t.module, it)));
        let s = terms.name_str(name);
        let said = match losing.len() {
        let said = said_by_the_kernel(&refused, &seen, copier, |t| t, &[]);
        let said = std::cell::LazyCell::new(|| what_it_quotes(e));
        let same = self.whole_under[&under].get(&digest).into_iter().flatten();
        let same = |a: &Said, b: &Said| match (a, b) {
        let says = &self.header.says;
        let second =
        let seen = seen::Seen::new(self.table, globals, self.rec);
        let SetFor {
        let shared = shared.min(self.depth);
        let Shared {
        let shown = &self.shown;
        let shown = antt_text::show::variables_shown(antt_text::show::Syntax::Surface, copy);
        let shown = match part {
        let shut = self.shut_owner(name);
        let since = match n.upto {
        let since = self.entered_since(mark);
        let since = self.entered_since(mark);
        let size = std::mem::size_of::<Lin>();
        let size = termmap::size_at_most(self.ts, t, self.left);
        let size = termmap::size_at_most(ts, t, largest).unwrap_or(largest);
        let slots = self.surface.innermost_first_by_id();
        let Some((g, declared)) = self.row_that_names(globals, item, whole) else {
        let Some((l, name, _)) = slot else {
        let Some(d) = d else {
        let Some(largest) = self.pairs.iter().map(|pair| pair.size).max() else {
        let Some(name) = written.filter(|_| l.0 < n) else {
        let Some(rest) = rest else { break };
        let Some(row) = self.rows.get(self.at(g)) else {
        let sort = self.sort_that_derived(globals, d)?;
        let stays =
        let stays = |at: usize| at >= had || rows.get(at).is_some_and(|c| c.get().is_some());
        let Table {
        let tables = std::iter::once(made).chain(made.blocks().map(|it| &**it.0));
        let tails =
        let taken = (before.iter()).filter_map(|job| job.side.as_ref()?.of_a_later_refusal);
        let taken = self.the_kernel_had(globals, name)
        let taken = |name: &str| has_a_constructor_named(decl, sort.sort, name);
        let takes = free && self.now().takes(&path);
        let telescopes = by_level(in_hand.map(|(lvl, _, telescope)| (*lvl, telescope.clone())));
        let term = (self.copier).term_under(names, floor, hidden, written, t);
        let term = as_shown(shown.term());
        let text = |part: &Part| crate::message::antt_syntax::parts(std::slice::from_ref(part));
        let there = |n| Numbers {
        let those = gives.as_deref()? == met.unwrap_or_default();
        let Tm::CofSym(d) = ts.get(last) else {
        let told = |of: Of| {
        let ts = self.ts;
        let twice = self.levels.iter_mut().skip(from).filter(|it| it.2);
        let two = word.split_once(' ').unwrap_or((word, ""));
        let uncopied = |node: &_| match node {
        let uncounted = &mut termmap::Uncounted::in_a_task(self.stack);
        let uncounted = &mut termmap::Uncounted::in_a_task(self.stack);
        let upto = self.items_so_far(globals);
        let value = fill(s, value);
        let Waiting { row, name, .. } = self.waiting(n);
        let Waiting { row, sealed, .. } = *self.waiting(n);
        let waits = all.waits(n);
        let watch = self.watch.get();
        let watch = self.watch.get();
        let ways = (at.map(|at| &*all[at].1).into_iter()).chain(more.map(|it| &*it.0));
        let whole = same.copied().find(|(k, _)| !self.inside.contains(k));
        let why = match &self.assumed {
        let word =
        let word = l.0 as usize / 64;
        let written = match who {
        let written = || copier().writing_what_the_text_hides();
        LineSymbols((Vec::from_iter(symbols), Default::default()).into())
        list.0 = trace.reads.len();
        list.resize(list.len().max(l + 1), None);
        list[l] = telescope;
        loop {
        lvl: Lvl,
        made_for: &dyn Fn(Lvl) -> Option<MadeFor>,
        mark: RowMark,
        mark: RowMark,
        mark: RowMark,
        match &mut *self.missed.borrow_mut() {
        match &self.reach {
        match (&self.around, &self.modules_of_an_entry) {
        match (self.row_of_item(item), item) {
        match anew {
        match copied {
        match end < reached.len() {
        match item {
        match kernel.key() {
        match of {
        match p.len - len(&first) == len(&first) - len(&second) {
        match self {
        match self {
        match self {
        match self.1.as_deref() {
        match self.cut.is_none() && self.promised == 0 {
        match self.is_a_walks {
        match ts.get(t) {
        match ts.get(value) {
        Members(all, names.map(|it| later(it).into()))
        Members(all, None)
        mentioned: &[usize],
        mentioned: &[usize],
        missed
        missed.dedup();
        missed.sort_unstable();
        missed: &std::sync::Arc<std::sync::atomic::AtomicBool>,
        module: &str,
        move |_| holed
        moved.ok()
        moved.ok()
        n: u32,
        name.rmatch_indices('.').find_map(|(dot, _)| {
        name: &str,
        name: &str,
        name: Name,
        names: &mut antt_text::print::Names,
        names: &mut antt_text::print::Names,
        names: Vec<(usize, String, usize)>,
        newest.is_some_and(|it| it.is_for_another_than(level) && !as_it_was(&it))
        newest.is_some_and(|it| it.is_for_another_than(level))
        newest_first.reverse();
        nodes += 1;
        None
        None => (noted, through_every_binder + 1, differing),
        None => Err(()),
        None => Position::Explicit,
        None => {
        note(g);
        note(g);
        note(sort.data);
        note: impl Fn(GlobalId) + 'a,
        note: impl FnOnce(DataId),
        note: impl FnOnce(GlobalId),
        note: impl FnOnce(GlobalId),
        numbering: Option<antt_text::binary::Numbering>,
        Ok(())
        Ok(())
        Ok(())
        Ok(())
        open: u32,
        others
        others.pairs.extend(self.pairs.iter().filter(stays));
        over: u32,
        part.memo.get(at).unwrap_or_else(|| {
        parts += 1;
        passes.text(&|row| self.stable_name(globals, GlobalId(row)).to_string())
        Pens {
        Phase::Clauses,
        Phase::Confirmation,
        Phase::Signature,
        Phase::Terms,
        Phase::Unification,
        Phase::Zonking,
        phi = rest;
        Place {
        PrintingAGoal(self)
        putting.put(t, 0)
        readings.push((self.run, it));
        readings.retain(|(run, _)| {
        reason = "a definition's name goes with which item it is, and the data type that is found by it is checked to list the definition: so the answer hangs on `d` alone"
        reason = "for the words of a refusal of a missing case, which no record keeps, and a line only while all that its module reaches is unchanged"
        reason = "it asks what the kernel still holds once a group's admission has ended: no group's record rests on the answer"
        reason = "it copies what the table holds; whoever goes by a copy lists that (OfTheHeader::AFixity)"
        reason = "it is a datum of a refusal or a goal, which the report shows with it; no word and no verdict goes by it"
        reason = "it moves what the table holds of a module, and reads nothing"
        reason = "it moves what the table holds of a module, and reads nothing"
        reason = "said_by_the_kernel calls Seen::printed beside each copy; the other reads are of the group's own items, for their traces"
        reason = "the cache's own code: it holds an item that has just been loaded to the row that stands for it"
        reason = "the raw question: whoever asks lists it with its answer (Recorder::name_taken), or holds a read to it"
        reason = "the table's own code, asked after the end of a check, by a test"
        reason = "the table's own code: a definition's name goes with which item it is, and the caller records the read of the declaration"
        reason = "the table's own code: it copies what it holds, and nothing is learned"
        reason = "the table's own code: the data type's name is fixed by which item this is, and whoever looks at the row that is handed out records that"
        reason = "whether an item is a member of a type goes with which item it is, and the type is there before it"
        reason = "which of the ids that the module in hand has spent hold a definition: a count"
        reason = "whoever writes a name behind it lists that with its answer (Recorder::written)"
        reason = "whoever writes a name by these ways lists that with its answer (Recorder::written)"
        Refusal {
        Rendered {
        return None;
        return None;
        return Some(*at);
        return true;
        return true;
        row
        RowMark {
        runs.into_iter().rev().flatten().copied().collect()
        s: antt_terms::syntax::SortRef,
        Said(text, false)
        scope.show_at(
        scope.show_prefixes(&self.copier, &reqs, mentioned, |names, floor, beside, t| {
        scope.swap_records(&mut had);
        scope.swap_records(&mut had);
        scope: &mut crate::live_scope::LiveScope<'_>,
        scope: &mut crate::live_scope::LiveScope<'_>,
        scope: &mut crate::live_scope::LiveScope<'_>,
        scope: &mut crate::scope::GlobalTable,
        scope: &mut crate::scope::GlobalTable,
        scope: &mut crate::scope::GlobalTable,
        seen.header_says(OfTheHeader::InAPattern, word) | own_item_named(seen, word)
        seen.printed(shown.term());
        self.0
        self.0
        self.0.1.get_or_init(|| {
        self.0.as_deref().map_or(&[], Vec::as_slice)
        self.0.get_or_insert_default().push(one);
        self.0.set(word, self.0[word] | 1 << (l.0 % 64));
        self.0.supposed().now = None;
        self.1
        self.around = around;
        self.around.as_ref().map_or(whole.into(), asked)
        self.around_for(whole)?.passed_on_by(whole)
        self.blocks.first().filter(line).map_or(0, |it| it.1)
        self.blocks.iter().map(|b| b.2).sum()
        self.bound.set(self.before);
        self.by_hole.entry(self.now).or_default()
        self.came.swap(a, b);
        self.charge(t)?;
        self.common
        self.common.digests.0.ahead(globals)
        self.common.digests.0.of(globals)
        self.common.for_the_core.a_row_goes(g);
        self.common.on_trust.get(number as usize).map(|it| &**it)
        self.common.share(&mut row.telescope);
        self.common.waiting.len()
        self.cut_short |= size.is_none();
        self.data_sigs.retain(|x, _| globals.data(*x).is_some());
        self.declare_aligned(g)
        self.declared_here = declared_here;
        self.declared_parts = declared_parts;
        self.display.guest.as_ref().map(|it| it.is)
        self.display.matched.has(level) || self.is_an_unnamed_hypothesis(level)
        self.display.unnamed.has(level)
        self.enter_row(
        self.fields.retain(|(r, _), _| globals.record(*r).is_some());
        self.fill(declared, row)
        self.fill(declared, row);
        self.filled(g).unwrap_or_else(|| {
        self.first as usize + self.rows.len()
        self.go_to_place(globals, self.place() + 1);
        self.group_bound.push(std::sync::Arc::new(GroupBinds {
        self.group_bound.truncate(before.1);
        self.has_the_hash_that_was_stated(globals, *row);
        self.has_the_hash_that_was_stated(globals, row);
        self.header = header;
        self.header = std::sync::Arc::new(Header {
        self.header_rebound.extend_from_slice(brought);
        self.header_rebound.truncate(before.0);
        self.home = home;
        self.home.openers = says.openers.as_slice().into();
        self.home.ways = self.home.ways.less(&|first| self.declares_by_now(first));
        self.home.ways.among_blocks(names.collect());
        self.home.ways.stand_in(&place.within);
        self.if_found().unwrap_or_else(|later| {
        self.implicits_shown = implicits_shown;
        self.is != Some(level) && self.is != Claimed::NOT_KNOWN
        self.jump = None;
        self.left -= size.unwrap_or(self.left);
        self.left = self.left.checked_sub(open as usize)?;
        self.left.load(std::sync::atomic::Ordering::Relaxed)
        self.left.store(bytes, std::sync::atomic::Ordering::Relaxed);
        self.levels.iter().any(|it| it.0 == path)
        self.levels.len()
        self.list().1.contains(&d)
        self.listed_by_now(self.in_a_block(item.key()?)?)
        self.lists_the_row_of(g, kernel, !copy.module.blocks.is_empty());
        self.lists_the_row_of(g, row.kernel, !row.module.blocks.is_empty());
        self.lists_the_row_of(row, kernel, in_a_block);
        self.log.last_load = Some(number);
        self.looks_at(g);
        self.looks_at(g);
        self.map(|(l, name, _)| (l.0, name))
        self.memo.swap(a, b);
        self.memo[at] = RowMemo::default();
        self.modules_of_an_entry = Some(modules);
        self.native_warnings.extend(warnings);
        self.note(g, std::panic::Location::caller());
        self.noted.push(Default::default());
        self.noted.swap(a, b);
        self.noted.truncate(kept);
        self.noted[at].set(0);
        self.now().lines.get(name).filter(|it| *it == path)?;
        self.now.is_some()
        self.number_the_next(globals);
        self.number_the_next(globals);
        self.numbers.get().is_some()
        self.numbers.get().map_or(0, |n| n.place)
        self.numbers.set(numbering.map(|n| Numbers {
        self.numbers.set(self.numbers.get().map(there));
        self.numbers.set(Some(Numbers {
        self.opened = opened;
        self.opened.0 == self.home.prefix && self.has_by_now(&self.opened.1, name)
        self.opened.0 == self.home.prefix && self.has_by_now(&self.opened.2, name)
        self.openers.dedup();
        self.openers.sort();
        self.pairs.last_mut().expect("just noted")
        self.pairs.push(WrittenPair {
        self.passed_on.sort();
        self.put_sharing(by, over, over, t)
        self.reach = reach;
        self.row_mut(g).name = name;
        self.rows
        self.rows.swap(a, b);
        self.rows_watched_aside();
        self.rows_with(None)
        self.spellings.dedup();
        self.spellings.sort();
        self.supposed().now = Some((hole.start, hole.end));
        self.supposed.borrow_mut()
        self.taken_from.sort();
        self.the_group_binds(|all| all.names.contains(spelling))
        self.unwatched(|| self.get(g).kernel)
        self.unwatched(|| self.whether_it_waits_or_not(g))
        self.watch.set(0);
        self.watch.set(self.watches.get());
        self.watched.borrow_mut().clear();
        self.watched.take()
        self.watched_as(0, f)
        self.watched_as(if watch == 0 { 0 } else { watch | ASIDE }, f)
        self.watched_aside.take()
        self.watches.set(self.watches.get() + 1);
        self.with(Took::of(one))
        self.words.dedup();
        self.words.get_or_init(|| {
        self.words.sort();
        Self::first_takes(&self.blocks, passes)
        SetFor {
        sets: &[GlobalId],
        shared: u32,
        shelf: Option<crate::scope::FileId>,
        shown
        site: Site,
        site: Site,
        size.map(|_| ())
        Some((sort, scope.derived_for.insert(sort, all)))
        Some(agrees) => (
        Some(antt_text::binary::Numbering {
        Some(around)
        Some(around::Around::new(module, None, first, nodes))
        Some(given)
        Some(i) => Ok(ts.add(Tm::Var(antt_terms::syntax::Ix(i + under)))),
        Some(if stands || !refused {
        Some(MadeFor::AHypothesis(*field, *nameable))
        Some(module.len() as u32 + 1)
        Some(OnlyLines::Lines) => {
        Some(OnlyLines::LinesIntoASubtypeWithNoFaces) => {
        Some(reached) => format!(
        Some(spine)
        Some(those)
        Some(x) => Position::Implicit {
        start,
        std::sync::Arc::clone(
        std::sync::Arc::make_mut(&mut self.header).patterns = names;
        std::sync::Arc::make_mut(&mut self.header).qualifiers = heads.to_vec();
        struct PutBack<'t>(&'t Table, u64);
        surface: Option<Name>,
        t = match ts.get(domain) {
        t = match ts.get(t) {
        t = of;
        t = rest;
        t: TmId,
        t: TmId,
        t: TmId,
        t: TmId,
        taken
        taken(plain).then(|| crate::names::given_way(plain, taken))
        takes
        telescope.push((x, domain));
        term
        term: &antt_text::show::Term,
        termmap::map_nodes_of_a_graph_under(self.ts, uncounted, t, under, &mut |_, under, node| {
        terms: &[TmId],
        terms: &Terms,
        text: &Part,
        there
        Tm::Var(index) => Some((index, fields)),
        Took {
        Took {
        true
        true => "",
        ts.push_children_under(t, under, &mut todo);
        ts: &Terms,
        ts: &Terms,
        twice.filter_map(|it| it.1.take()).count() > 0
        Unfilled(g)
        unfolds |= unstable.get(l as usize).copied().unwrap_or(false);
        unwritable: &[bool],
        use antt_terms::error::Part as Said;
        use antt_terms::globals::DataName;
        use antt_terms::globals::DefBody;
        use antt_text::atoms::{atoms, has_a_hole};
        use antt_text::copy::Referent;
        use antt_text::copy::Referent;
        use antt_text::copy::Referent;
        use antt_text::copy::Referent;
        use antt_text::copy::Referent;
        use antt_text::copy::{Position, Referent};
        use antt_text::show::Node::{Uncopied, Written};
        use antt_text::show::Node;
        use crate::ast::Derived;
        use crate::report::DeclKind;
        use crate::scope::GlobalKind::{Field, Record};
        use crate::scope::GlobalKind;
        use OfTheHeader as Of;
        warnings: impl IntoIterator<Item = crate::session::native_walk::NativeWarning>,
        what.to_string().into(),
        while !reached.is_char_boundary(end) {
        while from < to {
        while let Some(&x) = todo.last() {
        while let Some((value, node, bound)) = todo.pop() {
        while let Some(g) = rows.pop() {
        while let Some(l) = at {
        while let Some(mut link) = next {
        while let Some(node) = &at.0 {
        while let Some(Ok((_, mut before))) = next.map(Rc::try_unwrap) {
        while let Tm::App(f, a) = ts.get(head) {
        while let Tm::Lam(_, under) = ts.get(body) {
        while self.0.len() <= word {
        whole: &'w str,
        whole: &str,
        whole: &str,
        writable_by(&self.surface, &self.display, depth, terms, Who::AReader)
        write!(f, "the bodies read so far")
        write!(f, "{} tactic(s)", self.0.len())
        WrittenNow {
        {
        {
        {
        {
        {
        {
        || parts.contains(name)
        || seen.names_a_part_of_an_operator(name)
        || with_a_hole_more(name).any(|operator| names_an_item(&operator))
        || with_a_hole_more(name).any(|operator| seen.the_group_binds(&operator))
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        } = &**shared;
        } = module;
        } = self;
        } else if let Some(shown) = line(l, work.len() as u32 != depth - 1 - l)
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
        }));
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
    !name.contains('.') && seen.name_taken(name)
    #[allow(clippy::type_complexity)]
    #[cfg(test)]
    #[cfg(test)]
    #[cfg(test)]
    #[cfg(test)]
    #[cold]
    #[default]
    #[expect(
    #[expect(
    #[expect(
    #[expect(
    #[expect(
    #[expect(
    #[expect(
    #[expect(
    #[expect(
    #[expect(
    #[expect(
    #[expect(
    #[expect(
    #[expect(
    #[expect(
    #[expect(
    #[expect(
    #[expect(
    #[expect(clippy::disallowed_fields, reason = "a read is held to the answer")]
    #[expect(clippy::disallowed_fields, reason = "its caller says why")]
    #[expect(clippy::disallowed_fields, reason = "its callers say why")]
    #[expect(clippy::disallowed_fields, reason = "whoever asks keeps the answer")]
    #[expect(clippy::disallowed_methods, reason = "as for `Table::settle`")]
    #[expect(clippy::disallowed_methods, reason = "as for `Table::settle`")]
    #[expect(clippy::disallowed_methods, reason = "the table's own code")]
    #[expect(clippy::disallowed_methods, reason = "the table's own code")]
    #[expect(clippy::disallowed_methods, reason = "the table's own code")]
    #[expect(clippy::disallowed_methods, reason = "the table's own code")]
    #[expect(clippy::disallowed_methods, reason = "the table's own code")]
    #[expect(clippy::disallowed_methods, reason = "the table's own code")]
    #[expect(clippy::disallowed_methods, reason = "the table's own code")]
    #[expect(clippy::disallowed_methods, reason = "the table's own code")]
    #[expect(clippy::disallowed_methods, reason = "the table's own code")]
    #[expect(clippy::disallowed_methods, reason = "the table's own code")]
    #[expect(clippy::disallowed_methods, reason = "the table's own code")]
    #[expect(clippy::disallowed_methods, reason = "the table's own code")]
    #[expect(clippy::disallowed_methods, reason = "the table's own code")]
    #[expect(clippy::disallowed_methods, reason = "the table's own code")]
    #[expect(clippy::disallowed_methods, reason = "the table's own code")]
    #[expect(clippy::disallowed_methods, reason = "the table's own code")]
    #[expect(clippy::disallowed_methods, reason = "the table's own code")]
    #[inline(never)]
    #[inline(never)]
    #[inline]
    #[test]
    #[test]
    #[test]
    #[test]
    #[track_caller]
    #[track_caller]
    #[track_caller]
    #[track_caller]
    (decl.cons.iter()).any(|c| c.sort == sort && c.name.rsplit('.').next() == Some(name))
    (definition.strip_suffix(declared_as)).is_some_and(|home| {
    (guard.iter().map(|d| ts.add(Tm::CofSym(*d)))).reduce(|phi, psi| ts.add(Tm::CofAnd(phi, psi)))
    (more.into_iter().flatten()).filter({
    (nodes, sum)
    (noted.into_iter())
    (skeleton.iter().any(Option::is_some))
    (t, gone)
    )
    )
    )
    ) -> &mut WrittenPair {
    ) -> (String, Noted, bool) {
    ) -> (String, Noted, bool) {
    ) -> antt_text::copy::Telescopes<'a> {
    ) -> antt_text::show::Term {
    ) -> bool {
    ) -> bool {
    ) -> ByPlace {
    ) -> Few<NotInScope> {
    ) -> Global {
    ) -> GlobalId {
    ) -> impl Iterator<Item = (GlobalId, &Global)> {
    ) -> impl Iterator<Item = (u32, u32)> {
    ) -> Members {
    ) -> Option<(GlobalId, &'w str)> {
    ) -> Option<(GlobalId, Option<Vec<crate::ast::Derived>>)> {
    ) -> Option<antt_text::binary::Numbering> {
    ) -> Option<around::Around> {
    ) -> Option<String> {
    ) -> Option<u32> {
    ) -> Result<(), crate::by_need::NotEntered> {
    ) -> Result<(), String> {
    ) -> TmId {
    ) -> Unfilled {
    ) -> Vec<(String, crate::report::DeclKind, Span)> {
    ) -> Vec<(u32, antt_text::copy::PartOf)> {
    ) -> Vec<crate::message::Import> {
    ) -> Vec<Part> {
    ) {
    ) {
    ) {
    )]
    )]
    )]
    )]
    )]
    )]
    )]
    )]
    )]
    )]
    )]
    )]
    )]
    )]
    )]
    )]
    )]
    )]
    // (`.map` itself, not the start of `.mapped`)
    // (`true`: what it names is listed already)
    // (a name with a backtick in it would unpair the quotes)
    // (a name with no entry hides the variables of its spelling from a reader; what a tactic can reach does not change)
    // (a term that a zonk wrote as a graph can be a tree of any size: a node is walked once for each number of binders above it)
    // (asked of every name in scope for every name that is shown: a name that is no operator's is not cut at all)
    // (by level: the binder's number, and its place)
    // (the innermost has the largest number)
    // a variable of the context that a face may decide (a dimension) can make the type reduce;
    // one bound inside the type cannot
    // what the names of the items of its module begin with: its kernel name less its own
    ///
    ///
    ///
    ///
    ///
    ///
    ///
    ///
    /// # Panics
    /// # Panics
    /// ([`AsElaborated`])
    /// ([`crate::carried`])
    /// ([`crate::matter::Added::WhatTheyCompute`])
    /// ([`crate::scope::Admit::qualifiers_begin_with`]). As such a segment a word is nothing to a pattern, which binds it as a variable.
    /// ([`Self::kernel_by_place_since`] finds each one's item again). The cost follows the number of those rows, not the size of the table.
    /// ([`Shared::derived`]). To be called when the rows of the sort and of its constructors are in, wherever an entry is written. `Some`: the sort's row, and what
    /// ([`Table::declare`]), written once when what it denotes is settled ([`Table::fill`]: for an
    /// ([`Table::group_declares`])
    /// ([`Table::module_named`]); `None` otherwise
    /// ([`Table::stable_name`], [`Table::rhash`]), each worked out when first asked for
    /// (`antt_text::digest`): for code that is handed this and not the table. They are the CACHE's: they cover the names of
    /// (`crate::directory::DataDir`), kept up to date by [`Table::index_data`]
    /// (`data_dir`), without assuming that this order is table position
    /// (`usize::MAX` on a hand, which counts what it has admitted itself)
    /// (a `let` too — the type was read back, its value seen through), a dimension, a
    /// (a part of a message, which outlives the task: the refusal that is worded after a limit quotes it)
    /// (An entry stays when its item is withdrawn: the kernel then holds no item there to ask about.)
    /// (crates/antt-elab/clippy.toml).
    /// (Out of line, as [`shows::Elab::shown`] is.)
    /// (spec §4.9, Appendix B; `.f` on a record value is resolved by name against the value's
    /// (tests) how often [`shows::Cx::writable_at_levels`] has answered from the names noted; how often by going through every binder in scope;
    /// (The grammar of boundary terms has no `[ ]`, so a tube that can never hold is left out whole.)
    /// (The match is by name. That is safe: the copier keeps the binders of a term off every name of the context.)
    /// [`antt_text::show::Home::openers`]
    /// [`antt_text::show::Ways::a_block_has`]; `alone` if the word ends in a dot
    /// [`around::Around::as_asked`], of an item that has come: what to give [`Self::out_of_reach`] and its kin, and to keep the answer under.
    /// [`ast::Ast::levels_at_least`] of its declaration
    /// [`BroughtHere::words`], once asked
    /// [`Common::row_missed`]
    /// [`ContextNames::parts`] of the place. `unwritable`: by level.
    /// [`crate::live_scope::LiveScope::show_at`]); where that text names an item or a variable of `scope`; and
    /// [`crate::report::Goal::left_blank`]
    /// [`crate::scope::Admit::patterns_brought`]
    /// [`crate::scope::Admit::patterns_brought`].
    /// [`crate::session::CheckOptions::computed_types`]
    /// [`crate::session::CheckOptions::folds`]
    /// [`crate::session::CheckOptions::heads`]
    /// [`crate::session::CheckOptions::implicits_shown`] holds for that module
    /// [`crate::session::CheckOptions::normal_form_of`]
    /// [`crate::session::CheckOptions::parts_of_the_goal`]
    /// [`crate::session::CheckOptions::types_within`]
    /// [`crate::session::FaultAt::NoCallShown`]: no eliminator is shown as a call
    /// [`Display::gives_way`]. But a hidden variable keeps the name of an argument that has been matched: it may be that argument's old binder.
    /// [`Goal::opened`], [`Goal::opened_left_out`]
    /// [`Goal::records`]
    /// [`seen::Seen::copier`] goes by it: it unfolds a private shorthand, and writes any other private item as a mark
    /// [`Self::put`] where no more than the first `shared` of the variables of `t` are those of the place.
    /// [`Self::text_and_names`] of `t`, the binders of `scope` that have no name and that `t` mentions named for it. `at_sight` holds for this print alone.
    /// [`Self::unwatched`], for looks outside this file that are meant to be no reads of anybody's: those that make the words of a refusal's two
    /// [`shows::Cx::binder_steps`] of the context of `depth` entries whose newest step is `newest`.
    /// [`shows::Cx::blank_that_binds`] of the place.
    /// [`shows::Cx::made_for`], as far as the display tells.
    /// [`shows::Cx::writable`] of the place, whose context had `depth` variables; with each name, its binder's id.
    /// [`shows::Elab::bodies_read`]
    /// [`shows::Elab::body_symbols`]. Not the same for every text of the declaration: empty until the body is begun
    /// [`shows::Elab::deciding_from_here_on`]), but it may grow: whatever is asked or worded meanwhile serves only that
    /// [`shows::Elab::declared`]
    /// [`shows::Elab::finish_nf_jobs`] sets it for the goal's type and [`shows::Elab::finish_goal_records`] for the context, and those texts are
    /// [`shows::Elab::level_bounds`]
    /// [`shows::Elab::named_bare`]
    /// [`shows::Elab::opened`]
    /// [`shows::Elab::opened`]
    /// [`shows::Elab::place`]
    /// [`shows::Elab::where_names`]
    /// [`shows::Elab::where_names`], and what [`shows::Cx::place`] adds
    /// [`shows::WrittenAs::Call`]. A name and a projection say something only where the variable that they write stands.
    /// [`Table::begins_to_load`]
    /// [`Table::came_since`]
    /// [`Table::declare_aligned`] and [`Table::fill`] at once.
    /// [`Table::declare`] for a name whose scope checker's entry already exists: `g`, the id that
    /// [`Table::for_a_walk`]
    /// [`Table::get`], for whoever needs nothing of the kernel's item: a row that waits for it is handed out like any other, and no miss is noted.
    /// [`Table::native_warnings`]
    /// [`Table::out_of_turn`]
    /// [`Table::promised_looks`]
    /// [`Table::rename`] and [`Table::unadmit_since`]. (Only [`Table::roll_back`] takes a cell away, or
    /// [`Table::roll_back`] takes out the rows that were filled last, so a listed row goes only with every later row
    /// [`Table::roll_back`] where no cell made before the mark has been filled since. (Tests.)
    /// [`Table::settle`], of the row of a record or of a field. A record comes before its fields, in one load.
    /// `(DataId.0, sort index)`; a mutual signature has one entry per sort)
    /// `_`
    /// `antt_text::copy::ByLevel::parts`
    /// `antt_text::copy::Variables::faces_bear_on_instances`
    /// `antt_text::copy::Variables::is_an_instance`
    /// `antt_text::copy::Variables::is_found_again`
    /// `antt_text::copy::Variables::stands_under_a_face`
    /// `blank_at`: where the text binds the variable at a level as `_` ([`shows::Cx::blank_that_binds`]).
    /// `Err` if the record for which row `n` waited came without a field. To be asked when all rows of a load are settled.
    /// `Err`: the item is not what the row said that it would be.
    /// `Err`: the names of those that have not been looked up.
    /// `f` under the watch `watch` (0: none), and the one that ran put back however `f` ends.
    /// `in_a_block`; `rows_of_definitions`; `rows_of_other_items`).
    /// `in_blocks` is. Every such row is listed, also one with no implicit position: that it has none tells in how an application of
    /// `made_for`: what the elaborator made the variable at a level for ([`shows::Cx::made_for`]).
    /// `Name` entry that was made when the name was read
    /// `node`, if it is a metavariable applied, gone through but for each argument that is a hypothesis itself, the variable at a private field, or one that a match has left behind: the printer leaves out what no text can name.
    /// `None` for whatever else has no row: no text names it.
    /// `None`, and nothing is told, while no such module is in hand.
    /// `None`: not known; such a record replaces the others of its node, and gives way to the next
    /// `noted`, on a hand
    /// `open` line brings ([`crate::scope::Admit::rebinds`]). Somewhere in it such a spelling means the variable, so while it is
    /// `open` lines of the module that is being checked brought these names: the lines above a group, or the group is itself such a line. Kept for a text
    /// `passes` as text, with its rows by their stable names.
    /// `plain` is the term as recorded, whose text stands already
    /// `scope` (`LiveScope::show_prefixes`).
    /// `scope` held for it before. `None`: there is no entry, and nothing is told.
    /// `solution` as a goal at the blank would show it, cut at [`crate::fillings::LONGEST`] bytes
    /// `t` copied under `names` (`Copier::term_under`). A build with debug assertions holds the core
    /// `t` moved out of its `bound` innermost variables, if it names none of them.
    /// `t`, a term of a pair with `open` variables beyond the shared ones, as a term under `under` binders of the whole term, with `given` put for those. `None` if it names one for which nothing is given.
    /// `t`, a term over `over` variables, with what the text writes put for each value that it cannot write, in the arguments of a call that is put too. The variables of `t` are those of the
    /// `t`, which stands under `under` binders of the whole term.
    /// `Table::data_dir` anew). No row becomes admitted after it is filled
    /// `telescope` and their level parameters its `level_names`; empty at the top level
    /// `term` names a `let` that holds the constant of an `unfold … in`, which does not compute there: the term does not show what it waits for
    /// `terms`, each at `depth`, copied for one message by one assignment of names; the names that this settles stay in
    /// `text`, which is ready to stand between backticks.
    /// `what` and `is` as data, where the place that refuses gives them as data too ([`shows::Elab::the_sides_are`]): what the session then puts before the sentence is data as well
    /// `◌⊗◌` for `a ⊗ b`
    /// A `ruleset`'s hash reads its members' hashes, and sets nest as deep as a text likes. So those are worked out
    /// a `ruleset`: nothing in the kernel; its members are in the row ([`Global::set`])
    /// A `use` line brings the spelling: as a name, its own or an `as` name, of one item or of several, or as what the names behind a qualifier begin with. Or a group of the
    /// a call's task has filled in its solutions
    /// A chain of a million contexts is let go on a small stack, whole: owned by its last link alone, with
    /// a clause's patterns after the proof position, and its `where` block if it has one, which is elaborated where the body
    /// a declaration or an `open` line somewhere in the text takes the word, which is no operator's name
    /// a definition (a record's field among them), a data type (also where its eliminator is named), a record
    /// a definition by its kernel name, and how often its body was fetched; the most often first
    /// a definition that is opaque, or whose body unfolds one that is (spec §4.14): the kernel's SEALED
    /// a definition, record or field of a cached module whose kernel item has not entered the session yet (`crate::by_need`). The number
    /// a dependent of it cannot be elaborated
    /// a digest of what the branch assumes
    /// a field's name in a record term, at its token: as for `Projection`. (Its type there is a `Name` entry of its own.)
    /// a formula, which a face or a node holds and which has no number of its own in the tree: only the span says where it stands
    /// A function whose clauses were being read, and which stood as a variable meanwhile: its name. For a refusal that is told when it stands so no more ([`shows::Elab::were_in_hand`]).
    /// A group is about to be admitted whose own text binds `all`, whose names hide the spellings `brought` that the header or an
    /// A group of the module that is being checked declares these bare names. Said as the group's admission begins, whichever road it then takes,
    /// a host's term begins, under this many binders: they take the names that a reader has for them there
    /// a kernel binder at level `lvl`, declared `name`; `surface`: the name its surface slot was
    /// A list for another task, which begins with what this one holds now.
    /// A list of its own that holds what this one holds now, and what `trace`, another task's, holds.
    /// A load on trust has brought `items` of the module `module`: said by [`crate::artifact::take_on_trust`], through which every such load goes, and by nothing else.
    /// a metavariable stands in it
    /// a module that is still to be opened, of whose items one may have a name that was looked up: a miss too
    /// a name occurrence (a variable, global, constructor, field): its type at this use
    /// a name of several constructors, a ruleset, a tactic, or a word that the module's text takes or the group binds. This also hangs on what the header's modules hold.
    /// A name or an operator's part in the text, or in its scope, is spelled so. The empty word: there is a text.
    /// a name that heads an application, once the application is elaborated: its type at this use, beside the
    /// a new scope, under these level names
    /// a number that no other such list of the session has, nor this one once it is cut back
    /// A path can begin with it where no variable is called so: it names a module, the module's own library, or a library with which a `use` line begins or from which the
    /// a projection `.f`, at its token: no type is printed for it (`ty` is empty), and the one entry of `names` is the
    /// A public row with so many explicit arguments, no level parameter and no mark.
    /// a record field's projection function — the definition `R.f` written as a name denotes
    /// a record value that holds the variables of `records`, in that order ([`NfJob::paths`])
    /// A reference for the row `waiting.row`, which is about to be entered: its kernel item has not entered the session.
    /// a reference to a definition, still folded: one that unfolds, or a sealed one, which has no body to look at
    /// a resource limit (`at_a_limit`)
    /// A row that WAITS for its kernel item ([`KernelRef::Waiting`]) is handed out as it is, and the look is noted as a miss: the group's run that is in
    /// A side that holds a hole or something undetermined is not normalized, and its job has no [`NfSpec`]. This is then
    /// a sort applied: `ℕ` and `Vec A n` are at sight, since a Π's domain is evaluated when the Π is
    /// a step further back, by Myers' rule ([`Lin::jump_of_a_step_after`]); `None`: the empty chain before the first step
    /// a surface name for a level already bound
    /// a tactic: nothing in the kernel. The number finds its code in the table ([`Table::tactic`])
    /// A task of fewer steps than this leaves no [`Spent`]: nobody asks where so few went.
    /// a telescope's binders after `[φ]`
    /// A term as quoted may hide it: `Pick flag`, where `Pick` unfolds, is stuck on `flag`
    /// a term checked against a type: that type
    /// a term whose type was synthesized: that type
    /// A text's scope checker works this out for itself (`Scoper::note_binder`). This is for a group that a host built.
    /// A top-level group begins.
    /// a variable of the context: the byte of the elaborated file at which the name that binds it begins
    /// a variable that a host binds around its user's term, and lends under no name that can be written there
    /// a written `_`
    /// a λ's binders after the proof position
    /// abstract definition is unfolded in its own module and the modules below it alone
    /// Adds `it`, which stands for this record, to the readings of its node. It replaces what was read in its own branch, and beneath it, as under `[ φ ] →`: what stays is the type
    /// admission begins. It goes by the rows
    /// admitted by its signature alone.
    /// admitted the header counts as not bringing it, but for [`OfTheHeader::InAPattern`]. Gives what [`Table::group_done`] wants.
    /// afterward.
    /// an admitted row, whose name for the cache is made from the kernel's.
    /// An argument that a function's clauses match, shown at a point that the match has not yet reached. The number is its position, counting from 1 and including implicit arguments.
    /// an implicit argument of a function, omitted
    /// an implicit field of a constructor, omitted
    /// An induction hypothesis that no pattern has named, at a leaf of a match: as [`Display`]'s `hypotheses_of` has it.
    /// an induction hypothesis that no pattern has named.
    /// an item of a module that the one being checked reaches ([`Shared::reach`]). A session also holds
    /// an item's whole name, a space, and the module of the header that passes it on, or nothing ([`Table::passes_on`])
    /// An item's whole name, and the module from which the header takes names and which passes it on. An item is listed once at most. Empty for a host's term.
    /// an operator's whole name, a space, and the fixity that its module gives it
    /// and for a dimension or cofibration, which every telescope keeps ([`shows::meta::MetaCxt::fresh`]). At a leaf of the compiler of matches they are: every binder of its own
    /// and how many answers of the first kind differed from `writable_in`'s
    /// and the generated binders too
    /// and those that waited, run again
    /// and whether faces bear on them
    /// another module for a while. [`Table::set_for`] puts back what was taken. Called between groups: what a group in hand binds stays where it is.
    /// any earlier step is reached in a number of hops logarithmic in the chain's length. Weak: a step's parents own all that is before it.)
    /// anything else, a solved metavariable and a computation that has not been run among it
    /// Appends all of `more`.
    /// Appends each of `more` that is not yet listed.
    /// are its declaring name's, so this ties a report to its kernel item ([`ByPlace::of`]).
    /// are written inside it. It is the default, no module, while none is being checked
    /// as [`NfSpec`]'s
    /// as [`Reprint`]'s
    /// as the module that exports it names it
    /// Ask it only when the check has ended: it asks every row's hash, which is then kept ([`Table::rhash`]).
    /// assumed at ([`shows::Cx::assuming`]), outermost first: re-assumed at that depth in the rebuild
    /// at least once, if it was made several times
    /// axiom and a declaration with holes that stands in by its signature are alike: this is what tells them apart for the cache
    /// back to a checkpoint: which, of those since the scope began
    /// be computed there (`session/words/asked.rs`). Its `goal` is this side. `None` otherwise. `None` too where this side has
    /// be printed here. (Where no import graph says what is reached, every item the session holds
    /// be sorts or constructors and before the next definition is compiled: to ask for the directory
    /// before any entry (a `Kernel` step at depth 0): no ENTRY came wholesale (a branch's, a caller's)
    /// below the variable's, and that level. The rebuild binds the variable at it, because a stuck `x @ r` or `out_s x` takes its boundary
    /// binder is written; `None` if it has no such name there ([`shows::Cx::writable`])
    /// binders, or the same)
    /// both read the name, and are kept. (So does its record's hash, through `fields`, which the
    /// bound variables, which content hashes leave out (`antt_text::digest::Digests::with_bound_names`).
    /// Bring [`Shared::data_dir`] up to date with the rows. Call it after entering rows that may
    /// by [`Display::written_by`]
    /// by all of `whole`. A definition that antt derives for a data type (§6.7) has no row, and a text names it behind its type's name, `N.Below`: it goes by the type's row.
    /// By level, what was elaborated for each `let` and each name of a pattern that the text defines.
    /// by row: the last watch that it was handed out under, so that a watch lists a row once
    /// by the binders' own names
    /// By which numbers the task's metavariables are shown ([`shows::meta::MetaCxt::numbers`]).
    /// Called by a host's entry as it is opened: `modules` has a node for each module that its import lines loaded, and the entry adds one for each module as it begins it.
    /// caller has held the shapes to be well made ([`crate::tactic::ill_shaped`]). `identity` stands for the code in the cache: it
    /// cell made BEFORE it and filled since is emptied again and handed back, oldest fill first.
    /// checker's entry gets the row's name, kind and site.
    /// cofibration variable, or the proof of a hypothesis (whose face, unless it already held
    /// constant `c : A [ψ ↦ u]`. A mention of the name is the reference `c`, which the kernel reads as `out_s` of
    /// constructor's row holds only what tells, for its fields and then its type's parameters, and may be shorter
    /// context that is not live there, and the variable that stands for the function
    /// context, once that is known never to change; until then, what it contributes for now
    /// context. One of them may stand for an implicit argument that is not written (`shown_calls::Index::fill`). Empty elsewhere.
    /// Correct a filled row's name (a record's field becomes `R.f` once the record is admitted).
    /// counts: `Globals::name_heads_an_item`.)
    /// declaration's own error says which and why): whoever wants one rests on that declaration
    /// Declare a name: it gets its id, an empty cell here, and its entry in the scope checker's
    /// declared name — for the report's `depends_on_holes`. WHICH definitions have no body is asked
    /// declared to the scope checker but not admitted by the kernel (it had holes or an error):
    /// declared under some of them means the item at the blocks' own variables
    /// declaring token. (2) Tokens do not overlap. (3) Each declares one row. (4) Whatever else antt
    /// definitions' rows by the definition's number (`u32::MAX`: none), four bytes each, and the few others in a map.
    /// depth that it is scoped at. These keep their first texts
    /// derived from it
    /// display names by level
    /// does, and what follows them is explicit, which is how a text is read (`Elab::derived_skeleton`): so its answer is made from the type's row, which is noted.
    /// down that the scope check refuses declares its names as it is refused, and whether it is refused can hang on what other modules hold.)
    /// down; and whether a pattern can name it here, `(y → hy)`, which is so of a field's in a case of an `elim` expression ([`shows::Cx::with_the_hypotheses_of`])
    /// each place is asked ([`shows::WrittenHere::by_their_places`])
    /// each): the name by which text at the blank can write it and the byte where that name's
    /// elaborated a second time, with its unification and zonking, and the kernel's checks and comparisons
    /// elaborated group, after elaboration and the kernel), and never written again but by
    /// elaboration went past that refusal and ended in another, the job is dropped
    /// empties one, which is then filled anew.)
    /// Enter one row in both tables, declared and filled at once, and return its id. The scope
    /// Enter the row of a tactic that the module with the kernel-name prefix `home` exports as `name`, and return its id. The
    /// entry got, must be this table's next position (it panics otherwise).
    /// equations with its `Id`, matches §7.2); `None` while the prelude itself is checked
    /// Every row that has been filled, in the order in which they were filled; then those that have come off the shelves.
    /// every run of the unifier, with the solving it sets off (§5): the mode switch's comparisons,
    /// Every step in the building of every context is one [`Lin`] on the heap.
    /// explicit and instance positions). A
    /// field joins only after this.)
    /// field that it names, which only the elaborator knows. (A use of a name that an `open` brings is a projection too,
    /// file, are entered by other code than a group that is elaborated. A later group asks the table, so installing, loading and elaborating must leave the same.
    /// FILLED since it last ran, so a cell that is declared and still empty is nothing to it.
    /// finds in the table what the kernel will call the item, and where it lies ([`Table::waiting`])
    /// first side and 1 for the second
    /// first, by a loop with a work list, and the hash itself only looks them up ([`Table::rhash_worked_out`]).
    /// folded, and the term does not wait for it
    /// For [`Table::module_of`] alone: nothing is printed or decided by it.
    /// for a [`LinEv::Bind`]: what the binder contributes to a telescope closed over the whole
    /// for a `ruleset`: its members in the order written; empty in every other row
    /// for a definition: it is declared with `axiom`. To the kernel, and so to the hashes of its interface and its body, an
    /// for a definition: it is marked `instance`
    /// for a definition: it is marked `pattern`
    /// for a definition: it is marked `unfoldable` where it is declared, so whoever can name it may unfold it. Any other
    /// for a field with an `open` line under it: the names that the line lists; empty for `*`, and in every other row
    /// for a name that a text declares: its declaration is not marked `pub`, so only its own module and the modules below it can write the
    /// For a refusal that is told as it is.
    /// for a row that stands for nothing in the kernel (one that the kernel did not admit, a `ruleset`, a tactic): the
    /// For all of them, by the item's path: the levels that its line gives to the module (`None`: it gives none), and whether the item was met at others too.
    /// FOR antt's OWN TEXT IT CANNOT GIVE THE WRONG ROW. (1) A report that stands does so only at a
    /// for each entry of the blank's context, outermost first (`solution` stands under one λ for
    /// for its item, and [`Table::unadmit_since`] turns every row of an item that the kernel has withdrawn
    /// For rows entered since [`Table::index_data`] last ran (a cache record's, taken out again when
    /// for the [`LinEv::Bind`] of a defined entry, or of a typed λ binder whose annotation is a type: what was elaborated for it
    /// For whoever has looked a definition or a record up in the kernel by its name `whole`, has found neither, and would have gone on to use it: if it is one
    /// From here to [`Table::rows_watched`], note each row that [`Table::get`] or [`Table::find_row`]
    /// From now on the definitions that come into `globals` are those of one module of an import graph, which is elaborated, and `numbering`
    /// from the type of `x`. A variable that is not here is bound at a placeholder. (Filled in as `goal` is.)
    /// front end chooses its places, and can also declare one name twice at one place. A report
    /// Generated names may share an anchor, and there the name tells two declarations apart. A
    /// gets its type's computed form.
    /// given to a second telling of a type mismatch: the place, and the expected and the found type as the refusal prints them.
    /// goal and the entries were printed — what a later print of the goal's normal form uses
    /// gone stays, under its name and its id, as an unadmitted one of the module `home`, and what the
    /// group that declares it), or if no name has that id.
    /// hand (`crate::by_need::Loader::enter`).
    /// hand counts for nothing, and the check will start over with every module loaded whole ([`Table::begin_a_run`]). Where no group's run is in hand it panics:
    /// hands out. When a recorded group is admitted, each row noted must be its own, the prelude's or
    /// has it: [`meta::Origin`])
    /// has said what number it gets (`Globals::set_unfold_rank`).
    /// has the numbers for them ([`crate::session::numbered`]). `None`: no such module is in hand any more, and whoever admits a definition
    /// here a type was printed: which of [`shows::Elab::printed_early`]
    /// hides ([`Table::group_binds`]). So the answer follows from the text of the header, of the group and of the declarations above it. (With one exception: a group further
    /// how it comes to stand under the cofibration, what becomes of it, and what to write so that the note goes,
    /// How many are settled.
    /// how many calls stand around the walk
    /// how many definitions of the module the kernel holds for good, of those that came before the mark `upto` ([`Table::items_so_far`])
    /// how many entries the kernel context has after this step; 0 before the first `Bind` or `Kernel` step
    /// how many leading parameters the name passes unwritten: those that a `use` line gives, or the blocks around
    /// How many level parameters the file's `module` line has, if it is among the blocks.
    /// How many names have a cell, filled or not.
    /// How many numbers have been given to rows that wait.
    /// How many parameters the blocks declare between them.
    /// how many rows [`Table::kernel_by_place`] and [`Table::kernel_by_place_since`] have walked, for a test of what a host's session costs
    /// how many rows are promised ([`Table::promise`])
    /// How many rows the table held at the mark: the position of the first row pushed after it.
    /// how many stands have been taken ([`Table::stand`]): what is written now is stamped with it
    /// how many steps the chain has up to this one
    /// how many variables the context has
    /// how many variables the context of the place has
    /// how many variables the term stands over, and how many of those, the outermost, are the place's
    /// how many watches have begun
    /// How the item of the whole name `whole` is written for a reader of the module that is being checked, where no shorter text for it can be and
    /// if `ty` is cut (it then ends in [`antt_text::print::CUT_MARKER`]): by which bound
    /// If the row is declared and not yet filled (whoever reads a name's row must come after the
    /// If the row is not filled, or if its stable name or its interface hash has been asked for:
    /// if there is a `solution`: for each entry likewise, the name that it was bound with (`*` for a
    /// In a goal's record: [`ContextVariables`]. For what a refusal's sides compute to: those of them that the quoted sides or their variables' types name ([`shows::Elab::tell_the_sides_their_variables`]). Empty elsewhere.
    /// in a goal's record: the levels of the variables whose types were too large to write out. Empty elsewhere.
    /// In a goal's record: the variables that have a line there, "(not in scope)", and that no text can name, each by its level, with its type, a term over the whole
    /// In a host's entry, where `around` is `None`: the session's modules: those that the entry's import lines loaded and those that it has begun ([`Table::in_an_entry_over`]).
    /// In a session of many modules: whether the module in hand reaches one that has a declaration with holes. `None`: the session holds only what it reaches.
    /// in a text with named blocks: what is covered where it stands ([`antt_text::show::Ways::but_not`])
    /// in the note's words
    /// in the order in which a refusal shows the two types, where that is known
    /// is a module's name; or antt's built-in texts are being checked, and the table knows of no module.
    /// is hashed with the row, so a cached verdict of a declaration that calls the tactic holds for as long as it stays the same.
    /// is one ([`Global::axiom`])
    /// is only declared so): each by its level, with that name, and whether a name with no entry hides it. Nearly always empty, and thin.
    /// is written in the term's own text keeps its name: what walks a term's root by itself, as of a signature's telescope, comes into the term beneath such binders.
    /// is: the holes in that block
    /// it as it notes a row from [`Table::get`]. `wanted` sees every filled row before that one, and
    /// It goes by the name in a row ([`Self::row_that_names`]): `None` where there is none. The caller records the look at the row through `note`.
    /// it holds for the variables from this level on; of earlier ones a step of the lineage tells
    /// it is a part of the name of an operator that a `use` line brings, that such a group declares, or that the group in hand binds: `x` under `◌x◌`; or the word of a syntax that a line brings
    /// it is a record with a line `open f use *`, below which a word that nothing else spells may mean a field of `f`
    /// It is empty for antt's own tactics, whose code is the elaborator's, which every key names.
    /// It is for the lines that a print supposes, and no verdict goes by it. With no such row no way is looked for.
    /// it is known to be a dimension
    /// it is known to be bound in `⦃ ⦄`
    /// it is listed only while something shown mentions its binder
    /// It words a refusal, and no verdict goes by it.
    /// it; the most first. Not shares of `of`: two rows can cover the same steps.
    /// item, and an answer given before those are complete would stick. So: once the row's group has ended or its module is
    /// its arena and its first node
    /// its binder is anonymous and nothing shown mentions it any more: it reads `_`
    /// its binder is anonymous, and has a name only while something shown mentions it
    /// its first term's span, where the note points
    /// its install fails), never ones `data_dir` covers. A mark taken after `mark` must not be used
    /// Its key in the report.
    /// its level in the context of the print
    /// its row, unless it is of the declaration's own group
    /// its term, and not seen to be a dimension.
    /// its type with the solutions filled in and its blanks bound ([`shows::Elab::bound_once`]), if that differs
    /// its type, at the context's depth. A line whose type is too large to write out has none
    /// its value, and the depth that the value is scoped at
    /// itself generates has a row at a ZERO-WIDTH place, or under another file's id, or none. So
    /// kernel-name prefix of the module that declared it (`Data.Nat.`; `None` for a file that is no module), under which
    /// kind of declaration it is, and its place. For the reports of a module that has just been loaded from its checked file, which has none of its own for them
    /// kind, or that it was not admitted. It is outside the watch ([`Table::watch_rows`]), so each
    /// known to be equal ([`shows::Elab::the_sides_were_not_found_to_differ`])
    /// largest variant it would widen the frame of every function that keeps a [`DecidingGuard`].)
    /// last such variable.
    /// layout of the copy, its numerals written out, to what the plain printer prints ([`Pens`]).
    /// left out shows nothing.
    /// Lets several threads make those hashes before they are asked for.
    /// level parameters and how many parameters it declares
    /// Like [`Self::kernel_by_place`], over only the rows of `file` filled since `mark`, in filling order. A row from before the mark does not count, admitted
    /// Likewise, of an item that has no other way: the levels, and at which byte of the path the module ends that gets them.
    /// lines (`report::Entry::ty_lines`).
    /// links held from outside too and let go before or after it, and under a context held by value.
    /// loaded; a sort of the prelude's, whose `derived` is written after all its groups, once the
    /// long as the table lives. WHEN IT MAY BE ASKED: besides the row, the hash reads its sort's,
    /// marked `←`: the equation is taken right to left
    /// Marks `jobs`, a refusal's own and those of the refusals that it holds, as those of later refusals, by numbers that none of `before` has.
    /// mislead. (A hypothesis that is too large says so in its own line.) It is the one record of a goal with a type that has no `goal_tm`.
    /// module is set ([`Pens`]), or the place lies in a `module _` block, whose items are copied otherwise, or an implicit argument that is left out was
    /// module no path leads from it ([`Table::out_of_reach`]); `None` otherwise
    /// module takes names. (The other dependencies and mounts: [`Table::begins_a_path`].)
    /// module's artifact carries it (`antt_text::binary`), since the kernel keeps only what it
    /// module, the one in hand or one above it, declares it, admitted or not ([`Table::group_declares`]). Not a spelling that the header brings and a binder of the group in hand
    /// modules and of those modules it reaches through its imports that brought the kernel an item
    /// modules that this one does not import, and which of them it holds by now depends on the
    /// modules there are. In a host's entry, where `around` is `None`, those are the modules that the entry has loaded or begun ([`Table::in_an_entry_over`]). `None`: no beginning of the name
    /// More such items, by the module that passes them on. One counts unless its own module is among `taken_from`.
    /// name. `false` in every other row.
    /// no binder can be spelled so.
    /// No call is printed by an opened name. For two readings of a type that are held against each other.
    /// no path leads from that module to the item's ([`around::Around::way_to`]). `None`: by its whole name.
    /// No printer sets this: a refusal of the compiler of matches adds it to what the printer listed (`shows/matches_sem/owned.rs`).
    /// No question any more: a boundary comparison has failed and its two sides are being read back for the message. (Boxed: it is made only where a comparison has failed, and as the
    /// no question any more: a refusal of the declaration is finished, and more is being sought to say: one more sentence for it, or the other
    /// no question any more: the mode switch's comparison has failed and its two types are being read back for the message
    /// No side of a comparison and no type that was searched: a term that the refusal quotes ([`shows::Elab::to_show_computed`]). Or, with `is` given, a side's second job (`session::long_sides`).
    /// no text can name the variable where the goal or the message stands (`antt_text::copy::Variables::cannot_be_written`)
    /// normal forms together. A side that is plainly its own normal form is walked as this term; and so are both sides
    /// not be able to write the entry by it: `written` has the name for that
    /// not copied, at which the core text is cut sooner than the printer's (`antt_text::show::Node::Uncopied`), or a `_` is written.
    /// Not empty if the term is the type of these entries for the editor.
    /// Not empty when the job is for lines of [`Goal::records`]: each entry is an index into those and an index into that record's fields. `spec`'s term is then a record value that holds their types, in this order. Each line
    /// Notes the fixities that a module's table gives its operators, for a print that supposes a `use` line.
    /// nothing in it to compute, and where either side mentions the constant of an `unfold … in`.
    /// nothing of that kind is derived for a signature of its shape
    /// nothing of the task was open at some time after this step ([`shows::Cx::note_that_nothing_is_open`])
    /// nothing to unfold never had one to compute.
    /// numbered, in its goal's id and wherever it is shown. It says nothing of any other declaration
    /// numbers restart per file, and an imported module's names share this table) —, how many
    /// of `value` and of `written`: one more than the highest level that it names, or 0
    /// of `whole`, under so many binders of the term: by the digest of the value there, the pairs that have that value, in their order
    /// of a cached module that has not entered, that is a miss, as a look at a waiting row is ([`Table::get`]).
    /// of a clause or a case, or a tuple inside one: a constructor can be written in the variable's place
    /// Of a hover's type: whatever can be shown unfolded is, however long the text comes out ([`seen::Unfolded`]). Not set for any other text.
    /// Of a normal form that is shown: the calls that stand for parts of it ([`crate::values::calls::WrittenCalls`]). Empty for every other text.
    /// Of a side that stands alone: `quoted` is the print of `term` itself, not of a part of it.
    /// of a table whose directory is behind is a panic (`crate::directory::TableData::new`). The session calls it as each group's
    /// Of a text of a goal's record, or of what a refusal's side computes to, while it is printed: [`ContextNames::variables`] ([`Self::of_a_goal`]). Empty for every other text, and in every `Place`
    /// Of an item that [`Self::out_of_reach`] says is written through another module: [`around::Around::passed_on_by`].
    /// Of an item that the kernel holds: the module whose load on trust brought it ([`Table::took_on_trust`]); `None` if no such load did.
    /// of each entry that has no row yet: its place, its stable name, and [`antt_formats::rows::Member::home`]
    /// of each level `None`: it is no longer displayed; or whether it now gives way ([`Display::gives_way`])
    /// of its spellings, the first segments of the header's qualifiers, sorted ([`Table::header_qualifiers_read`])
    /// Of such a term, if it is no longer than a line, and no tactic has shown it or one has asked for this: the quote stays, and what it computes to is told in a line of its own.
    /// of the `module _` blocks as its data type does (spec §4.12). It is named `X.…` after its data type `X`; a type
    /// of the call's own work, which is what [`TACTIC_STEPS`] is held against
    /// of the group whose record is judged: the reads that its look-ups make ([`crate::records::ReadKind::Instances`])
    /// of the induction hypotheses that no pattern has named: the name of the field whose hypothesis each is, or none for the record of them by which a recursion goes more than one constructor
    /// of the kernel. An axiom's name is here too, with or without the flag
    /// of the rows that were declared under a `module _` block and that stand for a kernel item: which row stands for
    /// Of the same texts as `variables`: [`ContextNames::unnameable`].
    /// Of the same texts: [`ContextNames::helpers`].
    /// Of the shelves, only that of `shelf`, if one is named.
    /// Of those that were settled after the first `from`, the lines of items that were met at other levels too give none from now on. Whether there were any: what was printed since is then void.
    /// oldest first; `told` never falls along it
    /// on a hand: the last of its own definitions that `shown_calls` has read, and what the index has said since of memos and steps
    /// On a hand: what it admits is numbered below the promise whose symbol has the number `symbol`, or above it.
    /// on. It is called before each definition of a module that is elaborated goes to the kernel.
    /// Once those modules are open. `Err`: a member is not there, or is not what the set's file says.
    /// one cell per name, at its [`GlobalId`]: made empty when the name is DECLARED
    /// one for each entry of [`Rendered::context`], in that order
    /// one of the two bounds has been met
    /// One that does not stand gets that row only if no refused row, which would be its own, stands
    /// one's. So two declarations of one name are to have a place each.
    /// one) or a level a hypothesis had before a split re-bound it: a hole's placeholder leaves
    /// operator, it is the operator, and each part of the operator's name has such a record. If it calls a tactic, it is the tactic.
    /// operators among them ([`Table::opens_brought`])
    /// or refused. The cost follows the number of those rows, not the size of the table.
    /// order in which it shows them. It goes by the nodes that the print writes, not by the term: an implicit argument that is
    /// order, and on the process, in which a library's modules are checked; none of their items can
    /// over how many variables of the blocks around they stand; none if the name passes other levels
    /// own rows ([`Table::entered_since`]) and for whatever takes rows in as they come
    /// per block, outermost first: its identity — the file and the block within it (block
    /// per cell of `rows`: what the cache calls the row and the hash of its interface record
    /// per cell of `rows`: when it was filled and settled, and whether it is promised
    /// per position of `telescope`: how an implicit one is determined (spec §4.11; `None` if it is not, and at
    /// place ([`kept_from_an_unwritable_binder`]). Not a word that is only the first segment of a qualifier, which a pattern binds like any word.
    /// place as far as both go: `t` stands at the place, further out, or beneath further binders. No step is counted.
    /// place, its name and its hash, which was the file's word for this very item.
    /// prelude is done (nothing asks before: the prelude does not record).
    /// printed again. It does not hang on `spec`: an unsolved metavariable may leave the goal without a normal form, and a type with
    /// Prints `refused`, which `globals` answered to a call made for the declaration: one that would admit it or something generated for it, or a
    /// proof). It tells which entries are proofs, and names an entry in a message. Text at the blank may
    /// Put `l` in; whether it is new.
    /// question asked closed. Call it at once, while the terms that the refusal shows can still be read. They are copied as those of a
    /// question's refusal are ([`said_by_the_kernel`]): in the surface language, the module's own items as they are written at the declaration's place.
    /// re-evaluates, so that it is not read back again for that.
    /// record and field index: where `r.f` and a record literal find the field's implicit
    /// record's and fields' names, `derived` (of a sort), `fields` (of a record) and the kernel's
    /// Removes from `home.ways` each way that begins with a name that a group of this module has declared, since some sentences of a message call the module's own item by that name.
    /// replacing solved metavariables by their solutions (§5.7)
    /// restored when the guard is dropped
    /// row, also when the row has no implicit position. A definition that antt derives for every data type (§6.7: `X.NoConfusion` and its kin) has no row. It takes the type's parameters as the type
    /// row, and of the kernel's item, so it is worked out once, for as long as the table lives.
    /// run to run; [`crate::incr::row_name`]). It is a function of the row, of its sort's or record's
    /// Said right after [`Table::header_read`]: of those spellings, the first segments of the header's qualifiers, sorted
    /// says it as it is refused, which can be ahead of groups above it that are still waiting: that errs on the side of a longer print.)
    /// second kind also the level of the variable at the value's head, and how many applications and projections stand around it ([`head_variable`]).
    /// see this look: the caller notes it.
    /// session starts, for the whole run, and about no module that the run checks (`docs/native-extensions.md`, "The warning").
    /// Set if the term is no part of the refusal's words, but of the goal: what is told of it, once it is computed.
    /// set when the job is not for a goal but for a side of a refusal; `goal` is then 0 for the
    /// Set where the variable is shown under a name other than its own and the text wrote its own name elsewhere: that name, and whether a nearer binder with the same spelling, which the text can write, hides it here.
    /// Sets the bytes that are left of the room. (One thread elaborates the file that is recorded, so a read and
    /// Sets the table for the module that `module` was taken from ([`Table::set_for_no_module`]). What it held of another module is dropped.
    /// sides, and those of a check that runs in test builds alone. Each use says what of those looks can reach anything that is saved
    /// skeleton (spec §4.11 — a field's type is a declared telescope)
    /// so that a later question has one answer whether the group is elaborated or taken from its record. (A group that the scope check refuses
    /// so, and has nothing else. A boundary with a face missing, or a context without its goal, would
    /// solved, still mentions something unsolved, is not under one λ for each of `written`, or met
    /// sorted
    /// step jumps either to its parent or, when the parent's jump and that jump's jump are equally long, as far as the second. Then
    /// such name is a variable, so `p ≔ (suc x, p.1)` computes `p.0` and leaves `p.1`. (Filled in as `goal` is.)
    /// symbols of its seal are among them or entailed by them. A normal form mentions no such definition. In a term as quoted one may stand
    /// table keeps by the kernel's ids of those items goes. (Those ids are never issued again.)
    /// table, which is all that scoping reads of it. The two tables stay index-aligned.
    /// Takes in what `trace`, the trace of the task whose list this is, has got since the last call. (A trace only grows.)
    /// Takes out of the table all that it holds of the module that it is set for ([`SetFor`]), and leaves it set for no module. So the table can be set for
    /// Takes the size of `t` from what is left. `None` if it is larger, and then nothing is left.
    /// task ends: [`shows::Elab::finish_nf_jobs`])
    /// Tells `scope`, the scope checker's table, which definitions are derived for the sort `s` ([`crate::scope::GlobalTable::derived_for`]), by this table's entry for it
    /// Tells the kernel the number of the definition that comes next (`antt_terms::globals::Def::unfold_rank`), and returns the numbers from that one
    /// terms of its own that the same message shows, the body of the motive or of the line: each with how many of `bound` it stands beneath, and made ready to show
    /// terms: a definition's body, each clause's right-hand side, and whatever no other phase claims
    /// Test hook: how many calls of [`Lin::free_the_chain`] are under way on this thread, one inside another, and the most there have been.
    /// that a task hands on: a `Place` counts as holding no term (`crate::evacuate`).
    /// That group has been admitted, or refused.
    /// that is found by that name is checked to list `d`.
    /// that stands gets the last admitted row of its name there: a refused row does not hide it.
    /// that the definition has in the module's checked file, and the number that it gets where the file is loaded.
    /// that the outermost rule checked the node against.
    /// that the session prints once the check has ended ([`Table::an_open_line_brought`]). A goal is given the lines in force where it stands.
    /// that was spent on something refused or withdrawn counts for nothing, and what is withdrawn is what came last, so that is the place
    /// the `_`, or the application the argument was omitted from (as the metavariable's origin
    /// The `jump` of a step whose parent is `parent`. (Myers' skew-binary jump pointers, "An applicative random-access stack", 1983: a
    /// the `let`s that the record's types name, and those that they name in turn: each one's value, read back as `goal_tm` is, over the levels below the `let`'s; and that level
    /// the `module _` blocks it was declared in (spec §4.12): their parameters lead its
    /// the `module _` blocks that the declaration stands in ([`shows::Elab::modules`]): there the bare name of an item that was
    /// the `where` functions whose calls are shown by name
    /// The `where` names with the first segment of each opened name; and all the names whole, with the parts of those that are operators'.
    /// the abstract definition that the side's VALUE is stuck on at its head where the refusal stands, if it is stuck on one.
    /// the answer follows from the group's text and the blocks' alone.
    /// the answer follows from the group's text and the blocks' alone.
    /// the answer is the one that a session gives which holds them all.
    /// The arena does not share equal nodes: two terms are the same tree if they have one digest. Each node's is worked out once.
    /// the asker's own terms
    /// The binders beneath the place that a term of the kernel's mentions, each by its name, and whether it is a dimension. Empty if one of them is not the asker's, not found in
    /// The binders in scope at the place, the innermost first.
    /// the binders of the compiler of matches that a `_` in a pattern of the text passes over, each with the place of that `_` ([`shows::Cx::passing_over`])
    /// the binders that it bound beneath the goal's context before it asked the kernel, outermost first: the name that it gave each, and whether it is a dimension
    /// the binders that the elaborator made for the open places of a section, `(◌⊕ b)`: the text has no place to name one
    /// the binders that were in scope there
    /// the binders under which the two were noted and that do not stand at the place
    /// the blocks that the declaration stands in
    /// the built-in modules that were loaded from the cache, without the children of those
    /// the built-in prelude's ids once it is elaborated (the compiler of matches states its index
    /// The byte of `whole`, the whole name of `item`, at which the name that a text uses for it begins; what stands before it is its module's name, or its named block's.
    /// the bytes of the text at which the name is written
    /// The bytes that are left of the room.
    /// the cache to a fresh one (`crates/antt/tests/incremental_oracle.rs`). A group that is installed from its record, and a module that is loaded from its
    /// The cache's hashes ([`Table::digests`]) of what `globals`, the session that the rows stand for, has published.
    /// The caller records the read of the type's declaration through `note`.
    /// The calls in whose own text the walk stands. None of them is put there again: an argument that the served value drops can hold that very value.
    /// The cells themselves, and the ids of the filled ones in the order they were filled, for
    /// the check of antt's own work that reads each clause from its text, WHOLE: each clause's body
    /// The claims whose `told` is at most `depth`, newest first.
    /// The code behind the tactic's row that holds `number` ([`KernelRef::Tactic`]).
    /// the cofibration that could not hold, as it read on that visit
    /// the compiler of matches' own work. The steps of reading the bodies and the `where` blocks are `Terms`'
    /// the constant (`docs/kernel/sealed.md`): it is `u`, the definition's body, where `ψ` is assumed, and stuck elsewhere
    /// the context defines it, whether or not the value is shown
    /// The context in which the record's types are read back, and those types whose texts stand as recorded: each line's by its entry, and the goal's.
    /// the context that it stands over, as a later task can rebuild it: a part of the side in which no metavariable stands can still
    /// the context's depth
    /// The data type for which `d` was derived, if it was (§6.7). Such a definition has no row, and takes the parameters
    /// the declaration's level names, for printing a universe
    /// the declaration's level names, metavariable levels named
    /// The definition `holder`, which was in by its statement, has got the body of the sealed constant `sealed`.
    /// The definitions, data types and records that a text or a host declared among the rows of `file` filled since `mark`, in the order in which they were filled: each row's name, what
    /// the derivation library's, or among its recorded reads.
    /// the directory of data declarations (`crate::directory`).
    /// the directory of the admitted data declarations among the rows
    /// the display name of every binder of the context, by level (hidden ones too), as the
    /// the display names by level and the place ([`NfSpec::place`]) the goal was first printed by, and the level names as the task ends
    /// the entry of each admitted record's each field (its projection function `R.f`), by kernel
    /// the entry that is to hold the answer
    /// the expected type and the term's own ([`shows::Elab::show_val`])
    /// the faces the goal stands under, each a cofibration clause read back at the depth it was
    /// the fields of each constructor, by the constructor's number
    /// The filled rows with their ids: those that were set aside, those on the shelves, and this part's, each by position.
    /// The first filled row, in table order, for which `wanted` is true, with its id. The watch notes
    /// The first pair of whose value `node` is an instance, with how many open variables it has and what stands for each in `node`, the innermost first.
    /// the first that fits is put
    /// The fixity that its module gives the operator of that whole name.
    /// the fixity that the record's body declares for it
    /// the function or constructor whose argument was omitted, by its declared name; empty for a
    /// the goal's record as terms ([`Rendered::terms`]), until [`shows::Elab::finish_goal_records`] takes it
    /// the goal's type as printed
    /// the goal's type as read back for display (before tidying): what its normal-form job
    /// the goal's type read back at `depth` (metavariables filled in as far as solved when the
    /// the goal's type with the solutions filled in (a term, as [`NfSpec::goal`] is), if that differs from the type as recorded
    /// the group's recorded reads ([`Table::watch_rows`]).
    /// the group's recorder
    /// The hash of a set's member, while the set's own is worked out: [`Table::rhash`] has seen to it.
    /// The hash of the row `g`, which waits, is `hash`: its module's checked file says so, among what the module shows ([`Table::rhash`]).
    /// The hash of the row's interface record ([`crate::incr::key::rhash`]), worked out once, for as
    /// The header of the module that is being checked has been read ([`crate::scope::Admit::header_brings`]).
    /// The header's ways, as they stand for the group in hand, hold a start that is so written and stands for one item (`antt_text::show::Start`). They hold none for a qualifier,
    /// The holes of the text of the top-level group that is being admitted, in the order of their places ([`crate::scope::Scoped::holes`]): by its rank among them a hole is
    /// The host's term in which the place stands, if any ([`AGuest::is`]).
    /// the id of the first of `rows`
    /// The id of the row that stands for `item`, if it has one; for a field, the row of its projection function `R.f`. The watch does not
    /// The id of the row that stands for `item`, if that was declared under a `module _` block and has not left it. The watch does not see
    /// The id of the row that stands for the definition `d`, if it has one. The watch does not see this look: the caller notes it.
    /// The id the name has from now on.
    /// the ids of the rows in the order they were FILLED, for listing a module's or a group's
    /// The inverse of [`OfTheHeader::read_of`].
    /// the item at its levels, as a term
    /// the item is printed. A program that loads a library holds tens of thousands of rows, so this is kept small: the
    /// the item's row when it is asked for (a field's: from the row of its projection function `R.f`). The caller records each look through `note`, which is called whenever the item has a
    /// the items of which the runs that count have asked how they are written, where files may tell ([`around::Around::told_by_files`])
    /// The job is for [`crate::report::RecordInScope::paths`]. `spec`'s term is then a record value that holds the variables of [`Goal::records`], in that order.
    /// The job is for [`crate::session::CheckOptions::normal_form_of`]. `spec`'s term is then a pair of the term and its type, or `*` for none.
    /// the kernel context was replaced by a branch's, now `depth` deep (deeper by its proof
    /// The kernel has withdrawn items (`Globals::end_group`): a row filled since `mark` whose item is
    /// The kernel item `item` of a cached module was asked for at `place`, and has not entered.
    /// The kernel item as a map's key; a field's projection function, and a sealed constant, as the definition that it is. `None` if
    /// The kernel item that the row number `n` of the waiting ones waited for has entered (`d`: the definition, if it is one): the row stands for it from now on. It keeps its
    /// the kernel items that came while a stand was held, each with its stamp ([`Table::had_come`])
    /// the kernel signature each admitted data declaration was installed from, by id: the
    /// the kernel would have named it. The cache's name for the row begins with it ([`Table::stable_name`]). `None` in
    /// the kernel's words, with its terms
    /// the kernel-name prefix of the module that declared each (`None` for the entry file) and its
    /// the labels that lead to what it names, from the opened field
    /// the leading Π-binders of the declared type, in order, `Some` for an implicit one —
    /// the legend for them ([`shows::Elab::whose`]; empty when there is nothing to say)
    /// the level of the context that it is for
    /// The level of the name that is written, or projected from, for a value that is no variable. `depth`: the place's.
    /// the levels below the `let`'s, and that level. The rebuild defines them. (Filled in as `goal` is.)
    /// the levels of `unnamed_hyps`, as a set
    /// the levels of the instance variables of which `instances` says no
    /// the levels of those `lets` that the text can write, lowest first
    /// The lines `at`, each with its type, if it has one.
    /// The lines for the prints of `hole`, one for each module and levels. `hidden`: whether something of the file's hides that library.
    /// the lines of the context that stay, in order, if the context reads otherwise than as recorded
    /// The lines of the context whose text as recorded is too wide for a line, each by its entry as recorded, with its type as recorded: that type is laid out over
    /// The lines' and faces' values whose text as recorded is too wide for a line: they are laid out over lines (`report::Entry::value_lines`, `report::Face::lines`).
    /// the module has a child of that name; told of `Prim` alone
    /// The module of the header that passes the item `whole` on ([`HeaderSays::passed_on`]); empty if there is none, or the header in hand is another module's.
    /// The module that declares the item of the whole name `whole`, which the asker holds: one of antt's built-in modules, or [`around::Around::module_of`]. It goes by the name and by which
    /// the module that is being checked ([`antt_text::show::Home::prefix`]), and the bare names that its groups have declared so far
    /// the module that is being checked, for whatever is printed meanwhile: its own items are written as they
    /// the module that is being checked; the names that its `open` lines have brought so far; and the parts of the names of the
    /// the module that it was told of ([`antt_text::show::Home::prefix`])
    /// the modules from which the header takes names
    /// the most steps first
    /// the most steps first
    /// The name by which a reader writes the binder `id`, which is called `name`. In a host's term a binder around the term has the name that it is lent under, or none; but one that
    /// The name of a syntax that stands behind a word is among its spellings, `quote {◌}`. Its word counts as a part of an operator's name does:
    /// The name of the read ([`crate::records::ReadKind::HeaderBrings`]) of this question about `word`.
    /// The name that a text writes for `d` behind its data type, if `d` was derived for one that has a constructor of `d`'s own name ([`crate::names::given_way`]).
    /// The name that heads this node of this arena. If the node is a name and no more, that is the node itself. If it applies an
    /// the name that it is shown by
    /// the name that this token is: a binder, or the label of a projection
    /// the name, or the one part of an operator between its two operands
    /// the named binders that have no entry ([`shows::Cx::bind_phantom`]), oldest first: each with its name and the number of entries before it
    /// the named scrutinee of an enclosing `elim`: in scope, but its cases may not use it bare
    /// the names by which all of them are shown: of the place's context, then of the binders beneath it
    /// The names in scope at the place that have no entry in its context ([`shows::Cx::bind_phantom`]).
    /// the NAMES of the definitions admitted WITHOUT their body under `--allow-holes`: by kernel id,
    /// The names that `goal` or a `let` names and that a match has defined, and the `let`s that hold the constant of an `unfold … in`: the value as the record shows it, a term over the whole context, and the name's level. In that term each
    /// the names that `use` lines have brought for items in `solution`, the best first
    /// The names under which the printed term `text` shows variables of this context that the source cannot name where the print stands, in the
    /// the names, and each blank ([`Filled`]); its solution only if it touches this span
    /// the names, and the types of the groups that touch this span
    /// the nearest named block around it, `X.Y.`
    /// the nodes of `value`: no smaller term holds an instance of it
    /// the normal form of the term at this place ([`crate::session::CheckOptions::normal_form_of`])
    /// The note's words, for text that no visit elaborated.
    /// The number has the definition's PLACE behind the module's number: how many definitions of the module the kernel holds by then. An id
    /// The number of a promise's symbol (0), holder (1) or constant (2).
    /// the numbers of the module's first definition and of its last that has one of its own ([`crate::session::numbered`])
    /// the omitted argument's binder in that signature; its name is empty for a `_`
    /// the open place of a section, `(◌⊕ b)`
    /// The pairs that name none but the shared variables, and the calls that name others too: each by its number, with how many variables it stands over beyond the shared ones. Of the
    /// the parameters (the blocks' first) and indices of each sort, by the sort's number
    /// the part that is told of, and [`NfSide::is_around_the_part`]
    /// the parts of the names of the operators among `declared_here`'s names
    /// the parts of the names of the operators among its names ([`parts_of`])
    /// the parts of the names of the operators among those spellings ([`parts_of`])
    /// The place `span`, at which stands neither a node nor a name of its own ([`About::Place`]).
    /// the place of the text that the comparison was about, if it was one that had been put off and was being run again
    /// the place of the top-level group in hand
    /// the proposition symbols that are assumed where the refusal stands: an abstract definition unfolds there if all the
    /// the questions that the header's text answers yes, each with its word
    /// the record as terms
    /// The record of a goal whose type, or a face's value, is too large to show ([`shows::read_back_to_show`]): it says
    /// the refusal comes of a comparison of these two sides that failed. Not so for an index that a refusal names because it was not
    /// The refusal is not the declaration's first, but one that the first holds ([`ElabError::and_also`]), and only its long terms are computed. Each such refusal has a number of its own, from 1.
    /// the refusal stands in a signature or in a `data` or `record` declaration, of which no trial is run
    /// The row `g` stands for `kernel` from now on: it is listed under that item, unless an earlier row is (`in_blocks`, if it was declared
    /// The row `g` stood for `was`: it is listed under that item no more, and its name and hash are worked out anew.
    /// The row by which a text names `item`, and the part of `whole`, the item's whole name, that is the whole name of that row's item. An item with a row goes by its own, and
    /// The row of `g` if it is filled; `None` for a declared, empty cell and past the table's end.
    /// The row of a name. A row handed out while a recorded group is elaborated is checked against
    /// The row of an instance in scope, which the watch does not see.
    /// the row stands for no item.
    /// The row's STABLE name, by which cache keys and recorded reads refer to it (ids differ from
    /// The rows filled since `mark`, in the order they were filled.
    /// The rows noted apart since [`Table::watch_rows`].
    /// The rows noted since [`Table::watch_rows`]; the watch ends.
    /// The rows of `file` by the place of the declared name and that name. A report's span and name
    /// The rows of this part in the order in which they were filled, and a number that stays while that list only grows.
    /// the rows that the watch has stamped
    /// The rows that wait, from the number `from` on: each one's number and what it waits for.
    /// The run has ended: the items that it asked for and that had not entered, each once, in their order. If there is one, the run counts for nothing.
    /// The run of a top-level group begins: from now on a look at a waiting row is noted ([`Table::get`]).
    /// The same as a pattern reads the word, which looks at no binder of the group. The display asks so too, of a variable that cannot be written at the
    /// The same for lines of [`Goal::context`], by their names. A job has these or `fields`.
    /// the same for those lines of `context` that are computed ([`NfJob::lines`])
    /// the same of its value, with the depth that the value is scoped at
    /// The same, for whoever holds a record to the answer. The record may be stale, so this does not count for [`around::Around::told_by_files`].
    /// the same, in which proofs were left as they stand
    /// The same, with the tuples that `let`s take apart.
    /// The session has bound a native extension, and warns of these.
    /// the session's table
    /// The sets among `rows`, and among their members, whose members have not been looked up; and the unopened modules in which these lie.
    /// the side as a term, over the refusal's context, definitions not unfolded. `session/words/asked.rs` walks the two sides'
    /// the side as the refusal's message quotes it. With `at`, this ties the job to its refusal: if
    /// the side holds a hole or something undetermined, be it only a level: it is not normalized (but see `session::long_sides`)
    /// the signature qualifies; its generated definitions were refused when it was declared (that
    /// the signature: its elaboration, its horizon, §4.11's determination
    /// the size of the place's context
    /// the skeleton implicit arguments are matched against by name and brackets (spec §4.11)
    /// The spellings that the header of the module brings, or an `open` line in force (`opened`), and that a variable `name` hides: its own.
    /// The spellings under which the module can write a definition marked `pattern` bare, each with that definition: what its header brings, then what its groups have declared so far.
    /// the steps of the task (for a function run more than once, the reported run's; `DeclSteps::elaboration` adds the runs before it)
    /// the steps that the task had taken by then
    /// the steps that their comparison was given at the least
    /// The table is about to be told of another header for a while. [`Table::header_back`] takes what this gives.
    /// The table is taken apart with every field named and no `..`: whoever adds a field must say here whether it is held, or why not.
    /// the telescope by which the text reads a call of the variable, if it is a function that is being defined (`antt_text::copy::Variables::telescope`). The list ends at the
    /// the term that was read for a host, if the place lies in one
    /// the term's own type and the one expected of it, with what was solved by then; and, if a comparison that had been put off
    /// the terms that the name passes
    /// The text has named blocks. (A constructor of theirs may share its name with those of the header.)
    /// The text of `t`, a term over the `depth` binders of `scope` (`mentioned`: as for
    /// the text reads calls of the binder at this level by this telescope ([`shows::Cx::read_by`])
    /// the text writes the binder at this level only applied, and reads its calls by this telescope ([`shows::Cx::bind_function`])
    /// The texts of the goal's record that change once the metavariables solved since the hole was met are filled in:
    /// the tuple pattern, or the record's pattern, of a λ or a `let`, which holds names, `_` and patterns of those two kinds alone
    /// the two calls whose comparison was not finished
    /// the two types of the comparison that a limit stopped
    /// the type that another entry at this place has, a line break, and its computed form, if that reads otherwise ([`crate::session::CheckOptions::types_within`], `computed_types`)
    /// the type that it is held against, at the context's depth (`antt_text::copy::Copier::holding`)
    /// the types of the fields in `records` that can be computed after the task: [`NfJob::fields`], and a record value that holds those types in that order
    /// the types of the term variables that `goal`, the `lets` and these types themselves name, lowest first: each a term over the levels
    /// the value as recorded held the place of an `unfold … in` that waited, so the source has that form
    /// the value has one type, wherever it stands
    /// The value stays as it is among a blank's arguments, of which the printer leaves out a variable that no text can name: [`shows::WrittenAs::InAMark`].
    /// the value, and the depth that it is scoped at
    /// the value, at the context's depth
    /// the values of the boundary's faces that read otherwise than as recorded, as [`RecordTerms::faces`]
    /// The values that `shown`, the goal of this record, shows too wide for a line.
    /// the values that the boundary shows as terms
    /// The variable that it would mean, if it would mean one. [`Claimed::NOT_KNOWN`]: the claim only lifts the earlier ones.
    /// The variables that no text can name where the print stands, that are shown apart from their own names, and whose own names the TEXT wrote (`LiveBinder::written`: further out, say; not one that
    /// The watch that runs, if the row of `g` is set aside.
    /// The way to the item `whole`, if it ends in a row of which a host's table says [`crate::passes::Row::gives_its_levels`]: a `use` line can give the levels to that row's module.
    /// the whole names of the child modules of the native extensions that the session has enabled
    /// The word is the first segment of a qualifier and also the name of an item that a `use` line brings. Of `Prim`, also where a group declares that name.
    /// the word names a module before a dot: a qualifier's first segment, or a child of the module
    /// the word that tells this side from the other: "expected", "found"
    /// The words after "it stopped while".
    /// the words that a pattern writes as a label, `{x = p}`
    /// the write that follows it need not be one step.)
    /// the written `let`s that `goal` names, and those that they name in turn, lowest first: the definition as [`Rendered::lets`] has it, or else as it was elaborated, a term over
    /// them out unless something it keeps mentions one ([`shows::meta::MetaCxt::hole`]); in the order they were given
    /// there. (A rejected data type whose type the kernel holds has one row, an admitted one.) Of
    /// These symbols and those that they entail, worked out at the first call and kept: later calls don't run `bound`, which pushes the symbols in a symbol's bound.
    /// these terms, in order, at least one, and other text besides
    /// These texts stay as they are.
    /// They are noted apart, for a refusal that is kept ([`Self::rows_watched_aside`]).
    /// this body of a tube of boundary terms in a constructor's face, under the tube's cofibration, which is written at the span.
    /// This list without the pairs that show a value through a name at the level `end` or above.
    /// This list, moved to a context whose variables are those of the place at `levels`, in that order. A pair that names any other is left out.
    /// this look: the caller notes it.
    /// this node of this arena ([`crate::ast::Ast::tree`]), as a whole
    /// this operator section, past a proof position of the type it is checked at
    /// This place, for the texts of the goal's record whose context is `names`.
    /// this term, checked at a partial type `[φ] → A`, under `φ`
    /// this term, the `A`, `e` or `a` of a V form, under the form's `r = 0`
    /// this term, under a face or hypothesis that is itself written
    /// this.
    /// those are not noted: let it look at nothing but what tells the wanted row apart.
    /// those names, or their projections, that are written for a constructor's value ([`shows::WrittenAs::Whole`]): terms over the whole context
    /// those of `assumed` that are AXIOMS, by kernel id: the kernel does not tell an axiom from a declaration
    /// those of `hidden` that are an induction hypothesis no pattern has named (`(x → h)` names
    /// those rows, by the kernel's names for them
    /// two admitted rows the later answers: right for a later group's report, wrong for the earlier
    /// type or a constructor
    /// type, not through this)
    /// Undo what was done to the rows since `mark`: every cell made since is taken away, and every
    /// use says why it needs no read (crates/antt-elab/clippy.toml). Panics as [`Table::get`] does.
    /// was being run again and is about another text, the place of that text
    /// were shared and how many stood around the node: the digest of its value there, and the call as it was put.
    /// what [`Table::header_says`] goes by
    /// What a check has LEFT in the table, with no number of this run in it: each entry under a kind and a stable name. It is for a test that holds a session over
    /// What a copier is told of the items' implicit positions (`antt_text::copy::Copier::knowing_implicits`). An answer is made from
    /// What a later print by these names is told of the variables, beside the names.
    /// what a nested action `(← t)` of a `do` statement gave: the action's words
    /// what a tactic says that it is doing
    /// what each level of the context binds, so the small task can rebuild it: a term variable
    /// what each name of the text refers to
    /// What earlier puts have worked out of a pair that names none but shared variables, so that the many lines of one goal do not work it out again. By the pair's number, how many variables
    /// what else the record shows that can make it list a binder (assumptions, the faces' cofibrations, endpoints and patterns), each with the
    /// What has come into the kernel since [`Table::what_came_stays`] was last called is other modules': it has no place among the definitions of the module in
    /// what is derived for a private data type is as private as the type. The caller records the look at the row through `note`.
    /// what is left of [`MOST_NODES_MATCHED`]
    /// what is made beneath leaves these behind: a metavariable or a hole leaves them out of its telescope, but for one that its type mentions
    /// What is shown goes into a goal or a refusal, under which the `use` lines that it supposes are listed ([`Supposed`]).
    /// what it was solved to, with every solved metavariable filled in; `None` if it was not
    /// What lies around `module`, whose imports are `imports`, for its print. `None`: this is no host's entry.
    /// What one task took.
    /// What stands before the word in the name of a recorded read. No spelling begins so, but for the last.
    /// What stands for that code in the cache ([`Table::enter_tactic`]).
    /// What stands in `node` where `value` first names each of its `open` innermost variables. (That `node` IS `value` with these put in is for the caller to see.)
    /// what stands there, for a reader who cannot go by `span`
    /// what the branch of that visit assumed, if anything
    /// what the elaborator made it for, if the text has no binder for it at all
    /// What the elaborator made the variable at `level` for, if it is the open place of a section or one of `hypotheses_of`.
    /// what the kernel admitted for it, or `Unadmitted`: fixed when the row is filled, but that a row
    /// What the kernel holds for the report of `name` at `place`; `stands`: it is admitted, or
    /// What the kernel holds now stays: no group of the kernel's is open. So [`Table::number_the_next`] need not count it again.
    /// What the kernel read is listed ([`crate::incr::Recorder::refused`]).
    /// what the kernel will call it
    /// what the member's name passes in the set's own file
    /// What the question is for and the ways round it, for the end of the message.
    /// What the row stands for in the kernel, and nothing else of the row: which item, of what
    /// What the row that holds [`KernelRef::Waiting`] of `n` waits for, or waited for.
    /// What the session warns of in the native extensions that it has enabled, in the order in which they were bound: made when the
    /// What the signature calls the argument that was bound at `level` after [`shows::Cx::before_the_argument`].
    /// what the text leaves out, in words; the place of the call that leaves it out; and the steps for which comparisons went on without
    /// what the two sides are: "types", "indices"
    /// what the variable is
    /// what was elaborated for the tuples that `let`s take apart, where one may hold the constant of an `unfold … in`
    /// what was noted when the guard was made (an enclosing question),
    /// where `faces` has any: the goal's type as the record will show it, which they are held against (`antt_text::copy::Copier::holding`)
    /// where `ty` names a variable of its context or an item, in the text's order
    /// where `value` is given: the line's type, at the context's depth, with the solutions filled in, which the value is held against (`antt_text::copy::Copier::holding`)
    /// Where it comes to those two types, it compares them again and leaves where they part in `pointed` ([`refused`])
    /// where it lies: its module, by the loader's number, and its number in the body of the module's checked file (`crate::by_need`)
    /// where it was introduced, is among `assumed`)
    /// where the declaration stands
    /// Where the hashes of the session's kernel items are kept, each from when it is first asked for
    /// where the refusal stands
    /// where the refusal stands
    /// Where the table stands now: hand it to [`Table::entered_since`] or [`Table::roll_back`].
    /// where the text binds it as `_`, if it does
    /// where the text names it, by whatever name
    /// where there is no pair of normal forms, because one was not computed or could not be
    /// where this table stands, if it was put back to a stand ([`Table::stand_at`])
    /// Whether `e` is the refusal that each of `jobs` has a side of, but for those of later refusals. (It is spelled once for them all: its terms may be long.)
    /// whether `left_behind` holds anything
    /// Whether `module` is the whole name of a named block of another module.
    /// Whether `name` is a module's for the display: some kernel item's name begins `name.`, and it is
    /// Whether `name` is a part of the name of an operator that such a line brought.
    /// Whether `of` holds of `word` in the module that is being checked.
    /// Whether `so` holds of what the group in hand binds.
    /// Whether `term`, the copy of `t`, is laid out in the core text format as the plain printer prints `t`; true without a look where a
    /// Whether a group of this module has declared `name`.
    /// Whether a line `from module {levels} use rest` is supposed from now on. Not if it gives other levels already.
    /// Whether a line brings an operator with the part `word`, or, unless `as_a_part`, `word` itself. If none does, none will.
    /// Whether an `open` line of the module brought the name `name`, in whatever block.
    /// Whether it is a mark, `‹out of reach home.A.x›`: no text can name the item at the place, so nothing can be written with it.
    /// whether it is a sealed constant ([`KernelRef::Sealed`]); else a plain definition ([`KernelRef::Def`]), a record or a field
    /// whether it is told as computed
    /// whether it shows a metavariable, a level's or a hole among them.
    /// Whether no text here can name the item `whole`, declared as `name` with no `pub`: it is of a module that is neither this one nor above it, or of a named block that is not around the place.
    /// Whether one of the spellings of [`Self::bound_in_the_group`] is an operator's name that has the part `part`: `+` under a variable `◌+◌+◌`. So
    /// whether other parts have been set aside ([`Table::set_aside`])
    /// Whether the group in hand binds `spelling` somewhere in its own text, or a `module _` block around it does ([`Table::group_binds`]). So
    /// whether the kernel context was built one binder at a time up to this step, from the empty context or from a branch entered there
    /// Whether the last name of `path` may stand for it, from now on.
    /// Whether the line that brings `path` gives the levels `met`. The first call settles what it gives: `met` if `wanted`, else none. `None`: there is no such line, or it gives none.
    /// Whether the project lets a path of the module that is being checked begin with `word` ([`around::Around::begins_a_path`]). A host's entry knows its mounts alone.
    /// Whether the row by which a text names `item` ([`Self::row_that_names`]) is private to a module that is neither this one nor above it, so that no text of this module can name the item:
    /// Whether the run in hand has missed an item so far, or a name was looked up in a module that was left unopened.
    /// whether the signatures of LOADED data declarations are kept there too: for a run that writes some of them again
    /// Whether the text may not use the variable at `level`, though a print shows it with no remark: an `elim` around the place matches on it, or it is
    /// Whether the variable at `level` is an induction hypothesis that no pattern has named.
    /// Whether the variable at `level` is not to be shown as `name` where no text can write it: the name's newest claim is for something else. `depth`: as for [`Self::claims`].
    /// Whether there is a kernel item of exactly that name: in the kernel, or among the definitions of cached modules that have not entered it. No miss:
    /// which entry of [`Rendered::boundary`]
    /// which entry of the context as recorded
    /// which item, the first that was filled if several do ([`Table::row_in_a_block`]). No other row is left unlisted:
    /// which of [`shows::Elab::goals`] this is for
    /// which of the terms above [`shows::Elab::bound_once`] has made
    /// which positions of a data declaration's own items are implicit, while it is handed over ([`Lent`]); else empty
    /// Which row stands for which kernel item, the first that was filled, for the printer ([`Table::telescopes`]); kept as
    /// which two things were compared there
    /// while a group is admitted: the spellings of `header` that the group's own text binds ([`Table::group_binds`])
    /// while a group is admitted: what its own text binds ([`Table::group_binds`]), one entry for each group in hand, the innermost last
    /// while a module of an import graph is checked: the first segments of the names of the built-in
    /// while a module of an import graph is elaborated, and for an entry file after its check too: what lies around it, for how an item is written to whose
    /// while a module of an import graph is elaborated: how its definitions are numbered ([`Table::number_the_next`])
    /// While a recorded group is elaborated ([`Table::watch_rows`]): the watch's number. 0 while there is no watch
    /// while a top-level group runs ([`Table::begin_a_run`]): the items that it asked for and that had not entered; `None` otherwise
    /// while a trial run of the help with `unfolding` is under way, whose prints get less work (`seen.rs`, `MOST_MEASURED`)
    /// Whoever asks keeps the answer in a read (`Recorder::out_of_reach`).
    /// whoever gives such a row a place with a width, and the name of the declaration there, breaks
    /// whoever needs nothing of the kernel's item there asks [`Table::whether_it_waits_or_not`].
    /// whose item the kernel withdraws becomes `Unadmitted` ([`Table::unadmit_since`], which makes
    /// whose token is the name in the `open`'s list.)
    /// why there is none
    /// with holes that stands in by its signature. Written where an axiom is admitted, and where a row that comes from the cache says that it
    /// With one more task.
    /// With that: the term is not the part itself, whose job comes later, but the type of the binder of this number, or, with no number, its [`error::PartLeft::within`].
    /// Write a declared row. It stays, unless [`Table::roll_back`] takes it out again.
    /// written by, `None` for a binder that no written name finds
    /// wrong parts of a record value or a tuple. While this is noted nothing takes its place ([`shows::Elab::deciding`],
    /// §6.7's derived definitions, per SORT of each data declaration that qualified (by
    /// — shown with that said
    ];
    ];
    ];
    a_part: Option<Box<(error::PartLeft, Option<Option<usize>>)>>,
    about: About,
    AChild,
    AFixity,
    AFunction(Name),
    AHostsOwn,
    AHypothesis(Option<Name>, bool),
    Alias { lvl: Lvl, name: Name },
    all: Binds,
    AMatch,
    AMatchedArgument(u32),
    AModule,
    AnAction(String),
    antt_text::atoms::atoms(if operator { name } else { "" })
    antt_text::names::symbol_parts(symbol)
    any
    APart,
    applied: std::collections::BTreeMap<String, (String, usize)>,
    AppliedOnly(Lvl, Telescope),
    AReader,
    around: Option<around::Around>,
    around: surface::Surface<Option<(Lvl, Name, Option<TmId>)>>,
    as_shown: impl Fn(TmId) -> TmId,
    AsAName,
    ASection,
    AsOneItem,
    Assign(usize, crate::live_scope::LiveBinder),
    assumed: Option<String>,
    at: Span,
    at: Span,
    AtAPartialType(TmRef),
    ATupleOfNames,
    AWord,
    barred: crate::hash::TextSet<String>,
    becomes: &'static str,
    before: Option<usize>,
    Begin(Vec<std::sync::Arc<str>>),
    BeginsAPath,
    below: u32,
    beneath: Vec<(String, bool)>,
    beside: Vec<Part>,
    Bind {
    Binders,
    binders: u32,
    binds: u32,
    bound: Rc<std::cell::Cell<Option<usize>>>,
    Box::new(move |name: &str| {
    Brings,
    by_hole: std::collections::BTreeMap<Option<(u32, u32)>, Supposed>,
    ByThePlace,
    ByTheValue,
    calls: std::cell::RefCell<Map<PairAt, TmId>>,
    came: Vec<hand::Came>,
    came_lately: Map<antt_terms::globals::ItemRef, u32>,
    Checked,
    Checkpoint,
    claimed: crate::pvec::PVec<Claimed>,
    Clauses,
    clippy::disallowed_fields,
    clippy::disallowed_fields,
    closed: std::cell::OnceCell<meta::ClosedEntry>,
    Cof,
    Computed,
    Con(ConRef),
    Confirmation,
    const NOBODY: Asker<'static> = Asker {
    const NOT_KNOWN: Option<Lvl> = Some(Lvl(u32::MAX));
    const WORDS: [(OfTheHeader, &str); 13] = [
    copier: antt_text::copy::Copier<'e>,
    copier: impl Fn() -> antt_text::copy::Copier<'a>,
    counted: u128,
    crate::fixity::is_operator_name(name) && !text.contains(name)
    crate::matter::NamedItem::made(None, None, crate::names::shown(bare).into_owned(), false)
    crate::matter::NotYet::of(
    cut: Option<hand::Cut>,
    cut_short: bool,
    Data(SortRef),
    Declared,
    declared_here: (std::sync::Arc<str>, hand::Since),
    declared_here: (std::sync::Arc<str>, hand::Since),
    declared_parts: hand::Since,
    declared_parts: hand::Since,
    Def(DefId),
    depth: u32,
    depth: u32,
    depth: u32,
    depth: usize,
    derived::free_levels(ts, t, depth, &mut |_| any = true);
    derived::free_levels(ts, t, depth, &mut |l| {
    determined: std::cell::Cell<bool>,
    digests: std::cell::RefCell<Map<PairAt, crate::fillings::tree::TreeDigest>>,
    Dim,
    display: &'a Display,
    display: &Display,
    display: &Display,
    display: Rc<Display>,
    e: &Denied,
    elaborated: AsElaborated,
    enclosing: Option<Deciding>,
    entered: usize,
    entered: Vec<GlobalId>,
    entered_as: u64,
    ev: LinEv,
    Face(usize),
    false
    Field(DefId),
    Field,
    fields.reverse();
    fill: &mut dyn FnMut(&mut S, TmId) -> TmId,
    Fillings(Span),
    Finished(Box<ElabError>),
    first: u128,
    first: u32,
    fn a_hosts_own(&self, level: Lvl) -> Option<MadeFor> {
    fn a_level_list_keeps_the_order_given_and_a_long_one_is_dropped_without_recursion() {
    fn a_level_set_answers_like_a_set_and_a_clone_is_its_own() {
    fn a_long_chain_of_contexts_is_freed_on_a_small_stack_and_whole() {
    fn a_metavariables_spine(&mut self, node: TmId, under: u32) -> Option<TmId> {
    fn a_part_bound_in_the_group(&self, part: &str) -> bool {
    fn a_step_of_a_context_stays_small() {
    fn add(&mut self, l: Lvl) -> bool {
    fn add_assign(&mut self, other: PhaseSteps) {
    fn agree(
    fn and_what_comes(&self) -> BodiesRead {
    fn append(&mut self, more: Few<T>) {
    fn argument_bound_at(&self, level: Lvl) -> Option<Name> {
    fn around_for(&self, whole: &str) -> Option<&around::Around> {
    fn at(&self, t: TmId, open: u32, given: &[Option<TmId>], under: u32) -> Option<TmId> {
    fn below(&self, ts: &Terms, end: u32) -> WrittenNow {
    fn charge(&mut self, t: TmId) -> Option<()> {
    fn claims(&self, depth: Lvl) -> impl Iterator<Item = Claimed> {
    fn copy(
    fn copy_keeping_the_names(
    fn default() -> At {
    fn default() -> Few<T> {
    fn default() -> ForTheCache {
    fn definitions(&self, depth: u32) -> Vec<Option<TmId>> {
    fn definitions_and_wholes(&self, depth: u32) -> Vec<Option<TmId>> {
    fn deref(&self) -> &[DefId] {
    fn deref(&self) -> &[SetEntry] {
    fn deref(&self) -> &[T] {
    fn deref(&self) -> &antt_terms::Error {
    fn drop(&mut self) {
    fn drop(&mut self) {
    fn drop(&mut self) {
    fn drop(&mut self) {
    fn drop(&mut self) {
    fn eq(&self, other: &Denied) -> bool {
    fn extend(&mut self, more: Few<T>) {
    fn extend(&mut self, run: Vec<Lvl>) {
    fn fitting(&mut self, node: TmId, under: u32) -> Option<(usize, u32, Vec<Option<TmId>>)> {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
    fn free_the_chain(&mut self) {
    fn from(all: Vec<SetEntry>) -> Members {
    fn from(all: Vec<T>) -> Few<T> {
    fn from(f: FailedFace) -> Deciding {
    fn from(f: FailedTypes) -> Deciding {
    fn from(refused: antt_terms::Error) -> Denied {
    fn from_iter<I: IntoIterator<Item = DefId>>(symbols: I) -> Self {
    fn given_in(&mut self, value: TmId, open: u32, node: TmId) -> Option<Vec<Option<TmId>>> {
    fn gives_way(&self, level: Lvl, name: Name, depth: Lvl) -> bool {
    fn has(&self, l: Lvl) -> bool {
    fn has_the_hash_that_was_stated(&self, globals: &Globals, g: GlobalId) {
    fn hover_text(
    fn in_order(&self) -> Vec<Lvl> {
    fn is_for_another_than(&self, level: Lvl) -> bool {
    fn jump_of_a_step_after(parent: Option<&Rc<Lin>>) -> Option<std::rc::Weak<Lin>> {
    fn kept_by_a_block(&self, whole: &str) -> Option<antt_text::show::Spelling> {
    fn key(self) -> Option<(u8, u32, u32)> {
    fn level_and_name(self) -> Option<(u32, Name)> {
    fn list(&self) -> std::sync::MutexGuard<'_, (usize, crate::hash::Set<DefId>)> {
    fn lists_the_row_of(&mut self, g: GlobalId, kernel: KernelRef, in_a_block: bool) {
    fn made_for(&self, level: Lvl) -> Option<MadeFor> {
    fn memo_of(&self, g: GlobalId) -> &RowMemo {
    fn message(&self) -> String {
    fn misses(&self, item: (usize, u32), place: &std::panic::Location<'_>) {
    fn moved_out_of(&mut self, bound: u32, t: TmId) -> Option<TmId> {
    fn note(
    fn note(&self, g: GlobalId, at: &'static std::panic::Location<'static>) {
    fn of(scope: &crate::live_scope::LiveScope<'_>, depth: usize) -> ContextNames {
    fn of_rows<'t>(rows: impl Iterator<Item = &'t Global>) -> ByPlace {
    fn over(depth: u32) -> WrittenNow {
    fn over_the_variables(&self, ts: &Terms, levels: &[u32]) -> WrittenNow {
    fn push(&mut self, one: T) {
    fn put(&mut self, t: TmId, under: u32) -> TmId {
    fn put(&self, by: (&Terms, antt_terms::StackBudget), over: u32, t: TmId) -> TmId {
    fn put_sharing(
    fn row_mut(&mut self, g: GlobalId) -> &mut Global {
    fn row_that_names<'w>(
    fn settle_a_member(&mut self, globals: &Globals, n: u32) -> Result<(), String> {
    fn shut_owner(&self, whole: &str) -> Option<usize> {
    fn sort_that_derived(&self, globals: &Globals, d: DefId) -> Option<SortRef> {
    fn stands_no_more_for(&mut self, g: GlobalId, was: KernelRef) {
    fn text_and_names(
    fn through(&self, ts: &Terms, depth: u32) -> Option<u32> {
    fn types_of(&self, at: &[usize]) -> Vec<(usize, TmId)> {
    fn unwatched<R>(&self, f: impl FnOnce() -> R) -> R {
    fn watched_as<R>(&self, watch: u64, f: impl FnOnce() -> R) -> R {
    fn wide_values(&self, shown: &Goal) -> Vec<WideValue> {
    fn with_output_cap(self, bytes: usize) -> Self {
    fn with_what_they_entail(&self, bound: impl Fn(DefId, &mut Vec<DefId>)) -> &Set<DefId> {
    fn words(&self) -> &[crate::hash::TextSet<String>; 2] {
    fn written_by(&self, id: BinderId, name: Name) -> Option<Name> {
    Folded(DefId),
    for &t in terms {
    for (id, slot) in surface.innermost_first_by_id() {
    for (k, (x, domain)) in telescope.into_iter().enumerate().rev() {
    for (label, value) in (0..fields.len()).map(|k| ts.field(fields, k)) {
    for (lvl, telescope) in telescopes {
    for part in e.message.found() {
    for part in e.parts() {
    format!(
    found.reverse();
    found: std::sync::OnceLock<Vec<SetEntry>>,
    FoundAgain(std::sync::Arc<[antt_text::copy::Found]>, bool),
    functions: &[(Lvl, Name, Telescope)],
    functions: impl Iterator<Item = &'c [crate::scope::Clause]>,
    group_bound: Vec<std::sync::Arc<GroupBinds>>,
    Guest(Reach, u32),
    guest: &crate::ast::Guest,
    guest: Option<Rc<AGuest>>,
    Head(u32, TmRef),
    HeadAtItsUse,
    header: std::sync::Arc<Header>,
    header: std::sync::Arc<Header>,
    header_rebound: Vec<String>,
    here: &BroughtHere,
    hidden: LevelSet,
    Hide(Vec<(Lvl, Option<bool>)>),
    Hold(std::sync::Arc<str>),
    home: antt_text::show::Home,
    hypotheses_of: Vec<(Lvl, Option<Name>, bool)>,
    if !places.is_empty() {
    if (guest.lent.iter()).all(|o| lent.next().is_some_and(|it| alike(it, o)))
    if let Some((_, at)) = display.passed_over.iter().rev().find(|(l, _)| *l == lvl) {
    if text.contains(&format!(".«{field}»")) {
    if unfolds {
    Implicit,
    implicits_shown: bool,
    in_blocks: Map<(u8, u32, u32), GlobalId>,
    InABlock,
    InAPattern,
    InAV(TmRef),
    inside: Vec<usize>,
    instances_aside: bool,
    is: (u32, u32),
    is: Option<Lvl>,
    is_a_call: bool,
    is_a_hand: bool,
    is_a_part: bool,
    is_a_walks: bool,
    is_loading: bool,
    Item(KernelRef),
    ItsBuilder,
    jump: Option<std::rc::Weak<Lin>>,
    Kernel { depth: u32 },
    Label,
    last: u128,
    leaves_some_behind: bool,
    left: std::sync::Arc<std::sync::atomic::AtomicUsize>,
    left: usize,
    left_behind: LevelSet,
    len: u32,
    let (_, id, slot) = (surface.numbered().into_iter())
    let (before, after) = (!begins_with_a_hole(name), !ends_with_a_hole(name));
    let (mut nodes, mut sum, mut todo) = (0, 0u64, vec![(t, 0)]);
    let (mut order, mut met) = (Vec::new(), vec![false; depth as usize]);
    let (mut stack, mut seen) = (vec![t], crate::hash::Set::new());
    let (mut work, mut met) = (vec![t], crate::hash::Set::new());
    let (noted, through_every_binder, differing) = WAYS_TO_THE_NAMES.get();
    let (uncounted, mut gone) = (&mut termmap::Uncounted::in_a_task(stack), Vec::new());
    let (whole, mut cof) = (cof, cof);
    let [names, parts] = here.words();
    let alike = |a: &crate::scope::OpenedHere, b: &crate::scope::OpenedHere| {
    let bare = antt_text::names::bare;
    let begins = begins.filter(|text| !text.contains('`')).map(|text| {
    let bound = |name: &str| (opened.iter()).any(|o| o.bound_in_the_group && o.name == name);
    let dotted = format!(".{field}");
    let field = head.rsplit('.').next().unwrap_or(head);
    let known = std::cell::RefCell::new(Map::<Box<str>, bool>::default());
    let mark = antt_text::show::NOT_REACHED;
    let markers = &whole[cof.len()..];
    let more = [
    let moved = ts.rebuild_free_vars(t, &mut |ts, _, i, under| match i.checked_sub(by) {
    let mut any = false;
    let mut fields = Vec::new();
    let mut found = [false; 3];
    let mut found = Vec::new();
    let mut k = 0;
    let mut lent = opened.iter().filter(|o| o.lent);
    let mut list = Vec::new();
    let mut names: Vec<std::sync::Arc<str>> = Vec::new();
    let mut out: Vec<Option<(Name, BinderId)>> = vec![None; n as usize];
    let mut out: Vec<String> = toks.iter().map(|s| (*s).to_string()).collect();
    let mut parts = 0;
    let mut places: Map<u32, Option<(u32, u32)>> = (noted.iter())
    let mut said = crate::message::Parts::default();
    let mut said = e.message.plain().finding();
    let mut seen: Set<std::sync::Arc<str>> = Default::default();
    let mut seen: Set<u32> = Set::default();
    let mut telescope = Vec::new();
    let mut todo: Vec<&[crate::scope::Clause]> = functions.collect();
    let mut unfolds = false;
    let mut walked = Set::default();
    let mut whole = None;
    let mut work: Vec<(u32, bool)> = (0..depth).rev().map(|l| (l, false)).collect();
    let name = head.rsplit('.').next().unwrap_or(head);
    let names_an_item = |word: &str| {
    let no_entry: Map<BinderId, Name> = (display.no_entry.iter())
    let operator = crate::fixity::is_operator_name(name);
    let own = guest.lent.iter().map(|o| crate::scope::OpenedHere {
    let position = |(k, x): (usize, &Option<ImplicitBinder>)| match x {
    let start = id
    let Tm::Rec(fields) = ts.get(literal) else {
    let toks: Vec<&str> = cof.split(' ').collect();
    let what = if value { "value" } else { "type" };
    let why = match steps == SHOWN_STEPS {
    levels: Vec<(String, Option<String>, bool)>,
    limit: Option<usize>,
    Line(usize),
    line: impl Fn(u32, bool) -> Option<Vec<(TmId, u32)>>,
    lines: std::collections::BTreeMap<String, String>,
    list
    list: &'a WrittenNow,
    literal: TmId,
    log: parts::Log,
    loop {
    loop {
    lvl: Lvl,
    match (kind, name.rsplit_once('.')) {
    match begins.filter(|reached| !reached.is_empty()) {
    match found {
    match only {
    match ts.get(t) {
    matched: LevelSet,
    may_be: fn(&Terms, TmId) -> bool,
    memo: Vec<RowMemo>,
    missed: std::cell::RefCell<Option<Vec<(usize, u32)>>>,
    missed: std::sync::Arc<std::sync::atomic::AtomicBool>,
    modules_of_an_entry: Option<std::sync::Arc<around::Nodes>>,
    move |l| l < below && names.writable(l as usize) && !display.matched.has(Lvl(l))
    moved.ok()
    mut t: TmId,
    mut t: TmId,
    n: u32,
    Name(TokIx),
    Name,
    name: &str,
    name: Name,
    name: std::sync::OnceLock<std::sync::Arc<str>>,
    Names,
    names.into()
    names: &'a crate::live_scope::LiveScope<'_>,
    names: ContextNames,
    names: ContextNames,
    names: Vec<(BinderId, Name)>,
    names: Vec<(usize, String, usize)>,
    names_an_item(name)
    native_warnings: Vec<crate::session::native_walk::NativeWarning>,
    nested: usize,
    no_entry: crate::pvec::PVec<(BinderId, Name, u32)>,
    Node(u32, TmRef),
    NoNormalForm,
    NormalForm,
    NormalFormButForProofs,
    noted: Vec<std::cell::Cell<u64>>,
    noted_here: std::cell::RefCell<Map<GlobalId, u64>>,
    Nothing,
    now: Option<(u32, u32)>,
    now: u32,
    numbers: std::cell::Cell<Option<Numbers>>,
    of: std::sync::Arc<str>,
    one_by_one: bool,
    only: Option<&crate::matter::clauses::OnlyLines>,
    only_lines_in_words(only_lines(ts, t).as_ref())
    open: u32,
    opened: &[crate::scope::OpenedHere],
    opened: (std::sync::Arc<str>, hand::Since, hand::Since),
    opened: (std::sync::Arc<str>, hand::Since, hand::Since),
    opened: std::sync::Arc<[crate::scope::OpenedHere]>,
    order
    Other,
    out
    out.join(" ") + markers
    out_of_turn: Map<DefId, u32>,
    over: u32,
    pairs: Vec<WrittenPair>,
    parent: Option<Rc<Lin>>,
    parts: crate::hash::TextSet<String>,
    parts: std::collections::BTreeSet<String>,
    passed_over: Vec<(Lvl, Span)>,
    PassedOn,
    Patterns(Option<&'t [(Span, Option<String>)]>),
    patterns: Vec<(String, GlobalId)>,
    patterns: Vec<(usize, u32, (u32, usize))>,
    Place,
    place: u32,
    pretype_reasons(ts, t, &mut found);
    Prf,
    Printed(usize),
    printer: antt_text::print::Printer<'e>,
    Printing(Box<FailedFace>),
    PrintingTypes(FailedTypes),
    Projection,
    promised: usize,
    promised_looks: std::cell::RefCell<crate::hash::Set<GlobalId>>,
    promised_names: crate::hash::TextMap<std::sync::Arc<str>, GlobalId>,
    pub about: About,
    pub actual: Part,
    pub again: Option<Span>,
    pub against: Option<TmId>,
    pub against: Option<TmId>,
    pub ambient: read_again::Ambient,
    pub anonymous: bool,
    pub around: Option<around::Around>,
    pub as_data: Option<(crate::matter::Compared, crate::matter::SideIs)>,
    pub as_recorded: bool,
    pub asked: Option<TermNoted>,
    pub assumed: std::collections::BTreeMap<u32, (Option<String>, String)>,
    pub assumed: Vec<(TmId, u32)>,
    pub assumed: Vec<(TmId, u32)>,
    pub assumed: Vec<DefId>,
    pub at: Span,
    pub at: Span,
    pub at: Span,
    pub at: std::ops::Range<u32>,
    pub at: usize,
    pub at: usize,
    pub at_a_limit: bool,
    pub axiom: bool,
    pub axioms: std::collections::BTreeSet<u32>,
    pub back: bool,
    pub beside: Vec<(TmId, u32)>,
    pub binder: ImplicitBinder,
    pub blank: Blank,
    pub blank: Option<Span>,
    pub blocks: ModulePrefix,
    pub blocks: ModulePrefix,
    pub blocks: std::sync::Arc<[(BlockId, u32, u32)]>,
    pub bound: Vec<Bound>,
    pub bound_as: Vec<String>,
    pub boundary: Vec<Face>,
    pub by_a_star: bool,
    pub by_lines: Vec<ByALine>,
    pub by_then: std::cell::RefCell<Option<(Part, Part, Option<Span>)>>,
    pub calls: [antt_text::show::Term; 2],
    pub calls_stay: bool,
    pub cofibration: Option<String>,
    pub const ALL: [Phase; 6] = [
    pub const SHOWN: usize = 5;
    pub const WORTH: u64 = 10_000;
    pub context: Vec<Entry>,
    pub covered: Option<Vec<String>>,
    pub cut: Option<crate::report::CutBy>,
    pub data_sigs: Map<DataId, antt_terms::data::DataSig>,
    pub declared: std::sync::Arc<[std::sync::Arc<str>]>,
    pub defined: bool,
    pub depth: u32,
    pub derived: std::collections::BTreeMap<(u32, u32), derived::SortDerived>,
    pub determined: Vec<Option<determined::How>>,
    pub differ: bool,
    pub dimension: bool,
    pub expected: Part,
    pub faces: Vec<FaceTerms>,
    pub faces: Vec<FaceTerms>,
    pub faces_against: Option<TmId>,
    pub faces_bear: bool,
    pub failed: std::cell::RefCell<Option<FailedAttempt>>,
    pub field_types: Option<(Vec<(usize, usize)>, TmId)>,
    pub fields: &'a [Vec<Option<ImplicitBinder>>],
    pub fields: Map<(antt_terms::syntax::RecordId, u32), GlobalId>,
    pub fields: Vec<(usize, usize)>,
    pub file: crate::scope::FileId,
    pub filled_in: bool,
    pub fixity: Option<crate::ast::Fixity>,
    pub fn about(&self) -> String {
    pub fn an_open_line_brought(&self, name: &str) -> bool {
    pub fn an_open_line_brought_the_part(&self, name: &str) -> bool {
    pub fn and(self, one: &antt_terms::globals::TaskCost) -> Took {
    pub fn as_str(&self) -> &str {
    pub fn begins_a_path(&self, word: &str) -> bool {
    pub fn bound_in_the_group(&self, spelling: &str) -> bool {
    pub fn declare(
    pub fn declare_aligned(&mut self, g: GlobalId) -> Unfilled {
    pub fn digests(&self) -> &antt_text::digest::Digests {
    pub fn doing(&self) -> String {
    pub fn enter_row(&mut self, scope: &mut crate::scope::GlobalTable, row: Global) -> GlobalId {
    pub fn enter_tactic(
    pub fn entered_since(&self, mark: RowMark) -> &[GlobalId] {
    pub fn fill(&mut self, declared: Unfilled, mut row: Global) -> GlobalId {
    pub fn filled(&self, g: GlobalId) -> Option<&Global> {
    pub fn find_row(&self, wanted: impl Fn(&Global) -> bool) -> Option<(GlobalId, &Global)> {
    pub fn get(&self, g: GlobalId) -> &Global {
    pub fn group_binds(&mut self, brought: &[String], all: &Binds) -> (usize, usize) {
    pub fn group_declares<'n>(&mut self, names: impl Iterator<Item = &'n str>) {
    pub fn group_done(&mut self, before: (usize, usize)) {
    pub fn hashes<'a>(&'a self, globals: &'a Globals) -> antt_text::digest::DigestsOf<'a> {
    pub fn header_qualifiers_read(&mut self, heads: &[String]) {
    pub fn header_read(&mut self, says: HeaderSays) {
    pub fn header_says(&self, of: OfTheHeader, word: &str) -> bool {
    pub fn hidden_by_a_variable(&self, name: &str, opened: &dyn Fn(&str) -> bool) -> Vec<String> {
    pub fn id(&self) -> GlobalId {
    pub fn index_data(&mut self, globals: &Globals) {
    pub fn is_a_mark(&self) -> bool {
    pub fn kernel_of(&self, g: GlobalId) -> KernelRef {
    pub fn left(&self) -> usize {
    pub fn left_behind(&self, globals: &Globals) -> std::collections::BTreeMap<String, String> {
    pub fn len(&self) -> usize {
    pub fn mark(&self) -> RowMark {
    pub fn module_named(&self, globals: &Globals, name: &str) -> bool {
    pub fn name(self) -> &'static str {
    pub fn named_by_a_row_that_is_private_elsewhere(
    pub fn native_warnings(&self) -> &[crate::session::native_walk::NativeWarning] {
    pub fn new(bounds: crate::report::WholeTypes) -> HoverRoom {
    pub fn of(one: &antt_terms::globals::TaskCost) -> Took {
    pub fn opens_brought<'n>(&mut self, names: impl Iterator<Item = &'n str>) {
    pub fn out_of_reach(&self, whole: &str) -> Option<antt_text::show::Spelling> {
    pub fn own_name_begins(
    pub fn params(&self) -> u32 {
    pub fn push_aligned(&mut self, g: GlobalId, row: Global) {
    pub fn ready(text: String) -> Said {
    pub fn rename(&mut self, g: GlobalId, name: String) {
    pub fn rhash(&self, globals: &Globals, g: GlobalId) -> antt_text::hash::Digest {
    pub fn roll_back(&mut self, mark: RowMark) -> Vec<Unfilled> {
    pub fn row_in_a_block(&self, item: KernelRef) -> Option<GlobalId> {
    pub fn row_of_definition(&self, d: DefId) -> Option<GlobalId> {
    pub fn row_of_item(&self, item: antt_text::copy::Referent) -> Option<GlobalId> {
    pub fn rows(&self) -> impl Iterator<Item = (GlobalId, &Global)> {
    pub fn rows(self) -> usize {
    pub fn set_left(&self, bytes: usize) {
    pub fn stable_name(&self, globals: &Globals, g: GlobalId) -> std::sync::Arc<str> {
    pub fn telescopes<'a>(
    pub fn tell(&self, globals: &Globals, refused: antt_terms::Error) -> Refusal {
    pub fn truncate_rows(&mut self, mark: RowMark) {
    pub fn unadmit_since(
    pub fn whether_it_waits_or_not(&self, g: GlobalId) -> &Global {
    pub fn with(self, more: Took) -> Took {
    pub formers: &'a [decl::FormerSkeleton],
    pub found_again: std::sync::Arc<[antt_text::copy::Found]>,
    pub gave_the_term: bool,
    pub given: u64,
    pub goal: Option<Shown>,
    pub goal: Option<TmId>,
    pub goal: Option<TmId>,
    pub goal: TmId,
    pub goal: usize,
    pub goal_tm: Option<TmId>,
    pub head: Option<GlobalId>,
    pub held_a_form: bool,
    pub helpers: std::sync::Arc<[shown_helpers::Helper]>,
    pub helpers: Vec<shown_helpers::Helper>,
    pub home: antt_text::show::Home,
    pub home: Option<std::sync::Arc<str>>,
    pub if_mentioned: bool,
    pub in_a_signature: bool,
    pub info: Info,
    pub instance: bool,
    pub instance: bool,
    pub instances: Vec<bool>,
    pub is: String,
    pub is_around_the_part: Option<Option<usize>>,
    pub item: (usize, u32),
    pub item: TmId,
    pub kernel: KernelRef,
    pub kind: GlobalKind,
    pub kind: InfoKind,
    pub kinds: Vec<LevelKind>,
    pub kinds: Vec<LevelKind>,
    pub labels: std::collections::BTreeSet<String>,
    pub largest: u64,
    pub legend: error::Legend,
    pub lends: Vec<Listed>,
    pub lent: Lent<'a>,
    pub lets: Vec<(TmId, u32)>,
    pub lets: Vec<(TmId, u32)>,
    pub level: u32,
    pub level: u32,
    pub level_bounds: antt_text::copy::LevelBounds,
    pub level_bounds: antt_text::copy::LevelBounds,
    pub level_names: Vec<std::sync::Arc<str>>,
    pub level_names: Vec<std::sync::Arc<str>>,
    pub level_names: Vec<std::sync::Arc<str>>,
    pub level_names: Vec<String>,
    pub line_types: Option<(Vec<String>, TmId)>,
    pub lines: Option<Vec<LineAnew>>,
    pub lines: Vec<LineTerms>,
    pub lines: Vec<String>,
    pub made_for: Option<MadeFor>,
    pub member: GlobalId,
    pub metas: antt_text::print::MetaNumbers,
    pub module: crate::scope::ModuleId,
    pub module: ModulePrefix,
    pub name: std::sync::Arc<str>,
    pub name: String,
    pub name: String,
    pub name: String,
    pub name: String,
    pub named: Option<NamedHead>,
    pub named: Vec<u32>,
    pub named_bare: Option<std::sync::Arc<NamedBare>>,
    pub names: ContextNames,
    pub names: ContextNames,
    pub names: ContextNames,
    pub names: ContextNames,
    pub names: std::collections::BTreeSet<String>,
    pub names: Vec<NameIn>,
    pub names: Vec<String>,
    pub names_a_held_form: bool,
    pub of: Named,
    pub of: String,
    pub of: u64,
    pub of: ValueOf,
    pub of_a_later_refusal: Option<usize>,
    pub of_hovers: Vec<Entered>,
    pub only_long: bool,
    pub open: bool,
    pub open: bool,
    pub opened: (Vec<Entry>, u32),
    pub opened: std::sync::Arc<[crate::scope::OpenedHere]>,
    pub opened: Vec<(TmId, u32)>,
    pub openers: Vec<String>,
    pub operator: Option<String>,
    pub ops: &'n [DefId],
    pub other_instances: Few<u32>,
    pub over: Option<NfSpec>,
    pub over: Option<u32>,
    pub own_work: Vec<crate::report::OwnRow>,
    pub part_of_the_goal: Option<Box<error::Related>>,
    pub parts: Few<(u32, antt_text::copy::PartOf)>,
    pub passed: u32,
    pub passed_on: Vec<(String, String)>,
    pub passed_on_by: Vec<(String, PassedOn)>,
    pub passes: ast::Passes,
    pub paths: bool,
    pub pattern: bool,
    pub peak: u64,
    pub peak_charged: u64,
    pub place: &'a Place,
    pub place: Place,
    pub place: Place,
    pub place: Place,
    pub plain: TmId,
    pub point: std::cell::RefCell<Option<(Span, [String; 2])>>,
    pub pointed: std::cell::RefCell<Option<refused::Pointed>>,
    pub prim: Option<crate::session::Prim>,
    pub private: bool,
    pub proof_fields: &'n [(DataId, u32, u32)],
    pub quoted: String,
    pub reach: Option<reached::Reached>,
    pub read: BodiesRead,
    pub rec: &'a crate::incr::Recorder,
    pub record: Option<RecordTerms>,
    pub record_variables: Option<TmId>,
    pub records: Vec<crate::report::RecordInScope>,
    pub records: Vec<Option<antt_text::copy::TypeHead>>,
    pub reprint: Option<Reprint>,
    pub row: GlobalId,
    pub run: Option<Run>,
    pub sealed: bool,
    pub set: Members,
    pub shown: Option<String>,
    pub shown: std::cell::RefCell<Option<ShownComparison>>,
    pub side: Option<NfSide>,
    pub site: Site,
    pub site: Span,
    pub solution: Option<TmId>,
    pub solved_late: Vec<(String, Span, u64)>,
    pub span: Span,
    pub spec: Result<NfSpec, String>,
    pub spellings: Vec<String>,
    pub spent: u64,
    pub steps: u64,
    pub steps: u64,
    pub stuck_on: Option<DefId>,
    pub supposes: bool,
    pub symbols: LineSymbols,
    pub table: &'a Table,
    pub tactic: String,
    pub tactic_calls: Vec<DearCall>,
    pub taken_from: Vec<String>,
    pub telescope: std::sync::Arc<[Option<ImplicitBinder>]>,
    pub telescopes: Vec<Option<std::sync::Arc<[antt_text::copy::Position]>>>,
    pub term: TmId,
    pub term: TmId,
    pub terms: Option<RecordTerms>,
    pub terms: Vec<TmId>,
    pub to_read: Option<(read_again::Around, Vec<(Option<usize>, TmId)>)>,
    pub toil: Option<u64>,
    pub told_beside: bool,
    pub too_large: Vec<u32>,
    pub ty: Option<TmId>,
    pub ty: Option<TmId>,
    pub ty: String,
    pub types: Vec<(TmId, u32)>,
    pub under_a_face: Vec<TmId>,
    pub unfoldable: bool,
    pub unfolded: Vec<(String, u64)>,
    pub unfolding: Vec<String>,
    pub unnameable: std::sync::Arc<[(u32, TmId)]>,
    pub unnameable: Vec<(u32, TmId)>,
    pub unnamed: bool,
    pub untried: bool,
    pub unwritable: Vec<bool>,
    pub value: (TmId, u32),
    pub value: Option<(TmId, u32)>,
    pub value: Option<(TmId, u32)>,
    pub value: TmId,
    pub variables: (u32, std::sync::Arc<[(u32, TmId)]>),
    pub variables: ContextVariables,
    pub way: Vec<String>,
    pub what: String,
    pub where_names: std::sync::Arc<[std::sync::Arc<str>]>,
    pub whole: bool,
    pub wholes: Vec<TmId>,
    pub wide: Vec<(usize, TmId)>,
    pub wide_values: Vec<WideValue>,
    pub within: String,
    pub words: Vec<(OfTheHeader, String)>,
    pub written: std::sync::Arc<[antt_text::readback::WrittenCall]>,
    pub written: Vec<bool>,
    pub written: Vec<Option<(String, u32)>>,
    pub written_as: Option<Box<(String, bool)>>,
    pub written_elsewhere: Few<(u32, String, bool)>,
    pub(crate) asked_around: std::cell::RefCell<std::collections::BTreeSet<String>>,
    pub(crate) asked_of_the_unopened: std::cell::Cell<Option<usize>>,
    pub(crate) at: Span,
    pub(crate) at: Span,
    pub(crate) beside: &'x [(usize, TmId)],
    pub(crate) bound: &'x [(Name, bool)],
    pub(crate) branch: u64,
    pub(crate) built_in_from_cache: Vec<String>,
    pub(crate) common: std::sync::Arc<Common>,
    pub(crate) compared: crate::matter::boundary_mismatch::ComparedOnAFace,
    pub(crate) computed_types: bool,
    pub(crate) copy: u32,
    pub(crate) data_dir: crate::directory::DataDir,
    pub(crate) definition: Option<TmId>,
    pub(crate) depth: u32,
    pub(crate) face: Part,
    pub(crate) fn add_reading<T>(&self, readings: &mut Vec<(Option<Run>, T)>, it: T) {
    pub(crate) fn all_entered(&self) -> impl Iterator<Item = GlobalId> {
    pub(crate) fn all_of(jobs: &[NfJob], e: &ElabError) -> bool {
    pub(crate) fn and(&self, trace: &antt_terms::trace::Trace) -> BodiesRead {
    pub(crate) fn and_later(
    pub(crate) fn applies(&mut self, (module, rest): (&str, &str), levels: &str) -> bool {
    pub(crate) fn are_of_later_refusals(jobs: &mut [NfJob], before: &[NfJob]) {
    pub(crate) fn around_an_entry<'m>(
    pub(crate) fn as_asked<'w>(&self, g: &Globals, whole: &'w str) -> std::borrow::Cow<'w, str> {
    pub(crate) fn asked_by(read: &str) -> (OfTheHeader, &str) {
    pub(crate) fn bare(
    pub(crate) fn begin_a_run(&self) {
    pub(crate) fn binder_steps(newest: Option<&Lin>, depth: u32) -> Option<Vec<&Lin>> {
    pub(crate) fn binders(&self) -> impl Iterator<Item = BinderId> {
    pub(crate) fn blank_that_binds(&self, terms: &Terms, lvl: Lvl) -> Option<Span> {
    pub(crate) fn body_came(&mut self, holder: DefId, sealed: DefId) {
    pub(crate) fn bound_with_no_entry(&self) -> Vec<Name> {
    pub(crate) fn by_level(&self) -> antt_text::copy::ByLevel<'_> {
    pub(crate) fn came_whole(&self, globals: &Globals, n: u32) -> Result<(), String> {
    pub(crate) fn cells(&self) -> (u32, &[RowCell], &[GlobalId]) {
    pub(crate) fn declarations_come_first(&mut self) {
    pub(crate) fn declares_by_now(&self, name: &str) -> bool {
    pub(crate) fn end_the_run(&self) -> Vec<(usize, u32)> {
    pub(crate) fn fills(&self) -> (&[GlobalId], u64) {
    pub(crate) fn first_takes(blocks: &[(BlockId, u32, u32)], passes: &ast::Passes) -> bool {
    pub(crate) fn fixity_of(&self, whole: &str) -> Option<antt_text::show::Fixity> {
    pub(crate) fn gave_way(
    pub(crate) fn gives(&mut self, path: &str, met: Option<&str>, wanted: bool) -> Option<bool> {
    pub(crate) fn gives_way(&self, level: Lvl, name: Name) -> bool {
    pub(crate) fn go_to_place(&self, globals: &Globals, place: u32) {
    pub(crate) fn guest(&self) -> Option<(u32, u32)> {
    pub(crate) fn has_blocks(&mut self, all: &[crate::cst::InABlock]) {
    pub(crate) fn has_missed(&self) -> bool {
    pub(crate) fn has_or_bars(&mut self, word: &str, as_a_part: bool) -> bool {
    pub(crate) fn hashes_ahead<'a>(&'a self, globals: &'a Globals) -> antt_text::digest::Ahead<'a> {
    pub(crate) fn header_aside(&mut self) -> HeaderAside {
    pub(crate) fn header_back(&mut self, was: HeaderAside) {
    pub(crate) fn header_patterns_read(&mut self, names: Vec<(String, GlobalId)>) {
    pub(crate) fn holds(&self, d: DefId) -> bool {
    pub(crate) fn if_found(&self) -> Result<&[SetEntry], &Later> {
    pub(crate) fn in_an_entry_over(&mut self, modules: std::sync::Arc<around::Nodes>) {
    pub(crate) fn instance_in_scope(&self, g: GlobalId) -> &Global {
    pub(crate) fn is_a_block(&self, module: &str) -> bool {
    pub(crate) fn is_an_unnamed_hypothesis(&self, level: Lvl) -> bool {
    pub(crate) fn is_of_a_goal(&self) -> bool {
    pub(crate) fn is_out_of_reach(&self, level: Lvl) -> bool {
    pub(crate) fn is_settled(&self, path: &str) -> bool {
    pub(crate) fn items_declared_since(
    pub(crate) fn its_hash_is(&self, g: GlobalId, hash: antt_text::hash::Digest) {
    pub(crate) fn keeps_from_here(&self, whole: &str, name: &str, kind: GlobalKind) -> bool {
    pub(crate) fn kernel_by_place(&self, file: crate::scope::FileId) -> ByPlace {
    pub(crate) fn kernel_by_place_since(
    pub(crate) fn left_blank(&self, hole: Span) -> bool {
    pub(crate) fn levels_of_the_line(&self) -> u32 {
    pub(crate) fn lines(
    pub(crate) fn lines_may_give(
    pub(crate) fn looks_up_the_members(
    pub(crate) fn made_for(&self, level: Lvl) -> Option<MadeFor> {
    pub(crate) fn module_of<'w>(&self, whole: &'w str) -> Option<&'w str> {
    pub(crate) fn name_taken(&self, globals: &Globals, name: &str) -> bool {
    pub(crate) fn next_place(&self, globals: &Globals) {
    pub(crate) fn not_in_scope_in(
    pub(crate) fn not_shown() -> Rendered {
    pub(crate) fn note(&self, trace: &antt_terms::trace::Trace) {
    pub(crate) fn now(&mut self) -> &mut Supposed {
    pub(crate) fn number_definitions(
    pub(crate) fn number_on_a_hand(&self, globals: &mut Globals, symbol: u128, above: bool) {
    pub(crate) fn number_the_next(
    pub(crate) fn number_the_promised(&self, globals: &mut Globals, which: u128) {
    pub(crate) fn numbers_by_place(&self) -> bool {
    pub(crate) fn of(&self, place: Span, name: &str, stands: bool) -> Option<KernelRef> {
    pub(crate) fn of_a_goal(&self, names: &ContextNames) -> Place {
    pub(crate) fn opens_by(&self) -> Option<DefId> {
    pub(crate) fn others_came(&self, globals: &Globals) {
    pub(crate) fn out_of_reach_again(&self, whole: &str) -> Option<antt_text::show::Spelling> {
    pub(crate) fn parts(
    pub(crate) fn passed_on_by(&self, whole: &str) -> Option<String> {
    pub(crate) fn passes_said(&self, globals: &Globals, passes: &ast::Passes) -> String {
    pub(crate) fn patterns_by_name(&self, globals: &Globals) -> Vec<(String, GlobalId)> {
    pub(crate) fn place(&self) -> u32 {
    pub(crate) fn place(span: Span) -> At {
    pub(crate) fn printing_a_goal(&self, hole: Span) -> PrintingAGoal<'_> {
    pub(crate) fn read_of(self, word: &str) -> String {
    pub(crate) fn rhash_worked_out(&self, g: GlobalId) -> antt_text::hash::Digest {
    pub(crate) fn rows_watched(&self) -> Watched {
    pub(crate) fn rows_watched_aside(&self) -> Watched {
    pub(crate) fn rows_with(
    pub(crate) fn set_for(&mut self, module: SetFor) {
    pub(crate) fn set_for_no_module(&mut self) -> SetFor {
    pub(crate) fn sets_that_wait(&self, mut rows: Vec<GlobalId>) -> (Vec<GlobalId>, Vec<usize>) {
    pub(crate) fn settle(
    pub(crate) fn settled(&self) -> usize {
    pub(crate) fn sort(&mut self) {
    pub(crate) fn stands_in(&mut self, place: &Binds) {
    pub(crate) fn supposed(&self) -> std::cell::RefMut<'_, Supposing> {
    pub(crate) fn swap_rows(&mut self, a: usize, b: usize) {
    pub(crate) fn table_made(&mut self, made: &crate::scope::ModuleExports) {
    pub(crate) fn tactic(&self, number: u32) -> &std::sync::Arc<dyn crate::tactic::Tactic> {
    pub(crate) fn tactic_identity(&self, number: u32) -> &str {
    pub(crate) fn take(&self, passes: &ast::Passes) -> bool {
    pub(crate) fn taken_on_trust_with(&self, item: antt_terms::globals::ItemRef) -> Option<&str> {
    pub(crate) fn takes(&mut self, path: &str) -> bool {
    pub(crate) fn tell_what_is_derived(
    pub(crate) fn the_group_binds(&self, so: impl Fn(&Binds) -> bool) -> bool {
    pub(crate) fn took_on_trust(&mut self, module: &str, items: &[antt_terms::globals::ItemRef]) {
    pub(crate) fn unsettles(&mut self, from: usize) -> bool {
    pub(crate) fn waiting(&self, n: u32) -> &Waiting {
    pub(crate) fn waiting_from(&self, from: usize) -> impl Iterator<Item = (u32, &Waiting)> {
    pub(crate) fn waiting_so_far(&self) -> usize {
    pub(crate) fn waits(&mut self, waiting: Waiting) -> KernelRef {
    pub(crate) fn warn_of_an_extension(
    pub(crate) fn was_not_found(&self, whole: &str) {
    pub(crate) fn watch_over_others(&self, g: GlobalId) -> Option<u64> {
    pub(crate) fn watch_rows(&self) {
    pub(crate) fn way_that_gives_its_levels(&self, whole: &str) -> Option<std::sync::Arc<str>> {
    pub(crate) fn what_came_stays(&self, globals: &Globals) {
    pub(crate) fn with_the_watch_set_aside<R>(&self, f: impl FnOnce() -> R) -> R {
    pub(crate) fn writable_in(&self, terms: &Terms, depth: u32) -> Vec<Option<(Name, BinderId)>> {
    pub(crate) folds: Option<fn(&str) -> bool>,
    pub(crate) heads: Option<fn(&str) -> bool>,
    pub(crate) holes_of_the_group: meta::HolesOfTheText,
    pub(crate) implicits_shown: bool,
    pub(crate) in_a_trial: std::cell::Cell<bool>,
    pub(crate) instances_in_scope: Vec<crate::records::Read>,
    pub(crate) keeps_loaded_signatures: bool,
    pub(crate) left_blank: bool,
    pub(crate) native_children: Vec<&'static str>,
    pub(crate) no_call_shown: bool,
    pub(crate) normal_form_of: Option<crate::session::TermAsked>,
    pub(crate) parts_of_the_goal: Vec<crate::session::WantedArgument>,
    pub(crate) reaches_a_hole: Option<bool>,
    pub(crate) rows_walked_by_place: std::cell::Cell<u64>,
    pub(crate) static WAYS_TO_THE_NAMES: std::cell::Cell<(u64, u64, u64)> = const { std::cell::Cell::new((0, 0, 0)) };
    pub(crate) steps: u64,
    pub(crate) steps: u64,
    pub(crate) ty: Option<TmId>,
    pub(crate) types_within: Option<Span>,
    pub(super) fn passes_on(&self, whole: &str) -> &str {
    Push(crate::live_scope::LiveBinder),
    qualifiers: Vec<String>,
    question: Option<QuestionSink>,
    quoted: String,
    reach: [u32; 2],
    reach: Option<reached::Reached>,
    ReadBy(Lvl, Telescope),
    reason = "the table's own code: the impls that #[derive] writes"
    reason = "the table's own code: the impls that #[derive] writes"
    Record(RecordId),
    Refused,
    remedy: &'static str,
    Restore(usize),
    rhash: std::sync::OnceLock<antt_text::hash::Digest>,
    rows: usize,
    rows: Vec<RowCell>,
    rows_of_definitions: parts::ByDefinition,
    rows_of_other_items: Map<(u8, u32, u32), GlobalId>,
    s.probe();
    s: &mut S,
    said
    said
    said: crate::message::Parts,
    same: &mut dyn FnMut(&mut S, TmId, TmId) -> bool,
    says: HeaderSays,
    scope: &crate::live_scope::LiveScope<'_>,
    Sealed(DefId),
    Section(TmRef),
    sections_places: LevelSet,
    seen.into_sorted()
    seen.own_item_named(name).is_some()
    seen: &seen::Seen<'a>,
    seen: seen::Seen<'_>,
    Set,
    Shape,
    shared: std::sync::Arc<Shared>,
    shared: u32,
    shown: String,
    shown_to_the_hand: std::cell::RefCell<hand::ShownSoFar>,
    Signature,
    size: usize,
    Some(
    Some(found)
    Some(Span {
    Sort(SortRef),
    span: Span,
    stack: antt_terms::StackBudget,
    stack: antt_terms::StackBudget,
    stands: &'static str,
    static FREEING: std::cell::Cell<(u32, u32)> = const { std::cell::Cell::new((0, 0)) };
    stays_at_a_blank: bool,
    String,
    supposed: std::cell::RefCell<Supposing>,
    surface: &surface::Surface<Option<(Lvl, Name, Option<TmId>)>>,
    surface: &surface::Surface<Option<(Lvl, Name, Option<TmId>)>>,
    surface: surface::Surface<Option<(Lvl, Name, Option<TmId>)>>,
    Synthesized,
    Tactic(std::rc::Rc<dyn crate::tactic::Doing>),
    Tactic(u32),
    Telescope,
    Term(TmRef),
    Term,
    term: TmId,
    Terms,
    terms: &[TmId],
    terms: &Terms,
    terms: &Terms,
    terms: &Terms,
    TermsAnd(&'t [TmRef], More<'t>),
    text.match_indices(&dotted).any(|(i, _)| {
    text: impl Fn(TokIx) -> &'t str,
    TheTree,
    told: Lvl,
    told_computed: bool,
    trees: crate::fillings::tree::Walk<'a>,
    Truncate(usize),
    ts: &'a Terms,
    ts: &Terms,
    ts: &Terms,
    ts: &Terms,
    ts: &Terms,
    TubeInAFace(TmRef, Span),
    type Target = [DefId];
    type Target = [SetEntry];
    type Target = [T];
    type Target = antt_terms::Error;
    Types(Span),
    Unadmitted,
    Underscore,
    Unification,
    unnamed: LevelSet,
    unnamed_hyps: LevelList,
    upto: usize,
    use antt_terms::error::Part as Said;
    use antt_terms::syntax::Tm;
    use antt_text::atoms::{begins_with_a_hole, ends_with_a_hole, has_a_hole};
    use antt_text::copy::Position;
    use crate::matter::clauses::OnlyLines;
    use crate::matter::clauses::OnlyLines;
    use super::*;
    value: TmId,
    Variable(u32),
    Vec<Option<determined::How>>,
    Vec<Option<ImplicitBinder>>,
    Waiting(u32),
    watch: std::cell::Cell<u64>,
    watched: std::cell::RefCell<Watched>,
    watched_aside: std::cell::RefCell<Watched>,
    watches: std::cell::Cell<u64>,
    WAYS_TO_THE_NAMES.set(match agrees {
    where_names: std::sync::Arc<[std::sync::Arc<str>]>,
    while k + 2 < toks.len() {
    while let (true, Tm::Pi(x, domain, rest)) = ((telescope.len() as u32) < binders, ts.get(t)) {
    while let Some((l, ready)) = work.pop() {
    while let Some(clauses) = todo.pop() {
    while let Some(mut t) = work.pop() {
    while let Some(t) = stack.pop() {
    while let Some(text) = cof.strip_suffix(antt_text::print::CUT_MARKER) {
    while let Tm::Proj(of, field) = ts.get(t) {
    while nodes <= SHOWN_STEPS
    who: Who,
    whole
    whole: Vec<(usize, u32)>,
    whole_under: Map<u32, Map<crate::fillings::tree::TreeDigest, Vec<(usize, u32)>>>,
    wholes: crate::pvec::PVec<(Lvl, TmId)>,
    words: std::sync::Arc<std::sync::OnceLock<[crate::hash::TextSet<String>; 2]>>,
    written: TmId,
    Zonking,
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
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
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
    })
    })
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
#[allow(
#[allow(
#[allow(clippy::box_collection)]
#[allow(clippy::disallowed_fields, reason = "the table's own code")]
#[cfg(test)]
#[cfg(test)]
#[cfg(test)]
#[cfg(test)]
#[derive(Clone)]
#[derive(Clone)]
#[derive(Clone)]
#[derive(Clone)]
#[derive(Clone)]
#[derive(Clone, Copy)]
#[derive(Clone, Copy)]
#[derive(Clone, Copy)]
#[derive(Clone, Copy)]
#[derive(Clone, Copy)]
#[derive(Clone, Copy)]
#[derive(Clone, Copy)]
#[derive(Clone, Copy)]
#[derive(Clone, Copy, Debug)]
#[derive(Clone, Copy, Debug)]
#[derive(Clone, Copy, Debug)]
#[derive(Clone, Copy, Debug, Default)]
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
#[derive(Clone, Copy, Default)]
#[derive(Clone, Copy, Default)]
#[derive(Clone, Copy, PartialEq)]
#[derive(Clone, Copy, PartialEq, Eq)]
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
#[derive(Clone, Debug)]
#[derive(Clone, Debug)]
#[derive(Clone, Debug)]
#[derive(Clone, Debug)]
#[derive(Clone, Debug)]
#[derive(Clone, Debug)]
#[derive(Clone, Debug)]
#[derive(Clone, Debug)]
#[derive(Clone, Debug)]
#[derive(Clone, Debug)]
#[derive(Clone, Debug)]
#[derive(Clone, Debug)]
#[derive(Clone, Debug)]
#[derive(Clone, Debug)]
#[derive(Clone, Debug)]
#[derive(Clone, Debug)]
#[derive(Clone, Debug)]
#[derive(Clone, Debug)]
#[derive(Clone, Debug)]
#[derive(Clone, Debug)]
#[derive(Clone, Debug, Default)]
#[derive(Clone, Debug, Default)]
#[derive(Clone, Debug, Default)]
#[derive(Clone, Debug, Default)]
#[derive(Clone, Debug, Default)]
#[derive(Clone, Debug, Default)]
#[derive(Clone, Debug, Default)]
#[derive(Clone, Debug, Default, PartialEq)]
#[derive(Clone, Debug, Default, PartialEq, Eq)]
#[derive(Clone, Debug, Default, PartialEq, Eq)]
#[derive(Clone, Debug, PartialEq, Eq)]
#[derive(Clone, Debug, PartialEq, Eq)]
#[derive(Clone, Debug, PartialEq, Eq)]
#[derive(Clone, Debug, PartialEq, Eq)]
#[derive(Clone, Debug, PartialEq, Eq)]
#[derive(Clone, Debug, PartialEq, Eq)]
#[derive(Clone, Debug, PartialEq, Eq)]
#[derive(Clone, Default)]
#[derive(Clone, Default)]
#[derive(Clone, Default)]
#[derive(Clone, Default)]
#[derive(Clone, Default)]
#[derive(Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
#[derive(Copy, Clone, Debug, PartialEq, Eq, Hash)]
#[derive(Copy, Clone, PartialEq, Eq, Debug, Hash)]
#[derive(Debug)]
#[derive(Debug)]
#[derive(Debug)]
#[derive(Debug)]
#[derive(Debug, Default)]
#[derive(Debug, Default)]
#[derive(Debug, Default)]
#[derive(Debug, Default)]
#[derive(Debug, Default)]
#[derive(Default)]
#[derive(Default)]
#[must_use = "a declared row must be filled (Table::fill): reading it while it is empty panics"]
#[must_use = "prints are whole again when the guard is dropped"]
#[must_use = "what was noted before is put back when the guard is dropped"]
) -> &'static str {
) -> (TmId, Vec<u32>) {
) -> bool {
) -> crate::message::Parts {
) -> impl Fn(u32) -> bool + 'a {
) -> Option<(antt_terms::syntax::Ix, Vec<Name>)> {
) -> Option<Span> {
) -> Option<std::sync::Arc<[crate::scope::OpenedHere]>> {
) -> Option<TmId> {
) -> std::sync::Arc<[std::sync::Arc<str>]> {
) -> Vec<Option<(Name, BinderId)>> {
) -> Vec<u32> {
) -> Vec<usize> {
);
)]
)]
// (the box is the point: a `Vec` takes 24 bytes, a `Box<[String]>` 16)
// ------------------------------------------------------------ live display names (hover)
// ------------------------------------------------------------------------ looking at values
// ------------------------------------------------------------------------ per-declaration state
// ------------------------------------------------------------------------ the context
// ------------------------------------------------------------------------ the global table
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! for the cache and for the list of axioms.
//! The rules are `antt_refiner`'s; [`shows`] and [`forms`] put what it finds into words. None of it is trusted for typing; the table and [`seen`] are trusted
//! What the session knows of a module's names beside the kernel ([`Table`], [`Global`]), what a group may see of it ([`seen`]), and the data of reports: goals, hovers, errors.
///
///
///
/// ([`antt_text::show::Home`]) and outside `module _` blocks: the printer writes every name whole, and every argument of
/// ([`error::ElabError::of_a_name_that_was_not_admitted`]).
/// ([`LINE_GRANTS`]). `begins`: the print of the beginning of the type. It is quoted up to the first part that was not reached, and for [`BEGINNING_SHOWN`] bytes at
/// ([`shows::Elab::compute_sides_later`]). After the task the session computes each side's normal form as
/// ([`shows::Elab::finish_goal_records`]). A type in which a solution stands that may be shown as a variable then is held here with that
/// ([`shows::Elab::name_in_hand`]), which may stand by its signature already.
/// ([`shows::meta::MetaCxt::zonk_to_show_what_the_kernel_shows`]); after a task there are none, and the term is shown as it is.
/// ([`WrittenNow::put`]). Putting counts no step, so the work is bounded here. Past either bound a hypothesis is shown as it stands.
/// (`a ∈ s`): its name is an operator's and the text nowhere spells that name with its holes
/// (`antt_text::copy::Variables`).
/// (`closed`, `elaborated`): whatever changes a context's `k` must record a `Bind` step for the one entry it adds, or a
/// (`docs/elaborator/s7-report-and-formatter.md` §7.1).
/// (`r.f`'s field, an earlier field met as a variable).
/// (`tests::late_names`).
/// (`◌∈◌`, as an application by name does, qualified or projected, unless the field was
/// (By a loop: the list of a deep nest is as long as the nest, and the compiler's own drop would recurse along it.)
/// (file, line, column of the call) that asked. (A row taken back and entered again stands twice.)
/// (Freed by a loop: after a flat list of binders the last context alone owns the chain, a link for
/// (read back from a value, so a `let` of the context is already seen through and its level is a plain variable to it, unless the
/// (Such calls share arguments, so a walk with no bound could take time exponential in their depth.)
/// (tests) `agrees`: of an answer from the names noted, whether it is `writable_in`'s. Counted, not asserted: a panic here would be caught
/// (the arena given by its address).
/// [`crate::ast::Guest`], as a context has come into it.
/// [`Few`] names.
/// [`line_not_shown`].)
/// [`seen::Seen`], and the tables have no interior mutability. The group's recorder keeps each name's first answer,
/// [`SHOWN_STEPS`]: a test holds the two together.)
/// [`shows::Cx::blank_that_binds`], of a context with these binders in scope and this display.
/// [`shows::Cx::writable_or_generated_in`], of a context of `n` variables with these binders in scope and this display.
/// [`shows::Elab::named_bare`] of a name that has no whole name, since it stands for nothing in the kernel: for whoever has no elaboration in hand
/// [`shows::Elab::shut_among_all_mentioned`], and a refusal's own hints where the walk over its two sides finds nothing (`session.rs`). A judgment, not measured.
/// [`shows::Elab::underived`]'s two families of reason.
/// [`Supposed`] of the group in hand: for the goals of each hole, by its place, and for its other prints (`None`).
/// [`symbols`] read back. `None` if `phi` is no such conjunction.
/// [`Telescope`] of a function that is being defined, where it is a variable ([`shows::AmbientShared::opaque_fns`]). `skeleton` has the binder of each implicit position of its signature,
/// `as_shown`: what is shown for a term of the kernel's. A telling substitutes the metavariables and level metavariables that the core has solved
/// `ask`, put to each name once. One scope asks about the same name many times over (`LiveScope::kept`: at each decision
/// `else` of `if◌then◌else◌`. None of any other name.
/// `f p` and not `f {n = x} p`.
/// `functions`: the functions being defined that are variables of the context in which the kernel was asked, each by its level there, with its name and [`telescope_in_hand`].
/// `head` (`R.f`) by writing `.f`; an opened field is applied under a name of its own instead.
/// `Kernel` step, or a metavariable beneath is shown over another context's telescope.
/// `None` where the rule had only a value (an inferred type, say). Of a bound entry: the annotation of a typed λ binder, where it is a
/// `noted`, each variable by the place of the innermost written name that `reach` has for its level. One with no such name is left out. Where there is a variable
/// `opened` ([`shows::Elab::opened`]) with what is lent to `guest` in place of what is lent to the group's terms: another term's name means something else there, or nothing. `None`: the two are the same.
/// `report::SHOWN_CAP` bytes, and this is sixteen steps for each of them; for a goal's it is one (more freed nothing). It is a fixed number and no
/// `search` that goes on to the parts of its goal, each of which has those counts anew.
/// `session::limit_built` makes the refusal from this note.
/// `Shown.normal`; [`shows::Cx::normal_form_job`]): the type cannot be normalized inside the task —
/// `t` in the context without its last `by` variables; `None` if it names one of them.
/// `t` without the hypotheses `[ Υ f ] →` among its first `binders` Πs, and their places. They say what is unfolded where a blank stands, and no text can write them.
/// `t`, if `literal` is a record of `t`'s fields, each under its own name or as such a record in turn, as `fill` gives it. `may_be(t.f)` must hold before the λs round `t.f` are removed, which walks `t` as a tree.
/// `telescopes` as a list by level, which ends at the last of them.
/// `Unification`'s, not `Terms`'. Except inside `Confirmation`, which is counted whole.
/// `use lib.Low.{two}`, is not in scope at the clause's hole, so `two` written there means the item.
/// `Υ d₁ ∧ … ∧ Υ dₙ`, or `None` when `guard` is empty.
/// A call of a tactic.
/// A call that was noted under more binders than this, of those that do not stand where something is shown, says nothing there ([`shows::WrittenFor::shares`]).
/// A cell of the [`Table`]: empty, or a name's row.
/// A checkpoint of a [`shows::LiveNames`]' scope, and which it is of those that the scope has been asked for.
/// A comparison's two sides as a message shows them ([`ComparisonSink::shown`]).
/// a declaration's; past it the goal says so instead of showing a normal form.
/// A face as a goal lists it (`Elab::face_terms`): its cofibration read back in the goal's
/// A face on which a comparison has failed, of something with what the type requires there, with the cap or with another part of the same former, after `steps` steps of the task. Noted while
/// A goal left by a hole (spec §7.2): the report's own record, built here.
/// A goal's context, assumed cofibration, boundary and type, printed by ONE assignment of
/// A goal's record as the terms that it was printed from, with what it takes to print them again by the same names. A
/// a goal. (Past them, each node that was open still takes a step for each later part.)
/// A line of a goal's context that is still listed once the record is filled in ([`Reprint::lines`]).
/// A list that is nearly always empty, in 8 bytes where a `Vec` takes 24.
/// A message's print is cut at
/// A name in a printed type ([`Info::ty`]).
/// A name in the list of a record's `open` line.
/// a name it was renamed to on import (the note is added); s5 §5.10 lists both.
/// A name that a `use` line has brought for an item.
/// A name that is not in scope and yet has a meaning when it is pasted. It is what a signature calls an argument of a function in whose clause the place lies: the refusal advises to bind
/// A printed cofibration with each equation written variable-first — `i = 0`, as declarations,
/// A recursive call and what was served for it are one thing in the context in which the call was read, whatever stands for the variables that the clause's body binds there. So a call that was
/// A refusal of the kernel's as it is shown at the place where the kernel was asked ([`shows::Elab::shown_there`]).
/// A row that has been declared and is still to be filled: [`Table::fill`] takes it, so no row is
/// A row's name without the named blocks around its declaration: `f` of `X.f`, and `R.f` of the field `X.R.f`.
/// A set of context levels, a bit a level. A nest of matches adds a level or two to [`Display`]'s sets at each match and every context
/// A set's members. Those of a cached module's set that lie in other modules are looked up when a text takes the set ([`Table::looks_up_the_members`]).
/// A step that a [`shows::LiveNames`]' scope took, or a type printed between two steps. Taken again in their order, the
/// A stuck eliminator is shown as the call of such a definition alone (`shown_calls`): an eliminator that a function was compiled to comes into
/// A symbol's name read back: what `symbol` begins with, and the definitions. `None` if it is not so written.
/// A tactic tries things that may not work, and one such trial can be an evaluation that goes on for as long as the
/// a term by that function's unfolding. So what is shown hangs on nothing but the term and reads that the group's record lists anyway. A
/// A term of a [`Reprint`] that [`shows::Elab::bound_once`] has made, with the term that it made it of. Whether a print is fit to be pasted is settled by the
/// A term that has been shown, with its print.
/// A value in a goal's record whose text is too wide for a line ([`Reprint::wide_values`]).
/// A value that no text can write, and what the text writes for it: two terms over the context of the place and `open` more variables.
/// A variable of the context that a printed term shows and that the source cannot name where the print stands.
/// A variable's level, a term, and the number of variables over which the term stands.
/// already: what heads a dotted name of the module, `Bool.no_confusion`, `f.@where.g`, is itself an item of it. Whether
/// An [`Info`]'s place, what stands there, and whether its kind is [`InfoKind::Name`].
/// An elaboration task's steps by [`Phase`], in [`Phase::ALL`]'s order; they add up to the task's steps.
/// An implicit skeleton with §4.11's verdicts and the name messages use for its head, of a head that is not a global
/// an item of a block.
/// An item's name as a sentence states it ([`shows::Elab::said`]), ready to stand between backticks. It has been through [`crate::names::shown`], and may begin
/// and `told` the explicit positions that tell it. With it a call is shown as a call of an admitted function is,
/// and reported as the declaration's own error, and a test that does not look at errors would pass.
/// application or projection, a `let`, a metavariable, an eliminator — anything but type formers,
/// assumed face may decide; the term is scoped at `depth`; a `let` appears only in a type that was
/// belongs to the innermost phase in progress: the unifier's run on a clause's right-hand side is
/// binder's name (`LiveScope::own`; the other half is asked in [`shows::LiveNames::scope_under`]). Only the exact name is asked for, a question of a kind that is recorded
/// brought, or a part of either; or it would be read as a section of an operator in scope.
/// caught and survived.)
/// chunk of 64 words. (The first `add` deep in a context pushes a word per 64 levels below.)
/// constructors, literals and variables (none marked `unstable` by level — a dimension an
/// Context levels in the order they were given: what the last `extend` gave, and the list before it. A clone is one pointer.
/// context, its value there, and [`shows::PFace::call`] there.
/// context. It is the same for every text of the declaration, whenever it is printed, but for what [`shows::Cx::place`] adds.
/// definition, and any text may name a record's private field. Both prefixes end in a dot, so whole segments are compared.
/// derefs to), and what is this thread's alone.
/// display names ([`shows::Cx::render`]).
/// each binder, and the drop glue that rustc writes would recurse along it.)
/// Enough for some hundreds of bytes.
/// entered, and a refusal shows those items ([`seen::Seen::copier_of`]).
/// Equations between two variables or two constants are left as printed, and so
/// errs where an operand spells the name (the note is dropped) and where the head is applied by
/// faces and read-back write them (a term shown as its author wrote it may hold `0 = i`).
/// file's text and elaborate that. Such a run keeps the file's declarations out of the cache's records.
/// filled after it, [`Table::roll_back`] undoes what was done to the rows after it.
/// filled twice. (The compiler warns only of one thrown away where [`Table::declare`] is called.
/// For each place, and each name declared there: the last ADMITTED row's kernel object (`Unadmitted`
/// from inside those same blocks applies the name to the blocks' own variables; from outside,
/// function that the task has not unfolded, be it a twin of the one that it has, declared tomorrow or held by the session for another
/// Hashes to which the cache holds what it keeps: they cover the names of bound variables.
/// have lost it. Then a sixteenth, until [`MOST_AT_A_SIXTEENTH`] lines of the goal have lost that. Then a sixteenth of that, which still writes out a type such as `Vec ℕ n`.
/// header brings, a name of the prelude's (a tactic's or a form's too), a part of an operator's name, a `where`-bound function of the declaration, or a name that an `open` line
/// header's item only from there on inward. A variable that the signature binds and the clause does not write, `{two : N}` under
/// host can fill a whole module at one place.)
/// How deep calls are put inside calls, and how many nodes one term may cost in all: to find the instances of calls that were noted under further binders, and to write calls inside calls
/// How many fields of its variables a goal lists, and of how many lines that fit it computes the type.
/// How many leaves, from the innermost out, are asked whether a variable is a hypothesis's name ([`shows::WrittenAtALeaf::names`]). Further out, such a name is listed with its value.
/// How many nodes `t`, a term over `depth` variables, has as a tree, counted no further than one past [`SHOWN_STEPS`]; and the sum of `weights`, by level, over the variables among those.
/// How many of the names that `open` lines brought a goal lists.
/// How many pairs are read back where something is shown, the newest first, and among how many of the newest they are sought ([`shows::WrittenHere`]). A call that is shown mostly stands near what
/// How many steps the read-back of ONE value is granted where the term is only shown: in a message, in
/// How many steps the work of one call of a tactic may take, the terms that the user wrote inside the call left out.
/// How many terms or values are looked at to find what one stuck call of a native operation waits for (`session/words/asked.rs`).
/// How many variables a context has, and those of them that a text there can name and whose line shows a type, the outermost first: each by its level,
/// How the definitions of the module that is being elaborated are numbered ([`Table::number_the_next`]).
/// If `t` is a variable or a projection of one: its index, and the fields in their written order.
/// If `t` is a variable, applied and projected from or not: its index, and how many applications and projections stand around it.
/// if there is none), and whether a refused row stands there ([`Table::kernel_by_place`]). (Rows are kept by name as well as by place, because a
/// is a trailing [`antt_text::print::CUT_MARKER`] (where the printer stopped a long text).
/// is the very name that the reader writes the variable by, or, in a goal's record, the name of a line that shows its type,
/// it before the task ends.
/// it copies nothing. A comparison that waits keeps it, so that a late refusal names the variables as the text at its place does.
/// it does a goal's, and puts what the two show before the refusal's own sentence. One that stands alone is a type in which a
/// It says where steps were spent, not whether what they computed was needed.
/// it shows are handles, which are good while the task runs (`antt_terms::error::Shown::term`): whoever holds one words
/// its binders' names in step without re-reading the whole context. Terms hang on it too
/// Its kind, term and limit are read through `Deref`.
/// its own normal form and nothing is to be said.
/// its type still mentions an unsolved metavariable or another hole
/// its type's parameters: `inl x` may stand at `A ⊎ B` and at `A ⊎ C`.
/// Keeps a context's number its own ([`shows::Cx::identity`]).
/// keeps its own, so whole copies would be the square of the nest's depth: a clone shares its chunks and copies one pointer per
/// left, as the session's `admit` does.)
/// line, and otherwise the terms of the line that count, each with the number of variables over which it stands.
/// may help, as [`NOT_SHOWN`] says it.
/// memory limit was held against.
/// metavariable folded, while the first print shows its solution ([`shows::Cx::render`]).
/// metavariable may stand in a hole's record: the record is filled in when the declaration ends
/// module's sake, changes no text.
/// more. The first print that wants a name has it.
/// most toil that one of them took (`None` if none reported any), and the largest of their stores' peaks, of rows and of what the
/// name. A module's name is not kept from a binder: beside a variable `prog` the library's item is written `package.prog.Mem.P`, which the
/// nests too deep for the stack reads [`antt_text::session::TOO_DEEP`]: the refusal stands whether or not it can be shown.
/// No answer can change meanwhile: both callers' `ask` reads those tables through the shared borrow of a
/// no text can write is primed off it, and one that the reader wrote keeps it and hides that thing. It is an item of the module's own, a name that the
/// Of a data declaration that is being handed over to the kernel: which positions of its own items are implicit. No row says that until the group's rows are
/// Of a set that nobody has taken: none, and the check is to start over.
/// One `module _` block of one file of the session.
/// One blank of a declaration as its elaboration left it: where it
/// One entry of the info tree (spec §7.3, flattened): the type at `span` as elaborated there,
/// One line of a goal's context ([`RecordTerms::lines`]).
/// One member of a `ruleset`: a lemma, a constructor, a definition to open, or another set.
/// One run of [`WrittenNow::put`].
/// One side of a refusal that quotes two terms, definitions not unfolded
/// One step in the building of a [`shows::Cx`] (its `lin`): enough for the live display scope to keep
/// One that is kept and then dropped leaves its cell empty: whoever keeps tokens checks that none is
/// one variable can take 300,000 steps to read.
/// only if it is no worse to paste than the text of `plain` (`session::bound_text_is_no_worse`).
/// or the variable's level.
/// other node, the type it was checked against or synthesized. Hover and `antt info` answer a
/// over, with a note, if the cofibration can never hold there.
/// own with its own budget ([`NF_GOAL_STEPS`]), rebuilding the context level by level — term
/// parameters and parameters they contribute to its signature between them (spec §4.12). A use
/// position with the smallest enclosing entry.
/// printed in its context — for a NAME occurrence, the name's type at that use (what the editor
/// printer: it leaves an implicit argument out, marks an item that cannot be named, knows an `elim` by its shape. So the text of `term` is taken
/// question it was asked inside), unless the thread is
/// read under binders which do not stand at the place, `λ y. g n y`, is a pattern over them: `hn t` is shown as `g n t`, for any `t`.
/// read with its sharing kept, and counts as reducible). Conservative: an unknown form counts as reducible.
/// renamed on opening). Braces cannot be written inside that form. A test on the text, so it
/// Row ids in the order in which a watch first saw the rows, each with the place in antt's own code
/// search has found nothing ([`shows::Elab::look_later_for_what_it_is_stuck_on`]): of that only the computed form is said, if it is much shorter.
/// See [`NfJob::asked`].
/// See [`NfJob::reprint`].
/// See [`shows::Cx`]'s `display`.
/// share of the step limit, so that a larger limit always gets past the words.
/// shows as "the type under the current substitution" beside the declared signature); for any
/// shows it. What is not read is not put: then the hypothesis is shown with the line that says whose it is.
/// so that those speak first; but for `search` with `omega`'s share spent whole, and for a
/// so the later questions added nothing to its reads.
/// So the small lines are always shown, and many holes under one large context cost about what they did while the first line that was too large ended each goal.
/// some item's name BEGINS so would depend on which modules beneath this one the session holds.
/// Source text passed over on one visit ([`shows::Elab::passed_over`]).
/// stands and what it was solved to. [`crate::fillings`] writes the solution as source text.
/// stands under ([`NfSpec`]). `Err`: why this goal gets no normal form —
/// steps give a new scope, at each printing, the names that the first scope had there.
/// table"): its kernel identity, its level parameters' names, which positions of its signature
/// task (where a caller words the failure a second time, the count is taken then). Noted while the refusal's message is built: the read-back of the two types has steps of its own to take ([`SHOWN_STEPS`]).
/// task has steps. It lies above what the tactics' own counts of steps can add up to,
/// telescope are implicit and under what names, and where it was declared.
/// text nothing, and whose "don't know" does no harm.
/// that argument. Or an `open f use *` above would bring it.
/// that is made at once and for the one that had to wait.
/// that is taken again and each suffix that is tried), and an answer costs look-ups in the kernel's tables of names.
/// that puts bound entries first cannot use it.
/// that the group's report shows, and a group can bind thousands.
/// that what is written out stays short to read.
/// The `use` lines that some prints suppose: by the last name that one brings, its path. And the words that a print has used otherwise, which no such line may bring any
/// The anonymous modules a name was declared under, outermost first, with how many level
/// The bit of a watch's number that says it is set aside ([`Table::with_the_watch_set_aside`]).
/// The bounds within which the hover types of one checked file are printed whole, and what is left of the room that
/// The code behind the tactics' rows, each with what stands for that code in the cache ([`Table::enter_tactic`]).
/// The copier that takes a term out of the arena to be shown, and the plain printer set up the same way. A build
/// the declaration's — so the goal keeps its type as a TERM over its context
/// The definitions whose bodies a task's evaluation has looked through so far (`antt_terms::trace::ReadKind::Body`). Its copies share one list,
/// The display's question for a binder's written name, which the live scope's closure asks: whether a kernel item has exactly that
/// The display's second question for a binder's name (`LiveScope::own`): whether `name` means something where the declaration stands, so that a binder which
/// The header is asked [`OfTheHeader::InAPattern`], so what it brings counts even where the group in hand binds the spelling somewhere. Such a binder hides the
/// the kernel name `definition`, declared as `declared_as`, or stands below it: there any `unfolding` line may name a
/// The kernel object behind a surface global.
/// The kernel's refusal of a question asked inside a task, as the kernel gave it. The terms that
/// The key of [`WrittenNow`]'s `digests` and `calls`.
/// The kind of pattern that has bound a variable.
/// The levels below `depth` that a print of one of `terms` shows ([`derived::free_levels_once_shown`]) and `scope` has no name for (outermost first).
/// The levels below `depth` that have a line, outermost first, but each behind the lines that it names (as far as no two name each other). `line` is told whether the line has moved up ahead of its turn. It gives `None` for a level with no
/// The longest chain of definitions, each named by the next one's value, that the record writes out so.
/// the module's own items read as they are written in it. A term that
/// The most bytes that a line's note quotes of the beginning of a type that is too large.
/// The most definitions that a trial run is given to try where they are only named by a hint and nothing is known to wait on them:
/// The most nodes of a term in which a goal's record writes a definition out by its value, before and after, and of such a value. It is small, so
/// the most.
/// the name has its full type.
/// The name that heads an application, as the text has it.
/// The names that `name`, a word with a hole, may be a section of: `name` with a hole more at its beginning, at its end, or at both. `◌+` gives `◌+◌`, and `◌∙◌` gives none. (A
/// The names that the `where` blocks of `functions`' clauses bind, however deep: their functions', and what their `open` lines bring ([`shows::Elab::where_names`]). `text`: what a
/// The parts of `name`, if it is an operator's name as the reader of operators judges that ([`crate::fixity::is_operator_name`]): `if`, `then` and
/// The parts of the names of the prelude's operators, `¬◌`, `∥◌∥₁` and `∣◌∣₁`, which are in scope in every text. A test holds the list to the prelude's text
/// The place at the beginning of the text ([`At::place`]): what a field of this type holds until something sets it.
/// The plain reading of what `e` found, and after it, whole and in backticks, each term of which it shows only a part.
/// The refusal's kind and place are known by then, and a limit met meanwhile does not take them away:
/// the refusal's message is built: the read-back of the two values has steps of its own to take ([`SHOWN_STEPS`]). What becomes of it: as for [`FailedTypes`].
/// The same refusal: the same kind, place and limit, the same words, and the same handles under the same names.
/// The session's table of globals, indexed by the scope checker's [`GlobalId`], as one thread has it: what all threads share ([`Shared`], whose fields it
/// The source text a premise under a cofibration would elaborate: what is passed
/// The step budget of one goal's normal-form task ([`NfJob`]): generous for a type, far below
/// The step budget of the task that makes a hole's computed goal ([`crate::report::Goal::computed`]), and of the one for its context's lines: what the hole's author reads first. Late in a long program's proof,
/// The step budget of the task that unfolds one term of a refusal for a host, and of one that computes what a `use` line passes for a print.
/// The symbols that a body stands under, and, once asked, all that they entail.
/// the table's field of that name ([`Table::set_for_no_module`]). A new field of the table that is about one module belongs here too.
/// The telescope by which the text reads a call of a variable, if it has an implicit position (`antt_text::copy::Variables::telescope`).
/// The text at `at` has failed the mode switch's comparison of its type with the type expected of it, within `steps` steps of the
/// The text that stands under a cofibration besides the terms ([`Written::TermsAnd`]).
/// The type and the definition of a defined entry as the rule that bound it elaborated them, terms of the context before the entry;
/// The value of one face of a goal's boundary ([`RecordTerms::faces`]).
/// The variables of a context as a display named them, by level, for a later print by the same names: each one's name, whether it
/// The words that every note of [`DeadText::message`] has. No other note made while a declaration is elaborated has them.
/// themselves.
/// they share. The tasks of the file's declarations hold it in turn.
/// this looks through the binders in scope once.
/// token spells.
/// Two folded calls of one definition whose arguments conversion compared and did not find equal, so that it unfolded both.
/// type was too large to write out and names the `let`: [`NfSpec::lets`]), and the session re-evaluates it in a small task of its
/// type, which the elaborator has unified with the type that the entry is bound at. It may name `let`s above the entry, so a telescope
/// unfolding everything is unbounded work, and its steps and memory would be
/// unwinding: a resource-limit refusal reads the question as the unwind left it. (Inside a task, no unwind through the evaluator is
/// variable does not hide. A name with a dot is the whole name of the function that the variable stands for
/// variables, dimensions, cofibration variables, proofs — and re-assuming the faces the goal
/// What [`shows::Cx::displaying_a_clause`] is told of the arguments.
/// What `e` says, in parts: the kernel's words; each term that it shows, copied by a copier that `copier` makes, so that
/// What a [`Table`] holds of the one module that it is set for: what a reader of that module knows, by which a text is printed for such a reader. Each field is
/// What a declaration's own text brings into scope beside its variables ([`shows::Elab::brought_here`]). Both lists are in the group's key.
/// What a goal's context has, as a line's note, for a hypothesis whose type, or else (`value`) whose value, takes more than the `steps` that it was granted to write out
/// What a goal's record has for its type where the type, or a face's value, is too large to show. (A hypothesis that is too large says so in its own line:
/// What a group's text binds ([`crate::scope::Admit::binds`]).
/// What a header says of bare names ([`Table::header_read`]).
/// What a header says of words ([`crate::scope::Admit::header_brings`]). Each list is sorted.
/// What a hover has for a type whose read-back takes more steps than its print's cap allows.
/// What a line of a goal's context is granted, in steps. The whole grant, until [`MOST_TOO_LARGE`] line of the goal, or [`MOST_TOO_LARGE_IN_ALL`] of its declaration's goals,
/// What a message has in the place of a value that [`shows::read_back_to_show`] gave up on. (The number is
/// What a message has in the place of the sort of the pretypes, which has no name in the language.
/// What a name in a printed type refers to.
/// What a print is told of the types of some variables, each by its level.
/// What a refusal of a pretype goes on to say of [`only_lines`]: what to write instead.
/// What a refusal of the pretype `t` goes on to say ([`only_lines_in_words`]).
/// What a row waits for ([`KernelRef::Waiting`]): an item of a cached module that has not entered the kernel.
/// What a tactic that quotes a refusal of the kernel's in a sentence of its own adds to it ([`shows::Elab::said_by_the_kernel_in`]).
/// What a task was deciding when a resource limit stopped it ([`shows::Elab::deciding`]).
/// What a text names that writes no whole path to an item of its blocks; whether it has an `unfolding` line; and the definitions in the terms that are told of it.
/// What a type mismatch ends with where one of its types is quoted only as far as [`SHOWN_STEPS`] steps wrote it out: why, and what
/// What an [`Info`] is about. In a text `Info::span` says as much. A tree that a host built may hold many nodes and names at one span, so
/// What an admitted surface name is, beyond what the kernel knows of it (spec §1.2 "the global
/// What an elaboration task's evaluation did most, at most [`Spent::SHOWN`] rows of each
/// What an elaboration task's steps are spent on (`antt report`'s `steps.phases`, s7 §7.1). Each step
/// What hides an item of the module wherever a text of one declaration is shown, beside the variables of the text's
/// What is asked of the header of the module in hand about a word ([`Table::header_says`]).
/// What is held against the boundary of an extension type, as its caller names it: "this λ's body", "the `loop` case". Words, until the callers give more. The one maker, for the refusal
/// What is told of the enabled native extensions: [`seen::native_ops`], [`seen::native_proof_fields`].
/// What is told, outside the task that words it, of a comparison at which a run stopped or was refused.
/// What it takes to show a goal's type in NORMAL form after the declaration's task (spec §7.2
/// What it takes, beside the kernel's tables, to print what the kernel refuses of a declaration after its elaboration. The session makes one.
/// What kind of blank a [`Filled`] is.
/// What makes `t` a pretype, marked in `found` in this order: a function from `𝕀`; one into a subtype with no faces; anything else.
/// What makes something a pretype: said in a message about one when [`line_hint`] is empty.
/// What one level of a goal's context binds ([`NfSpec::kinds`]).
/// What several kernel tasks took together: their steps summed, the most that one of them took, the
/// What stands at the head of `v` AT SIGHT: nothing is forced or unfolded, so no step, toil or read is spent. For a question that may cost an admitted
/// what stands at the head of its type or, where that tells more, the whole type or as much of it as is at hand, and whether no text can name it
/// What tells one source text from another across visits: its first term, as a node of an arena
/// What tells the type of such a value where it stands in a shown term. A name is written for the value only where that is the name's type, and a constructor's term does not state
/// What the cache asks of a row again and again, kept once it has been worked out.
/// What the elaboration of the entry file gathers beside its verdicts, for a command that goes on to write into the
/// What the elaborator made a variable for that no binder of the text stands for.
/// What the hands of one [`Table`] share ([`Table::hand`]). It cannot be written while a hand lives.
/// What the text at some place can write ([`shows::Cx::reach`]): the place's binders in scope, and what its display leaves out. Three pointers, and taking
/// What the text of one group binds ([`Table::group_binds`]). It is put together once for a group: a question about it is asked for each name
/// What the text writes for what it cannot write, as terms, at one place ([`shows::WrittenHere`]).
/// When dropped, puts back what was noted before the question [`shows::Elab::deciding`] noted (nothing, or the
/// when the task ends (no fresh task can evaluate `?k`) — or, when empty, that the type is plainly
/// Where a [`Table`] stood at one moment ([`Table::mark`]): [`Table::entered_since`] lists the rows
/// Where a printed type names an item or a variable of its context, in the text's order: the bytes, and the item
/// Where a promise's three numbers begin among those of its group: above its body's own definitions.
/// Where a task leaves the first thing that it asked for and that was not admitted ([`shows::Elab::rests_on`], [`shows::Elab::keep_what_was_not_admitted_in`]).
/// Where a task leaves the goals of the holes that it has met ([`shows::Elab::keep_goals_in`]).
/// Where a task leaves what it was [`Deciding`] when it stopped; it outlives the task.
/// Where a type is recorded: the place, and what stands there ([`shows::Elab::whole`], [`shows::Elab::head_of`], [`shows::Elab::name_at`]).
/// Where an [`Info`] was recorded. A text is read once in each copy of a catch-all clause and in each branch of a face.
/// Whether `head` is an operator that `text`, an application's source text, applies in operator form
/// Whether `name` is how an item of the module being checked is written inside it: one half of the display's second question for a
/// Whether `t`, a term over `depth` variables, names one. Under a face a value may compute to a term that names none, which any text can write.
/// Whether `text`, an application's source text, projects the field of the projection function
/// Whether a hover names the `let` at a level: it lies below `below`, and a goal at the place would name it ([`shows::Cx::lets_to_show`]).
/// Whether anything in `t` could unfold or reduce when normalized: a definition, an
/// Whether functions from `𝕀`, or from `𝕀` into a subtype with no faces, are all that makes `t` a pretype. (Public for a tactic that refuses a pretype, as antt's own do.)
/// Whether sort number `sort` of `decl` has a constructor that was declared as `name`.
/// Whether the module whose items' kernel names begin with `own_prefix` (`lib.M.`) is the one that declares the item with
/// which grows while the task runs.
/// Which judgment produced an [`Info`] entry.
/// While it lives, what is printed is of a goal ([`Table::printing_a_goal`]).
/// While this lives, a print that has no cap of its own has this bound, and not [`crate::report::TERM_CAP`].
/// Who names the variables of a context ([`writable_by`]).
/// whoever lays the types over a print of such a tree must go by this.
/// Whole names, sorted, each with the length of its module's name.
/// Whose value a [`WideValue`] is: a line's of the context or a face's of the boundary, by its entry as recorded.
/// with `package.`, which that would escape. So it is no `str`, and `shown` does not take it. Whoever makes a `String` of it keeps that from `shown`
/// with debug assertions holds the copy's layout in the core text format to what the printer prints, but only where no module is set
/// with that type, a term over the whole context. Among them an argument of a shown call that nothing tells is chosen (`shown_calls::Index::fill`).
/// word that lacks an inner hole of an operator is refused wherever it stands: `fixity::match_section`.)
const _: () = assert!(SHOWN_STEPS == antt_text::readback::SHOWN_STEPS);
const ASIDE: u64 = 1 << 63;
const BEGINNING_NODES: usize = 128;
const BEGINNING_SHOWN: usize = 400;
const BY_VALUE_NODES: usize = 256;
const LINE_GRANTS: [u64; 3] = [SHOWN_STEPS, SHOWN_STEPS / 16, SHOWN_STEPS / 256];
const MOST_AT_A_SIXTEENTH: u32 = 8;
const MOST_BINDERS_LEFT_OPEN: u32 = 256;
const MOST_CALLS_NESTED: usize = 64;
const MOST_FIELDS: usize = 96;
const MOST_LEAVES_ASKED: usize = 64;
const MOST_NODES_MATCHED: usize = 1 << 16;
const MOST_OPENED: usize = 24;
const MOST_PAIRS_LOOKED_AT: usize = 1024;
const MOST_PAIRS_READ: usize = 64;
const MOST_TOO_LARGE: u32 = 1;
const MOST_TOO_LARGE_IN_ALL: u32 = 8;
const NEVER_HOLDS: &str = "that can never hold here";
const PROMISED: u128 = 1 << 31;
enum LiveStep {
enum Who {
fn a_hover_names<'a>(
fn blank_that_binds(
fn by_level(telescopes: impl Iterator<Item = (Lvl, Telescope)>) -> Vec<Telescope> {
fn could_reduce(ts: &Terms, t: TmId, depth: u32, unstable: &[bool]) -> bool {
fn each_behind_what_it_names(
fn has_a_constructor_named(decl: &antt_terms::data::DataDecl, sort: u32, name: &str) -> bool {
fn head_variable(ts: &Terms, mut t: TmId) -> Option<(u32, usize)> {
fn moved_down(ts: &Terms, t: TmId, by: u32) -> Option<TmId> {
fn names_in(noted: Noted, reach: &Reach) -> Vec<NameIn> {
fn opened_in(
fn pretype_reasons(ts: &Terms, t: TmId, found: &mut [bool; 3]) {
fn remembered<'g>(ask: impl Fn(&str) -> bool + 'g) -> Box<dyn Fn(&str) -> bool + 'g> {
fn telescope_in_hand(skeleton: &[Option<ImplicitBinder>], told: &[determined::Told]) -> Telescope {
fn unnamed_mentioned(
fn what_it_projects<S: termmap::Steps>(
fn what_it_quotes(e: &ElabError) -> String {
fn what_meets_a_boundary(what: &str) -> crate::matter::NotYet {
fn with_a_hole_more(name: &str) -> impl Iterator<Item = String> {
fn without_the_unfoldings(
fn writable_by(
impl Asker<'_> {
impl At {
impl BodiesRead {
impl BroughtHere {
impl ByPlace {
impl Claimed {
impl ContextNames {
impl DeadText {
impl Deciding {
impl Default for At {
impl Default for ForTheCache {
impl Display {
impl Drop for Beginnings {
impl Drop for DecidingGuard {
impl Drop for LevelList {
impl Drop for Lin {
impl Drop for PrintingAGoal<'_> {
impl Eq for Denied {}
impl From<antt_terms::Error> for Denied {
impl From<FailedFace> for Deciding {
impl From<FailedTypes> for Deciding {
impl From<Vec<SetEntry>> for Members {
impl FromIterator<DefId> for LineSymbols {
impl Global {
impl HeaderSays {
impl HoverRoom {
impl Info {
impl KernelRef {
impl LevelList {
impl LevelSet {
impl Lin {
impl Lin {
impl LineSymbols {
impl Members {
impl ModulePrefix {
impl NfSide {
impl NfSide {
impl OfTheHeader {
impl PartialEq for Denied {
impl Pens<'_> {
impl Phase {
impl Place {
impl Putting<'_> {
impl Reach {
impl RecordTerms {
impl Rendered {
impl RowMark {
impl Said {
impl Spent {
impl std::fmt::Debug for BodiesRead {
impl std::fmt::Debug for Tactics {
impl std::fmt::Display for Said {
impl std::ops::AddAssign for PhaseSteps {
impl std::ops::Deref for Denied {
impl std::ops::Deref for LineSymbols {
impl std::ops::Deref for Members {
impl Supposed {
impl Supposing {
impl surface::Slot for Option<(Lvl, Name, Option<TmId>)> {
impl Table {
impl Teller<'_> {
impl Took {
impl Unfilled {
impl WrittenNow {
impl WrittenPair {
impl<T: PartialEq> Few<T> {
impl<T> Default for Few<T> {
impl<T> Few<T> {
impl<T> From<Vec<T>> for Few<T> {
impl<T> std::ops::Deref for Few<T> {
mod call_words;
mod idmap;
mod level_collections {
mod shared_parts;
mod spans;
mod surface;
pub const SHOWN_STEPS: u64 = 16 * crate::report::SHOWN_CAP as u64;
pub enum About {
pub enum Blank {
pub enum InfoKind {
pub enum KernelRef {
pub enum LevelKind {
pub enum MadeFor {
pub enum Named {
pub enum OfTheHeader {
pub enum Phase {
pub mod around;
pub mod decl;
pub mod derived;
pub mod determined;
pub mod error;
pub mod forms;
pub mod meta;
pub mod modules;
pub mod reached;
pub mod refused;
pub mod seen;
pub mod termmap;
pub struct At {
pub struct Binds {
pub struct BlockId {
pub struct ByALine {
pub struct ContextNames {
pub struct DearCall {
pub struct Few<T>(Option<Box<Vec<T>>>);
pub struct Filled {
pub struct Global {
pub struct HeaderSays {
pub struct Info {
pub struct Listed {
pub struct Members(Vec<SetEntry>, Option<std::sync::Arc<Later>>);
pub struct ModulePrefix {
pub struct NamedHead {
pub struct NameIn {
pub struct NotInScope {
pub struct PhaseSteps(pub [u64; Phase::ALL.len()]);
pub struct RowMark {
pub struct Run {
pub struct SetEntry {
pub struct Shared {
pub struct Spent {
pub struct Table {
pub struct Unfilled(GlobalId);
pub type PassedOn = std::sync::Arc<[(Box<str>, usize)]>;
pub use crate::report::Goal;
pub use spans::Spans;
pub(crate) const A_PRETYPE_IS: &str = " (a pretype is, or has inside it, a cubical subtype, a partial type, or a function from `𝕀` or `𝔽`)";
pub(crate) const BY_VALUE_ROUNDS: usize = 32;
pub(crate) const COMPUTED_GOAL_STEPS: u64 = 2_000_000;
pub(crate) const GOAL_NOT_SHOWN: &str = "(this goal is not shown: writing out its type, or a face's value, takes more than 65536 steps. antt prints a top-level definition by its name, so moving a part that repeats into one may make it small enough)";
pub(crate) const HEAD_STEPS: u64 = 16_384;
pub(crate) const NATIVE_ARGUMENTS: usize = 1 << 10;
pub(crate) const NF_GOAL_STEPS: u64 = 200_000;
pub(crate) const NOT_SHOWN: &str = "(not shown: writing it out takes more than 65536 steps. antt prints a top-level definition by its name, so moving a part that repeats into one may make it small enough)";
pub(crate) const PARTS_OF_THE_PRELUDES_OPERATORS: [&str; 5] = ["¬", "∥", "∥₁", "∣", "∣₁"];
pub(crate) const SHOWN_FOR_A_PRETYPE: &str = "(a pretype)";
pub(crate) const TACTIC_STEPS: u64 = antt_tactics::CEILING;
pub(crate) const TRIED_AT_MOST: usize = 4;
pub(crate) const TYPE_NOT_SHOWN: &str = "(this type is not shown: writing it out takes too many steps. antt prints a top-level definition by its name, so moving a part that repeats into one may help)";
pub(crate) enum AtSight {
pub(crate) enum BoundIn {
pub(crate) enum Deciding {
pub(crate) enum Gather {
pub(crate) enum LinEv {
pub(crate) enum More<'t> {
pub(crate) enum TypeTold {
pub(crate) enum UnderivedWhy {
pub(crate) enum ValueOf {
pub(crate) enum Written<'t> {
pub(crate) fn as_written(cof: &str) -> String {
pub(crate) fn at_home(definition: &str, declared_as: &str, own_prefix: &str) -> bool {
pub(crate) fn count_the_way(agrees: Option<bool>) {
pub(crate) fn display_name_taken(seen: seen::Seen<'_>, name: &str) -> bool {
pub(crate) fn in_its_block(name: &str, kind: GlobalKind) -> &str {
pub(crate) fn in_operator_form(head: &str, text: &str) -> bool {
pub(crate) fn kept_from_an_unwritable_binder(
pub(crate) fn line_hint(ts: &Terms, t: TmId) -> &'static str {
pub(crate) fn line_not_shown(value: bool, steps: u64, begins: Option<&str>) -> String {
pub(crate) fn named_bare_with_no_whole_name(bare: &str) -> crate::matter::NamedItem {
pub(crate) fn names_a_variable(ts: &Terms, t: TmId, depth: u32) -> bool {
pub(crate) fn only_lines(ts: &Terms, t: TmId) -> Option<crate::matter::clauses::OnlyLines> {
pub(crate) fn only_lines_in_words(
pub(crate) fn own_item_named(seen: seen::Seen<'_>, name: &str) -> bool {
pub(crate) fn parts_of(name: &str) -> impl Iterator<Item = &str> {
pub(crate) fn path_from_a_variable(
pub(crate) fn quoted_so_far() -> String {
pub(crate) fn said_by_the_kernel<'a>(
pub(crate) fn symbol_members(symbol: &str) -> Option<(&str, Vec<&str>)> {
pub(crate) fn symbols(ts: &Terms, guard: &[DefId]) -> Option<TmId> {
pub(crate) fn symbols_of(ts: &Terms, mut phi: TmId) -> Option<Vec<DefId>> {
pub(crate) fn weighed(ts: &Terms, t: TmId, depth: u32, weights: &Map<u32, u64>) -> (u64, u64) {
pub(crate) fn where_names<'c, 't>(
pub(crate) fn writes_the_projection(head: &str, text: &str) -> bool {
pub(crate) mod by_number;
pub(crate) mod hand;
pub(crate) mod parts;
pub(crate) mod read_again;
pub(crate) mod scan;
pub(crate) mod shown_as_variables;
pub(crate) mod shown_calls;
pub(crate) mod shown_helpers;
pub(crate) mod shows;
pub(crate) mod twin;
pub(crate) mod unfold;
pub(crate) mod written_out;
pub(crate) struct AsElaborated {
pub(crate) struct Asker<'x> {
pub(crate) struct Beginnings {
pub(crate) struct BodiesRead(std::sync::Arc<std::sync::Mutex<(usize, crate::hash::Set<DefId>)>>);
pub(crate) struct Bound {
pub(crate) struct BroughtHere {
pub(crate) struct ByPlace(Map<Span, Map<String, (KernelRef, bool)>>);
pub(crate) struct ComparisonSink {
pub(crate) struct DeadText {
pub(crate) struct DecidingGuard {
pub(crate) struct Denied(antt_terms::Error);
pub(crate) struct Display {
pub(crate) struct FaceTerms {
pub(crate) struct FailedAttempt {
pub(crate) struct FailedFace {
pub(crate) struct FailedTypes {
pub(crate) struct Header {
pub(crate) struct Held(#[expect(dead_code, reason = "it is held, and not read")] Option<Rc<Lin>>);
pub(crate) struct HoverRoom {
pub(crate) struct Later {
pub(crate) struct Lent<'a> {
pub(crate) struct Lin {
pub(crate) struct LineAnew {
pub(crate) struct LineSymbols(std::sync::Arc<(Vec<DefId>, std::sync::OnceLock<Set<DefId>>)>);
pub(crate) struct LineTerms {
pub(crate) struct Natives<'n> {
pub(crate) struct NfJob {
pub(crate) struct NfSide {
pub(crate) struct NfSpec {
pub(crate) struct Place {
pub(crate) struct Printed {
pub(crate) struct PrintingAGoal<'t>(&'t Table);
pub(crate) struct Reach {
pub(crate) struct RecordTerms {
pub(crate) struct Rendered {
pub(crate) struct Reprint {
pub(crate) struct Said(String, bool);
pub(crate) struct SetFor {
pub(crate) struct ShownComparison {
pub(crate) struct ShownThere {
pub(crate) struct Supposed {
pub(crate) struct Supposing {
pub(crate) struct Teller<'a> {
pub(crate) struct TermNoted {
pub(crate) struct TextKey(usize, TmRef);
pub(crate) struct Took {
pub(crate) struct Waiting {
pub(crate) struct WideValue {
pub(crate) struct WrittenNow {
pub(crate) type ArgumentsAtALeaf = (Vec<(Name, Option<Lvl>)>, Vec<(Lvl, Name)>);
pub(crate) type ContextVariables = (u32, Vec<(u32, TmId)>);
pub(crate) type Entered = (Span, About, bool);
pub(crate) type FewNames = Few<String>;
pub(crate) type GoalFace = (TmId, TmId, Option<TmId>);
pub(crate) type GoalSink = std::rc::Rc<std::cell::RefCell<Vec<Goal>>>;
pub(crate) type HeaderAside = (std::sync::Arc<Header>, antt_text::show::Home);
pub(crate) type NamedBare = (Vec<GlobalId>, bool, Vec<DefId>);
pub(crate) type NamedSkeleton = (
pub(crate) type NotAdmittedSink = std::rc::Rc<std::cell::RefCell<Option<Box<ElabError>>>>;
pub(crate) type QuestionSink = std::rc::Rc<std::cell::RefCell<Option<Deciding>>>;
pub(crate) type RowCell = std::sync::OnceLock<Global>;
pub(crate) type Watched = Vec<(u32, &'static std::panic::Location<'static>)>;
pub(crate) use call_words::what_the_set_stands_for;
pub(crate) use parts::Common;
struct AGuest {
struct Claimed {
struct ForTheCache(antt_text::digest::Digests);
struct GroupBinds {
struct LevelList(Option<Rc<(Vec<Lvl>, LevelList)>>);
struct LevelSet(crate::pvec::PVec<u64>);
struct Numbers {
struct Pens<'e> {
struct Putting<'a> {
struct RowMemo {
struct Tactics(crate::appended::Appended<(std::sync::Arc<dyn crate::tactic::Tactic>, String)>);
struct WrittenPair {
thread_local! {
thread_local! {
type Checkpoint = (crate::live_scope::LiveMark, usize);
type Noted = Vec<(std::ops::Range<u32>, Result<Named, Lvl>)>;
type PairAt = (usize, u32, u32);
type Telescope = Option<std::sync::Arc<[antt_text::copy::Position]>>;
type TermFor = (Lvl, TmId, u32);
type TypesAtSight = Vec<(usize, Option<antt_text::copy::TypeHead>)>;
use antt_terms::Globals;
use antt_terms::syntax::{ConRef, DataId, DefId, Name, RecordId, SortRef, Terms, Tm, TmId};
use antt_terms::value::Lvl;
use antt_text::refusal::Refusal;
use crate::ast::{self, BinderId, GlobalId, ImplicitBinder, TmRef};
use crate::hash::{Map, Set};
use crate::message::Part;
use crate::report::{Entry, Face, Shown};
use crate::scope::{GlobalKind, Site};
use crate::span::Span;
use crate::token::TokIx;
use error::ElabError;
use std::rc::Rc;
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
