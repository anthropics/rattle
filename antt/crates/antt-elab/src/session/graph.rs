















































































































































































































                                        file: FileId(j as u32 + 1),
                                        module: module.clone(),
                                        set: Default::default(),
                                    crate::scope::ModuleExports::seen_whole_from(module, by)
                                    let by = &self.mods[by].text.name;
                                    let late = SetToCome {
                                    waits.len() - 1
                                    waits.push((k, late.into()));
                                    };
                                "{}. But `{}` passes the definition on{renamed}, and a `use` line can bring it in from there",
                                // (one for those that will see the whole table, and one for the others)
                                crate::names::shown(&passer)
                                false => format!(" as `{}`", crate::names::shown(&spelling)),
                                let at = at.unwrap_or_else(|| {
                                let at = waits.iter().position(|it| whole(it.0) == its);
                                let its = whole(k);
                                let module = &self.mods[j].text.name;
                                let mut waits = self.sets_to_come.borrow_mut();
                                let waits = waits.entry(j).or_default();
                                let whole = |by: usize| {
                                n.why,
                                ReachedSet::ToCome(waits[at].1.clone())
                                true => String::new(),
                                });
                                };
                            "{A_CYCLE}`{}` already needs this module, `{}`",
                            "{}. Or another module that this file can name could pass the definition on by a line marked `unfoldable pub`, and a `use` line bring it in from there. Among the modules that this file's imports reach, antt knows of none that does",
                            )
                            _ => return None,
                            continue;
                            crate::names::written(&module),
                            crate::names::written(&self.mods[k].text.name)
                            format!(
                            let renamed = match spelling == n.declared {
                            let writer = self.mods[j].text.name.clone();
                            n.why
                            None if self.met_for_opening.borrow().get(j) == Some(&true) => {
                            self.follow(&written, Some(&writer), index, stack, resolve, cache)
                            self.mods[j].edges.push((written, at, Err(why)));
                            Some(Ok(e)) => ReachedSet::Held(self.view(j, e, &m.text.name)),
                            |step: &&[usize]| !self.known_imports(step[0]).any(|j| j == step[1]);
                            }
                            };
                        !items.any(|item| view.is_namespace(item))
                        "it is made with its owner, after the owners of the groups' reads are found"
                        "only a group's record holds one: left out where a module's reads are gathered"
                        "{none}: this check has only an excerpt of that module, from a lower step of the build, and the excerpt does not show the definition. A lower step's `pub use` of the module would show it, or another module can pass the definition on"
                        && !(plugins.lack(&name) && self.tree.part(&name).is_some()) => {}
                        && resolve.no_module(&name).is_some()
                        (link, may.unwrap_or_else(|| self.may_name(m, name, resolve)))
                        (None, _) => n.why.clone(),
                        (Some(_), None) => format!(
                        (Some(_), Some((passer, spelling))) => {
                        ),
                        ),
                        .and_then(|g| self.passes_on(&[(g, None)], reached, from, resolve));
                        .and_then(|it| self.visit_named(&it, index, stack, resolve, Some(cache))),
                        .chain(&on[..1])
                        .collect();
                        .iter()
                        .map(|it| crate::names::written(it));
                        .map(|j| self.mods[j].text.name.clone())
                        .map(|so| so && !texts)
                        .map_err(|why| WhyNot::in_the_words_of_a_resolver(Some(&import), why))
                        .map_err(|why| WhyNot::in_the_words_of_a_resolver(Some(name), why))?,
                        .or_else(|| Some(shown.get(&j)?.1.as_ref()?.a_row_for_a_module(seen)))
                        .unwrap_or_else(|| of(&tie(m.artifact.as_ref()?.head()))),
                        // (no module can pass on what is not `pub`)
                        // (that name was given to another module as the notes of this file were gone through)
                        at,
                        Err(_) => {
                        Err(why) if !matches!(*why, WhyNot::Cycle { .. }) => {
                        from: Some(j),
                        if let Some(of) = antt_text::names::Made::Clauses.above(&r.name) =>
                        in_doubt.extend(way.windows(2).filter(unsure).map(|step| step[0]));
                        item(of)
                        let (link, may) = make();
                        let j = *r.as_ref().ok()?;
                        let link = self.link_to_the_shared(m);
                        let may = self.has_led((of, &link), name).map(|_| Ok(()));
                        let mut items = view.names.named(row).iter();
                        let set = match &done[j] {
                        let unsure =
                        let way = self.way_to(d, k, false).expect("it leads there");
                        library: found::library(library),
                        marks.push((link.clone(), public));
                        may_lack_a_mod_line: false,
                        module,
                        module: found::module(name),
                        None
                        None => own.clone(),
                        None => view.names.iter(),
                        None if taken.contains(own) => return false,
                        Ok(d) => Ok(d),
                        on,
                        order.push(k);
                        out.push((link, found.at, may));
                        place.insert(written, marks.len());
                        placed[k] = true;
                        refusal,
                        return false;
                        return false;
                        Some((written.clone(), set))
                        Some(spelled) => view.names.named(spelled).iter(),
                        Some(under) => under.clone(),
                        to,
                        told.clone_from(&unfolded);
                        unowned = true;
                        way
                        way.extend(to.map(|d| (d, 0)));
                        way.push((k, next + 1));
                        words: format!(
                        written,
                        }
                        }
                        }
                        };
                    #[cfg(test)]
                    && let (link, may) = make()
                    && link.module() != from
                    && resolve.children_given(name).is_none(),
                    && self.entry.as_ref() == on.first()
                    && self.names_by_its_path(&holder, from, resolve)
                    &self.below,
                    (&mut help.with_use_lines, a.module(), &a.declared_as)
                    (cached_at.as_ref()).is_some_and(|at| at.is_a_steps(&self.plain_below, name));
                    (j == k || taken[j].is_some()) && stated.iter().any(|it| it.name == axiom.name)
                    (None, Some(A_PART_LIES_THERE.to_string()))
                    (plain.into_iter().chain(gives)).map(move |it| row.clone().giving(it))
                    (reached.iter().flatten().copied()).filter(serves).collect();
                    (self.lists_gone.borrow().a_row_for_a_module(j, seen))
                    (self.view(k, &whole, from).names.named(declared).iter()).any(|row| row.unfold);
                    (to.as_ref().err()).filter(|no| !matches!(***no, WhyNot::AtALimit { .. }))?;
                    ),
                    ),
                    ),
                    *(m.hashes_stated).get_or_init(|| Stated::is_there(&self.below, &m.text.name))
                    *at,
                    *reached = Some(self.reached_from(from));
                    *words = format!("{A_CYCLE}{}", Vec::from_iter(round).join(" → "));
                    .and_then(|h| KeptRefusals::of_a_lower_step(h, &text.src))
                    .as_ref()
                    .borrow_mut()
                    .chain(&on[..1])
                    .chain(m.facts.begins.iter().map(|(name, _)| name))
                    .collect(),
                    .collect();
                    .collect();
                    .collect();
                    .filter(|_| resolve.no_module(&named).is_none());
                    .filter(|h| !h.refused().is_empty() && (came_as_a_part || below && hashed()))
                    .filter(|it| self.tree.part(it).is_none());
                    .filter(|o| o.module == n.module)
                    .filter_map(|(written, _, r)| {
                    .find(|row| {
                    .insert(k, std::sync::Arc::clone(view))
                    .is_some_and(|file| kept.go_with(file.bytes()))
                    .iter()
                    .iter()
                    .map(|it| crate::names::written(it));
                    .map(|k| (k, self.mods[k].edges.len()))
                    .map(|o| Some((o.public?, Some(o.declared.as_str()))))
                    .map(|row| row.spelling.characters().to_string())
                    .map_err(|_| at_the_stacks_end(no_stack(self.budget)))?;
                    .map_err(|_| at_the_stacks_end(no_stack(self.budget)))?;
                    .outside
                    // ("<first sort> <constructor>")
                    // (a whole name of another module: nothing would ask it again)
                    // (behind a name that a type has too, the type's members come first)
                    // (in a module's file: definitions of one module)
                    // (no owner, and none needed)
                    // (the kept clauses of a function come and go with an edit of its module)
                    // a dependency is elaborated before its dependents; one not done is on a
                    // cycle through this module, reported at the edge that closed it
                    a_cycle |= met[k] && !placed[k];
                    all.push((k, at, d));
                    allow_holes,
                    begins.push(line);
                    beneath.push(format!("{}.", self.mods[i].text.name).into());
                    break;
                    c,
                    clippy::disallowed_fields,
                    clippy::disallowed_fields,
                    clippy::disallowed_methods,
                    continue;
                    continue;
                    continue;
                    continue;
                    crate::matter::scope::Finding::ModuleOfALowerStepCheckedAgain {
                    crate::message::PathCame::AsData,
                    CYCLES_THAT_MENTIONS_CLOSE.with_borrow_mut(|all| all.push(on.clone()));
                    earlier.push(Mention {
                    edge.2 = Err(WhyNot::whole(String::new()).into());
                    Err(e) => (None, Some(e), None),
                    Err(Err(_)) => (None, Some(NO_ARTIFACT.to_string()), None),
                    Err(Ok(why)) => (None, Some(why), None),
                    Err(why) => (self.tree.text_of_a_part((name, why), resolve))
                    Err(WhyNot::Cycle {
                    false => all.retain(|it| it != d),
                    false => g.visit_named(name, &mut index, &mut stack, resolve, cache),
                    false => {
                    had_by_name(|name| handed(name).map(|(_, table)| table), name)?.ok()
                    head = seal.to_vec();
                    head_alone,
                    help.no_use_line.push(match (n.public, passer) {
                    if !with.through(module, passer, &under) {
                    if (!children.is_empty() || not_carried.contains(&name))
                    if let crate::matter::Added::ATrialBoreTheHintOut { unfolded: told } = added {
                    import.split('.').next().unwrap_or(import),
                    known.insert(link.written.clone());
                    left.remove(&i);
                    let (Some(passer), Some(own)) = (passer, name_of.get(*module)) else {
                    let beside = self.tree.children_beside_an_item(it, resolve);
                    let denotes = std::sync::Arc::<str>::from(denotes);
                    let gives = (!none).then_some(Some(gives));
                    let gives = Gives::of(exports.takes_in_all().0, &at_its_own).to_string();
                    let handed = |name: &str| builtins.natives.iter().find(|(it, _)| it == name);
                    let in_doubt = a_cycle.get_or_insert_default();
                    let it = (&*name, !self.mods[k].facts.header.mods.is_empty());
                    let module = self.mods[d].text.name.clone();
                    let mut rows = match spelled {
                    let none = at_its_own.is_empty();
                    let on: Vec<String> = (way.into_iter())
                    let passer = (n.public)
                    let plain = as_it_is.is_empty().then_some(None);
                    let round = on
                    let row = crate::elab::around::Row::new(spelling, denotes, public, module);
                    let shown = self.shown.borrow();
                    let stated = part.head().without_bodies("").unwrap_or_default();
                    let to = match to {
                    let under = match name_of.get(passer) {
                    let way = self.way_to(d, k, true).unwrap_or_else(|| {
                    let why = why.words();
                    Link::written(name),
                    m.facts_forged = true;
                    marks.push(mark);
                    may_lack_a_mod_line: false,
                    met_from[d] = Some(k);
                    module: on[0].clone(),
                    name,
                    name_of.insert(passer.clone(), under);
                    near.push(i);
                    None => (m.fetched(|it| it.stated.take()))
                    None => (resolve.named_whole(&import))
                    None => Err(WhyNot::whole("part of an import cycle through this module")),
                    None => return None,
                    None => {
                    None => {
                    None if hidden => format!("{none}: it {private}"),
                    None if not_shown => format!(
                    Ok(read) => (Some(read), None, a.intact),
                    Ok(read) => (Some(read), None, None),
                    Ok(text) => text,
                    on,
                    on.drain(1..on.len() - 1);
                    out.push((link, led.at, may));
                    ReadKind::Brought
                    ReadKind::ConShared => item(r.name.split(' ').next().unwrap_or(&r.name)),
                    ReadKind::Iface | ReadKind::Body | ReadKind::RestsOn => item(&r.name),
                    ReadKind::Named => unreachable!(
                    ReadKind::NameTaken
                    ReadKind::NameTaken if r.name.contains('.') => Whose::Nobodys,
                    ReadKind::NameTaken | ReadKind::ModuleNamed => Whose::TheBuilds,
                    ReadKind::Scope => rows.get(&r.name).map_or(Whose::Nobodys, row),
                    ReadKind::Standing => item(r.name.split(' ').next().unwrap_or(&r.name)),
                    reason = "the unfolding help's words, as above"
                    reason = "the unfolding help's words: it speaks of a declaration that was refused, and neither a checked file nor a record keeps those words"
                    return Ok(j);
                    return Some((format!("{holder}.{row}"), spelling));
                    rows.find(|row| row.global == *g && row.unfold)
                    self.dropped.push(d);
                    self.lost_files.push(k);
                    self.may_name(name, entry, resolve),
                    self.over_parts,
                    self.passes_on(&[(none.public?, None)], &reached, from, resolve)?;
                    self.shown_above = Err(format!("module {name} cannot be shown: {why}"));
                    self.without_the_paths_of_its_file(k, ON_A_CYCLE);
                    shown.insert(k, Shows::All(children.clone(), beside));
                    shown.insert(k, Shows::Nothing);
                    Some(&j) => Ok(j),
                    Some(&known) => marks[known].1 &= public,
                    Some((link.written.clone(), why(to.as_ref().map_err(|no| &**no))?))
                    Some(Err(why)) => Err(why.clone()),
                    Some(Ok(e)) => Ok(self.view(*k, e, viewer)),
                    Some(to) => {
                    Some(unread) => Some(of(&unread.tie)?.held_to(unread.list)),
                    Some(why) => format!("{none}: {}{too}", why.by(&mounts).said_of(&mounted)),
                    taken.insert(under.clone());
                    todo.extend(self.imports(k));
                    todo.push(d);
                    true
                    true => (Link::new(m.to_string(), Some(m.to_string())), Ok(())),
                    true => all.extend((!all.contains(d)).then_some(*d)),
                    true => g.visit(name, None, &mut index, &mut stack, resolve, cache),
                    Whose::Module(module) => Some(module),
                    Whose::Nobodys => {
                    Whose::TheBuilds => None,
                    with.written_here(module, declared, &path);
                    words: format!("{A_CYCLE}{}", Vec::from_iter(round).join(" → ")),
                    {
                    | ReadKind::BeginsAPath
                    | ReadKind::Entails => unreachable!(
                    | ReadKind::HeaderBrings
                    | ReadKind::Instances
                    |m: &mut Mention<usize>| m.from.is_some_and(|k| in_doubt.contains(&k));
                    || of_it.is_some_and(|it| !it.natives_beneath.is_empty())
                    || self.over_parts && below::Stated::of(&self.below, name, "").is_some();
                    || standing.contains(&m.name))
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
                    });
                    });
                    });
                    });
                    };
                    };
                    };
                    };
                   data D1 : Type 0 where\n";
                "shorten the chain of imports below module `{module}`, because antt can't order the definitions of a chain of {HIGHEST} modules or more"
                "there was no stack left to read this module's `use` lines: the chain of imports that leads here is too long for the {} MiB of stack the checker runs with. Shorten the chain",
                "use E\nmod B where\n  use A\n  pub use C.{d}\nmod F where\n  use A\n",
                "use E\npub mod B where\n  use A\n  pub x : Type 1\n  x = Type 0\n",
                "{text:?}"
                #[cfg(test)]
                #[expect(
                #[expect(
                && !h.source_only()
                && !self.leave_for_late(j, (cache, ranks[j]), (done, builtins), loader, table)
                && (!h.source_only() || retires_a_file_that_failed_to_load(h))
                && (file.is_some_and(|file| file.head().natives().is_some_and(|n| !n.is_empty()))
                && (h.refused().is_empty() || kept.is_some())
                && (h.refused().is_empty() || saying.is_some())
                && h.source() == source_hash
                && loader.place(j).is_some()
                && own.may_carry(&name, !resolve.plugins().leave_to_a_file(&name));
                && part.is_none_or(|part| {
                &mut self.reach_pieces.borrow_mut(),
                (
                ("A", 0, false),
                ("B.c", 1, false),
                ("B.D.e", 3, false),
                ("B.D.G.h", 3, false),
                ("B.⟦◌⟧", 1, true),
                ("I.j", 0, false)
                ((m.clone(), Span::default(), may), (m, true))
                (artifact.as_ref().map(CachedFile::head))
                (g.listed(name, as_written, resolve)).map_err(WhyNot::whole)?;
                (m.artifact, m.artifact_intact) = (None, None);
                (m.edges.iter().filter(|_| !supplied.keeps_its_imports))
                (m.edges[m.written..].iter().map(|(name, ..)| name))
                (m.to).and_then(|()| self.follow(&m.written, writer, index, stack, resolve, cache));
                (m.view_opened(&self.tree), unread.head.clone(), src)
                (mounts?.below_as_written(whole).map(|it| it.0) != *below).then_some(whole)
                (mounts?.child(child).is_none_or(|it| it.1 != *library)).then_some(child)
                (mounts?.written(whole) != *path).then_some(whole)
                (None, (Some(whole), None, Some(Ok(()))))
                (None, part) => !part.is_none_or(|it| crate::carried::shows_a_module(it.1)),
                (None, Some(A_PART_LIES_THERE.to_string()))
                (Ok(j), link)
                (passers.iter()).all(|(module, passer)| {
                (r, link)
                (read.iter().filter(|path| !path.after_a_refusal).cloned()).collect();
                (seen, parsed.by_its_seal(head), Some(src))
                (self.by_number).resize(self.by_number.len().max(s + 1), Vec::new());
                (self.dropped).extend(loaded.extract_if(.., of_those).filter_map(|m| m.to.ok()));
                (Some(at), read)
                (Some(at), Some(file), None, intact)
                (Some(unread), _) => unread.waits,
                (spelling, module, row.public, true, passes)
                (text, look)
                )
                );
                );
                )]
                )]
                .and_then(|()| self.visit_named(name, &mut index, &mut stack, resolve, cache));
                .and_then(|it| self.visit_named(&it, &mut index, &mut stack, resolve, cache));
                .chain(help.added.iter().map(|a| a.written_as.clone()))
                .chain(std::iter::once(name))
                .collect(),
                .collect(),
                .collect();
                .collect();
                .collect();
                .collect();
                .collect();
                .filter(move |it| m.facts.led_to_by_lines.contains(&it.0) == by_a_line)
                .filter(|h| h.no_use_line.is_empty())
                .filter(|h| h.runs > 0 && h.line.is_none() && !h.as_declared)
                .filter_map(|(_, _, r)| r.as_ref().ok().copied())
                .filter_map(|(link, _, to)| {
                .filter_map(|a| self.no_use_line_brings(a, from, resolve))
                .filter_map(|it| it.2.as_ref().ok().copied())
                .filter_map(|line| self.index.get(&line.module).copied())
                .first()
                .holders
                .iter()
                .map(crate::names::written)
                .map(String::as_str)
                .map(|&d| Some(d)),
                .map(|(g, spelled)| {
                .map(|c| c.name.clone())
                .map(|h| CachedFile::Head(bytes, Box::new(h))),
                .map(|h| CachedFile::Whole(bytes, Box::new(h))),
                .map_err(|why| WhyNot::in_the_words_of_a_resolver(Some(&name), why))
                .map_or(&led.written, |(link, _)| &link.written);
                .nth(n - self.edges.len())
                .or_insert_with(|| std::sync::Arc::new(whole.outside())),
                // ([`crate::carried::as_one`] has held it to its checksum, or has just made it)
                // (A file that states a refusal serves the module's readers alone. The module is made from its text, as over a marker, and behind a refused declaration the
                // (A module that has children, and no text or part, has no names but those. One that the step below could not show stays on its parent's list of children.)
                // (each for itself, and under whatever name: a module may pass on one of two definitions that the line takes from one module)
                // (Nobody wrote a part's import lines. They are the carried modules that its module reaches, and the modules met on the way that
                // (nothing that it reaches is in hand: that would be visited, and the module would not stand)
                // (Of the definition's own library: `Asked::behind_package` was worked out for the first name of the definition's whole name alone.)
                // (only the record of what was judged still reads the other lines)
                // (the leaves of a line stand together)
                // (The module was loaded for this mention alone, perhaps. The edge fails, so it counts as one that was dropped: if nothing
                // (what the resolver cannot read may have come as a part)
                // else reaches the module, its report is listed apart.)
                // every step has for itself, by their whole names: so they go past what the module's library declares, and past the
                // for this module, which is then reported rather than elaborated against missing imports
                // marks on the way. They give the graph its order, and no text a name.)
                // reading ahead and the check may differ on what is a path: so nothing of the text is taken from such a file. But where all stands as it was judged, its lines are right.)
                // the graph was built from this same header, read by itself. A graph built from another is wrong
                _ = self
                _ => Whose::Nobodys,
                _ => {
                _ if the_builds => Whose::TheBuilds,
                a.written_as = Some(path);
                ahead.wanted(new.clone().map(|it| (it.clone(), false)).collect());
                ahead.wanted(new.map(|it| (it.clone(), false)).collect());
                artifact
                at: m.at,
                AXIOM_MODULE_NAME => Some(std::sync::Arc::clone(&builtins.axiom)),
                budget.bytes() >> 20
                changed = true;
                clippy::disallowed_fields,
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
                continue;
                continue; // built in: never a file
                d.says_instead(NoteKind::UnfoldingHelp, &after);
                dropped_before = self.dropped.len();
                Err(_)
                Err(Err(_)) => (None, Some(NO_ARTIFACT.to_string())),
                Err(Ok(why)) => (None, Some(why)),
                Err(why)
                Err(why) => Err(WhyNot::clone(why)),
                Err(why) => {
                facts = SourceFacts::of(&look);
                false => g.mentioned_in(&header, &named, &from, resolve),
                false => Ok(d),
                false => self.dropped.extend(k),
                false => self.imports(k).for_each(&mut meet),
                false => Some((root.clone(), false)),
                false,
                for (written, at, to) in self.mods[j].edges.drain(written..).collect::<Vec<_>>() {
                for k in in_doubt {
                for n in &none {
                format!("{none}: this file cannot name module `{written}`: {why}{too}")
                format!("{passer}.{spelling}")
                from: m.from,
                head.forgets_what_it_saw();
                help.line = Some(format!("unfolding {}", names.join(" ")));
                help.with_use_lines = None;
                help.with_use_lines = None;
                if !known.contains(written)
                if !std::mem::replace(&mut met[k], true) {
                if HEADER_TAKEN_FOR_ANOTHER.with_borrow(|of| of.as_deref() == Some(&*m.text.name)) {
                if in_doubt.is_empty() {
                if let (Some(with), Some(module), Some(declared)) =
                if let Err(WhyNot::Cycle { words, on, .. }) = to.as_mut().map_err(|why| &mut **why)
                if let Some(d) = edge.2.as_ref().ok().copied().or_else(|| closed(edge)) {
                if let Some(j) = self.has_led((of, &dep), name).filter(off_the_way) {
                if let Some(row) = row
                if let Some(seal) = crate::artifact::seal_of(&head).filter(|_| !for_the_record) {
                if met_from[d].is_none() {
                if next == 0 && (self.place[k] < from || std::mem::replace(&mut met[k], true)) {
                if own(&self.mods[i].text.name) && met.insert(i) {
                if passers.iter().any(|(module, _)| *module == n.module) {
                if reached.is_none() {
                if self.over_parts && path.is_a_steps(&self.plain_below, &m.text.name) {
                if sought.remove(&i) {
                if StoppedBy::of(&stopped) == StoppedBy::Errors && self.below.iter().any(lower) =>
                it.public && it.table.module == *whole && it.spelling.characters() == name
                lead_with_the_line(help, &mut d.errors);
                leaf.is_some_and(|leaf| leaf.start < ends.end)
                left.remove(&i);
                let (at, read) = read_for_the_visit(
                let (first, as_data) = (
                let (head_alone, allow_holes) = (self.leave_unopened, self.allow_holes);
                let (import, names) = front.named_by(s, to);
                let (m, may) = match came_as_a_part {
                let (mut head, alone) = header.cut_to_head(bytes);
                let (passer, spelling) =
                let (spelling, module) = (row.spelling.to_string(), row.table.module.clone());
                let a_plugins = self.mods[j].text.plugin.is_some();
                let after = crate::report::unfolding_help_text(help);
                let ahead = self.for_visits.as_ref().and_then(|it| it.look(&text));
                let all = &mut self.mods[k].came_late;
                let all: Option<Vec<(crate::ast::GlobalId, Option<&str>)>> = (none.iter())
                let before: Vec<(usize, usize)> = (loaded.iter().filter_map(|m| m.from))
                let below =
                let below = todo[from..]
                let came = self.imports(k).any(|i| i == *d);
                let denotes = whole_name(table, globals, row.global)?;
                let front = &self.front.as_ref().expect("it gave the line").0;
                let hashed =
                let holder = self.mods[k].text.name.clone();
                let import = import.to_string();
                let in_doubt = self.take_in_order(&loaded, true).unwrap_or_default();
                let intact = file.intact();
                let j = self.follow(&dep, Some(name), index, stack, resolve, cache)?;
                let kept = |it: &Link| it.address() == dep.address();
                let last = last.filter(|at| marks[*at].0.written == *written);
                let last = marks.len().checked_sub(1);
                let leaf = unused.get(unused.partition_point(|leaf| leaf.end < ends.end));
                let led = |(of, to)| ((of, dep.address()), (j, to));
                let library = wanted.split('.').next().unwrap_or_default();
                let library = |path: &str| path.split('.').next().map(str::to_string);
                let link = self.link_to(&import);
                let look = (ahead.map_or_else(|| tree::Look::of(&text, self.budget, resolve), Ok))
                let look = tree::Look::of(&text, self.budget, resolve)
                let m = &self.mods[k];
                let may =
                let new = (new.map(|m| m.written.module())).filter(|it| !index.contains_key(*it));
                let new = self.mentions[asked..].iter().rev().filter(|m| m.to.is_ok());
                let no =
                let of = |tie: &str| Stated::of(&self.below, &m.text.name, tie);
                let of_those =
                let off_the_way = |j: &usize| stack.place(&self.mods[*j].text.name).is_none();
                let on = Vec::from_iter(way.iter().map(|&j| self.mods[j].text.name.clone()));
                let out_of_reach = (self.tree.out_of_a_texts_reach(&named, from, resolve))
                let passer = all.and_then(|all| self.passes_on(&all, reached, from, resolve));
                let passes = [exports.passes(row), row.passes.clone()];
                let passes = [exports.takes_the_module_at(row), row.table.taken_at.clone()];
                let r = match index.get(&import) {
                let reached = reached.filter(|_| self.links.get(&dep.written).is_some_and(kept));
                let reached = self.tree.reached(&self.mods[j].text.name);
                let reached: Vec<usize> =
                let read = match read {
                let round = on
                let row = (view.modules.iter().filter(|row| row.table.module == module))
                let saw = self.mods[k].unread.iter().flat_map(|it| &it.saw);
                let seen = m.may_wait(&self.tree, |seen| {
                let serves = |j: &usize| library(&self.mods[*j].text.name) == library(module);
                let Some(path) = self.whole_path_for_a_line(a, from, &mut reached, resolve) else {
                let Some(Some(Ok(whole))) = self.done.get(k) else {
                let src = (!unread.filled).then(|| std::sync::Arc::clone(&m.text.src));
                let src = std::sync::Arc::clone(&m.text.src);
                let text = match resolve.read(name) {
                let tie = |it: crate::artifact::Head<'_>| Stated::tie(it.content(), it.rests_on());
                let view = self.view(k, whole, from);
                let whole = CachedFile::Part(part.expect("just asked"));
                let written = self.mods[j].written;
                loader.open_a_part_late(table, j, self.part_to_open(j, cache, rank, false));
                m.artifact = Some(whole);
                m.artifact_unusable = Some(why.clone());
                m.facts_forged = tree::Header::of_cst(&m.text.src, t, c) != *m.facts.header;
                m.saw = all;
                match &m.unread {
                match a.artifact {
                match as_written {
                match came {
                match last.as_ref().or_else(|| place.get(&**written)) {
                match match r.kind {
                match out_of_reach {
                match self.mods[k].comes_after(next) {
                may.then(|| format!("{module}.{declared}"))?
                may_lack_a_mod_line: p + 1 == stack.names.len()
                module: name.to_string(),
                near.push(i);
                next.extend(self.imports(k));
                None => {
                None => {
                not_carried.extend(below.cloned());
                Ok(())
                Ok(file) => (Some(file), None),
                Ok(file) if file.head().part().is_some() => {
                Ok(j)
                Ok(j) if at >= written => self.mods[k].looked_at.push(j),
                Ok(k) => match &done[*k] {
                Ok(k) => {
                Ok(k) if self.tree.is_a_part_that_shows_nothing(&name) => {
                on: stack.names[p..].to_vec(),
                passers.push((&n.module, passer.map(|(passer, _)| passer)));
                PRIM_MODULE_NAME => Some(std::sync::Arc::clone(&builtins.prim)),
                r => (self.mods[k].edges).push((link, Span::default(), r.map_err(Box::new))),
                reached.all(theirs);
                reached.one(number(head(&import.text.name)));
                read = others;
                reason = "the unfolding help's words: it speaks of a declaration that was refused, and neither a checked file nor a record keeps those words"
                refusal.message.each_added(&mut |added| {
                return Err((self.tree).no_such_beginning(why, first, as_data, from, resolve));
                return self.parked.append(&mut loaded);
                return Some((name, spelling));
                return true;
                roots.extend(self.known_imports(k));
                self.by_number[s].resize(names, None);
                self.by_number[s][to as usize] = index.get(&import).map(|&j| (j, link.clone()));
                self.dropped.extend(to.as_ref().ok());
                self.dropped.extend(to.as_ref().ok());
                self.entry_edges.push((dep, at, r.map_err(Box::new)));
                self.follow(&name, Some(entry), &mut index, &mut stack, resolve, cache)
                self.stated.led.extend(of.zip(reached).map(led));
                self.take_back(&before, (entrys_before, dropped_before));
                self.tree.knows_of_no_line(name);
                self.tree.seen(name, &text, &look);
                Some(&stated_too) => marks[stated_too].1 = mark.1,
                Some((row.spelling.clone(), denotes, row.public, false, passes))
                Some(a.at),
                Some(CachedFile::Head(head, Box::new(alone)))
                Some(format!("module `{}`: {}", written.written, no.words()))
                Some(module) if module < 1 << 31 => Whose::Module(module),
                Some(parsed),
                Some(unread) => !unread.by_its_head,
                std::iter::once(j).chain(self.imports(j).filter(move |_| a_plugins))
                stopped.told_anew(|refusal| {
                super::tree::Header::scanned(text, stack).ok(),
                to,
                todo.extend(saw.filter_map(|module| self.index.get(module)));
                todo.extend(self.imports(i));
                todo.extend(self.imports(k));
                todo.extend(self.imports(k).chain(self.saw(k)));
                todo.push_back(i);
                true => self.known_imports(k).for_each(&mut meet),
                true => self.lost_beneath.extend(k.is_none().then(|| name.clone())),
                true => Some((resolve.resolve(None, root).ok()?, false)),
                true => Vec::new(),
                true => {
                true,
                wanted.push(j);
                WhyNot::Cycle {
                words: format!("{A_CYCLE}{}", cycle.join(" → ")),
                written: m.written,
                {
                {
                {
                {
                |(spelling, denotes, public, module, [as_it_is, at_its_own])| {
                || !self.reaches_a_part(k)
                || blocks && whole_name(table, globals, row.global) != declared()
                || natives.iter().any(|(its, _)| *its == file);
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                } {
                })
                })
                })
                })
                })
                });
                })?;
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
            !(self.mods[j].is_part() && part.is_none())
            !hashed || !self.is_not_at_hand(module) || lines.any(|line| line.module == *module)
            "choosing what is next {}, waiting for threads {}, judging and loading files {}, beginning modules {}, closing them {}, their files' lines {}, filing and reporting {}",
            "is private to `{written}` and the modules below it, and to be named from here it wants `pub` where `{written}` declares it"
            "No `use` line of this file can bring `{written}.{}` in from `{written}`",
            "the chain of imports that leads here is too long for the {} MiB of stack the checker runs with (a limit of this build of the checker, not a judgment about the input)",
            #[expect(
            && !alone.head().source_only()
            && !self.heads_written.borrow().contains_key(&k)
            && (below || m.written_at.get().is_some())
            && (list.bytes() >= A_LONG_LIST && !gone.contains_key(&k))
            && (self.artifact.as_ref()).is_some_and(|file| !file.head().refused().is_empty())
            && (self.mods[k].is_part() || self.imports(k).any(|i| noted.contains(&i)));
            && below
            && by_paths.rev().eq(last_written)
            && let Some((unread, led_to, text)) = front.unread(name, resolve)
            && let Some(afar) = &part.0.2
            && let Some(seal) = crate::artifact::seal_of(head)
            && match &m.unread {
            && not_had().next().is_none()
            && stated().eq(written())
            &[DepModule],
            &std::sync::Arc<crate::elab::around::Nodes>,
            &tree::Tree,
            (
            (
            ("", true),
            ("mod B where\n  use A\npub x : Type 1\nx = Type 0\n", false),
            ("mod M (\n  A : Type 0\n) where\nuse A\n", true),
            ("mod M {u} (x : A) where\nuse A\n", true),
            ("module (\n  A : Type 0\n)\nuse A\n", true),
            ("use A", true),
            ("use A\n-- no more\n{- than this -}\n", true),
            ("use A\ninfixl 5 ◌+◌\n", false),
            ("use A\nmod _ (x : A) where\n  f = x\n", false),
            ("use A\nmod M (x : A) where\nf = x\n", false),
            ("use A\npub mod B\n", true),
            ("use A\nx : Type 1\nx = Type 0\n", false),
            (child.clone(), library.clone(), private_to)
            (failed.map(|(link, ..)| link.lent())).find(|link| !then.contains(link) && asked(link))
            (file.head().saw().iter().filter(|line| own(&line.module)))
            (front.as_ref()).map_or_else(Default::default, |(it, _)| it.lines_by_parts());
            (front.as_ref()).map_or_else(Default::default, |(it, _)| it.rests_as_said());
            (g.for_visits.iter()).for_each(|ahead| {
            (g.workers, g.for_visits) = (Some(workers), Some(ahead));
            (header.paths.iter().zip(found)).partition(|(path, _)| is_unused(path));
            (m.artifact, *m.for_its_turn.get_mut()) = (Some(whole), Some(with.into()));
            (m.artifact, m.artifact_unusable, m.cached_at) = (artifact, unusable, Some(at));
            (m.edges, m.written, m.looked_at) = (Vec::new(), 0, imports);
            (m.edges.iter())
            (m.edges[m.written..].iter().map(|(name, ..)| name.clone())).collect();
            (m.idle, m.heads, m.source_hash, m.cached_at) = Default::default();
            (None, _) => (None, (None, None, None)),
            (None, Some(CachedFile::Head(head, parsed))) => {
            (private_to.map(str::to_string), shut),
            (self.order[at], self.place[j]) = (j, at);
            (self.outside.borrow_mut().entry(k))
            (self.refused_late).extend(loaded.err().map(|why| (name.clone(), why)));
            (Some(_), _) if part.is_some() => {
            (Some(_), Some(a)) => (
            (Some(c), None) => {
            (Some(unread), _) if unread.waits || texts => {
            )
            )
            )));
            ),
            ),
            ),
            );
            );
            );
            )]
            *head = seal.to_vec();
            *none_yet = shown;
            ..crate::artifact::made_under(&opts.limits)
            ..Default::default()
            ..self.mods[k].text.clone()
            ..SourceFacts::default()
            .and_then(|(_, whole)| Some(whole.names.named(declared).first()?.global));
            .and_then(|cache| self.file_at_its_second_place((name, &source_hash), cache));
            .and_then(|k| Some((*k, self.done.get(*k)?.as_ref()?.as_ref().ok()?.clone())));
            .any(|(path, found)| path.public && found.all && !found.public);
            .any(|(reached, module)| *reached && module.is_part())
            .any(|root| crate::scope::ModuleExports::seen_whole_from(root, name))
            .any(|why| matches!(**why, WhyNot::Cycle { .. }))
            .chain(&m.looked_at)
            .chain(&m.looked_at)
            .chain((&exports.modules).into_iter().map(|row| {
            .chain(m.looked_at.iter().copied())
            .chain(natives_among(&m.facts.begins))
            .chain(natives_among(&self.entry_begins))
            .chain(self.mods[k].saw.iter().map(|&j| j as usize))
            .chunk_by(|a, b| a.spelling == b.spelling)
            .cloned()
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
            .copied()
            .copied()
            .copied()
            .extend(led_to.iter().map(|(written, at, _)| (written.clone(), *at)));
            .filter(|&i| self.mods[i].heads.is_some())
            .filter(|(at, (link, ..))| *at >= m.written || !m.idle.contains(&link.written))
            .filter(|(link, ..)| !is_builtin_module(&link.written))
            .filter(|_| is_a_text(j))?;
            .filter(|it| failed.contains(it) != had)
            .filter(|it| met.contains(first_name(&it.name)) && !plugins.lack(&it.name))
            .filter(|kept| {
            .filter(|module| *module != name && !is_builtin_module(module))
            .filter(|module| library(module) != library(name));
            .filter(|rows| rows.iter().any(elsewhere))
            .filter(|row| !crate::scope::is_made(row))
            .filter_map(|(_, (_, _, r))| r.as_ref().ok().copied())
            .filter_map(|(_, _, r)| r.as_ref().ok().copied())
            .filter_map(|(_, _, to)| nodes.of(&mods[*to.as_ref().ok()?].text.name))
            .filter_map(|(_, _, to)| to.as_ref().err())
            .filter_map(|d| d.unfolding_help.as_deref()?.with_use_lines.as_ref())
            .filter_map(|module| self.index.get(module).copied())
            .filter_map(|row| {
            .find(|(link, then)| !then.contains(link) && asked(link));
            .find(|it| *it.0 >> HEIGHT_AT & HIGHEST == HIGHEST)
            .flat_map(
            .flat_map(|&j| {
            .flat_map(|file| file.head().saw_modules())
            .flat_map(|i| std::iter::once(i).chain(edges(*i).filter(|_| lends_syntax(*i))))
            .flat_map(|stated| stated.imports.iter().map(|(module, _)| module))
            .flat_map(|with| with.made_from.iter())
            .flatten()
            .into();
            .is_none_or(|said| said.built.is_some() || said.syntax.is_empty());
            .is_some_and(|(k, it)| self.mods[*k].is_part() && it.names.named(declared).is_empty());
            .is_some_and(|(k, whole)| !self.view(*k, whole, from).if_hidden(declared).is_empty());
            .iter()
            .iter()
            .map(Box::new);
            .map(Link::to_string))
            .map(|(_, &k)| k)
            .map(|(idle, wanted)| idle && !wanted)
            .map(|(link, ..)| link.written.clone())
            .map(|(link, ..)| link.written.clone())
            .map(|(link, _, to)| (link.lent(), to.as_ref().map_or(&failed_then, |_| &then)))
            .map(|(name, at)| {
            .map(|(t, c)| tree::Header::of_cst(src, &t, &c)),
            .map(|(w, at, _)| (w.clone(), *at))
            .map(|it| (&*it.name, Some(it.hash.clone())));
            .map(|k| (k, self.mods[k].edges.len()))
            .map(|m| m.name.clone())
            .map(|m| {
            .map(|name| {
            .map(|p| (&*p.whole, p.groups, p.syntax))
            .map(|u| (u.declares.clone(), u.under.clone()))
            .map_err(|why| WhyNot::in_the_words_of_a_resolver(None, why))?;
            .map_or_else(Vec::new, |h| h.paths().to_vec());
            .nodes
            .of(&self.mods[j].text.name)
            .ok()
            .or_else(|| Some(m.artifact.as_ref()?.head().content()));
            .or_else(|| {
            .over(texts.unwrap_or_default())
            .seed(entry, children.as_ref().unwrap_or(&header.mods));
            .take_while(move |(name, _)| name.starts_with(prefix))
            .then_some(k)
            .unzip();
            // (a failure stands among the edges, where the module's turn finds it)
            // (A marker that took the place of a file which failed to LOAD is there to keep that file out of this run, so that the module is
            // (a module, and how many of its edges have been followed)
            // (a part that is not read states no axiom)
            // (A part's import lines are whole names, and nobody's: see above. The resolver is still told of each, so that the module which is
            // (as [`DepGraph::visit_named`] settles what it read)
            // (each module as a text must write it)
            // (nothing of the graph has an edge to the entry)
            // (of a path that goes through rows, the module that has the first: a step that holds that module in part sees no further)
            // (of a text's header only the `mod` lines are wanted)
            // (the whole file, not its head alone)
            // (what is handed over as data begins at the libraries)
            // (What the runs added stands in the refusals' data too, each with how the line can write it: told anew, now that more names are known. No word is made of the spellings.)
            // (where a line is wanting for a name alone: the `use` lines may be spelled out or only spoken of)
            // aside until its text is read, as in a check from nothing, and the others are settled without them.
            // First, what the line can write with no `use` line at all: by the whole path of the module that declares it, or of one that passes it on.
            // found is a module of its own library.)
            // made from its text: [`retire_artifact`]. It stays in force where that can be done. Where the module reaches a part it cannot,
            // No mention fails for the sake of an edge that only a checked file states: the text may not be read so any more. Such a module's paths are set
            // of each module that cannot serve: one that passes on all that the line takes from it, if every such definition is `pub`
            // since nothing can be named through a part: there the file below is tried again, as in a check from nothing.)
            [
            [false, false, false, false, false, true]
            ]
            _ => &m.edges[..],
            _ => last.insert((name, looked_up(name))).1,
            _ => None,
            _ => None,
            _ => None,
            _ => None,
            _ => None,
            _ => Ok(()),
            _ => Ok(()),
            _ => return false,
            _ => return None,
            _ => stopped,
            _ if mounts.is_empty() || text.src.is_empty() => source,
            _ if self.head().source_only() => None,
            a.insert(name.written.clone(), entry);
            a_cycle = self.take_in_order(&loaded, true).is_some();
            added_natives: files::added_natives(opts.natives),
            admitted_upto: 0,
            again: None,
            ahead.wanted(new.map(|it| (it.clone(), false)).collect());
            ahead.wanted(roots.iter().filter_map(named).collect());
            ahead.wanted(roots.iter().map(|it| (it.clone(), true)).collect());
            all || table.file_of(row.global) != exports.file
            all.extend(of_a_block((whole, path), (public, shared), rows));
            all.set(&m.text.name, new.map(|i| numbers[i]).collect());
            all: Default::default(),
            allow_holes: opts.allow_holes,
            alone.its_turn_is_over();
            artifact => (artifact, artifact_unusable),
            artifact,
            artifact: None,
            artifact_hash: Vec::new(),
            artifact_intact,
            artifact_intact: None,
            artifact_unusable,
            artifact_unusable: None,
            asked = self.mentions.len();
            asked_for: Default::default(),
            AskedOutside::Below(whole, below) => {
            AskedOutside::Covered(whole, is) => (mounts?.cover(whole) != *is).then_some(whole),
            AskedOutside::Means(path, meant) => (mounts?.meant(path) != *meant).then_some(path),
            AskedOutside::Mounted(child, library) => {
            AskedOutside::Written(whole, path) => {
            asker: None,
            assert!(late.set.set(set).is_ok(), "a module is opened once");
            assert_eq!(
            assert_eq!(order, self.order, "the order differs from one made anew");
            assert_eq!(parsed.alone, alone, "{text:?}");
            at += 1;
            at += 1;
            at += 1;
            at += 1;
            at,
            at,
            at,
            at: m.cached_at.clone()?,
            at_its_second_place: Default::default(),
            at_its_second_place: Default::default(),
            at_openings: loader.at_openings,
            AXIOM_MODULE_NAME.to_string(),
            back_to_entry: false,
            behind_a_row.push((name, spelling));
            below: Lower::default(),
            beneath,
            bodies: (loader.bodies_withheld(), loader.given),
            brought_items: false,
            brought_items: false,
            budget: stack,
            by_names(self, &mut loaded);
            by_number: Vec::new(),
            bytes_alone: Default::default(),
            bytes_alone: Default::default(),
            bytes_alone: self.bytes_alone.get(),
            cache.path_of(&m.text.name),
            cache.second_place_of(&m.text.name),
            cached_at,
            cached_at: unread.at.clone(),
            CachedFile::Head(..) => None,
            CachedFile::Head(_, alone) => alone.head(),
            CachedFile::Head(bytes, _) | CachedFile::Whole(bytes, _) => bytes,
            CachedFile::Head(bytes, alone) => Some(alone.head().head_intact(bytes)),
            CachedFile::Part(part) => &part.0,
            CachedFile::Part(part) => part.1.head(),
            CachedFile::Part(part) => Some((&part.0, &part.1)),
            CachedFile::Part(part) => Some(part),
            CachedFile::Part(part) => Some(part.1.intact(&part.0)),
            CachedFile::Whole(_, header) => header.head(),
            CachedFile::Whole(bytes, header) => Some((bytes, header)),
            CachedFile::Whole(bytes, header) => Some(header.intact(bytes)),
            came_late: Vec::new(),
            came_late: Vec::new(),
            clippy::disallowed_fields,
            clippy::disallowed_fields,
            clippy::disallowed_fields,
            clippy::disallowed_fields,
            clippy::disallowed_methods,
            content: (self.mods[j].unread.as_ref()).map(|it| it.content.clone()),
            crate::hash::fit(&mut imports);
            crate::names::shown(declared)
            crate::parse_file(src, antt_terms::StackBudget::UNLIMITED).expect("parses");
            crate::report::say(format_args!("antt: cache: {}: {outcome}", m.text.name));
            d.says_instead(NoteKind::UnfoldingHelp, &after);
            declared: declared.to_string(),
            digest_ahead.or_else(|| artifact.as_ref().and_then(CachedFile::intact));
            done: Vec::new(),
            dropped: Vec::new(),
            edges: Vec::new(),
            edges: Vec::with_capacity(imports.len()),
            else {
            else {
            entered: (loader.brought, loader.nodes),
            entry: None,
            entry_begins: Vec::new(),
            entry_begins_by_lines: 0,
            entry_edges: Vec::new(),
            entry_written: 0,
            Err(_) => None,
            Err(_) => return Ok(()),
            Err(SessionRefused::NotApart(format!("rename module `{a}` or `{b}` because their names give the same number when hashed, and antt uses that number to choose whose definitions to unfold first")))
            Err(tree::Unread::NoStack) => panic!("stack enough"),
            Err(why @ WhyNot::NoSuchBeginning { .. }) => {
            Err(why) => matches!(**why, WhyNot::Cycle { .. }),
            Err(why) => {
            Err(why) => {
            Err(WhyNot::AtALimit { limit, .. }) => Some(NotTheTexts::Limit(*limit)),
            Err(WhyNot::Cycle { module, on, .. }) if on.len() > 1 => index.get(module).copied(),
            export_hash: Vec::new(),
            exports.identity = supplied.identity.clone();
            exports.reach = crate::scope::Reach::with_sets_to_come(
            exports.syntax = supplied.syntax.clone();
            facts,
            facts,
            facts.led_to_by_lines = their_marks.iter().map(|it| it.0.clone()).collect();
            facts.paths_from = PathsFrom::ItsFile;
            facts_forged: false,
            facts_forged: false,
            false => all.iter().filter(at_the_top).cloned().collect(),
            false => cache.path_of(&self.text.name),
            false => crate::artifact::Header::parse(&bytes)
            false => crate::artifact::Seen::Whole,
            false => crate::names::shown(&path).into_owned(),
            false => None,
            false => place.bytes(),
            false => self.mentioned_in(header, &named, entry, resolve),
            false => Some(name.to_string()),
            false => String::new(),
            file.is_of(&source_hash)
            filed_in_part: Default::default(),
            filed_in_part: Default::default(),
            first => hashed(format!("{source} {first:?}")),
            for &k in reached {
            for (_, _, to) in &mut m.edges[..m.written] {
            for (at, edge) in m.edges[..m.written].iter_mut().enumerate() {
            for (written, _, make) in led.links() {
            for (written, public, make) in found.links() {
            for a in help.added.iter_mut().filter(|a| a.written_as.is_none()) {
            for i in met.drain(..).filter(|&i| seen.insert(i)) {
            for i in self.imports(j) {
            for i in self.imports(j).filter(|&i| met.insert(i)) {
            for j in still_to_come {
            for n in &none {
            for refusal in &mut d.errors {
            for_its_turn: Default::default(),
            for_its_turn: Default::default(),
            for_turns: None,
            for_visits: None,
            format!(
            format!("{:.1} s ({times})", time.as_secs_f64())
            from: None,
            from: self.tree.parts_found().expect("it came as a part"),
            from: Some(k),
            from: Some(k),
            front: None,
            goes_by_the_record: false,
            gone.insert(k, rows);
            h.bytes(format!("\0leads to {led:?}").as_bytes());
            h.in_part() && !h.states_holes() && !m.lies_below() && old.is_of(&m.source_hash)
            h.kernel() == crate::artifact::kernel_id()
            has_second_places: false,
            hashes_stated: Default::default(),
            hashes_stated: hashes_stated.map_or_else(Default::default, Into::into),
            head,
            head.inspect(|it| self.keep_a_node_with(k, it.head().passes().to_vec()));
            head.its_turn_is_over();
            header.paths.iter().map(|p| p.public).collect::<Vec<_>>(),
            header: look.header.clone().unwrap_or_default(),
            heads: Default::default(),
            heads: None,
            heads: None,
            heads_for_an_interface: Default::default(),
            heads_of: 0,
            heads_written: Default::default(),
            held: loader.held,
            idle,
            idle.remove(written);
            idle: std::mem::take(&mut unread.idle),
            if !(m.artifact.as_ref()).is_some_and(|f| retires_a_file_that_failed_to_load(f.head()))
            if !a_lower_step_answers_for(&self.below, name) {
            if !help.with_use_lines.as_mut().is_some_and(&mut through) {
            if !lower || !met.insert(name.clone()) {
            if !stays {
            if !stays {
            if !std::mem::replace(&mut known[k], true) {
            if !std::mem::replace(&mut met[k], true) {
            if !std::mem::replace(&mut reached[i], true) {
            if !unread.filled && unread.no_mod_line {
            if done[j].is_none()
            if import.brought_items {
            if is_builtin_module(&name.written) {
            if k == to {
            if led_to.iter().any(|(module, ..)| !known.contains(module)) {
            if let (Some(k), Ok(d)) = (m.from, &m.to) {
            if let Ok((t, c)) = &parsed {
            if let Some(ahead) = &self.for_visits {
            if let Some(all) = head.head().saw_modules().map(place).collect() {
            if let Some(names) = names.filter(|_| help.on_the_line.is_some()) {
            if let Some(theirs) = &import.heads {
            if none.is_empty() {
            if reached.insert(k) {
            if self.asker.is_some() {
            if self.names_by_its_path(&name, from, resolve) {
            if self.place[k] < self.admitted_upto || m.is_part() || m.lies_below() {
            if self.tree.stands_as_a_part(&name).is_some() {
            if std::mem::replace(&mut free[k], false) && !beneath(k)[1] {
            if std::mem::replace(&mut met[j], true) {
            if waits {
            in_order: (0, 0),
            index: ByName::new(),
            is_begun: false,
            is_begun: false,
            kept,
            kept.forget_the_text(name);
            kept.keep_text(name, path, &text.src);
            kept: None,
            kept_whole: Default::default(),
            kernel: opts.kernel.map(|it| it.name),
            laid_out_at: u32::MAX,
            laid_out_at: u32::MAX,
            laid_out_from: None,
            leave_unopened: false,
            led_to.iter().map(|(module, ..)| module.clone()).collect();
            left_for_other_limits: Default::default(),
            let (above, name) = whole.rsplit_once('.').expect("a block has a file");
            let (artifact, unusable) = match read {
            let (dep, at, r) = (m.written.clone(), m.at, m.to.clone());
            let (import, [in_part, second]) = (&self.mods[i], self.mods[i].over_files.get());
            let (order, anew) = (self.order.clone(), self.order_made_anew);
            let (path, shared) = (block.block_path().expect("a block"), !shared.is_empty());
            let (public, shared) = (above.modules.iter().any(shows), above.names.named(name));
            let (r, link) = if let Some((j, link)) = known {
            let (time, times) = self.all[on as usize];
            let (toks, cst) = crate::parse_file(text, stack).expect("parses");
            let (unread, read) = ((unread, led_to), (text, facts));
            let [a, b] = [it[0].1, it[1].1].map(|m| crate::names::written(&m.text.name));
            let _ = folder_of(&second).and_then(|()| std::fs::hard_link(&first, &second));
            let _ = self.tree.unlisted(entry, false, resolve);
            let _ = std::fs::remove_file(&second);
            let above = blocks.get(above).copied().unwrap_or(exports);
            let above = of.rmatch_indices('.').map(|(dot, _)| &of[..dot]);
            let after = crate::report::unfolding_help_text(help);
            let ahead = fetched::ForVisits::begin(&mut g, (cache, &workers), resolve);
            let all = (begins.iter()).filter(|it| self.has_led((of, &it.0), name).is_none());
            let all = all.map(|it| it.0.module()).chain(&looked_at);
            let around = Around::new(from, resolve.may_begin_with(from), first, nodes);
            let below = children.iter().map(|child| format!("{name}.{child}"));
            let children = self.tree.children_of(&name, resolve).unwrap_or_default();
            let children: Vec<String> = (children.iter().filter(|c| c.public))
            let cycle = self.way_to(d, k, false).map(|way| {
            let cycle: Vec<_> = stack.names[p..]
            let declared = || Some(format!("{}.{}", exports.module, row.spelling));
            let entered = &self.mods[self.heads_of..];
            let entry = match r {
            let failed = m.edges[..m.written].iter().filter(|(_, _, to)| to.is_err());
            let file = of_it.and_then(|it| it.artifact.as_ref());
            let file = table.file_of(g);
            let first = led
            let first = stated.partition_point(|&at| marks[at].0 < mark.0);
            let found = self.follow(&link, Some(name), index, stack, resolve, cache);
            let from = todo.len();
            let h = file.head();
            let h = old.head();
            let hash = hash.or_else(|| Some(resolve.read(it).ok()?.source_hash()));
            let head = (m.artifact.as_ref()).filter(|_| m.node.get().is_none());
            let head = bytes[..header.head().ends_at(bytes)].to_vec();
            let heads = std::sync::Arc::make_mut(&mut self.heads);
            let import = &self.mods[i];
            let k = (resolve.named_whole(&name))
            let k = whole.and_then(|it| self.visit_named(&it, index, stack, resolve, cache).ok());
            let known = (self.by_number.get(s)).and_then(|all| all.get(to as usize)?.clone());
            let known = |it: &&str| is_builtin_module(it) || self.index.contains_key(*it);
            let known: crate::hash::TextSet<&Link> =
            let led = (first, led.module.is_ok());
            let led_to = lead_to(self, &others);
            let link = Link::new(written.clone(), Some(written));
            let loaded = (self.listed(name, false, resolve).map_err(WhyNot::whole))
            let lower = !own.holds(&name)
            let m = &mut self.mods[k];
            let m = &mut self.mods[k];
            let m = &mut self.mods[k];
            let m = &mut self.mods[k];
            let m = &self.mods[k];
            let m = &self.mods[k];
            let module = crate::names::written(&m.text.name);
            let mounts = resolve.mounts(&name);
            let mut earlier: Vec<Mention<usize>> = Vec::new();
            let mut facts = SourceFacts::default();
            let mut imports = self.imports(k).collect();
            let mut lines = head.imports().iter().chain(head.saw());
            let mut meet = |d: usize| {
            let mut met = vec![false; self.mods.len()];
            let mut names = std::iter::once(&**of).chain(above);
            let mut names: Vec<&str> = entered.iter().map(|m| head(&m.text.name)).collect();
            let mut passers: Vec<(&str, Option<String>)> = Vec::new();
            let mut still_to_come: Vec<usize> = self.order[self.admitted_upto..].to_vec();
            let mut through = |with: &mut crate::report::WithUseLines| {
            let mut way: Vec<(usize, usize)> = vec![(root, 0)];
            let name = &m.text.name;
            let name = self.mods[j].text.name.clone();
            let name_of = |k: Option<usize>| k.map(|k| g.mods[k].text.name.clone());
            let named = tree::UsePath::all_read_as_paths(&src, read);
            let named = |root: &String| match as_written {
            let names: Option<Vec<String>> = (help.on_the_line.iter().flatten().cloned().map(Some))
            let new = (self.imports(k)).filter(|&i| std::mem::replace(&mut met[i], k) != k);
            let new = all.filter(|it| !index.contains_key(*it));
            let new = all.iter().rev().filter(|it| plugins.lack(it));
            let none: Vec<NoUseLine> = (help.added.iter().filter(|a| a.written_as.is_none()))
            let of_it = self.index.get(&m.name).map(|&k| &self.mods[k]);
            let others: Vec<_> =
            let parsed = parse(&m.text.src);
            let parsed = super::tree::Header::of_cst(text, &toks, &cst);
            let part = (self.mods[j].artifact.as_ref()).filter(|_| self.mods[j].is_part());
            let passed_on = self.tree.passed_on_by(&name, resolve);
            let place = |module| self.index.get(module).map(|&j| j as u32);
            let private_to = tree.private_to(child).map(str::to_string);
            let r = may.and_then(|()| {
            let r = may.and_then(|()| {
            let r = r.and_then(|d| match asks && self.leads_to(d, k) {
            let reached = reached.get_or_insert_with(|| self.reached_from(from));
            let rows = [Seen::FromOutside, Seen::Whole].map(|seen| list.a_row_for_a_module(seen));
            let rows = Self::rows_passed_on(block, (true, shared), session);
            let rows: Option<Vec<&crate::scope::Import>> = (all.iter())
            let set = self.view(k, &exports, &self.mods[importer].text.name);
            let shows = |it: &crate::scope::ModuleRow| {
            let Some((at, read)) = below::read_below(&self.below, name, false, self.allow_holes)
            let Some(help) = (d.unfolding_help.as_deref_mut())
            let Some(i) = todo.pop_front() else { break };
            let Some(k) = m.from else {
            let Some(m) = self.mentions.pop() else { break };
            let Some(Some(Ok(whole))) = self.done.get(j) else {
            let Some(spelling) = rows.and_then(|rows| Some(rows.last()?.spelling.clone())) else {
            let stack = antt_terms::StackBudget::UNLIMITED;
            let stays = at <= written || led_to.iter().any(|(module, ..)| module == name);
            let stays = at <= written || there.contains(name);
            let the_builds = [PRIM_FILE, AXIOM_FILE, DERIVE_LIB_FILE].contains(&file)
            let to =
            let unfolded: Vec<_> = help.added.iter().map(found::asked_for).collect();
            let view = self.outside_view(&of, done, builtins);
            let view = self.view(j, whole, from);
            let visited = self.visit_named(&name, index, stack, resolve, cache);
            let waits = match (&m.unread, m.artifact.as_ref().and_then(CachedFile::whole)) {
            let was = self.mods.swap_remove(k);
            let whole = resolve.named_whole(name).ok();
            let whole = std::mem::replace(bytes, head);
            let workers = walks::Employed::at(places, opts.limits.stack);
            let writer = m.from.map(|k| self.mods[k].text.name.clone());
            let writer = writer.as_deref().or(entry);
            let written = self.mods[k].written;
            limit: Limit::Stack,
            links: Default::default(),
            list: Default::default(),
            list: Default::default(),
            lists_gone: Default::default(),
            lists_were_held: false,
            loaded.extend(earlier);
            loaded.push(Mention {
            loaded.sort_by_cached_key(|m| (name_of(m.from), m.written.clone()));
            loader: None,
            loading: Loading::of(self, j, cache),
            loading: Loading::of(self, j, cache),
            looked_at: Vec::new(),
            looked_at: Vec::new(),
            looks_up_late: false,
            loop {
            lost_beneath: Vec::new(),
            lost_files: Vec::new(),
            m.artifact_intact = artifact.as_ref().and_then(CachedFile::intact);
            m.asked_for = self.asked_for.contains(&m.name);
            m.at_its_second_place.set(false);
            m.facts = no_facts.clone();
            m.facts.header.clone(),
            m.facts.header.clone(),
            m.facts.unused.clone(),
            m.hold_to(&opts.axioms);
            m.is_part() || self.of_a_step(*k) || m.artifact.as_ref().is_some_and(retires)
            m.origin.taken_from_its_file().is_some()
            m.parsed = Some(Box::new(parsed));
            m.text.name.clone(),
            m.text.name.clone(),
            m.text.src.clone(),
            m.was_parsed = true;
            match (file.0 as usize).checked_sub(1) {
            match at < also.len() {
            match k {
            match known {
            match named.is_empty() {
            match r {
            match stated.get(first).filter(|&&at| marks[at].0 == mark.0) {
            may_rest_on_a_hole: Default::default(),
            mentions: Vec::new(),
            met
            met.extend(self.imports(i));
            met_for_opening: Default::default(),
            met_the_budget: Default::default(),
            met_the_budget: Default::default(),
            mods: Vec::new(),
            module,
            module: module.to_string(),
            module: name.to_string(),
            name,
            name.split('.').next().unwrap_or(name)
            name: m.text.name.clone(),
            name_the_refused(refused, &format!("{}.", m.name), &mut m.decls);
            named: None,
            names.dedup();
            names.find(known).map(str::to_string)
            names.into_iter().for_each(|name| heads.add(name));
            names.push("Prim");
            names.sort_unstable();
            natives_beneath: Vec::new(),
            natives_beneath: Vec::new(),
            node: Default::default(),
            node: Default::default(),
            nodes: Default::default(),
            None => (cached_at, artifact, artifact_unusable, artifact_intact),
            None => (self.entry_edges.iter())
            None => (self.looked_at.iter().chain(&self.came_late))
            None => self.artifact.as_ref(),
            None => Self::by_its_directory(table, name),
            None => std::mem::take(&mut self.parked),
            None => Whose::TheBuilds,
            None => {
            None => {
            None => {}
            not_at_hand: Vec::new(),
            not_the_texts: (edges.iter())
            nowhere: (edges.iter()).find_map(|(written, _, to)| {
            of(SpentOn::Beginning),
            of(SpentOn::Choosing),
            of(SpentOn::Closing),
            of(SpentOn::Filing),
            of(SpentOn::Judging),
            of(SpentOn::Lines),
            of(SpentOn::Waiting),
            Ok(j) => named == Some(j),
            Ok(k) => self.mods[*k].stopped_for.get(),
            Ok(named) => named,
            Ok(named) => {
            Ok(std::sync::Arc::clone(&builtins.axiom)),
            Ok(std::sync::Arc::clone(&builtins.prim)),
            Ok(whole) => {
            on: SpentOn::Choosing,
            opened: loader.opened(),
            order: Vec::new(),
            order_made_anew: false,
            other => other,
            outside: Default::default(),
            over[0] |= in_part || import.filed_in_part.get() && content[i].is_some();
            over[1] |= second || import.at_its_second_place.get() && content[i].is_some();
            over_a_part: Default::default(),
            over_files: Default::default(),
            over_files: Default::default(),
            over_parts: false,
            owners.push(
            parked: Vec::new(),
            parsed: None,
            parsed: None,
            Part::ImportRefused(it) if StoppedBelow::of(&it.why).is_none() => it.why.module(),
            passed_over: Vec::new(),
            passes: Default::default(),
            passes_on = crate::elab::around::of_the_spellings_with_a_pub_row(passes_on);
            passes_on,
            path.places.last().is_some_and(|ends| {
            paths,
            PathsFrom::ItsFile => &m.edges[..m.written],
            PathsFrom::Nobody(why) => Some(why),
            place: Vec::new(),
            plain_below: Vec::new(),
            prefix: prefix.into(),
            PRIM_MODULE_NAME.to_string(),
            public,
            rank,
            rank,
            ranks: None,
            reach_a_hole: Default::default(),
            reach_pieces: Default::default(),
            reason = "the module's own table, in the making: what its plug-in says of it is written in"
            reason = "the unfolding help's words, as above"
            reason = "the unfolding help's words: it speaks of a declaration that was refused, and neither a checked file nor a record keeps those words"
            reason = "the unfolding help's words: it speaks of a declaration that was refused, and neither a checked file nor a record keeps those words"
            reason = "what is made of the rows is asked through Around, which says what each answer rests on: the loop makes reads of that"
            refused_late: Vec::new(),
            rests_as_said: Default::default(),
            rests_on_holes: RestsOn::default(),
            return afar.whole(&part.1.content).map(|it| (&it.0[..], &it.1));
            return around.with_mounts(mounts);
            return at.shown(content);
            return at.shown(content);
            return changed;
            return changed;
            return Default::default();
            return Err("it was written anew since this run read its head".into());
            return Err("it was written anew since this run read its head".into());
            return Err(at_the_stacks_end(self.chain_too_long()));
            return Err(Ok(crate::artifact::HOLED_FILE.to_string()));
            return Err(SessionRefused::NotApart(format!(
            return Err(WhyNot::Cycle {
            return false;
            return false;
            return false;
            return false;
            return false;
            return idle;
            return link.clone();
            return link.clone();
            return match name {
            return None;
            return None;
            return None;
            return None;
            return None;
            return Ok(());
            return Ok(());
            return Ok(());
            return Ok(());
            return Ok(false);
            return Ok(k);
            return Ok(self.enters_unread(name, unread, read, index, stack, resolve, c));
            return out;
            return self.visit(&link.written, from, index, stack, resolve, cache);
            return self.visit_named(module, index, stack, resolve, cache);
            return Some(format!("the mounts on the way to {path} have changed"));
            return source;
            return std::sync::Arc::clone(whole);
            return stopped;
            return waits;
            return;
            return;
            return;
            return;
            return;
            return;
            rows_wait,
            saw: Default::default(),
            saw: Default::default(),
            scanned => scanned.unwrap_or_default(),
            seen,
            self.admitted_upto = from;
            self.back_to_entry |= p == 0;
            self.below = below.with_last(|b| self.plain_below.contains(&b.dir));
            self.bring_the_lists_together(&mut index, &mut stack, resolve, cache);
            self.budget.bytes() >> 20
            self.comes_next(k);
            self.cut_by_names(first_new, index);
            self.entry_edges.push((name, at, r.map_err(Box::new)));
            self.heads_of = self.mods.len();
            self.imports(k).map(named),
            self.keep_a_node(k, &exports, covered, session);
            self.kept_whole.borrow_mut().insert(k, whole);
            self.lost_beneath.extend(visited.err().map(|_| name));
            self.mods[k].edges.push((dep, at, r.map_err(Box::new)));
            self.mods[k].edges.push((dep, span, r.map_err(Box::new)));
            self.mods[k].edges.truncate(edges);
            self.mods[k].edges[at].2 = cycle.map_or(Ok(d), |why| Err(why.into()));
            self.mods[k].edges[written..].sort_by(|a, b| a.0.cmp(&b.0));
            self.mods[k].heads.clone()?,
            self.mods[k].laid_out_at = at as u32;
            self.mods[k].laid_out_at = was.laid_out_at;
            self.mods[k].looked_at.extend(found);
            self.mods[k].parsed = Some(Box::new(Ok(Default::default())));
            self.mods[k].turn_over = false;
            self.note_the_sum(k, file.bytes());
            self.note_the_sum(k, file.bytes());
            self.order_made_anew = anew;
            self.over_parts && (may_come_late.is_some() || cached_at.as_ref().is_some_and(a_steps))
            self.places.remove(&name);
            self.put_in_order();
            self.put_in_order();
            self.put_in_order();
            self.settled_anew = true;
            self.shown_through.insert(name, todo[from..].to_vec());
            self.take_back(&before, (entrys_before, dropped_before));
            self.take_back(&before, (entrys_before, dropped_before));
            self.tells_the_jobs(k, None);
            self.views.held().outside.entry(of).or_insert(view);
            self.with_what_its_reads_lead_to(look.hash.clone(), &header, &text, resolve);
            session_wanted: false,
            sets_to_come: Default::default(),
            sets_wait: false,
            settled_anew: false,
            shown.remove(&k);
            shown: Default::default(),
            shown_above: Ok(Default::default()),
            shown_through: Default::default(),
            since: std::time::Instant::now(),
            Some((_, _, to)) => Some(to.as_ref().ok().copied().filter(not_late)),
            Some((at, file)) => {
            Some((it, whose)) if it == name => whose,
            Some((it.into(), tree::as_listed(it, hash, resolve)?))
            Some(_) => Vec::new(),
            Some(CachedFile::Whole(bytes, header)) if !header.head().source_only() => {
            Some(file) if !came_as_a_part && file.head().part().is_some() => {
            Some(it) => Self::owner_of((table, globals), it),
            Some(k) => self.imports(*k).collect(),
            Some(None) => Self::by_its_directory(table, crate::artifact::item_name(globals, item)),
            Some(none) => {
            Some(now) if now == was => {}
            Some(now) if now.mods == was.mods => self.tree.keep_no_rows(),
            Some(Some(module)) => Whose::Module(module),
            Some(Some(view)) => exports = std::sync::Arc::clone(view),
            Some(Some(view)) if exports.whole => {
            Some(taken) => taken,
            Some(unread) => unread.file(&self.text.name),
            Some(wanted)
            Some(wanted) => *wanted = Some(self.view(k, &exports, "")),
            Some(why @ WhyNot::Private { .. }) => Err(why),
            Some(why) if resolve.no_module(&named).is_none() => Err(why),
            Some(why) if resolve.no_module(&named).is_none() => Err(why),
            some_waited: false,
            source = hashed(format!("{source} by {kernel:?}"));
            source = hashed(format!("{source} {:?}", mounts.children));
            source = hashed(format!("{source}{}", self.added_natives));
            source_hash,
            source_hash: String::new(),
            src,
            src,
            stack.push(entry);
            stated: Default::default(),
            stays
            stays
            std::sync::Arc::clone(&self.heads),
            still_to_come.retain(|&j| !self.mods[j].is_begun);
            stopped_by_its_text: Default::default(),
            stopped_for: Default::default(),
            stopped_for: Default::default(),
            sums: Default::default(),
            tail.sort_by_key(|&k| (self.mods[k].laid_out_at, &self.mods[k].text.name));
            text,
            text,
            to,
            to,
            to,
            todo.extend(below.map(|it| mounts.child(&it).map_or(it, |it| it.1.clone())));
            todo.extend(passed_on);
            todo.extend(self.imports(j));
            todo.extend(self.tree.passed_on_by(name, resolve));
            told: Told::default(),
            tree: tree::Tree::new(stack),
            true => all,
            true => cache.second_place_of(&self.text.name),
            true => crate::artifact::HeadAlone::parse(&bytes)
            true => crate::artifact::Seen::FromOutside,
            true => crate::names::written_behind_package(&path),
            true => format!("; and the definition itself {private}"),
            true => place.head(),
            true => resolve.resolve(None, name).ok(),
            true => Vec::new(),
            true => {
            turn_over: false,
            turn_over: false,
            unopened: Vec::new(),
            unreachable!("asked of a head alone")
            unreachable!("asked of a head alone")
            unread: None,
            unread: Some(Box::new(unread)),
            use crate::scope::{ReachedSet, SetToCome};
            views: Default::default(),
            wanted(self, &passed_on);
            wanted(self, &todo[from..]);
            was_parsed: false,
            was_parsed: false,
            way.push(before);
            while let Some((k, next)) = way.pop() {
            while let Some(k) = todo.pop() {
            why,
            with_markers: Vec::new(),
            with_tactics: m.has_tactics().then(|| Box::new(m.text.clone())),
            words,
            workers: None,
            writes_names: Default::default(),
            writes_names: Default::default(),
            written,
            written,
            written,
            written: 0,
            written: imports.len(),
            written_at: Default::default(),
            written_at: Default::default(),
            {
            {
            {
            |(_, _, to): &Edge| matches!(to, Err(why) if matches!(**why, WhyNot::Cycle { .. }));
            |it: &&String| plain(it) || !mounts.hide(it) || mounts.top.of(it).next().is_some();
            |j: usize| (self.mods[j].text.plugin.as_ref()).is_some_and(|it| !it.syntax.is_empty());
            || !a_lower_step_answers_for(&self.below, name)
            || !m.artifact.iter().any(moved)
            || !read.is_some_and(|file| retires_a_file_that_failed_to_load(file.head()))
            || (self.artifact.as_ref()).is_some_and(|file| file.head().part().is_some())
            || (self.artifact_unusable.as_deref()).is_some_and(|why| why != NO_ARTIFACT)
            || (self.front.as_ref()).is_some_and(|it| it.0.stands_at_its_second_place(name));
            || m.file_is_not_judged()
            || m.lies_below()
            || new > 0 && self.order[from..].iter().rev().all(late)
            || own.datas(globals).next().is_some()
            || own.records(globals).next().is_some()
            || self.file_is_of_another_text()
            || self.parked.iter().any(|it| it.from == Some(k))
            || self.paths_set_aside().is_some()
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            } else if !unread.filled {
            } else {
            })
            })
            })
            })
            })
            })
            })
            })
            }))
            }),
            });
            });
            });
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
            };
        !left.is_empty()
        !self.is_part() && (self.artifact.iter()).any(|file| !file.is_of(&self.source_hash))
        #[cfg(debug_assertions)]
        #[cfg(test)]
        #[expect(
        #[expect(
        #[expect(
        #[expect(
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
        &mut self,
        &mut self,
        &mut self,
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
        &self,
        &self,
        &self,
        &self,
        &self,
        &self,
        &self.hashed
        ([also, fetched], front): (&[Vec<String>; 2], Option<(standing::Front, bool)>),
        (at, file): (ReadFrom, CachedFile),
        (below, carries): (&Lower, bool),
        (below, carries): (&Lower, bool),
        (blocks, all): (bool, bool),
        (cache, rank): (&Cache, u64),
        (cache, ranks): (&Cache, &[u64]),
        (denoted.filter_map(|of| self.index.get(of)))
        (done, builtins): (&[Option<crate::scope::Loaded>], &Builtins),
        (done, builtins): (&[Option<crate::scope::Loaded>], &Builtins),
        (edges(k).filter(|i| !later.contains(*i)))
        (file.is_of(source) && file.head().part().is_none()).then_some((place, file))
        (g, loaded)
        (g.index, g.stated) = (index, Default::default());
        (g.leave_unopened, g.front) = (leave_unopened, front);
        (header.shown(bytes).ok()).filter(|_| header.content == content)
        (idle.into_iter().zip(wanted))
        (in_part, holes): (bool, bool),
        (k, its_imports): (usize, bool),
        (known.iter().filter_map(|(_, _, r)| r.as_ref().ok()))
        (leave_unopened, named): (bool, Option<&str>),
        (links
        (m.artifact, m.artifact_unusable, m.cached_at) = (Some(file), None, Some(at));
        (m.artifact_intact, m.kept) = (file.intact(), None);
        (m.edges.iter().enumerate())
        (m.edges.iter().filter_map(|(_, _, r)| r.as_ref().ok()))
        (m.edges[..m.written].iter()).filter_map(|(_, _, r)| r.as_ref().ok().copied())
        (m.edges[if in_blocks { 0 } else { m.written }..].iter())
        (m.facts.imports_written)
        (m.facts.paths, m.facts.paths_from) = (read, PathsFrom::TheText);
        (m.facts.paths, m.facts.paths_from) = (Vec::new(), PathsFrom::Nobody(why.to_string()));
        (may && !a_row_for_a_module(seen)?).then_some(seen)
        (modules.iter().filter(names_an_extension))
        (mut unread, [imports, brought]): (standing::Unread, [Vec<u32>; 2]),
        (name, source): (&str, &str),
        (nodes, mods, tree): (
        (opts, places): (&CheckOptions, Option<std::sync::Arc<dyn Places>>),
        (order, a_cycle)
        (out, marks)
        (own, mut roots): (&Own, Vec<usize>),
        (owners, unowned)
        (private_to == 0 || crate::scope::ModuleExports::seen_whole_from(above(), from))
        (self.cached_at.as_ref().filter(|_| self.artifact_found())).map(ReadFrom::told)
        (self.dropped).extend(m.edges.drain(m.written..).filter_map(|(_, _, to)| to.ok()));
        (self.edges[self.written..].iter())
        (self.entry_edges.iter())
        (self.entry_edges[if in_blocks { 0 } else { self.entry_written }..].iter())
        (self.front, self.lists_were_held) = (Some((front, unread)), held);
        (self.front.as_ref()).filter(|(front, _)| front.may_enter() > 0)?;
        (self.heads_written.borrow_mut()).extend(line.map(|line| (k, line)));
        (self.index, self.again) = (index, None);
        (self.mentions).extend(led_to.into_iter().map(|(written, at, to)| Mention {
        (self.mentions).extend(led_to.into_iter().map(|(written, at, to)| Mention {
        (self.mentions).extend(mentioned.into_iter().map(|(written, at, to)| Mention {
        (self.mods.iter()).position(|m| m.edges[..m.written].iter().any(a_cycle))
        (self.mods.iter().flat_map(|m| &m.edges)).any(|(_, _, to)| match to {
        (self.mods[k].artifact.iter())
        (self.not_at_hand.iter())
        (self.reaches(k).iter().zip(&self.mods))
        (self.since, self.on) = (now, next);
        (self.stated.links).insert(at, (module.clone(), link.clone()));
        (self.text.plugin.as_ref()).is_some_and(|said| !said.tactics.is_empty())
        (self.tree).is_told(below.and_then(|h| h.imports_written()).unwrap_or_default());
        (self.unread.as_ref()).is_some_and(|it| it.at.is_none())
        (self.views, self.links, self.passes, self.by_number) = Default::default();
        (sorted.range::<str, _>((Included(prefix), Unbounded)))
        (src, entry, header): (&str, &str, &tree::Header),
        (table, globals): (&Table, &Globals),
        (table, globals): (&Table, &Globals),
        (table, since): (&Table, usize),
        (text, facts): (ModuleText, SourceFacts),
        )
        )
        )
        )));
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
        )]
        )]
        )]
        )]
        )]
        *held = match held.take() {
        .collect()
        .map_err(Ok)
        // ("from `M`": another module may pass the definition on)
        // (A file in part is written only where it has moved. A module with a refusal is often made again; two runs may be at one directory, and a host may go by the files' dates.)
        // (A file in part of this text, which a file over holes replaces, is kept at the second place if that is free: a run without the flag may have made it.)
        // (a leaf's place runs from the last piece of its path through its `as` name: so the path's end lies in it)
        // (a line at which the loader itself met a limit says as little against any text as one whose module did)
        // (A lower step's module cannot be read again over parts, and one whose refusals are kept stands as it was judged.)
        // (a marker may yet give way to the file below: [`Self::take_lower_files_from_below`])
        // (A marker that retires a file which failed to load states nothing of the text, and the file below may replace it once the graph is whole.
        // (a module with no text that came as a part, [`tree::Tree::part`]: the part is its file, and lies nowhere by itself)
        // (a name in the index is whole, so `named_whole` would give it back)
        // (a part lies nowhere by itself, so its rest could not be read again)
        // (a part shows no rows: where a lower step's module went behind them, its file says)
        // (A part stands for a module only where the module came as one. At the place of a module's own checked file it is
        // (a path may bring modules while the loop runs)
        // (a step that carries holds the lower steps' files as one does that lacks a library)
        // (a table that was opened from outside is that view already, and no module below it is checked)
        // (a text is read, hashed and scanned once: by the tree, if somebody's `use` path led it here first, or now, and then the
        // (and of a part, whose blocks have rows on a shelf)
        // (and what its file keeps of warnings, on the child by which a library is written)
        // (as [`DepGraph::may_name`] reads a module's name)
        // (as [`DepGraph::visit`] will read it)
        // (behind a byte with which no text begins, or a file could hold these very words and have this hash)
        // (by module: the last that was seen to import it)
        // (by name, however many times a module's mentions were added to)
        // (first the imports that are stated for a module that its plug-in fills, each a module's whole name; then what the paths
        // (for each module that was met, the one from which it was met; for `from`, itself)
        // (Go to the file at the second place where the module stands as judged over it, or where the first cannot be taken: it is of another text, a marker, or states a refusal whose
        // (if only late modules stand from `k` on, nothing that was laid out needs it, and there the names decide)
        // (Most of them lie near, so a walk within the library usually ends early. The rest are looked for in all that `k` reaches.)
        // (most of them lie near, so the walk usually ends early)
        // (mostly the line is as it would be written now, and nothing failed: that needs no sets)
        // (Mostly they close no cycle, and one walk shows that for all. What stands before the asker in the order does not reach it.)
        // (no module's name is empty, so nothing is seen whole from there)
        // (no plug-in is at hand here: the uses end by the counted pair)
        // (of a line that leads back to the entry file, the way by which the visit came is left out)
        // (of a module that its plug-in fills with groups, the imports are stated with it, each module by name)
        // (of a module that was taken from the cache, the file that the graph read is the file that was taken)
        // (of a named block, its file)
        // (of a table that was opened from outside, or with rows to look up later, the node stands that the file's head gave)
        // (one table for the view from outside, whoever made it: the scope checker compares tables by address)
        // (So with the leaves that nothing uses. In a module that has a child every leaf counts, and a host can give a module a child with
        // (that a chain of `mod` lines leads to a file was seen before this: [`resolver_for`]. It is walked again here
        // (that flag is for the entry's own import lines: a mention which leads back to the entry fails in silence, like any other)
        // (the bottom of `stack`, the path of module names, may be the file itself, which has no index entry)
        // (the digest is computed once, by the read-ahead or here, and its verdict kept for the checking loop)
        // (the entry file is on the way throughout, as at load: an edge back to it is a cycle)
        // (The first segments are numbered when the loop comes to its first module, in the order of the names. Those of the modules that
        // (the graph holds a module under its name, whoever can name it)
        // (the head of a file below is read again for the record: no run writes there)
        // (the header's paths are walked once for the visit: what the walk found answers the three questions below)
        // (the lower steps have carried what statements need, which is not enough to load their files whole)
        // (The module's name as a text must write it: a library called `package` is `«package»` there.)
        // (the modules that the roots reach by written imports: only a checked file tells ahead where a path in a term leads, and an empty cache has none)
        // (the quick answer)
        // (the reads of one name stand together)
        // (the report of such a root has no path, so the words give it)
        // (the text of a module that its plug-in fills with groups is for places, and is not read)
        // (there a step's file goes before a plain directory's, as before the own directory's)
        // (to a library that is only a child in this one's tree no path leads from the top)
        // (What a bare name of its text means can turn on the names with which mounts begin. Where its paths led, its file says: [`Self::lost_mention`].)
        // (what stands outside the graph may yet enter it)
        // (what the text names by a path is known once it is read: [`DepGraph::go_by_the_entrys_paths`])
        // (What the text names by a path is known only once it is read. A checked file of this build for this very text states which names were
        // (where a module's children are given, as a plug-in's may be, `mod` lines decide nothing)
        // (whoever comes to hold this module's table is to know its children too: [`tree::ModLines`])
        // (whoever prints asks who may name a child at which a library is mounted)
        // A module has one name in all the notes of a file, and two modules have two, so that what two notes spell out can be
        // A module that the loop has not come to is reached from none of `from`: the loop comes to a module after all that
        // A name that a plug-in had read only after it was told of a refusal is taken last: if that refusal was for want of a module that another name
        // cycle with these has not, since it waits for one of them. (An edge that failed for another reason than a cycle stays as it
        // enter the graph after that, [`DepGraph::go_by_the_paths_read`], are numbered here, after the old.)
        // every module under the name that the loop has come to is found: mostly there is none, and nothing is walked.
        // is. Where none of these fails, a settling of all would end as this one has: with these the graph has no cycle, so all that is
        // it reaches, and nothing but a held-back module reaches a held-back one. The walk, nearest first, stops once
        // its source facts now and the checking loop later
        // no file of the module: it would be taken with no test of the source.)
        // of the header begin with: a text's, or such a module's `use` lines)
        // of this list brings, the next reading may not come to it, and its edge could meanwhile close a cycle that is not there. So
        // one over the cache has at load those that the checked files state. So if one of these fails as a cycle, they are taken back, and
        // own, if it has one. Else it takes that of the module which it stands for, which no line of this file will name.
        // read so. Where they lead is asked of the tree as it stands now.)
        // settled anew together with the mentions that became edges earlier, of the modules that have not had their turn: a module on a
        // so that the headers on it are among those that this check is known to rest on)
        // So the visit goes by that file's head, as over an empty directory. If the marker stays in force the module is made from its text, and
        // taken would be taken, and what failed earlier failed over edges that stand before it by name, which would be taken again.)
        // the file itself is on the import stack throughout: an edge back to it is a cycle
        // the module's artifact, if the cache holds one: fetched ahead, or else read here; kept for
        // the reading before the check puts its edges and unused leaves right.)
        // the text as it was. A module that a plug-in fills has none, and no reading to put a forged line right.)
        // tree learns the module's children from this text)
        // what the module needs: read off its header and the tree, in every run
        // Whether some mention leads to a module that has not had its turn. If none does, no mention can close a cycle, and the order stands.
        // Which of the mentions on a cycle fails must not hang on which of them was found first: a check from nothing finds them turn by turn, and
        // while some other name leads to a module that is not known yet, the round goes by those others alone.
        // words are not kept. A marker that retires a file which failed to load stays: in a check over parts the file below may replace it, [`DepGraph::take_lower_files_from_below`].)
        // written together. Each module that declares something has its name already. A module that stands for another keeps its
        [also, fetched]: [&Vec<String>; 2],
        [roots, also, fetched]: &[Vec<String>; 3],
        ] {
        _ = resolve.kept().map(Kept::let_go_of_what_was_read_ahead);
        _ = self.read_whole(k);
        a
        a.extend(builtins.natives.iter().cloned());
        a.insert(
        a.insert(
        a: &crate::report::Asked,
        a: &crate::report::Asked,
        a_cycle
        a_row_for_a_module: impl FnOnce(crate::artifact::Seen) -> Option<bool>,
        all
        all
        all
        all.extend(headers.chain(texts));
        all.into_iter().filter_map(listed).collect()
        all.sort_unstable_by_key(|(rank, m)| (**rank, &m.text.name));
        all: &[(crate::ast::GlobalId, Option<&str>)],
        allow_holes: bool,
        around.with_mounts(mounts)
        as_written: bool,
        as_written: bool,
        assert!(!header.alone);
        assert_eq!(
        assert_eq!(
        assert_eq!(mods, [("X", true), ("Y", false)]);
        assert_eq!(scanned.ok(), Some(header));
        at.is_some_and(|at| at.is_a_steps(&self.plain_below, &m.text.name))
        begins: Vec<(Link, Span, Result<(), WhyNot>)>,
        Behind {
        below: &Lower,
        below: Option<StoppedBelow>,
        beneath.sort();
        builtins: &Builtins,
        builtins: &Builtins,
        builtins: &Builtins,
        builtins: &Builtins,
        by_names(self, &mut loaded);
        ByName::default()
        ByNeedTold {
        cache: &Cache,
        cache: &Cache,
        cache: &Cache,
        cache: &Cache,
        cache: &Cache,
        cache: Option<&Cache>,
        cache: Option<&Cache>,
        cache: Option<&Cache>,
        cache: Option<&Cache>,
        cache: Option<&Cache>,
        cache: Option<&Cache>,
        cache: Option<&Cache>,
        cache: Option<&Cache>,
        cache: Option<&Cache>,
        cache: Option<&Cache>,
        cache: Option<&Cache>,
        cache: Option<&Cache>,
        cache: Option<&Cache>,
        cache: Option<&Cache>,
        cache: Option<&Cache>,
        cache: Option<&Cache>,
        cache: Option<&Cache>,
        cache: Option<&Cache>,
        cache: Option<&Cache>,
        changed
        content: &[Option<String>],
        covered: Covered,
        covered: Covered,
        covered: Covered,
        crate::artifact::Header::parse(&bytes).map(|header| (bytes, header))
        crate::artifact::MadeUnder {
        crate::artifact::Own::of(came.filter(|it| table.whose(*it) == Some(Some(k))))
        crate::atomic_write::write_atomic(&place, file).map(|()| true)
        crate::by_need::LatePart {
        crate::hash::fit(&mut facts.begins);
        cst: &Cst,
        cst: &Cst,
        decls: &mut [DeclReport],
        DepGraph {
        done: &[Option<crate::scope::Loaded>],
        done: &[Option<crate::scope::Loaded>],
        done: &[Option<crate::scope::Loaded>],
        done: &[Option<crate::scope::Loaded>],
        done: &[Option<crate::scope::Loaded>],
        done: &mut [Option<crate::scope::Loaded>],
        done[k] = Some(Ok(exports));
        edges: &[Edge],
        edges: &[Edge],
        edges: &[Edge],
        entry: &str,
        entry: &str,
        entry: &str,
        entry: &str,
        entry: &str,
        entry: Option<&str>,
        Err(not_importable(&self.text.name, stopped, below))
        Err(not_importable(&self.text.name, stopped, None))
        exports
        exports: &crate::scope::ModuleExports,
        exports: &crate::scope::ModuleExports,
        exports: &crate::scope::ModuleExports,
        exports: crate::scope::ModuleExports,
        facts.begins = marks;
        facts.begins.extend(built_in_taken_out(&mut mentioned));
        facts.by_lines = (begins.len(), begins_by_lines);
        facts.imports_written = (begins.iter().chain(&mentioned))
        facts.passes_on_a_private_module = (header.paths.iter().zip(&found))
        facts.paths = (stating.map(CachedFile::head).filter(of_this_text))
        facts.unused = unused_by_its_file(stating, kept.is_some(), &source_hash, &text, resolve);
        false
        file: &[u8],
        fn head(name: &str) -> &str {
        folder_of(&place)?;
        for &(k, edges) in writers {
        for &j in reached {
        for &k in &self.order[self.admitted_upto..] {
        for (_, led) in (header.paths.iter().zip(&found)).filter(|(path, _)| path.for_a_term) {
        for (at, &k) in self.order.iter().enumerate().skip(self.admitted_upto) {
        for (at, j) in (from..).zip(moved) {
        for (at, name) in also.iter().chain(fetched).enumerate() {
        for (at, to) in imports.into_iter().chain(brought).enumerate() {
        for (dep, span, may) in begins {
        for (importer, late) in waited.into_iter().flatten() {
        for (k, at, d) in all {
        for (k, m) in self.mods.iter().enumerate() {
        for (line, mark) in by_lines.into_iter().zip(their_marks) {
        for (module, spelling) in behind_a_row {
        for (name, _) in (index.sorted.iter()).filter(|(name, k)| known[**k] && own.holds(name)) {
        for (name, _, r) in edges {
        for (name, at, may) in begins {
        for (text, alone) in [
        for (whole, block) in blocks.sorted() {
        for (written, ..) in used.into_iter().flat_map(|(_, found)| found.links()) {
        for d in decls {
        for found in found {
        for i in self.imports(k) {
        for i in self.imports(k).filter(|_| self.has_second_places) {
        for k in 0..self.mods.len() {
        for k in new {
        for k in self.with_markers.clone() {
        for k in writers {
        for led in (self.tree).find_mentioned(header, mentioned, found, from, resolve) {
        for m in &mut self.mods[first..] {
        for m in loaded {
        for m in loaded.iter().filter(|_| self.laid_out_from.is_some()) {
        for m in reports {
        for name in outside {
        for name in roots {
        for of in denoted.into_iter().flatten() {
        for r in reads {
        for root in roots {
        for written in looked_at {
        format!(
        format!(
        format!("sha256:{}", h.finish().to_hex())
        found.map_or(Whose::Nobodys, |it| Whose::Module(it.0))
        found: &[tree::Found],
        found: &[tree::Found],
        found: &[tree::Found],
        free
        from: &str,
        from: &str,
        from: &str,
        from: &str,
        from: &str,
        from: &str,
        from: &str,
        from: &str,
        from: &str,
        from: &str,
        from: &str,
        from: Option<&str>,
        from: Option<&str>,
        from: usize,
        front.held_over((&m.text.name, &sum, a_steps), &parts, resolve)
        g
        g.add_entry(src, cst, toks, entry, resolve, cache);
        g.bring_the_lists_together(&mut index, &mut stack, resolve, cache);
        g.for_visits.iter().for_each(fetched::ForVisits::forgets);
        g.leave_unopened |= g.over_parts;
        g.lies_over((below, carries), cache, resolve);
        g.lies_over((below, false), cache, resolve);
        g.mods.shrink_to_fit();
        g.named = named.map(str::to_string);
        g.rests_as_said =
        g.settle_the_mentions(None, &mut index, &mut stack, resolve, cache);
        g.take_in_lower([also, fetched], &mut index, &mut stack, resolve, cache);
        g.tree.by_parts[0] =
        g.tree.forget_texts();
        g: &Globals,
        globals: &Globals,
        h.bytes(source.as_bytes());
        hashed: bool,
        head.kernel() == crate::artifact::kernel_id() && head.source() == source
        head: crate::artifact::Head<'_>,
        head_alone: bool,
        header: &tree::Header,
        header: &tree::Header,
        header: &tree::Header,
        header: &tree::Header,
        header: &tree::Header,
        header: &tree::Header,
        Home {
        idle
        idle.extend((unused.iter().flat_map(|(_, found)| found.links())).map(|l| l.0.clone()));
        idle: &[bool],
        if !allow_holes && crate::artifact::Header::states_holes(&bytes) {
        if !alone.begins(&head, &bytes) {
        if !alone.begins(head, &bytes) {
        if !facts.paths.is_empty() && below.is_none() && kept.is_none() && !came_as_a_part {
        if !header.paths.iter().any(|path| path.for_a_term) {
        if !new.iter().any(|&k| lines(&self.mods[k])) {
        if !self.added_natives.is_empty() {
        if !self.over_parts
        if !self.over_parts {
        if !whole.whole || crate::scope::ModuleExports::seen_whole_from(&whole.module, viewer) {
        if a_cycle {
        if a_cycle {
        if again.is_none() {
        if again.is_some() {
        if head.kernel() != crate::artifact::kernel_id() || head.source() != m.source_hash {
        if index.contains_key(module) {
        if is_builtin_module(import) {
        if is_builtin_module(module) {
        if is_builtin_module(name) {
        if is_first {
        if is_first || m.at_its_second_place.get() && lies_at(&second) {
        if led_to.is_empty() {
        if led_to.is_empty() {
        if let (None, Some(at)) = (held, &self.cached_at) {
        if let (Some((front, true)), Some(c), None) = (&mut self.front, cache, &no_place)
        if let (Some(kept), Some(path)) = (resolve.kept(), &text.path) {
        if let CachedFile::Part(part) = self
        if let Ok(none_yet) = &mut self.shown_above {
        if let Some(&k) = index.get(name) {
        if let Some((_, link)) = self.stated.links.get(&at) {
        if let Some((_, m)) = all
        if let Some((_, Some(list))) = shown.get(&k)
        if let Some((whole, with)) = fetched.filter(|it| head.begins(kept, it.0.bytes())) {
        if let Some(ahead) = &self.for_visits {
        if let Some(ahead) = &self.for_visits {
        if let Some(at) = self.written_at.get() {
        if let Some(cache) = cache.filter(|_| places.is_some()) {
        if let Some(CachedFile::Head(_, head)) = &mut m.artifact {
        if let Some(CachedFile::Head(head, alone)) = &mut self.mods[k].artifact
        if let Some(CachedFile::Whole(bytes, header)) = &mut self.mods[k].artifact {
        if let Some(entry) = &entry {
        if let Some(file) = &self.mods[k].artifact
        if let Some(file) = &self.mods[k].artifact {
        if let Some(kernel) = self.kernel {
        if let Some(link) = self.links.get(module) {
        if let Some(name) = self.names.pop() {
        if let Some(p) = stack.place(name) {
        if let Some(path) = means_another {
        if let Some(supplied) = &m.text.plugin {
        if loaded.is_empty() {
        if m.edges.iter().all(|(_, _, to)| to.is_ok())
        if m.facts.paths_from != PathsFrom::ItsFile {
        if m.is_part() {
        if m.is_part() {
        if mentioned.is_empty() {
        if mounts.a_library_is_several_children() {
        if mounts.children.is_empty() {
        if moved.iter().filter(|&&j| j >= first_new).count() < new
        if moves {
        if outside.is_empty() {
        if read.iter().any(|path| path.after_a_refusal) {
        if resolve.project().is_some() {
        if self.allow_holes && holes && m.artifact.as_ref().is_some_and(of_use) {
        if self.asked_for.contains(name) || own.is_some_and(|own| own.holds(name)) {
        if self.asker.is_none() || self.mods.len() > had || !self.with_markers.is_empty() {
        if self.budget.exhausted() {
        if self.has_second_places && !m.at_its_second_place.get() {
        if self.heads_of != self.mods.len() {
        if self.laid_out_from.is_some() {
        if self.laid_out_from.is_some() {
        if self.mods[k].facts.header.mods.is_empty() {
        if self.mods[k].is_built() {
        if self.mods[k].is_part() {
        if self.mods[k].parsed.is_none() {
        if self.over_parts
        if self.over_parts {
        if some_wait && !asker.is_some_and(|k| self.comes_after_what_it_reaches(k, first_new)) {
        if tells {
        if text.is_built() {
        if THE_HELP_TAKES_NO_WHOLE_PATH.get() {
        if unused.is_empty() {
        if unused.is_empty() {
        import: &str,
        import: &str,
        imports: &[(String, Span)],
        index.insert(name.to_string(), k);
        index.insert(name.to_string(), k);
        index.remove(name);
        index: &mut ByName,
        index: &mut ByName,
        index: &mut ByName,
        index: &mut ByName,
        index: &mut ByName,
        index: &mut ByName,
        index: &mut ByName,
        it
        it.bytes_alone &= self.met_the_budget.get() || !opts.writes_an_interface();
        item: antt_terms::globals::ItemRef,
        j: usize,
        j: usize,
        j: usize,
        k
        k: usize,
        k: usize,
        k: usize,
        k: usize,
        k: usize,
        k: usize,
        k: usize,
        k: usize,
        k: usize,
        k: usize,
        k: usize,
        k: usize,
        k: usize,
        k: usize,
        k: usize,
        k: usize,
        k: usize,
        led_to.retain(|(module, ..)| !had.contains(module));
        led_to.retain(|(module, ..)| !known.iter().any(|(name, ..)| name == module));
        let &(k, private_to) = self.stated.led.get(&(of?, link.address()))?;
        let (_, lower) = below::read_below(&self.below, name, true, self.allow_holes)?;
        let (artifact, artifact_unusable) = match artifact {
        let (back_to_entry, first_new) = (self.back_to_entry, self.mods.len());
        let (begins, marks) = self.begun_with(&header, entry, resolve);
        let (by_lines, their_marks) = Self::begun_among(&found);
        let (bytes, header) = self.file()?.whole()?;
        let (cached_at, (artifact, artifact_unusable, digest_ahead)) = match (its_cache, ahead) {
        let (cached_at, artifact, artifact_unusable, artifact_intact) = match second {
        let (end, mut index) = (self.order.len(), std::mem::take(&mut self.index));
        let (entrys_before, mut dropped_before) = (self.entry_edges.len(), self.dropped.len());
        let (first, second) = (
        let (from, new) = (self.place[k], self.mods.len() - first_new);
        let (header, from, src) = (
        let (header, from, unused) = (
        let (heads, its) = (
        let (idle, wanted) = (reached_from(self.dropped.clone()), reached_from(roots));
        let (k, s) = (self.mods.len(), unread.source());
        let (lines, begins_by_lines) = m.facts.by_lines;
        let (lines, begins_by_lines) = m.facts.by_lines;
        let (m, i, n) = self.whole.get();
        let (m, module) = (&self.mods[k], &self.mods[k].text.name);
        let (module, declared) = (a.module()?, a.declared_as.as_deref()?);
        let (module, declared) = (a.module()?, a.declared_as.as_deref()?);
        let (mounts, plugins) = (resolve.mounts("").children, resolve.plugins());
        let (mut begins, mut marks): (Vec<_>, Vec<_>) = (stated.iter())
        let (mut index, mut stack) = (std::mem::take(&mut self.index), Way::default());
        let (mut met, mut placed) = (vec![false; self.mods.len()], vec![false; self.mods.len()]);
        let (mut moved, _) = self.dependencies_first([k], from);
        let (mut near, mut met, mut at) = (vec![k], Set::new(), 0);
        let (mut near, mut met, mut at) = (vec![k], Set::new(), 0);
        let (mut order, mut a_cycle) = (Vec::new(), false);
        let (mut over, m) = ([false; 2], &self.mods[k]);
        let (mut owners, mut unowned) = (Vec::with_capacity(reads.len()), false);
        let (mut seen, mut todo) = (Set::new(), std::collections::VecDeque::new());
        let (mut shown, gone) = (self.shown.borrow_mut(), &mut self.lists_gone.borrow_mut().0);
        let (mut stack, entry) = (Way::default(), self.entry.clone());
        let (mut todo, mut met) = (vec![from], vec![false; self.mods.len()]);
        let (seen, head, src) = match (&m.unread, &m.artifact) {
        let (Some(CachedFile::Head(kept, head)), Some(path)) = (&m.artifact, &m.cached_at) else {
        let (Some(sum), Some((front, _))) = (sum, &mut self.front) else {
        let (tail, _) = self.dependencies_first(tail, self.admitted_upto);
        let (text, look) = match self.tree.taken(name) {
        let (toks, cst) =
        let (unused, used): (Vec<_>, Vec<_>) =
        let (written, mut at) = (m.written, 0);
        let (written, mut at) = (self.entry_written, 0);
        let (written, outcome) = refresh_reaches(file.bytes(), path, reaches);
        let a_cycle =
        let a_steps = self.of_a_step(k);
        let a_steps = |at: &ReadFrom| at.is_a_steps(&self.plain_below, name);
        let above = || &self.mods[k].text.name[..private_to];
        let again = self.again.take();
        let ahead = self.for_visits.as_ref().and_then(|it| it.file(name));
        let all = self.passed_over.len() > 4 && lower && self.reaches_a_part(k);
        let around = Around::new(from, libraries, first, nodes).with_mounted(children.collect());
        let artifact_intact: Option<Result<(), String>> =
        let asked = |(_, module): &(&str, &str)| {
        let asker = self.asker.filter(|_| was_in_order);
        let at = (m.cached_at.as_ref()).filter(|_| m.artifact_found() || m.unread.is_some());
        let at = module.as_ptr() as usize;
        let at_once = its_imports.then(|| self.wanted_at_once(k));
        let at_the_stacks_end = |words: String| WhyNot::AtALimit {
        let at_the_top =
        let axioms = (below.iter().flat_map(|h| h.rests_on())).map(|axiom| &axiom.module);
        let barred = || {
        let before: Vec<(usize, usize)> = (loaded.iter().filter_map(|m| m.from))
        let begins: Vec<_> = (begins.into_iter())
        let begins_by_lines = facts.begins.len();
        let below = (stating.map(CachedFile::head).filter(of_this_text)).filter(|_| {
        let below = matches!(&m.artifact, Some(CachedFile::Head(..))) && m.lies_below();
        let below = self.mods[k].lies_below();
        let beneath = (self.front.as_ref()).map(|it| it.0.beneath_the_steps());
        let beneath = |k: usize| beneath.as_ref().map_or([false; 2], |it| it(&self.mods[k]));
        let blocks = exports.blocks().map(|it| (&*it.0.module, &**it.0));
        let blocks: Map<_, _> = blocks.collect();
        let by_names = |g: &DepGraph, loaded: &mut Vec<Mention<usize>>| {
        let by_paths = m.edges[m.written..].iter().map(|(link, ..)| link.lent());
        let bytes = (place.bytes()).map_err(|e| format!("it can no longer be read: {e}"))?;
        let bytes = (place.bytes()).map_err(|e| format!("it can no longer be read: {e}"))?;
        let bytes = bytes.map_err(Err)?;
        let bytes = match head_alone {
        let CachedFile::Head(head, alone) = self else {
        let CachedFile::Head(head, alone) = self else {
        let came = table.came_since(g, since).into_iter();
        let came_as_a_part = part.is_some();
        let changed = m.edges.len() > m.written || m.facts.begins.len() > begins_by_lines;
        let changed = m.facts.begins[begins_by_lines..] != natives[..] || there != had;
        let children = declared.map(|(child, library)| {
        let children = resolve.children_given(entry);
        let closed = |(_, _, to): &Edge| match to.as_ref().map_err(|why| &**why) {
        let content = (m.unread.as_ref().map(|it| &*it.content))
        let count = || (self.mods.iter().zip(idle)).filter_map(|(m, idle)| (!idle).then_some(m));
        let covered = Covered::among(file.map_or(&[][..], |file| file.head().passes()));
        let declared = (mounts.children.iter()).filter(|(child, _)| tree.is_declared(child));
        let denoted = node.rows().filter_map(|row| row.module()).map(home);
        let denoted = self.texts_denoted_by(j);
        let early = Vec::from_iter(paths.filter(|d| !self.came_late.contains(d)));
        let edges = |j: usize| (self.mods[j].edges.iter()).filter_map(|it| it.2.as_ref().ok());
        let elsewhere = |row: &crate::scope::Import| {
        let failed = self.edges[self.written..].iter().filter(|it| it.2.is_err());
        let failed = Vec::from_iter(failed.map(|it| &it.0));
        let failed_then: crate::hash::TextSet<(&str, &str)> = not_had().collect();
        let fetched = (self.for_turns.as_ref()).and_then(|it| it.all.take(&k)?);
        let file = (m.artifact.as_ref()).filter(|_| !parts.is_empty());
        let file = CachedFile::read(&place, self.leave_unopened, self.allow_holes).ok()?;
        let file = m.artifact.as_ref().expect("it has just been judged");
        let file = m.artifact.as_ref().filter(|_| !m.lies_below())?;
        let file = self.mods[k].artifact.as_ref();
        let file = self.mods[k].file();
        let first = (edges.iter())
        let folder_of = |at: &std::path::Path| at.parent().map_or(Ok(()), std::fs::create_dir_all);
        let for_the_record = self.goes_by_the_record && !self.mods[k].lies_below();
        let found = self.tree.find_all(&facts.header, name, resolve);
        let found = self.tree.find_all(header, from, resolve);
        let found = self.tree.find_all(header, from, resolve);
        let found = self.tree.find_all(header, from, resolve);
        let found = table.by_need().named(name);
        let from = &*text.name;
        let from = self.asker.map_or(self.admitted_upto, |k| self.place[k]);
        let from = self.laid_out_from.expect("the loop has begun");
        let from = self.laid_out_from.expect("the loop has begun");
        let gone = || (stated().chain(not_had())).find(|link| !now.contains(link) && asked(link));
        let had = self.mods.len();
        let had: crate::hash::TextSet<Link> =
        let hashed = |words: String| crate::artifact::sha256(&[b"\xff", words.as_bytes()].concat());
        let hashes_stated = ahead.as_ref().and_then(|it| it.hashes_stated);
        let head = m.artifact.take().expect("just seen");
        let head = self.head();
        let header = alone.with_the_rest(&bytes)?;
        let header = crate::artifact::Header::parse(&bytes).expect("it differs in one line");
        let header = facts.header.clone();
        let header = super::tree::Header::of_cst(src, &toks, &cst);
        let header = tree::Header::of_cst(src, toks, cst);
        let headers = (self.tree.read().iter())
        let held = &mut self.mods[k].artifact;
        let held = front.were_held_together(here.map(|(_, m)| &*m.text.name), resolve);
        let held = self.artifact.as_ref().and_then(CachedFile::whole);
        let here = (self.mods.iter().enumerate()).filter(|(k, m)| {
        let hidden = (whole.as_ref())
        let home = |of: &'_ std::sync::Arc<str>| {
        let idle = self.named_by_idle_lines_alone(&header, &from, &unused, resolve);
        let idle = Self::idle_among(&header, &found, &facts.unused);
        let imported = (self.entry_edges.iter()).filter_map(|(_, _, r)| r.as_ref().ok().copied());
        let in_blocks = header.paths.iter().any(|it| it.block.is_some());
        let in_blocks = m.facts.header.paths.iter().any(|it| it.block.is_some());
        let is_a_text = |i: &usize| m.is_built() && self.mods[*i].text.plugin.is_none();
        let is_a_text = |j: usize| self.mods[j].text.plugin.is_none();
        let is_first = (in_part || m.at_its_second_place.get()) && lies_at(&first);
        let is_taken = |k: &&usize| taken.get(**k) == Some(&true);
        let is_unused = |path: &tree::UsePath| {
        let its_cache = cache.filter(|_| self.named.as_deref() != Some(name));
        let k = *(self.index.get(module)).filter(|_| !is_builtin_module(module))?;
        let k = *self.index.get(name)?;
        let k = again.unwrap_or(self.mods.len());
        let kept = (saying.and_then(KeptRefusals::read))
        let known = &self.entry_edges[written..];
        let known = match m.facts.paths_from {
        let last = moved.iter().fold(from, |last, &j| last.max(self.place[j]));
        let last_written = written().rev().take(by_paths.len());
        let late = |&j: &usize| self.mods[j].laid_out_at == u32::MAX;
        let late = |m: &DepModule| !m.came_late.is_empty() || m.laid_out_at == u32::MAX;
        let later = self.opened_when_asked_for(k);
        let lends_syntax =
        let libraries = libraries.map(|all| match all.iter().all(|it| at_the_top(&it)) {
        let libraries = resolve.may_begin_with(from);
        let libraries = resolve.may_begin_with(name);
        let library = antt_text::show::first_name(&m.text.name);
        let library = |module: &str| module.split('.').next().map(str::to_string);
        let lies_at = |at: &std::path::Path| std::fs::read(at).is_ok_and(|old| old == file);
        let line = crate::artifact::seal_of(file).map(<[u8]>::to_vec);
        let lines = found.chunk_by(|a, b| a.written == b.written);
        let lines = |m: &DepModule| m.edges[..m.written].iter().any(|it| closed(it).is_some());
        let link = Link::written(module);
        let link = self.link_to(module);
        let links = self.facts.imports_written.iter().map(|(link, _)| link);
        let listed = |(it, hash): (&str, Option<_>)| {
        let loaded = roots
        let look = tree::Look::of(&text, self.budget, resolve);
        let looked_at: Vec<String> = (saw.chain(axioms))
        let looked_up = |name| match item_named(globals, name) {
        let looks_further = !artifact.as_ref().is_some_and(stays)
        let lost = (moved.map(|(link, _)| link)).or_else(gone).or_else(barred);
        let lost = seen().find(|&i| !reached[i])?;
        let lower = m.is_part() || self.of_a_step(k);
        let lower = |b: &Below| b.may_hold(name) && !self.plain_below.contains(&b.dir);
        let m = &mut self.mods[k];
        let m = &mut self.mods[k];
        let m = &mut self.mods[k];
        let m = &mut self.mods[k];
        let m = &mut self.mods[k];
        let m = &mut self.mods[k];
        let m = &self.mods[j];
        let m = &self.mods[j];
        let m = &self.mods[k];
        let m = &self.mods[k];
        let m = &self.mods[k];
        let m = &self.mods[k];
        let m = &self.mods[k];
        let m = &self.mods[k];
        let m = &self.mods[k];
        let m = &self.mods[k];
        let m = &self.mods[k];
        let m = &self.mods[k];
        let m = &self.mods[k];
        let m = &self.mods[k];
        let m = &self.mods[k];
        let m = &self.mods[k];
        let m = &self.mods[k];
        let m = &self.mods[k];
        let m = &self.mods[k];
        let m = &self.mods[k];
        let may = (self.text.plugin.as_ref())
        let may = |of: &String| self.index.get(of).is_none_or(|&i| is_a_text(i));
        let may_come_late = self.file_that_may_come_late(name, artifact.as_ref());
        let means_another = head.asked().iter().find_map(|it| match it {
        let met = count().map(|m| first_name(&m.text.name));
        let mods: Vec<(&str, bool)> = (header.mods.iter().map(|m| (&*m.name, m.public))).collect();
        let mounted = mounts.written(module);
        let mounts = resolve.mounts(from);
        let mounts = self.tree.mod_lines().mounts_for(from, resolve);
        let mounts = self.tree.mod_lines().mounts_for(from, resolve);
        let mounts = self.tree.mod_lines().mounts_for(from, resolve);
        let moved = (m.edges[m.written..].iter())
        let moved = self.mods[k].idle != idle;
        let moved = |it: &CachedFile| !it.head().source_only() && it.head().reaches() != reaches;
        let moves = self.order[from..].iter().any(|&k| late(&self.mods[k]));
        let mut a = crate::scope::LoadedModules::default();
        let mut a_cycle = some_wait && self.dependencies_first(writers, from).1;
        let mut a_cycle: Option<Vec<usize>> = None;
        let mut all = covered.beside(own);
        let mut all = std::collections::BTreeMap::from_iter(met.iter().map(|it| (*it, None)));
        let mut all = Vec::from_iter(self.ranks.iter().flatten().zip(&self.mods));
        let mut all = Vec::new();
        let mut all: Set<usize> = to(false).filter(is_a_text).collect();
        let mut asked = 0;
        let mut behind_a_row = Vec::new();
        let mut beneath: Vec<std::sync::Arc<str>> = Vec::new();
        let mut changed = self.entry_begins[self.entry_begins_by_lines..] != natives[..];
        let mut exports = std::sync::Arc::new(self.supplied(k, exports, covered, done, session));
        let mut facts = SourceFacts::of(&look);
        let mut free = vec![true; self.mods.len()];
        let mut g = DepGraph::empty(opts);
        let mut g = DepGraph::empty(opts);
        let mut h = antt_text::hash::Sha256::new();
        let mut idle: crate::hash::TextSet<String> = Default::default();
        let mut index = ByName::new();
        let mut index = std::mem::take(&mut self.index);
        let mut index = std::mem::take(&mut self.index);
        let mut index = std::mem::take(&mut self.index);
        let mut it = self.made_under(opts);
        let mut item = |name| match last {
        let mut known = crate::hash::TextSet::from_iter(lines.map(|it| it[0].written.clone()));
        let mut known = vec![false; self.mods.len()];
        let mut last: Option<(&str, Whose)> = None;
        let mut lead_to = |g: &mut DepGraph, read: &[crate::scope::PathRead]| {
        let mut led_to = lead_to(self, &read);
        let mut led_to = match named.is_empty() {
        let mut left: Set<usize> = seen().collect();
        let mut left: Set<usize> = self.saw(k).filter(|&i| i != k).collect();
        let mut loaded: Vec<Mention<usize>> = match self.asker {
        let mut marks: Vec<(Link, bool)> = Vec::new();
        let mut mentioned = self.mentioned_among(&header, &named, &found, name, resolve);
        let mut met = self.met_for_opening.borrow_mut();
        let mut met = std::collections::BTreeSet::from_iter(met);
        let mut met = vec![usize::MAX; self.mods.len()];
        let mut met: crate::hash::TextSet<String> = Default::default();
        let mut met: Vec<usize> = from.into_iter().collect();
        let mut met_from: Vec<Option<usize>> = vec![None; self.mods.len()];
        let mut name_of: std::collections::BTreeMap<String, String> = (decls.iter())
        let mut new = Vec::from_iter(first..self.mods.len());
        let mut next: Vec<usize> = match self.index.get(from) {
        let mut not_carried: crate::hash::TextSet<String> = Default::default();
        let mut noted = self.over_a_part.borrow_mut();
        let mut of_this_one = (self.passed_over.iter()).filter(|(of, _)| all || *of == m.text.name);
        let mut out: Vec<(Link, Span, Result<(), WhyNot>)> = Vec::new();
        let mut out: Vec<(Link, Span, Result<(), WhyNot>)> = Vec::new();
        let mut place: crate::hash::TextMap<&str, usize> = Default::default();
        let mut places = vec![usize::MAX; self.mods.len()];
        let mut reached = Gathering::over(&self.heads);
        let mut reached = std::collections::BTreeSet::new();
        let mut reached = vec![false; self.mods.len()];
        let mut reached: Option<Vec<usize>> = None;
        let mut reached: Vec<usize> = reached.into_iter().collect();
        let mut read = read;
        let mut shown = std::collections::BTreeMap::new();
        let mut sought: Set<usize> = (self.under(&prefix))
        let mut source = match mounts.first_names() {
        let mut stack = Way::default();
        let mut stack = Way::default();
        let mut stack = Way::default();
        let mut stated: Vec<usize> = (0..marks.len()).collect();
        let mut tail = self.order.split_off(self.admitted_upto);
        let mut taken: std::collections::BTreeSet<String> = Default::default();
        let mut todo = vec![from];
        let mut todo = vec![k];
        let mut todo: Vec<String> = own.shows.iter().cloned().collect();
        let mut todo: Vec<usize> = self.imports(k).collect();
        let mut todo: Vec<usize> = steps.collect();
        let mut wanted = Vec::new();
        let mut way = vec![to];
        let mut writers: Vec<usize> = loaded.iter().filter_map(|m| m.from).collect();
        let name = &*text.name;
        let name = &self.mods[k].text.name;
        let name = resolve.resolve_or_why(from, import)?;
        let name = self.mods[j].text.name.clone();
        let named = (imports.iter())
        let named = match as_written {
        let named = match resolve.resolve_or_why(Some(from), import) {
        let named = resolve.resolve(Some(from), module);
        let named = self.named.as_ref().and_then(|it| self.index.get(it));
        let named = tree::UsePath::all_read_as_paths(&text.src, &facts.paths);
        let named = tree::UsePath::all_read_as_paths(src, read);
        let named = |j: usize| self.mods[j].node.get().ok_or(&*self.mods[j].text.name);
        let names_an_extension = |m: &&ModuleReport| {
        let natives = built_in_taken_out(&mut led_to);
        let natives = built_in_taken_out(&mut led_to);
        let natives = native_modules(natives);
        let no_facts = SourceFacts::default();
        let no_place = self.tree.has_no_place(name, resolve);
        let no_stack = |budget: antt_terms::StackBudget| {
        let node = self
        let nodes = std::sync::Arc::clone(nodes);
        let none = format!(
        let not_had = || head.not_had().iter().map(|it| Link::read(it));
        let not_late = |d: &usize| n < self.written || !self.came_late.contains(d);
        let not_shown = (whole.as_ref())
        let now = std::time::Instant::now();
        let now: crate::hash::TextSet<(&str, &str)> = written().collect();
        let number = |name: &str| self.heads.number(name).expect("numbered above");
        let numbers = reached.done();
        let numbers: Vec<u32> = (self.mods.iter().map(|m| all.number(&m.text.name))).collect();
        let of = libraries.as_ref().map(|it| it.as_ptr() as usize);
        let of = |on: SpentOn| {
        let of_this_text = |h: &crate::artifact::Head<'_>| {
        let of_use = |old: &CachedFile| {
        let order = self.dependencies_first([k], 0).0.into_iter().enumerate();
        let others = denoted.filter(|of| of.as_ref() != Some(&self.mods[j].text.name));
        let others = self.order[from..=last].iter();
        let outside = (front.of_the_steps()).filter(|it| !held && !index.contains_key(*it));
        let outside: Vec<String> = outside.map(str::to_string).collect();
        let own = cached_at.as_ref().is_some_and(|at| !at.lies_below());
        let own = mounts.own_libraries();
        let own = Self::own_items(since, k, globals);
        let own = Self::rows_passed_on(exports, (!blocks.is_empty(), false), session);
        let own = |module: &str| antt_text::show::first_name(module) == library;
        let part = self.tree.stands_as_a_part(name);
        let parts = (&self.nodes, &self.mods[..], &self.tree);
        let parts: Vec<&str> = parts.iter().map(|&j| &*self.mods[j].text.name).collect();
        let passes_on = (exports.names.not_on_a_shelf())
        let path = match self.no_use_line_brings(a, from, resolve) {
        let path = mounts.written(&path).into_owned();
        let paths = paths.filter_map(|(_, _, to)| to.as_ref().ok().copied());
        let paths = self.edges[self.written..].iter();
        let paths: Vec<(&str, usize, bool)> = (header.paths.iter())
        let place = (self.has_second_places).then(|| ReadFrom::second_place(cache, name))?;
        let place = m.place(cache);
        let plain = |it: &str| !own.contains(it) && antt_text::atoms::canonical(it) == it;
        let plugins = resolve.plugins();
        let prefix = format!("{name}.");
        let private = format!(
        let private_to = (self.tree.private_to(module)).or(shut.then_some(&**module));
        let project = (resolve.project()).map(|(project, _)| (project, resolve.plugins()));
        let public = (whole.filter(|_| !hidden))
        let reached = (!left.is_empty()).then(|| self.reaches(k))?;
        let reached_from = |mut todo: Vec<usize>| {
        let retires = file.is_some_and(|it| retires_a_file_that_failed_to_load(it.head()));
        let retires = |file: &CachedFile| retires_a_file_that_failed_to_load(file.head());
        let row = |g: GlobalId| {
        let saw = (below.iter().flat_map(|h| h.saw()).map(|line| &line.module))
        let saying = (self.front.as_ref()).and_then(|it| it.0.refusals_of(name));
        let scanned = super::tree::Header::scanned(src, antt_terms::StackBudget::UNLIMITED);
        let second = (cache.filter(|_| looks_further && own))
        let seen = self.view_opened(tree);
        let seen = || {
        let shut = m.is_part() && content.is_some_and(crate::carried::shows_nothing);
        let so = self.over_parts
        let Some((mut front, unread)) = self.front.take_if(|_| self.over_parts) else {
        let Some(bytes) = written else { return false };
        let Some(late) = self.to_open_late(j, cache, rank, denoted.is_some()) else {
        let Some(module) = &link.behind else {
        let Some(named) = named else {
        let some_wait = (loaded.iter()).any(|m| matches!(m.to, Ok(d) if !self.mods[d].turn_over));
        let sorted = &self.index.sorted;
        let source_hash =
        let src = "use A\npub mod X\nuse B.{c, D.{e as f, G.h}, syntax ⟦◌⟧}\nunfoldable pub use I.j\nmod Y\n\
        let stack = opts.limits.stack;
        let stated = (text.plugin.as_ref()).and_then(|s| s.built.clone());
        let stated = || (head.imports_written().into_iter().flatten()).map(|it| Link::read(it));
        let stating = may_come_late.as_ref().or(artifact.as_ref());
        let stays = |file: &CachedFile| {
        let steps = (0..free.len()).filter(|&k| self.mods[k].is_part() || self.is_hashed(k));
        let sum = below::mark_of(file).filter(|_| self.goes_by_the_record);
        let sum = file.and_then(|file| below::mark_of(file.bytes()));
        let text = ModuleText {
        let texts = count().filter(|m| !m.is_part());
        let texts = resolve.kept().map(|kept| kept.lent());
        let texts = texts.map(|m| (&*m.text.name, Some(m.text.source_hash())));
        let then: crate::hash::TextSet<(&str, &str)> = stated().collect();
        let there: crate::hash::TextSet<Link> =
        let tie = all.windows(2).find(|it| *it[0].0 > 0 && it[0].0 == it[1].0);
        let to = |by_a_line: bool| {
        let too = match hidden {
        let visited = self.visit_named(name, &mut index, &mut Way::default(), resolve, cache);
        let waited = self.sets_to_come.borrow_mut().remove(&k);
        let wanted = (stopped.message.found().iter()).find_map(|part| match part {
        let wanted = |g: &DepGraph, all: &[String]| {
        let was = self.mods[k].facts.header.clone();
        let was_in_order = self.in_order == (first_new, self.dropped.len());
        let whole = (resolve.named_whole(module))
        let whole = (self.index.get(module))
        let whole = done.get(k)?.as_ref()?.as_ref().ok()?;
        let whole = self.done.get(k)?.as_ref()?.as_ref().ok()?.clone();
        let whole = self.mods[k].artifact.as_ref().and_then(CachedFile::whole);
        let why = match resolve.resolve(Some(from), module) {
        let why = |to: Result<&usize, &WhyNot>| match to {
        let writers = before.iter().map(|it| it.0);
        let written = crate::names::shown(&mounted);
        let written = imports.len();
        let written = || m.facts.imports_written.iter().map(|(link, _)| link.lent());
        link
        link
        link: &Link,
        loader.open_late(table, j, late);
        loader: &mut crate::by_need::Loader,
        loader: &mut crate::by_need::Loader,
        loop {
        lost.map(|(_, it)| format!("module {it}, which the text names by a path, has come or gone"))
        lower.ok().filter(|file| file.head().part().is_none())
        m.artifact = Some(CachedFile::Whole(bytes, header.into()));
        m.came_late.clear();
        m.edges.retain(|(name, _, to)| {
        m.facts.begins.extend(natives);
        m.facts.begins.truncate(begins_by_lines);
        m.facts.begins.truncate(begins_by_lines);
        m.facts.imports_written.truncate(lines);
        m.facts.imports_written.truncate(lines);
        m.facts.unused = unused_by_its_file(Some(&file), false, &m.source_hash, &m.text, resolve);
        m.for_its_turn.take();
        m.node.set(Some(self.nodes.keep_by_numbers(
        m.over_files.set(over);
        match &self.facts.paths_from {
        match &self.unread {
        match head.with_the_rest(path) {
        match head_alone {
        match look.ok().and_then(|it| it.header.ok()) {
        match self {
        match self {
        match self {
        match self {
        match self.at_its_second_place.get() {
        match self.edges.get(n) {
        match self.over_parts && self.is_hashed(k) {
        match self.tree.out_of_reach(&named, from, resolve) {
        match self.tree.unlisted(&named, true, resolve) {
        match self.views.held().outside.get_mut(&self.mods[k].text.name) {
        match Some(&self.mods[k]).filter(|m| m.is_part())?.file()? {
        match table.whose(item) {
        match tree.has_no_child(&self.text.name) {
        match tree::Header::scanned(src, stack) {
        match wanted.filter(|module| self.is_not_at_hand(module)) {
        mentioned: &[tree::UsePath],
        mentioned: &[tree::UsePath],
        met.resize(self.mods.len(), false);
        met_from[from] = Some(from);
        met_from[to]?;
        modules: &[ModuleReport],
        mounts: Option<&antt_text::show::Mounts>,
        moved
        moved.extend(others.filter(|&&j| self.place[j] != usize::MAX));
        moved.iter().for_each(|&j| self.place[j] = usize::MAX);
        moves
        mut exports: crate::scope::ModuleExports,
        name: &str,
        name: &str,
        name: &str,
        name: &str,
        named.is_ok_and(|it| self.tree.out_of_a_texts_reach(&it, from, resolve).is_none())
        named: impl Fn(&str) -> bool,
        natives: antt_terms::native::NativeSet,
        new.sort_by_key(|&k| &self.mods[k].text.name);
        no_place.map(WhyNot::whole).map_or(Ok(()), Err)?;
        None
        noted.extend(so.then_some(k));
        of_this_one.next().map(|(_, why)| why)
        oi: usize,
        oi: usize,
        Ok(CachedFile::Whole(bytes, Box::new(header)))
        Ok(k)
        Ok(self.whole().expect("not left unopened, so read whole"))
        opts.carry.is_some() && self.imports(k).any(|i| self.mods[i].bytes_alone.get())
        opts: &CheckOptions,
        opts: &CheckOptions,
        opts: &CheckOptions,
        order.for_each(|(at, j)| places[j] = at);
        others.map(|of| of.filter(may)).collect()
        out
        over
        own.defs(globals).next().is_some()
        own: Option<&Own>,
        parse: impl FnOnce(&str) -> Result<(Tokens, Cst), ElabError>,
        parse_module(src, token::Guests::NONE)
        parts: &[usize],
        passes_on
        path: &std::path::Path,
        place: &ReadFrom,
        place: &ReadFrom,
        places
        rank: u64,
        rank: u64,
        reached
        reached
        reached.one(number("Prim"));
        reached.sort_by(|a, b| self.mods[*a].text.name.cmp(&self.mods[*b].text.name));
        reached: &[usize],
        reached: &mut Option<Vec<usize>>,
        Reached::new(std::sync::Arc::clone(&self.heads), numbers)
        reaches: &[String],
        reaches: &[String],
        read: &[crate::scope::PathRead],
        read: Vec<crate::scope::PathRead>,
        reads: &[crate::records::Read],
        refused: &mut crate::hash::TextSet<String>,
        reports: &mut [ModuleReport],
        resolve: &mut Resolve<'_>,
        resolve: &mut Resolve<'_>,
        resolve: &mut Resolve<'_>,
        resolve: &mut Resolve<'_>,
        resolve: &mut Resolve<'_>,
        resolve: &mut Resolve<'_>,
        resolve: &mut Resolve<'_>,
        resolve: &mut Resolve<'_>,
        resolve: &mut Resolve<'_>,
        resolve: &mut Resolve<'_>,
        resolve: &mut Resolve<'_>,
        resolve: &mut Resolve<'_>,
        resolve: &mut Resolve<'_>,
        resolve: &mut Resolve<'_>,
        resolve: &mut Resolve<'_>,
        resolve: &mut Resolve<'_>,
        resolve: &mut Resolve<'_>,
        resolve: &mut Resolve<'_>,
        resolve: &mut Resolve<'_>,
        resolve: &mut Resolve<'_>,
        resolve: &mut Resolve<'_>,
        resolve: &mut Resolve<'_>,
        resolve: &mut Resolve<'_>,
        resolve: &mut Resolve<'_>,
        resolve: &mut Resolve<'_>,
        resolve: &mut Resolve<'_>,
        resolve: &mut Resolve<'_>,
        resolve: &mut Resolve<'_>,
        resolve: &mut Resolve<'_>,
        resolve: &mut Resolve<'_>,
        resolve: &mut Resolve<'_>,
        resolve: &mut Resolve<'_>,
        resolve: &mut Resolve<'_>,
        resolve: &mut Resolve<'_>,
        resolve: &mut Resolve<'_>,
        resolve: &mut Resolve<'_>,
        resolve: &mut Resolve<'_>,
        roots: &[String],
        roots: impl IntoIterator<Item = usize>,
        rows: &crate::incr::NameIndex,
        rows_wait: bool,
        self.add_edges(begins, entry, resolve, cache);
        self.add_edges(named, entry, resolve, cache);
        self.admitted_upto
        self.admitted_upto += self.order[from..].iter().take_while(is_taken).count();
        self.admitted_upto = oi;
        self.admitted_upto = self.order.len();
        self.again = Some(k);
        self.all[next as usize].1 += 1;
        self.all[self.on as usize].0 += now - self.since;
        self.artifact.is_some()
        self.artifact_found() && self.cached_at.as_ref().is_some_and(ReadFrom::lies_below)
        self.asker = None;
        self.asker = Some(k);
        self.available_from(&self.entry_edges, entry, done, builtins)
        self.available_from(&self.mods[k].edges, &self.mods[k].text.name, done, builtins)
        self.back_to_entry = back_to_entry;
        self.back_to_entry = false;
        self.below = below.clone();
        self.came_late.splice(..0, early);
        self.comes_next(k);
        self.dropped.extend(Vec::from_iter(self.imports(k)));
        self.dropped.truncate(dropped);
        self.entry = Some(entry.to_string());
        self.entry_begins = marks;
        self.entry_begins.extend(natives);
        self.entry_begins.truncate(self.entry_begins_by_lines);
        self.entry_begins_by_lines = marks.len();
        self.entry_edges.clear();
        self.entry_edges.retain(|(name, _, to)| {
        self.entry_edges.truncate(entrys);
        self.entry_written = self.entry_edges.len();
        self.export_hash = Default::default();
        self.file_states_a_refusal()
        self.for_visits.iter().for_each(fetched::ForVisits::forgets);
        self.has_second_places = !self.allow_holes && !carries;
        self.hashed.insert(name, k);
        self.hashed.remove(name);
        self.heads_written.take();
        self.home_of(name, imported)
        self.in_order = (self.mods.len(), self.dropped.len());
        self.in_order = (self.mods.len(), self.dropped.len());
        self.in_order.0 = self.mods.len();
        self.index = index;
        self.index = index;
        self.index = index;
        self.index = index;
        self.index.get(&axiom.module).is_some_and(|&j| {
        self.keep_a_node_with(k, Self::passed_on(exports, covered, session));
        self.kept.is_none()
        self.kept_whole.borrow_mut().remove(&k);
        self.laid_out_from = None;
        self.laid_out_from = None;
        self.laid_out_from = Some(self.admitted_upto);
        self.let_go_till_its_turn(k);
        self.links.insert(module.to_string(), link.clone());
        self.mentioned_among(header, mentioned, &found, from, resolve)
        self.mods.push(DepModule {
        self.mods.push(DepModule {
        self.mods[j].view_opened(&self.tree)
        self.mods[k].edges.reserve_exact(begins.len());
        self.mods[k].has_a_path_that_failed_as_a_cycle()
        self.mods[k].heads = Some(numbers.clone());
        self.mods[k].idle = idle;
        self.mods[k].written = self.mods[k].edges.len();
        self.names.push(name.to_string());
        self.nodes.forget(name);
        self.not_at_hand = resolve.plugins().absent().iter().cloned().collect();
        self.note_its_marker(k);
        self.note_its_marker(k);
        self.note_the_sum(k, file);
        self.now_on(SpentOn::Choosing);
        self.of_a_step(k)
        self.order.push(k);
        self.order_made_anew = true;
        self.outside.take();
        self.over_a_part.get_mut().remove(&k);
        self.over_parts = !self.tree.below.is_empty() && (carries || !self.not_at_hand.is_empty());
        self.passes = crate::passes::Tables::new(&opts.passes, project)
        self.place.resize(self.mods.len(), usize::MAX);
        self.place[k] = self.order.len();
        self.places.get(name).copied()
        self.places.insert(name.to_string(), self.names.len());
        self.plain_below = below.plain();
        self.put_in_order();
        self.put_in_order();
        self.put_in_order();
        self.reach_pieces.take();
        self.sets_to_come.take();
        self.settle_the_idle_lines(k, resolve);
        self.settle_the_mentions(entry.as_deref(), &mut index, &mut stack, resolve, cache);
        self.settle_the_mentions(None, &mut index, &mut stack, resolve, cache);
        self.settle_the_mentions(None, index, stack, resolve, cache);
        self.settle_the_mentions(Some(entry), &mut index, &mut stack, resolve, cache);
        self.settle_the_mentions_late(end, resolve, cache);
        self.settle_the_mentions_late(from, resolve, cache);
        self.settle_the_mentions_late(oi, resolve, cache);
        self.settle_the_mentions_late(self.admitted_upto, resolve, cache);
        self.settle_the_mentions_late(self.order.len(), resolve, cache);
        self.shown.take();
        self.shown_through.insert(String::new(), todo.clone());
        self.some_waited |= some_wait;
        self.sorted.insert(name.clone(), k);
        self.sorted.remove(name);
        self.stated = Default::default();
        self.stated = Default::default();
        self.stated.libraries.extend(of.zip(libraries));
        self.stopped_by_its_text.remove(&k);
        self.stopped_for.set(NotTheTexts::of(stopped));
        self.stopped_for.set(NotTheTexts::of(stopped));
        self.sums.borrow_mut().extend(sum.map(|it| (k, it)));
        self.sums.take();
        self.take_in_lower([also, fetched], &mut index, &mut stack, resolve, cache);
        self.take_in_order(&loaded, false);
        self.text.is_built()
        self.tree
        self.tree.below = cache.map_or_else(Lower::default, |_| below.clone());
        self.tree.forget_texts();
        self.tree.forget_texts();
        self.tree.forget_texts();
        self.tree.is_told(&[]);
        self.tree.keep_the_lines_alone();
        self.tree.lines_above_the_mounted(resolve);
        self.tree.read_the_lines_down_to(name, resolve);
        self.tree.read_the_lines_down_to(name, resolve);
        self.unread.as_ref().is_some_and(|it| it.filled)
        self.unread.is_none() && (self.artifact.as_ref()).is_none_or(|it| it.head().source_only())
        self.views.set_down(k, &exports);
        self.visit_named(&name, index, stack, resolve, cache)
        self.visit_named(&whole, index, stack, resolve, cache)
        self.whole.set((m + 1, i + items, n + nodes));
        self.with_markers.extend(retires.then_some(k));
        Self::begun_among(&self.tree.find_all(header, from, resolve))
        Self::idle_among(header, &found, unused)
        Self::reached_around(parts, from, edges, resolve).with_afar(self.passes.clone())
        session: (&Table, &Globals),
        session: (&Table, &Globals),
        session: (&Table, &Globals),
        session: (&Table, &Globals),
        so
        Some(&self.mods[lost].text.name)
        Some(crate::by_need::Late {
        Some(crate::elab::reached::Reached::new(heads, its).sorted())
        Some(match a.behind_package {
        Some(NoUseLine {
        Some(self.0.get(&k)?[usize::from(seen == crate::artifact::Seen::Whole)])
        Some(self.view(k, whole, ""))
        Some(way)
        source: String,
        SourceFacts {
        src: &str,
        src: &str,
        src: std::sync::Arc<str>,
        stack.check_thread();
        stack.pop();
        stack.pop();
        stack.push(entry);
        stack.push(name);
        stack.push(name);
        stack: &mut Way,
        stack: &mut Way,
        stack: &mut Way,
        stack: &mut Way,
        stack: &mut Way,
        stack: &mut Way,
        stack: &mut Way,
        standing: &crate::hash::TextSet<String>,
        stated.sort_by_key(|&at| &marks[at].0);
        std::sync::Arc::clone(
        stopped: &ElabError,
        stopped: ElabError,
        table: &mut Table,
        table: &mut Table,
        table: &Table,
        tail.into_iter().for_each(|k| self.comes_next(k));
        taken: &[bool],
        tells: bool,
        text: &ModuleText,
        texts: bool,
        tie.map_or(Ok(()), |it| {
        TimeSpent {
        to(true).for_each(|i| _ = all.remove(&i));
        todo.extend((0..free.len()).filter(|&k| beneath(k)[0]));
        todo.extend(own.shows_if_filed.iter().cloned());
        toks: &Tokens,
        toks: &Tokens,
        tree: &tree::Tree,
        true
        true
        true
        true
        true
        unread.parts = unread.at.is_none().then(|| self.tree.is_a_part(name));
        unused: &[Span],
        unused: &[Span],
        use antt_text::show::first_name;
        use antt_text::show::Gives;
        use crate::artifact::Seen;
        use crate::carried::Shows;
        use crate::elab::around::Around;
        use crate::elab::around::of_a_block;
        use crate::elab::reached::{Gathering, Reached};
        use crate::message::{Part, StoppedBy};
        use crate::records::ReadKind;
        use std::ops::Bound::{Included, Unbounded};
        viewer: &str,
        viewer: &str,
        visited.is_ok()
        wanted
        wanted(self, &todo);
        wanted.dedup();
        wanted.extend(at_once.into_iter().flatten().filter(|i| loader.is_late(*i)));
        wanted.sort_unstable_by_key(|j| loader.place(*j));
        way.reverse();
        what(self.for_its_turn.borrow_mut().as_mut()?)
        what: impl FnOnce(&mut fetched::WithTheFile) -> Option<T>,
        while !sought.is_empty() {
        while (mounts.iter()).any(|it| met.contains(&*it.1) && met.insert(first_name(&it.0))) {}
        while let Some(&j) = near.get(at).filter(|_| !left.is_empty()) {
        while let Some(&j) = near.get(at).filter(|_| !left.is_empty()) {
        while let Some(before) = met_from[way[way.len() - 1]].filter(|_| way[way.len() - 1] != from)
        while let Some(i) = todo.pop() {
        while let Some(j) = todo.pop() {
        while let Some(k) = next.pop() {
        while let Some(k) = roots.pop() {
        while let Some(k) = todo.pop() {
        while let Some(k) = todo.pop() {
        while let Some(k) = todo.pop().filter(|&k| k != to) {
        while let Some(name) = todo.pop() {
        whole.is_some_and(|(bytes, header)| header.names_modules_as(bytes, named))
        whole: &std::sync::Arc<crate::scope::ModuleExports>,
        writers.dedup();
        {
        {
        {
        {
        {
        {
        {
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
        } else if exports.whole && !m.lacks_its_text() && !exports.has_late_rows() {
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
    "a part of the module lies where the module's own checked file belongs";
    #[allow(clippy::type_complexity)]
    #[allow(clippy::type_complexity)]
    #[default]
    #[expect(clippy::disallowed_fields, reason = "as below")]
    #[test]
    (
    )
    ) -> (DepGraph, Vec<Result<usize, WhyNot>>) {
    ) -> (Vec<(Link, Span, Result<(), WhyNot>)>, Vec<(Link, bool)>) {
    ) -> (Vec<(Link, Span, Result<(), WhyNot>)>, Vec<(Link, bool)>) {
    ) -> (Vec<Option<usize>>, bool) {
    ) -> (Vec<usize>, bool) {
    ) -> [bool; 2] {
    ) -> bool {
    ) -> bool {
    ) -> bool {
    ) -> bool {
    ) -> bool {
    ) -> bool {
    ) -> bool {
    ) -> crate::artifact::Own {
    ) -> crate::by_need::LatePart {
    ) -> crate::elab::around::Around {
    ) -> crate::elab::around::Around {
    ) -> crate::hash::TextSet<String> {
    ) -> crate::hash::TextSet<String> {
    ) -> crate::interface::Texts {
    ) -> crate::scope::LoadedModules {
    ) -> crate::scope::LoadedModules {
    ) -> crate::scope::LoadedModules {
    ) -> crate::scope::ModuleExports {
    ) -> DepGraph {
    ) -> ElabError {
    ) -> Option<(ReadFrom, CachedFile)> {
    ) -> Option<(String, String)> {
    ) -> Option<crate::artifact::Seen> {
    ) -> Option<crate::by_need::Late> {
    ) -> Option<NoUseLine> {
    ) -> Option<std::sync::Arc<crate::scope::ModuleExports>> {
    ) -> Option<String> {
    ) -> Option<String> {
    ) -> Option<T> {
    ) -> Result<(), String> {
    ) -> Result<(), WhyNot> {
    ) -> Result<(Vec<u8>, crate::artifact::Header), String> {
    ) -> Result<CachedFile, Result<String, std::io::Error>> {
    ) -> Result<T, WhyNot> {
    ) -> Result<usize, WhyNot> {
    ) -> Result<usize, WhyNot> {
    ) -> Result<usize, WhyNot> {
    ) -> std::io::Result<bool> {
    ) -> std::sync::Arc<crate::scope::ModuleExports> {
    ) -> String {
    ) -> usize {
    ) -> usize {
    ) -> Vec<(Link, Span, Result<(), WhyNot>)> {
    ) -> Vec<(Link, Span, Result<(), WhyNot>)> {
    ) -> Vec<crate::elab::around::Row> {
    ) -> Vec<crate::elab::around::Row> {
    ) -> Vec<String> {
    ) -> Vec<usize> {
    ) -> Whose {
    ) {
    ) {
    ) {
    ) {
    ) {
    ) {
    ) {
    ) {
    ) {
    ) {
    ) {
    ) {
    ) {
    ) {
    ) {
    ) {
    ) {
    ///
    ///
    ///
    ///
    ///   a cycle.
    ///   is still reached through another.
    ///   order again, dependencies first ([`DepGraph::settle_the_mentions`]). So `k` may no longer stand at `oi`: it waits.
    /// ([`CheckOptions::cache_below`]). Without a cache nothing is read from them.
    /// ([`crate::artifact::Stated::refused`]).
    /// ([`crate::elab::around::Around`]). `edges`: its edges. The loop is done with each module that they lead to. It takes time by the number of the
    /// ([`crate::elab::around::Node`]). It is called for a module after all that it imports.
    /// ([`crate::plugin::BuiltModule::reads`]): the beginning of its path that the loader found, and whether that is refused. The loader works it out anew in every run, before any
    /// ([`DepGraph::mentioned_in`])
    /// ([`DepGraph::settle_the_mentions_late`]). No `use` line is refused as a cycle for a mention's sake: each mentioned module is loaded as a
    /// ([`entry::Entry::open_what_is_shut`]).
    /// ([`Modules::resolve`]: two spellings of one module meet here), and everything it imports;
    /// ([`PathsFrom::ItsFile`]) on the way of a failed mention that has no other way; empty if each failure has a way without such edges. Without `asks` none fails.
    /// ([`read_by_names_alone`]). `read`: the dotted names that were read as paths. From here on the module's edges past its `use` lines are those that
    /// ([`Self::passes_on`]). Else the lines are taken
    /// ([`tree::Found::public`])
    /// (`shown`) until [`DepGraph::let_go_of_the_list`] lets it go, and for a loaded one [`DepModule::shown_by_file`] reads
    /// (session/entry.rs).
    /// - `imports-written` has it, and no name leads to it any more. Its library was taken off the dependencies that the file's library declares, say, and
    /// - `imports-written` has the module, and the edge for the path fails now. `pub` was taken off a `mod` line on the way, say; or the edge would close
    /// - A `use` line leads to it now and fails there, while other leaves keep the set of imports as it was. A private child came on its way, say.
    /// - A module that a name leads to and no edge is loaded now, with all that its own lines reach, and what has not had its turn is put in
    /// - A name leads to it and fails there, now or then, and at the other time did not lead to it. A private child `d` came beside a definition, or went: `M.d.x` was, or is now, a field.
    /// - A name leads to it now, and `imports-written` lacks it. A library was added, say, and a path that a plug-in saw refused is now read.
    /// - A native extension's module is no file: it goes with what the header begins with ([`built_in_taken_out`]).
    /// - An edge that no name leads to is dropped. It came from a checked file that has not held, or from an earlier reading in the same turn.
    /// [`Behind`] for `edges`, the `use` lines of a file of this graph with what they lead to. A stop counts whether it
    /// [`CachedFile::rest_read`] for whoever gives the head up for the whole: what was parsed of the head is kept, and its lines are not parsed again.
    /// [`check_library`]): there is no entry file, every root is a module like any other, loaded
    /// [`crate::carried`]'s rule. It is asked ONCE in the turn of a module that is read, by the loop. With the value in hand the judge skips what the file read of
    /// [`crate::plugin::Plugin::build`] may name wherever the syntax is used: none, if the module keeps its imports.
    /// [`DepGraph::add_entry`] for an entry whose import lines are given as data (each module's
    /// [`DepGraph::begun_with`], given what [`tree::Tree::find_all`] found for the header, path by path.
    /// [`DepGraph::go_by_the_paths_read`] for the entry file, the module `entry`, whose text is `src` and whose header is `header`. The loop has come
    /// [`DepGraph::go_by_the_paths_read`].
    /// [`DepGraph::imports`], less those that only the module's checked file states ([`PathsFrom::ItsFile`]).
    /// [`DepGraph::leave_unopened`]; then of each cached file the head alone is held to its digest here.
    /// [`DepGraph::link_to`] a name that many modules share.
    /// [`DepGraph::lost_mention`] reads them to know where the names led.)
    /// [`DepGraph::mentioned_in`], given what [`tree::Tree::find_all`] found for `header`, path by path. Call it before another header is walked: the
    /// [`DepGraph::named_by_idle_lines_alone`], given what [`tree::Tree::find_all`] found for `header`, path by path.
    /// [`DepGraph::put_in_order`], where the order was right until the module `k` got edges and the modules from `first_new` on entered: what `k` reaches and stands behind it
    /// [`DepGraph::settle_the_mentions`] while the checking loop runs: it stands at place `oi` of the order, and what stands before that has had its turn.
    /// [`DepGraph::visit_named`] of a module that is not read.
    /// [`DepGraph::visit`] of the module `name`, a name that `resolve` has given out ([`Modules::resolve`], [`Modules::named_whole`]).
    /// [`DepGraph::visit`] of the module to which `link` leads from the module `from`. Behind a row nobody wrote its name.
    /// [`DepModule::hashes_stated`], if it will be asked
    /// [`DepModule::heads`], by name.
    /// [`DepModule::stopped_by`] where `stopped` says in words that an import cannot be had. `below`: of that import, if its own check had stopped.
    /// [`LibraryChecked::cached_with_natives`] among `modules`. `standing`: those that the record of what was judged says so of.
    /// [`Link::written`], made once for all the importers of `module`.
    /// [`ModuleReport::checked_file_at`].
    /// [`refresh_reaches`] for the file of module `k`, which is left unopened: the graph goes on with the file that lies at `path`. Says whether it was written.
    /// [`Self::around`] without the tables: it knows the modules that `from` reaches.
    /// [`Self::home_of`] the entry file, the module `name`.
    /// [`Self::keep_a_node`] of the module `k`, with the rows given: those of its table, or, of a module that is left unopened, those that its
    /// [`Self::whole`], with the clusters of a part that were left in its archive.
    /// [`standing::Front::held_over`] of module `k`'s cached file, which is read whole, and the modules `parts`.
    /// `entry`.
    /// `Err` if the module `from` may not name the module `import`, which a host hands over whole, as data: an import that a
    /// `Err` if the root `name` ([`DepGraph::load_roots`]) is no module because no chain of `mod` lines leads to it: a module
    /// `Err` if two modules have one number ([`UnfoldRanks`]): then the schedule has ordered their definitions. And if one has the greatest height: it may stand below its import.
    /// `Err` when it names nothing importable, cannot be had, or importing it here would close a
    /// `Err`: why the module may not be named from there, or could not be loaded. `Ok`: nothing yet, or the module once it is loaded
    /// `from` is held to. The help makes them from definitions' whole names, where nothing knows the tree of modules or a module's
    /// `its_imports`: whether `k` itself wants tables.
    /// `mod` line is marked `pub` ([`tree::Found::public`]).
    /// `None`: no such path is to be had. So for a built-in module. Or the session cannot tell: the module's table is not at hand.
    /// `None`: the unopened module `j` is not opened late. It is a text that lends syntax; or its table leads to other modules' tables, unless those are
    /// `pub` rows.
    /// `read`. `None` unless the check could hold a part, `read` is a marker that retires a file which failed to load, and a lower step states a
    /// `roots` and what they reach, dependencies first, but for what stands before the place `from` in the order; and whether some edge among them closes a cycle.
    /// `source`, the hash that stands for the source of the module `from`, whose header is `header`, with what each leaf that is stated for its terms leads to
    /// `stopped`, which ended the check of the module `k` from its source. If the module is a lower step's, and a line of it was refused for what it names in a library that is not at hand, the
    /// `texts` ([`DepGraph::texts_denoted_by`]).
    /// `use` lines followed even if the rest does not parse; one whose header cannot be read has none.
    /// a `pub use` line passes on a module whose `mod` line is not `pub`
    /// A definition of a cached module that has not entered the kernel, or is entering, is that module's all the same.
    /// a module that came as a part ([`SoFar::not_asked`]); the same value goes to the loader, which makes the hash again and refuses the
    /// A module with a line that has failed as a cycle, in a check whose roots were not all taken in at first. Which line of a cycle fails goes by the order of the roots.
    /// a part, which the graph shares with its tree
    /// A reading of the text in this run; or a part, a lower step's file, or a file whose refusals are kept; or nothing has been said yet.
    /// A row that is not `pub` is seen at and below the module alone. So where the module's text has no `mod` line, only the spellings that have a `pub` row
    /// A way from the module `from` to `to` over the edges, or, if `known`, over those of [`DepGraph::known_imports`]: both ends in it, each module before one that it imports. Of several
    /// All have had their turns. If some module got an edge late, or entered late, their order is made once more from where it was laid out, since what had passed by then went by the schedule.
    /// and the leaves that nothing uses, the visit has taken already: [`DepGraph::file_that_may_come_late`].)
    /// another head, or does not parse.
    /// are kept, each with all its rows: most modules have no such line, and nearly all of their rows are those of their own `use` lines, which would fill
    /// as written, once, in source order, with the place of the first path that begins with it, and why it cannot
    /// at a module's turn may be another's: `crate::by_need`.)
    /// be called when the checking loop has ended.
    /// be named if it cannot. The built-in modules are among them. Beside it, for each: as written, and whether its
    /// becomes an edge unless the module that it names reaches the one that it stands in, over the `use` lines and the mentions taken
    /// before it. (The entry's are all taken: nothing of the graph has an edge to it. So of two files that mention each other, which one
    /// begins with the module is among `unused`, the places of the leaves that nothing uses, in the order of the text.
    /// both the module and the definition are out of reach, it says both, so that the second is not news at the next check. A
    /// built-in module is no node of the graph, and nothing is said of its definitions.
    /// built-in module's is kept in that form.
    /// by library and link: the module it led to, and the length of the name of the module to which that is private (0: none)
    /// By module: its place in the order of a graph that has the root `k` alone.
    /// By module: whether it is no part and no hashed file ([`Self::stated`]), and none of those imports it or looked at it, through whatever modules.
    /// can pass it on
    /// checked file is judged. So the module's checked file goes when a leaf comes to lead elsewhere, or to be refused. A module that states no leaf adds nothing for them.
    /// checked file keeps ([`crate::artifact::Stated::passes`]).
    /// cycle. Modules are indexed, stacked and reported by name.
    /// directory, in a check that holds no part.
    /// each list that [`Modules::may_begin_with`] gave: its address stands for a library
    /// edges.
    /// ended the module in this call of the checking loop or in an earlier one.
    /// file unless it is among those stated ([`load_on_trust`], or item by item: [`below::Stated::holds`]).
    /// file which failed to load, where the module reaches a part. Only the whole graph can tell that. To be called
    /// For a checked file of this build for the very text of module `k`, of the head `head`: in words, a module on which the paths of the text, asked of the
    /// For each module, whether it is in the session for nothing: a dropped edge ([`DepGraph::dropped`]) leads to it, and
    /// For each of `reads` the module that owns what it names, if one does; and whether some read was found to be
    /// For the checked file: the links of [`SourceFacts::imports_written`] to modules that could be `had`, or that a path led to and that could not.
    /// Frees what nothing reads after the checking loop and [`standing::Front::close`]. [`DepGraph::imports`] still answers: each module's imports move to `looked_at`.
    /// from nothing before the text is read. `why`: what is told of the file if the module is then made from its text. The answer is that of
    /// From now on this is the cached file of module `k`, whose turn is to begin again.
    /// From the text's header alone, as it was scanned ([`tree::Look`]): what [`tree::Header::of_cst`] gives for a text
    /// from the texts alone: which other modules the graph holds goes by what is checked beside `from`.
    /// from then on the graph holds no file for the module, and keeps the reason, as for a file that it could not parse.
    /// Gives `reports`, which the checking loop has just made, what goes by the call and not by the module: whether each was asked for, and
    /// gives them, less `from` itself and those from which a line of the header takes.
    /// Hands the unopened module `j` to `loader`, to be opened when it is needed, if it can be opened so.
    /// Has the whole of module `k`'s cached file read, if the graph holds its head alone. `Err` ([`CachedFile::rest_read`]'s):
    /// hash for the module. The visit reads from it the paths of the text and the `use` leaves that nothing uses. Whether the file replaces the
    /// holds it ([`crate::scope::Import::unfold`]). Where a definition comes with a name, the row is to have that spelling. The
    /// how many of `imports_written`, and of `begins`, from the first, the header's lines gave. The rest are what `paths` leads to
    /// imports alone ([`DepModule::looked_at`]), so it could not use such a file. A file in a directory below the cache is not asked about.
    /// imports if it lends syntax ([`crate::scope::Reach`]).
    /// In a check that holds a part: what the lower steps state that the items of module `k` rest on, if its checked file lies in a lower
    /// is moved before it. `false`: that would not place all that entered, and nothing was moved.
    /// is refused goes by where the run begins, as for two that `use` each other.) One that is not taken is an edge that failed, which is
    /// it stands in, over the `use` lines and the mentions taken before it. `None` if none failed so. Otherwise the modules that have an edge which only a checked file states
    /// It stays after what the paths that were read ahead lead to, whichever of those edges go.
    /// item that the session does not hold, or one that no module brought and the build does not have. (A bare
    /// Its cached file; of a module that is not read, the head, which is read now.
    /// Its head alone, bytes and parsed. A graph that may leave modules unopened reads no more of a file until more is
    /// its identity, and the export sets of the modules that its own text imports, which
    /// its name where an `unfolding` line of `from` can write that ([`Self::whole_path_for_a_line`]). If every name is found so, the help gets its line.
    /// leads there from a module that it can name, `lib.List.Perm` for a private `lib.List.Defs.Perm`.
    /// Lets go of all of module `k`'s cached file but its head, once the module has been loaded from it or left unopened. What is asked of
    /// Lets go of most of the head of module `k`'s file, if that lies below, where no run writes. The heads are most of what a large graph holds before the loop, and at its turn the file is read whole.
    /// Lets go of the lines by which the file of module `k` was judged. If every module on its `saw` lines is in the graph, those are kept as places in the graph.
    /// Lets go of the list of what the module `k` shows, if it is long and the file lies below or is this run's. For whoever asks later it is read again ([`SoFar::shows`]), and then it stays.
    /// library that passes it on with the right to unfold ([`Self::passes_on`]; `reached`: [`Self::reached_from`], made when first asked for).
    /// line may be sound, and the error says what the check lacks.
    /// Load the module `import <import>` names where it is written — in the module
    /// Load the modules `begins` ([`DepGraph::begun_with`]) and record them as the edges of the entry file, the module
    /// loaded from it is cut down to this, or to the last line of the bytes ([`DepGraph::let_go_of_the_rest`]); so is a file below until then ([`DepGraph::let_go_till_its_turn`]).
    /// Loads the modules that were only mentioned ([`DepGraph::mentioned_in`]), and makes edges of the mentions. It is called when the
    /// Lower steps list the hashes of what their modules rest on, and the lists are compared at the modules' turns. A module that stands has no turn. So those
    /// Make `src` (module `entry`) the graph's ENTRY file: load the modules that its imports
    /// Makes [`DepModule::idle`] of the module `k` anew, by its [`SourceFacts::unused`]. It answers whether that moved.
    /// Makes edges of the mentions `loaded`, one by one as they stand. One becomes an edge that failed if the module that it names reaches the one that
    /// marker waits for the whole graph.
    /// marker, which has neither. To be asked when the file has just been read.
    /// Module `k`'s direct imports that resolved, and [`DepModule::looked_at`].
    /// Module `k`'s export set with what only its plug-in knows, if it is a plug-in's: its syntax,
    /// Module `k`'s table `whole` as the module `viewer` sees it: all of it from `k` itself and from below, else the
    /// module it is about to elaborate, or whose declared names it needs.
    /// module that declares them is out of `from`'s reach, so it is not the one found. If `from` can name none of them, the result is the path through a row that
    /// module's checked artifact, `--@ imports-written` and `--@ not-had`. There
    /// modules a session holds does not: it goes by the order, and the process, in which a library is checked.
    /// Modules enter when the loop has come to the end of the order ([`standing::Front::settle`]), as [`DepGraph::load_roots`] takes them in.
    /// modules left out ([`DepGraph::begun_with`]); then the modules that `paths` leads to, in the order of those names. (Also recorded in the
    /// Modules that are no roots, by their whole names: those that roots outside the graph reach, and those that are fetched for roots that wait, which count only if a root turns out to reach them.
    /// name as written and where): what a front end with no concrete tree of antt's hands over
    /// name found free, which no module's item can take, and what counts as a module's name, which goes by what
    /// name. It answers whether an edge or a native extension's module came or went: then the module's turn is to begin again.
    /// named `from` (`None`: a root) — once, under its name
    /// native extensions' modules that it begins with ([`natives_among`]). All its edges, if lines in named blocks made some: such a line's path is read as a term's is.
    /// Nobody sees the rows that are not `pub` of a module with no child.
    /// nobody's: it names a row or an
    /// none of `roots` is it or reaches it over the edges that are left. It was loaded for a path that a checked file stated or an earlier reading took, or that closes a cycle. Nothing
    /// not be loaded) lines up with the argument. `as_written`: each root is an import as a module
    /// not be read.
    /// Notes that `file` is what this run has put at module `k`'s place in the cache.
    /// Notes that `stopped` stopped this module, and gives what stands for the module from now on: what its importers are
    /// nothing elaborated, as that reading gave them ([`DepGraph::go_by_the_paths_read`])
    /// Nothing else can be done: the parked mentions are settled. An edge that fails may have moved the order, so that is made anew. It gives the place of the first module that is not `taken`.
    /// nothing is told so when it is loaded. A module that has no text may come as a part, so its marks count all the same.)
    /// nothing uses name ([`DepModule::idle`]).
    /// Of a file that is `hashed` ([`DepGraph::stated`]) this is not asked for a module that is not at hand and of which the file has no `import` or `saw` line. The file's step took nothing from
    /// of a module that is filled: those of them to which the header's paths lead, be they stated as imports too or not
    /// Of a module that its plug-in fills: the texts among its imports to which no `use` line and no leaf for its terms leads. Their tables are wanted when the plug-in asks for them
    /// Of a text under no plug-in's root: the modules that its rows denote, if all are such texts, or built in. Their tables are what their files give, so the loader can have them.
    /// of imports.
    /// of the session's own library writes it; else it is a name `resolve` already knows. `leave_unopened`:
    /// Of the table `exports`: [`Self::rows_passed_on`], the texts that are `covered`, and the rows of its named blocks.
    /// once however many roots or imports name it; `roots` (each root's index or why it could
    /// once the graph is whole, before the loop comes to the modules that are still to be admitted. (What the file states of the text, its paths
    /// opened late are handed to `loader`, and the others are opened now. So are the late ones whose tables are wanted at once: what `k` imports, and what that
    /// or the header may stop. Until then the edges for them fetch modules and give the order. No cycle is refused over them alone.
    /// out of the help, which then says why ([`crate::report::UnfoldingHelp::no_use_line`]). The declaration's note is worded anew. To
    /// Parse module `k`'s text now, unless it is held already: the checking loop calls this for a
    /// Per module, whether `k` reaches it through imports; `k` itself is reached.
    /// plug-in states for a module that it fills, or an import line of a front end's entry. It is held to
    /// Puts `file`, which this run has made of module `k`, at [`DepModule::place`]; if that is the first place, a run with second places removes what lies at the second. It says whether it wrote. `holes`: the module has a hole or reaches one, under the flag.
    /// Puts the bytes of module `k`'s file aside for whoever opens the module. To be followed by [`DepGraph::let_go_of_the_rest`].
    /// qualifier. Each once, as [`DepGraph::begun_with`]
    /// reach, and record the imports as the entry's edges.
    /// Records that the checking loop has come to the module `k`, and returns what the display takes for a module's name
    /// rests on it, so its report counts for no verdict, and is listed apart ([`LibraryChecked::opened_for_nothing`]).
    /// root is, with nobody on the way to it but the entry, `entry`. Then the mentions of the graph's modules are gone through in the order of the names, and one
    /// Says in which directories checked files, and parts of modules, are looked for beneath the cache
    /// Sets aside what the checked file of module `k` says of the text's paths, if nothing else has said it ([`PathsFrom::ItsFile`]): the module has the edges of its `use` lines, as in a check
    /// shown cannot be had.
    /// step's directory and some step states it. A file for which this is `Some` is HASHED, and that is THE ONE SWITCH of
    /// such a module's file from then on goes by its head, but for the list of what it shows: that of an unopened module is kept
    /// table (`session/words/unfolding_help.rs`). A line that cannot be written stops the check of the whole file. So where a module
    /// Takes the file below for the one case that a module's visit leaves ([`read_for_the_visit`]): a marker in the own directory that retires a
    /// term may name an item by its module's whole path, with no `use` line, or by a path that goes down from a
    /// that `from` reaches passes the definitions on, and a name is to be had for it, the line names that one instead
    /// that could be had when the file was written, and its `not-had` line those that could not. No read sees the edits that make the two differ: for a `use` line they show as another set
    /// that has no text, is told so when it is loaded.)
    /// that have a list are visited all the same, unless one earlier run has compared their lists with each other and with those of all that the graph holds.
    /// that is asked for by name is held to that as a file is ([`resolver_for`]). (A root that names nothing, or a module
    /// that module (it was stopped there, say), so it need not have carried a part of it.
    /// That no `use` line of the module `from` can bring the definition `a` in from the module that declares it, if none can. Where
    /// that parses. ([`DepGraph::ensure_parsed`] holds the two to each other.) A text whose header can be read has its
    /// that, and why: a sentence but for its full stop
    /// the `mod` lines that lead to it, and to their marks, as a `use` path written in `from` is. (An import that names
    /// The `n`th of the steps from this module to those that the order puts before it. The inner `None`: the edge failed, or is taken later; the outer: there are no more.
    /// The checking loop stands at place `oi` of the order, at the module `k`, whose text has just been read with nothing elaborated
    /// The checksum's verdict on what is held: the head's on a head, the file's on a file. `None` for a source-only
    /// the definition, if its row there is `pub`, so that it is the module alone that is out of reach: then another module
    /// the digest's verdict on the bytes (`None` for a source-only marker or no artifact)
    /// the dotted names of the text that were read as paths ([`crate::scope::Asked::paths`]), each spelling once, in the order in which they
    /// The entry file's direct imports that resolved.
    /// The file also has what its check asked of the mounts. A question that `mounts` answers otherwise is told first.
    /// The file at `place` whole, which must begin with the head that is held: `Err` if it cannot be read, begins with
    /// The file at `place`, or its head alone; or why there is no usable artifact there. `Err(Err(_))`: it could
    /// The file at the second place of the module `name`, if the run goes by such places, and the file is of this build and of the text with the hash `source`.
    /// the file that is checked. None of them imports `from`, so a `use` line of `from` that names one closes no cycle. And they follow
    /// The file's bytes, as far as they are held.
    /// The file's word has been set aside, with its edges ([`DepGraph::without_the_paths_of_its_file`]). The file is not judged until the text has been read.
    /// the file, or why the cache holds no usable artifact
    /// The first module of `k`'s own library on the `saw` lines of its cached file that `k` no longer reaches through imports. A step above finds modules of this library through
    /// The first module of `reached` that the module `from` can name and that passes each definition of `all` on to it, to be
    /// The graph over every module named in `roots` and what they import (a whole library:
    /// the graph's, itself alone. Beneath it are the modules under its name that are reached from those through imports. That follows from the texts alone. Which
    /// The head of the file below that [`DepGraph::take_lower_files_from_below`] may later take for the module `name`, whose file at its visit is
    /// the heads of their files. It goes by the text alone, as a checked file's bytes must. A plug-in can give a module a child with no such line, and with
    /// The home of the module `name`. `from`: the modules of the graph that it imports, or, if it is itself one of
    /// The kernel items that the module `k` has brought since that mark.
    /// the leaves of the header's `use` lines that nothing uses, by their places: as the module's checked file states
    /// the lines are taken in the order of the modules' names, and one fails if it closes a cycle.
    /// the list again. A graph holds thousands of files, and the rest is nearly all of a file.
    /// the list of what its file shows cannot be read.
    /// The loop is done with the module `k`, whose table is `exports`: keeps what the display may ask of it when a module that reaches it is checked
    /// The lower modules that a check which carries shows to the steps above ([`crate::carried`]) enter the graph, and are noted with what is shown of each. Or why one that is to be
    /// The module `k`, which nothing imports, is visited again, for the text `src` that `resolve` gives now. `false`: that has other `mod` lines, or cannot be visited.
    /// The module `k`, which was left unopened, has been opened, and its file gave the table `exports`.
    /// the module that declares the definition
    /// the module that it names
    /// the module that the name stands in; `None`: the entry
    /// The module to which `link` has led from another module of the library that `of` stands for, if `from` may name it too.
    /// The module's checked file, which is of this very text. Whether the names are still read so is known at the module's turn: a table that the text takes names from may cover one by now,
    /// The modules of the graph on the `saw` lines of `k`'s cached file.
    /// The modules that `k` imports that count for its place in the unfolding order ([`UnfoldRanks`]): all but those that only `use` lines which
    /// The modules that `mentioned`, dotted names in the text of the module `from`, lead to ([`tree::Tree::find_mentioned`]), whose header is `header`: a
    /// The modules that a table's rows denote, and what those of a plug-in import.
    /// The modules that module `k`'s edges for paths name, as written: their whole names ([`crate::scope::Scoper::with_mentioned`]). And the
    /// the modules that the header's paths begin with, as written and in source order, each once, the built-in
    /// The modules that the imports of the module `from` reach, in the order of their names. `from` is a module of the graph, or
    /// The modules that the paths of `header`, the header of the module `from`, begin with ([`tree::Tree::find`]): each
    /// The modules whose names begin with `prefix`, which ends in a dot: those under a module's name.
    /// The modules whose tables are wanted before the module `k` is elaborated.
    /// The modules, as written, that paths of `header`, the header of the module `from`, begin with and that nothing uses: each leaf whose path
    /// the name that it was declared by
    /// The order stands as no schedule can have moved it. From here on it is this order, with each module after what it turns out to need.
    /// the reader reaches, have no owner and need none.)
    /// The rows under each spelling that has a row for an item of another module or, where the file has `blocks`, of another place in it, or `all`; and the rows that denote modules.
    /// The same at any time, by a walk.
    /// The same for the entry file.
    /// the same with the built-in modules among them, each with whether its `mod` line is marked `pub`
    /// The string is the reason that the report gives if the module is then made from its text.
    /// The table of the module named `name`, if it is in, as a module sees it that is neither that one nor below it. A
    /// the text as it was. For that child nothing is written through a spelling of the module's that has no `pub` row.
    /// The texts of the modules that are not `idle`. And of their libraries, and of those in which these are mounted: the root, and each text whose header was read.
    /// The whole file and its header, if the graph holds them. A part may lack its clusters ([`Self::to_load`]).
    /// the whole file, and its header parsed
    /// The whole path by which an `unfolding` line of the module `from` can name the definition `a`, with no `use` line for its module: `lib.B.f`.
    /// them, if it is of this build and for this very text, and then as the reading ahead finds them ([`ByNamesAlone::unused`])
    /// them: so it is called for a module at its turn, in the loop's order, when `brought_items` is set on all that `k` reaches. (Once more
    /// Then the `use` lines that the help still spells out are held to what a `use` line of
    /// these names lead to, by the tree of `mod` lines ([`DepGraph::mentioned_in`]):
    /// Those of them that its `use` lines wrote.
    /// to the end of the order.
    /// told ([`not_importable`]).
    /// told only if the text really asks for the module. Last, the order of what has not been admitted yet is put right, dependencies first.
    /// tree goes by what its last walk noted ([`tree::Tree::find_mentioned`]).
    /// tree of `mod` lines as it stands now ([`SourceFacts::paths`]), and the file disagree. Its `imports-written` line has the modules
    /// Undoes [`DepGraph::take_in_order`], given how many edges there were before it: of the writers, of the entry, and in `dropped`.
    /// unfolded there (by `unfoldable pub use` all the way; from below that module a private `unfoldable use` counts too); with the name that the last of them has there. A row says that of whoever
    /// walk of the `use` lines has ended, for the mentions that checked files state; and while the checking loop runs, when a text has been read
    /// wanted ([`DepGraph::read_whole`]), which is at its module's own turn. And a file whose module has been left unopened or
    /// ways it gives one, and which one goes by the order of the edges alone. `None`: there is no way.
    /// were first read: as the module's checked file states them, if it has one of this build for this very text; then, once the module is read with
    /// What a header says is listed in the order written, through groups in one another.
    /// What a module is told at which the stack gives out, deep in a chain of modules that need one another.
    /// What has not been admitted yet is put in order again, dependencies first. (What has entered since the order was laid out, and is needed by nothing, comes last, by name.)
    /// What is opened before the module `k` is elaborated, in the order in which the loop came to it. Of the unopened modules that `k` reaches and that no earlier call met, those that can be
    /// What its part states.
    /// What lies around the module `from`, for how an item is written to whose module no path leads from there
    /// What module `k`'s `use` lines may name, given the modules elaborated so far.
    /// What the checked file will state is laid out as a load from that file lays it out: in the order of the names, and the edges by
    /// What the file states that this run writes for it. A check that writes an interface hands on parts and no cached files, so there a file says `alone` only if the module's own check met the budget: an inherited mark would outlast its cause.
    /// What the file that this run wrote, or else its cached file, shows its readers, if its content hash is `content`. (Where the graph does not hold the file whole, the list is read from what lies at its place.)
    /// What the lines of the entry file, the module `entry`, may name.
    /// Where `from` cannot name the module that declares it, and the definition is `pub` there: the path of a module of the same
    /// Where in the cache's own directory this run writes its file or a marker.
    /// where it was met, or looked for in vain ([`below::read_first`])
    /// Where something nearer than the libraries is spelled like the path's first name, it stands behind `package.`.
    /// where the first such name stands
    /// where the module's turn begins again, [`DepGraph::go_by_the_paths_read`]: the later answer stands.)
    /// Where the unfolding help has no name for a definition in `decls`, the reports of the module `from`: first, the definition's whole path is taken for
    /// Whether `from` can name `module` by its whole name.
    /// Whether `k`'s cached file has a `saw` line for a module that `k` does not reach.
    /// Whether a file for it was read from the cache directory, even one that does not parse.
    /// Whether all that the session has of it is a part ([`crate::carried`]): some of its items and rows, and no text.
    /// Whether an edge has failed as a cycle, or leads to the named module, from which all were reached.
    /// Whether an edge of `k` is parked, or has failed as a cycle and may be settled anew.
    /// Whether it is of this build, and of the text with this hash.
    /// Whether its cached file is passed over at this turn with no look at its reads.
    /// Whether its cached file states a declaration that was refused, whose words are not kept: such a file serves the module's readers alone, and the module is made from source at its turn
    /// Whether its cached file was read in a directory below the cache.
    /// Whether its cached file was written for another text of the module, or by another build. [`crate::artifact::Header::valid_for`] refuses such a file without looking at any other module's file.
    /// Whether its plug-in fills it with groups ([`crate::plugin::PluginModule::built`]).
    /// Whether module `k` reaches other libraries than its file says, and the reads that go by that hold under `named`, so that the file can be judged apart all the same. Only of a file in the cache's own
    /// Whether module `k`, whose turn it is, reaches through imports a module that came as a part.
    /// Whether module `k`, whose turn it is, reaches through imports a module whose file in this run is in part; and one whose file lies at its second place.
    /// Whether some step states hashes for the file of module `k`. Of a module that is not read, its line says so: what the steps state is in the record's key.
    /// Whether the axiom's module is in the graph; and, if it came as another part than `k`, was taken; and states the axiom.
    /// Whether the cached file of module `k` was read in a lower step's output ([`Below::is_a_steps`]).
    /// Whether the check carries, and `k` imports a module whose file serves this byte budget alone. A step above may get `k` without that module, so what it gets is to say so too.
    /// Whether the check could hold a part is settled here too, before the first module is visited ([`DepGraph::over_parts`]).
    /// Whether the module `from` is `to`, or reaches it over the edges.
    /// Whether the module `k` has brought an item since that mark. (What enters
    /// Whether the module `name` is of a library that is not at hand ([`crate::plugin::Plugin::at_hand`]).
    /// Which `use` line of a cycle fails goes by where the visit entered the cycle. For the modules from `first` on, which paths have fetched, the schedule would decide that. So there
    /// which of its axioms are not accepted. And [`name_the_refused`].
    /// Which view of its table is opened, if the module can be opened late ([`DepGraph::to_open_late`]). `a_row_for_a_module`: whether that view has a row for a module whose table the loader cannot have; `None` if
    /// while `k` is checked ([`crate::elab::Shared::reach`]). That is built from the sets stored on `k`'s imports when the loop came to
    /// Whose `item` is.
    /// Why an earlier attempt of this check gave up on the file of the module `k`. After a few such, it is said of every lower step's file: each costs an attempt.
    /// Why the paths of its checked file were set aside, if they were.
    at: Span,
    by_lines: (usize, usize),
    declared: String,
    fn a_headers_paths_and_children_are_listed_in_the_order_written() {
    fn add_edges(
    fn add_entry(
    fn available_from(
    fn begun_among(
    fn begun_with(
    fn bring_the_lists_together(
    fn by_its_directory(table: &Table, name: &str) -> Whose {
    fn chain_too_long(&self) -> String {
    fn comes_after_what_it_reaches(&mut self, k: usize, first_new: usize) -> bool {
    fn comes_next(&mut self, k: usize) {
    fn cut_by_names(&mut self, first: usize, index: &ByName) {
    fn dependencies_first(
    fn deref(&self) -> &Self::Target {
    fn enters_unread(
    fn file_that_may_come_late(&self, name: &str, read: Option<&CachedFile>) -> Option<CachedFile> {
    fn follow(
    fn has_a_path_that_failed_as_a_cycle(&self) -> bool {
    fn has_led(&self, (of, link): (Option<usize>, &Link), from: &str) -> Option<usize> {
    fn idle_among(
    fn insert(&mut self, name: String, k: usize) {
    fn is_not_at_hand(&self, name: &str) -> bool {
    fn keep_a_node(
    fn known_imports(&self, k: usize) -> impl Iterator<Item = usize> + '_ {
    fn leads_to(&self, from: usize, to: usize) -> bool {
    fn let_go_till_its_turn(&mut self, k: usize) {
    fn link_to(&mut self, module: &str) -> Link {
    fn link_to_the_shared(&mut self, module: &std::sync::Arc<str>) -> Link {
    fn listed(
    fn may_name(
    fn mentioned_among(
    fn mentioned_in(
    fn named_by_idle_lines_alone(
    fn names_by_its_path(&mut self, module: &str, from: &str, resolve: &mut Resolve<'_>) -> bool {
    fn no_use_line_brings(
    fn note_its_marker(&mut self, k: usize) {
    fn note_the_sum(&self, k: usize, file: &[u8]) {
    fn of(look: &tree::Look) -> SourceFacts {
    fn opened_when_asked_for(&self, k: usize) -> Set<usize> {
    fn passes_on(
    fn place(&self, name: &str) -> Option<usize> {
    fn pop(&mut self) {
    fn push(&mut self, name: &str) {
    fn put_in_order(&mut self) {
    fn reached_from(&self, from: &str) -> Vec<usize> {
    fn remove(&mut self, name: &str) {
    fn rows_passed_on(
    fn settle_the_mentions(
    fn settle_the_mentions_late(
    fn take_back(&mut self, writers: &[(usize, usize)], (entrys, dropped): (usize, usize)) {
    fn take_in_lower(
    fn take_in_order(&mut self, loaded: &[Mention<usize>], asks: bool) -> Option<Vec<usize>> {
    fn texts_denoted_by(&self, j: usize) -> Option<Vec<String>> {
    fn to_open_late(
    fn under<'g>(&'g self, prefix: &'g str) -> impl Iterator<Item = usize> + 'g {
    fn view_opened(&self, tree: &tree::Tree) -> crate::artifact::Seen {
    fn visit(
    fn visit_named(
    fn way_to(&self, from: usize, to: usize, known: bool) -> Option<Vec<usize>> {
    fn whole_path_for_a_line(
    fn with_the_rest(self, place: &ReadFrom) -> Result<CachedFile, String> {
    fn with_what_its_reads_lead_to(
    from: Option<usize>,
    Head(Vec<u8>, Box<crate::artifact::HeadAlone>),
    ItsFile,
    led: Map<(usize, usize), (usize, usize)>,
    led_to_by_lines: crate::hash::TextSet<Link>,
    libraries: Map<usize, std::sync::Arc<[String]>>,
    links: Map<usize, (std::sync::Arc<str>, Link)>,
    module: String,
    Nobody(String),
    Part(tree::Part),
    paths_from: PathsFrom,
    pub artifact: Result<CachedFile, String>,
    pub at: ReadFrom,
    pub hashes_stated: Option<bool>,
    pub intact: Option<Result<(), String>>,
    pub(crate) fn head(&self) -> crate::artifact::Head<'_> {
    pub(crate) fn read(
    pub(crate) fn rest_read(
    pub(crate) fn whole(&self) -> Option<(&[u8], &crate::artifact::Header)> {
    pub(super) begins: Vec<(Link, bool)>,
    pub(super) fn a_cycle_beside_roots_that_waited(&self) -> Option<usize> {
    pub(super) fn a_row_for_a_module(&self, k: usize, seen: crate::artifact::Seen) -> Option<bool> {
    pub(super) fn a_whole_load(&self, items: usize, nodes: usize) {
    pub(super) fn add_imports(
    pub(super) fn around(
    pub(super) fn artifact_found(&self) -> bool {
    pub(super) fn asks_anew_what_is_passed_on(
    pub(super) fn available(
    pub(super) fn behind(&self, edges: &[Edge]) -> Behind {
    pub(super) fn bytes(&self) -> &[u8] {
    pub(super) fn cached_with_natives(
    pub(super) fn carries_over_bytes_alone(&self, k: usize, opts: &CheckOptions) -> bool {
    pub(super) fn come_to(&mut self, k: usize) -> crate::elab::reached::Reached {
    pub(super) fn comes_after(&self, n: usize) -> Option<Option<usize>> {
    pub(super) fn complete(
    pub(super) fn cut_the_cycles(
    pub(super) fn empty(opts: &CheckOptions) -> DepGraph {
    pub(super) fn ensure_parsed(
    pub(super) fn entry_available(
    pub(super) fn entry_home(&self, name: &str) -> Home {
    pub(super) fn entry_imports(&self) -> Vec<usize> {
    pub(super) fn fetched<T>(
    pub(super) fn file(&self) -> Option<&CachedFile> {
    pub(super) fn file_at_its_second_place(
    pub(super) fn file_is_not_judged(&self) -> bool {
    pub(super) fn file_is_of_another_text(&self) -> bool {
    pub(super) fn file_states_a_refusal(&self) -> bool {
    pub(super) fn filed_under(&self, opts: &CheckOptions) -> crate::artifact::MadeUnder {
    pub(super) fn found_at(&self) -> Option<std::path::PathBuf> {
    pub(super) fn go_by_the_entrys_paths(
    pub(super) fn go_by_the_paths_read(
    pub(super) fn goes_by_another_file(
    pub(super) fn has_brought(since: (&Table, usize), k: usize, globals: &Globals) -> bool {
    pub(super) fn has_met_a_cycle(&self) -> bool {
    pub(super) fn has_no_file_to_judge(&self) -> bool {
    pub(super) fn has_tactics(&self) -> bool {
    pub(super) fn held_over(
    pub(super) fn here_for_nothing(&self, roots: Vec<usize>) -> Vec<bool> {
    pub(super) fn hold_the_advised_use_lines(
    pub(super) fn home_of(&self, name: &str, from: impl IntoIterator<Item = usize>) -> Home {
    pub(super) fn imports(&self, k: usize) -> impl Iterator<Item = usize> + '_ {
    pub(super) fn imports_used(&self, k: usize) -> impl Iterator<Item = usize> + '_ {
    pub(super) fn intact(&self) -> Option<Result<(), String>> {
    pub(super) fn is_built(&self) -> bool {
    pub(super) fn is_hashed(&self, k: usize) -> bool {
    pub(super) fn is_laid_out(&mut self) {
    pub(super) fn is_left_unopened(&mut self, k: usize) {
    pub(super) fn is_of(&self, source: &str) -> bool {
    pub(super) fn is_part(&self) -> bool {
    pub(super) fn is_put_in_its_last_order(&mut self) -> bool {
    pub(super) fn keep_a_node_with(&self, k: usize, mut passes_on: Vec<crate::elab::around::Row>) {
    pub(super) fn keep_whole(&mut self, k: usize) {
    pub(super) fn keeps_its_place(&mut self) {
    pub(super) fn lacks_its_text(&self) -> bool {
    pub(super) fn leave_for_late(
    pub(super) fn led_to<'n>(&self, denoted: impl Iterator<Item = &'n str>) -> Vec<usize> {
    pub(super) fn let_go_of_the_list(&self, k: usize) {
    pub(super) fn let_go_of_the_rest(&mut self, k: usize) {
    pub(super) fn libraries_reached_by(&self, k: usize) -> Option<Vec<String>> {
    pub(super) fn lies_below(&self) -> bool {
    pub(super) fn lies_over(
    pub(super) fn links_written(&self, had: bool) -> Vec<String> {
    pub(super) fn load(
    pub(super) fn load_roots(
    pub(super) fn looked_beyond_its_reach(&self, k: usize) -> bool {
    pub(super) fn lost_from_its_reach(&self, k: usize) -> Option<&str> {
    pub(super) fn lost_mention(
    pub(super) fn made_under(&self, opts: &CheckOptions) -> crate::artifact::MadeUnder {
    pub(super) fn may_have(&self, axiom: &RestedOn, k: usize, taken: &[Option<String>]) -> bool {
    pub(super) fn may_wait(
    pub(super) fn mentioned_by(&self, k: usize) -> Vec<String> {
    pub(super) fn mentioned_by_the_entry(&self, header: &tree::Header) -> Vec<String> {
    pub(super) fn new() -> ByName {
    pub(super) fn new() -> TimeSpent {
    pub(super) fn no_two_tie(&self) -> Result<(), SessionRefused> {
    pub(super) fn note_what_files_it_reaches(
    pub(super) fn note_whether_it_reaches_a_part(&self, k: usize) -> bool {
    pub(super) fn now_on(&mut self, next: SpentOn) {
    pub(super) fn of(loader: &crate::by_need::Loader) -> ByNeedTold {
    pub(super) fn of_a_step(&self, k: usize) -> bool {
    pub(super) fn only_its_reach_has_moved(
    pub(super) fn outside_view(
    pub(super) fn own_items(
    pub(super) fn owner_of(
    pub(super) fn owners(
    pub(super) fn part(&self, k: usize) -> Option<&tree::Part> {
    pub(super) fn part_to_open(
    pub(super) fn passed_on(
    pub(super) fn paths_set_aside(&self) -> Option<&str> {
    pub(super) fn place(&self, cache: &Cache) -> std::path::PathBuf {
    pub(super) fn places_below(&self, k: usize) -> Vec<usize> {
    pub(super) fn put(
    pub(super) fn reached_around(
    pub(super) fn reached_by_nothing_stated(&self) -> Vec<bool> {
    pub(super) fn reaches(&self, k: usize) -> Vec<bool> {
    pub(super) fn reaches_a_part(&self, k: usize) -> bool {
    pub(super) fn read_whole(&mut self, k: usize) -> Result<(), String> {
    pub(super) fn renews_its_reach(
    pub(super) fn said(mut self) -> String {
    pub(super) fn saw(&self, k: usize) -> impl Iterator<Item = usize> + '_ {
    pub(super) fn settle_the_idle_lines(&mut self, k: usize, resolve: &mut Resolve<'_>) -> bool {
    pub(super) fn shown_by_file(&self, content: &str) -> Option<crate::artifact::Shown> {
    pub(super) fn stands_on_a_cycle(&self, k: usize) -> bool {
    pub(super) fn stated(&self, k: usize) -> Option<below::Stated> {
    pub(super) fn stopped_by<T>(&self, stopped: &ElabError) -> Result<T, WhyNot> {
    pub(super) fn stopped_for_want_of<T>(
    pub(super) fn supplied(
    pub(super) fn take_in_late(
    pub(super) fn take_lower_files_from_below(&mut self) {
    pub(super) fn take_what_is_shown(
    pub(super) fn takes_another_text(
    pub(super) fn texts_read(
    pub(super) fn the_loop_is_over(&mut self) {
    pub(super) fn to_load(&self) -> Result<(&[u8], &crate::artifact::Header), String> {
    pub(super) fn to_open_for(
    pub(super) fn told_of_a_lower_module(
    pub(super) fn view(
    pub(super) fn view_wanted(&self, j: usize) -> crate::artifact::Seen {
    pub(super) fn wanted_at_once(&self, k: usize) -> Vec<usize> {
    pub(super) fn was_opened(
    pub(super) fn why_passed_over(&self, k: usize) -> Option<&crate::artifact::Refused> {
    pub(super) fn with_its_imports(&self, mut all: Imports) -> Imports {
    pub(super) fn without_the_paths_of_its_file(&mut self, k: usize, why: &str) -> bool {
    pub(super) fn written_imports(&self, k: usize) -> impl Iterator<Item = usize> + '_ {
    pub(super) fn wrote(&self, k: usize, file: &[u8]) {
    pub(super) header: std::sync::Arc<tree::Header>,
    pub(super) imports_written: Vec<(Link, Span)>,
    pub(super) passes_on_a_private_module: bool,
    pub(super) paths: Vec<crate::scope::PathRead>,
    pub(super) unused: Vec<Span>,
    public: Option<crate::ast::GlobalId>,
    src: &str,
    stack: antt_terms::StackBudget,
    TheText,
    to: Result<T, WhyNot>,
    type Target = crate::hash::TextMap<String, usize>;
    Whole(Vec<u8>, Box<crate::artifact::Header>),
    why: String,
    written: Link,
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
#[cfg(test)]
#[cfg(test)]
#[derive(Clone, Debug, Default)]
#[derive(Clone, Debug, Default, PartialEq)]
#[derive(Default)]
#[derive(Default)]
) -> (tree::Header, Option<tree::Header>) {
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! The import graph.
/// [`DepModule::artifact_unusable`] where no file could be read.
/// A line or a path of a module's, where it stands, and the module to which it leads. (A large check holds millions, so the reason is boxed.)
/// A list of fewer bytes is not worth a second read. (In this crate's tests every list counts as long, so that they all take that road.)
/// A module that a text's dotted name begins with ([`DepGraph::mentioned_in`]), on its way to being an edge.
/// A module's cached file as the graph holds it.
/// For each module whose list was removed from [`DepGraph::shown`]: the answers of [`crate::artifact::Shown::a_row_for_a_module`] for the view from outside and for the whole table.
/// For tests: the header of `src` as [`SourceFacts::scanned`] reads it, and as the parsed text has it if it parses.
/// One module's artifact as [`fetched::ForVisits`] found it: exactly what [`DepGraph::visit`]
/// text and the tree in every run, so no run believes the cache about the project's structure: not which modules
/// that and the tree when the graph is built, the modules that its `use` paths begin with. Both are read off the
/// That no `use` line of a module can bring a definition in from the module that declares it ([`DepGraph::no_use_line_brings`]).
/// The first words of a [`WhyNot::Cycle`] ([`DepGraph::take_in_order`], [`DepGraph::visit_named`]).
/// The same, where the file that was read is a part ([`crate::carried`]).
/// there are, nor who may name them.
/// To be emptied whenever those links or the tree's `reached` are.
/// What a report gives as the reason where a checked file's paths were set aside ([`DepGraph::settle_the_mentions`]) and the module was then made from its text.
/// What the import graph needs of a module's source: what its header says ([`tree::Header`]), and, worked out from
/// What the visits found for the imports that plug-ins state. The keys are addresses, so what they point to is held: names and lists here, links in [`DepGraph::links`].
/// Who says which names of a module's text are paths ([`SourceFacts::paths`]).
/// would have read, parsed and digested itself.
const A_LONG_LIST: usize = if cfg!(test) { 1 } else { 8 << 10 };
const A_PART_LIES_THERE: &str =
const ON_A_CYCLE: &str = "a module path that the checked file lists would have closed an import cycle, so the module was checked from its text";
enum PathsFrom {
impl ByName {
impl ByNeedTold {
impl CachedFile {
impl DepGraph {
impl DepGraph {
impl DepModule {
impl ListsGone {
impl SourceFacts {
impl std::ops::Deref for ByName {
impl TimeSpent {
impl Told {
impl Way {
mod source_facts_tests {
pub(crate) const A_CYCLE: &str = "import cycle: ";
pub(crate) enum CachedFile {
pub(crate) fn header_scanned_and_parsed(
pub(super) const NO_ARTIFACT: &str = "no artifact";
pub(super) struct ListsGone(Map<usize, [bool; 2]>);
pub(super) struct Mention<T> {
pub(super) struct OfStatedImports {
pub(super) struct ReadAhead {
pub(super) struct SourceFacts {
pub(super) type Edge = (Link, Span, Result<usize, Box<WhyNot>>);
pub(super) type Waits = (usize, std::sync::Arc<crate::scope::SetToCome>);
struct NoUseLine {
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
