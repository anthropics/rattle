





















































                        .is_some_and(|its| its == number || known.list(its).iter().all(holds))
                       antt's maintainers. A check of texts that rest on no axiom, without the `antt` \
                       command's `--allow-holes` (`allow_holes` in the Rust API), avoids this fault.";
                     each item mentions do not cover what its check read: {why}"
                     hole, because the kernel does not hold `{}`, a helper definition that antt's \
                     report of `{of}` lists. {NO_LIST}",
                     say which declarations depend on a hole or an axiom, because the kernel's lists of what \
                    "a fault in antt, not in your text: antt cannot say whether `{of}` depends on a \
                    "a fault in antt, not in your text: please report it. An item was summed before one that it mentions",
                    "a fault in antt, not in your text: please report this message. antt cannot \
                    && (known.number_of(read.item()))
                    && assumed(d)
                    &c.globals,
                    &c.table,
                    &home(),
                    &mut d,
                    .expect(
                    .map_or_else(|| format!("{it:?}"), |n| crate::names::shown(n).to_string())
                    .number_of(*m)
                    all.dedup();
                    all.extend(lists.iter().flat_map(|its| known.list(*its)));
                    all.push(d.0);
                    all.sort_unstable();
                    crate::names::shown(&a.name),
                    FileId(file),
                    known,
                    known.number(all)
                    lists.push(its);
                    None,
                    of = crate::names::shown(&rep.name)
                 at `{}`. {NO_LIST}",
                 because antt's table of names has no admitted declaration at the place where the \
                 hole, because the kernel's lists of what each item mentions go round in a circle \
                 name is declared. {NO_LIST}",
                 on trust cannot be told by module. Please report this message to antt's maintainers",
                !stands,
                !unlisted
                "a fault in antt, not in your text: antt cannot say whether `{}` depends on a hole or an axiom, \
                "a fault in antt, not in your text: antt cannot say which declarations depend on a \
                "a fault in antt, not in your text: the kernel holds `{}`, which it did not check, and {what}. So what this run took \
                "admitted",
                "it is noted as brought by the module `{module}`, whose name does not begin its own"
                "{what}: {said}"
                && let Err(why) = globals.trace_within_mentions(it)
                &(|d: &mut Vec<DeclReport>| d[1].span = nowhere) as &dyn Fn(&mut Vec<DeclReport>),
                &c.globals,
                &c.table,
                &home(),
                &mut c.decls,
                (crate::items::KernelItems::of(globals).name_of(it))
                (globals.data(x)).and_then(|x| Some((x.admission, &x.sorts.first()?.name)))?
                )
                );
                );
                );
                .eq(kernels.iter().map(|name| &**name)),
                .expect("what something admitted rests on is there")
                .iter()
                .map(String::as_str)
                .name
                .or_insert_with(|| self.as_read(session, item)),
                .to_string(),
                0,
                [] if all.is_empty() => NOTHING,
                [one] if all.is_empty() => one,
                _ => {
                body: "".into(),
                body: "".into(),
                crate::names::shown(&rep.name)
                crate::names::shown(whole)
                d[1].depends_on_holes.clone()
                entered.insert(it),
                FileId(0),
                if its != NOTHING && !lists.contains(&its) {
                if let ItemRef::Def(d) = *m
                it.items.insert(name, half(sum));
                items.push(ItemRef::Def(d));
                known,
                let its = known
                let known = &mut RestsOn::default();
                let mut sum = Sha256::new();
                let name = crate::artifact::item_name(globals, item).to_string();
                let unlisted = matches!(read.item(), ItemRef::Def(d) if assumed(d) && !holds(&d.0));
                let whole = whole.get_or_init(|| table.kernel_by_place(file));
                name: "b.@where.g".into(),
                name: def.name.clone(),
                None,
                panic!(
                panic!(
                said.contains("no admitted declaration at the place") && said.ends_with(NO_LIST),
                settle_depends_on_holes(
                sum.bytes(&holes.to_le_bytes());
                sum.str(&directory.modules[*module as usize]);
                sum.str(&format!("{stands_in} {holes:?}"));
                sum.str(name);
                ty: "".into(),
                ty: "".into(),
                under.insert(d.0);
                unreachable!("a report is of the file's own declarations")
                what: "".into(),
                what: "".into(),
                whole.of(rep.span, &rep.name, stands)
                {
                }
                }
                }
             an axiom or has holes. The check stops here and gives no verdict. Please report this message to antt's maintainers",
            "a fault in antt, not in your text: it asked what an item rests on that is not there",
            "a fault in antt, not in your text: the kernel holds `{}` with no body, and no report of this run says that it is \
            "a fault in antt, not in your text: what came in on trust, told by module, is not what the kernel lists: {listed:?} against {kernels:?}"
            "abbrev h : Type 1\nh = ?\n\nabbrev b : Type 1\nb = h\n",
            "abbrev h : Type 1\nh = ?\n\nabbrev b : Type 1\nb = h\n",
            "abbrev h : Type 1\nh = ?\n\nabbrev b : Type 1\nb = h\n",
            "nothing of a rejected declaration is held"
            "{said}"
            "{said}"
            #[cfg(test)]
            &c.globals,
            &c.table,
            &home(),
            &mut c.decls,
            (
            ("another file's id", 7, &|_| {}),
            ("assumed", 0, &|d| d[0].span = nowhere),
            (d[1].span, d[1].status) = (nowhere, Status::Rejected)
            (decls.iter().filter(|d| d.assumed)).map(move |d| format!("{prefix}{}", d.name))
            (defs.len(), all)
            (rep.depends_on_holes, rep.depends_on_axioms) = (Vec::new(), axioms.clone());
            (whole.looked_at, whole.with_no_body(&c.globals)),
            )
            ))
            ),
            ),
            );
            );
            );
            ..CheckOptions::on(antt_terms::StackBudget::UNLIMITED)
            ..CheckOptions::on(antt_terms::StackBudget::UNLIMITED)
            ..CheckOptions::on(antt_terms::StackBudget::UNLIMITED)
            ..CheckOptions::on(antt_terms::StackBudget::UNLIMITED)
            ..RestsOn::default()
            ..RestsOn::default()
            .and_then(|recent| recent.of(rep.span, &rep.name, stands))
            .collect();
            .collect();
            .count();
            .expect("h has no body");
            .filter(|d| d.body.is_assumed())
            .filter(|held| matches!(held, KernelRef::Unadmitted) != stands)
            .map(OnTrust::whole_name)
            .map(|&d| axiom_named(globals, table, d))
            .map_err(|p| p.downcast_ref::<String>().cloned().unwrap_or_default())
            .or_else(|| {
            .rfind(|of| !declared.contains(own) && declared.contains(of));
            .rposition(|d| d.as_ref().is_some_and(|d| d.body.is_assumed()))
            // (a report that does not stand: nothing of it is held)
            // (a set holds nothing in the kernel; its users' own items rest on what they use of it. Nor does a tactic.)
            // (by its kernel name)
            // (entered and not yet known: its second entry is still on the stack, so the walk
            // `lists`: the answers of its mentions, each once. `all`: those of its mentions that have no body. Its answer is the union, and a lone list is taken as it is.
            // came back to it through its own mentions)
            // every build each read must add nothing to the answer; where one might, the kernel is asked.
            // The walk trusts the kernel's mention lists. The kernel checks only in debug builds that an item mentions all that its check read. So in
            _ => *(seen.entry(rests_on(session.0, &self.known, item)))
            _ if table.with_no_body()[1] == 0 => crate::records::NAME_FREE,
            all.extend(rests_on(globals, &known.known, it));
            all.iter().partition(|d| table.is_an_axiom(**d));
            allow_holes: true,
            allow_holes: true,
            allow_holes: true,
            allow_holes: true,
            assert!(
            assert!(
            at: d.span,
            clippy::disallowed_fields,
            continue;
            continue;
            crate::elab::parts::meanwhile();
            crate::names::shown(&d.name)
            d[1].auxiliary.push(AuxReport {
            doctor(&mut d);
            false => format!("{}.{}", self.module, self.name),
            fault("no module's checked file, record or part is noted as having brought it".into())
            fault(format!(
            FileId(0),
            for m in mentioned {
            helpers.entry(of.to_string()).or_default().push(AuxReport {
            if !reads(it).iter().all(adds_nothing)
            if let Some(holes) = beneath[*module as usize].and_then(|it| it.items.get(name)) {
            if stands_in || !holes.is_empty() {
            if themselves && let antt_terms::globals::ItemRef::Def(d) = item {
            item,
            ItemRef::Data(x) => (&self.of[1], x.0),
            ItemRef::Data(x) => globals.data(x).map(|x| &x.mentions[..]),
            ItemRef::Data(x) => globals.data(x).map_or(&[], |x| &x.trace.reads),
            ItemRef::Data(x) => {
            ItemRef::Def(d) => (&self.of[0], d.0),
            ItemRef::Def(d) => globals.def(d).map(|d| (d.admission, &d.name))?,
            ItemRef::Def(d) => globals.def(d).map(|x| &x.mentions[..]),
            ItemRef::Def(d) => globals.def(d).map_or(&[], |x| &x.trace.reads),
            ItemRef::Def(d) if table.is_an_axiom(d.0) => self.as_read(session, item),
            ItemRef::Record(r) => (&self.of[2], r.0),
            ItemRef::Record(r) => globals.record(r).map(|r| (r.admission, &r.name))?,
            ItemRef::Record(x) => globals.record(x).map(|x| &x.mentions[..]),
            ItemRef::Record(x) => globals.record(x).map_or(&[], |x| &x.trace.reads),
            items.push(ItemRef::Def(d));
            known,
            known.named.1.insert(by_id, rep.depends_on_axioms.clone());
            let (mut lists, mut all) = (Vec::new(), Vec::new());
            let (numbers, id) = known.cell(it);
            let adds_nothing = |read: &antt_terms::trace::Read| {
            let def = |&d: &u32| globals.def(antt_terms::syntax::DefId(d));
            let holds = |d: &u32| known.list(number).binary_search(d).is_ok();
            let holes = under.iter().filter(|&&d| is_a_hole(d)).filter_map(def);
            let holes: std::collections::BTreeSet<&str> = holes.map(|hole| &*hole.name).collect();
            let mentioned = mentions(it);
            let mut d = c.decls.clone();
            let number = match lists[..] {
            let said = settled(file, doctor).expect_err(what);
            let Some(d) = globals.lookup(&a.name) else {
            let stands_in = matches!(item, ItemRef::Def(d) if is_a_hole(d.0) && globals.def(d).is_some_and(|x| x.body.is_assumed()));
            let under = rests_on(globals, &known.known, item);
            listed
            looked_at,
            looked_at: c.globals.defs().len(),
            module: module.to_string(),
            module: module.to_string(),
            name: d.name.clone(),
            name: name.to_string(),
            None => &[],
            None => (globals.defs().get(*d as usize))
            None,
            numbers.set_if_none(id, number);
            Ok(Vec::new()),
            opts,
            opts,
            opts,
            panic!(
            reason = "the test takes away what a part-way refusal never enters"
            rejected,
            return found;
            return Vec::new();
            said.contains("does not hold `b.@where.g`") && said.ends_with(NO_LIST),
            said.contains("fewer definitions with no body (0)") && said.ends_with(NO_LIST),
            settle_depends_on_holes(
            Some((prefix, name)) => format!("{}{name}", prefix.as_deref().unwrap_or("")),
            Some((prefix, name)) if prefix.as_deref() == Some(own_prefix) => name.clone(),
            Some(at) => (self.lists.get(at as usize)).expect("a list is there before its number"),
            Some(KernelRef::Con(c)) => items.push(ItemRef::Data(c.data)),
            Some(KernelRef::Def(d) | KernelRef::Sealed(d) | KernelRef::Field(d)) => {
            Some(KernelRef::Record(r)) => items.push(ItemRef::Record(r)),
            Some(KernelRef::Set | KernelRef::Tactic(_)) => {}
            Some(KernelRef::Sort(s)) => items.push(ItemRef::Data(s.data)),
            Some(KernelRef::Unadmitted) | None => assert!(
            Some(KernelRef::Waiting(_)) => {
            stack.extend(mentioned.iter().map(|m| (*m, None)));
            stack.push((it, Some(mentioned)));
            std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
            sum.bytes(&holes.to_le_bytes());
            sum.str(name);
            told.contains(&*d.name),
            true => self.name.clone(),
            under.extend(rests_on(globals, &self.known, item).iter().copied());
            used.extend(rests_on(globals, &known, item).iter().copied());
            {
            |name: &&String| known.contains(*name) || known.contains(&format!("{prefix}{name}"));
            || (globals.lookup(name)).is_some_and(|d| used.contains(&d.0))
            }
            }
            }
            }
            }
            }
            }
            }
            })
            }))
            });
            });
            };
            };
            };
         because it has counted fewer definitions with no body ({with_no_body}) than the {} that \
         its table of names holds. {NO_LIST}",
        !BUILT_IN_AXIOMS.contains(&&**name)
        "a fault in antt, not in your text: antt cannot say which declarations depend on a hole or an axiom, \
        "a fault in antt, not in your text: it is not known whether a definition with no body is an axiom; please report this"
        #[expect(
        &self,
        &self,
        &self,
        &self,
        &self,
        (decls.iter().filter(move |d| is_such(d))).map(move |d| ListedAxiom {
        (globals, table): (&Globals, &Table),
        (globals, table): (&Globals, &Table),
        )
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
        .collect()
        .collect()
        .collect();
        .collect();
        .expect(
        .expect("what something admitted rests on is there")
        .filter(|d| d.body.is_assumed() && !BUILT_IN_AXIOMS.contains(&&*d.name));
        .flat_map(|(prefix, decls)| {
        .flat_map(|m| declared_or_rested_on(&m.name, &m.decls, &m.rests_on))
        .flat_map(|m| ListedAxiom::among(&m.name, &m.decls))
        .flat_map(|m| ListedAxiom::such(&m.name, &m.decls, |d| d.assumed))
        .name
        .to_string();
        // (A declaration's own item is no helper. A name may stand behind two declarations, `h` and a host's `h.@generated`: it is the second's.)
        // (a list with a hole is not kept: a hole may yet turn out to be an axiom)
        // (By the definitions' numbers in the unfolding order, which go by the import graph and each one's place in its module: [`numbered`]. The order in which
        // (by the kernel's name for it, the table having none to give)
        // (by their names: a checked file keeps an axiom's list, and the numbers can move under a file that holds)
        // (nearly every session: nothing is walked)
        // (the helpers of a declaration that was not admitted left the kernel with it, and their names
        // (the kernel does not tell a hole from an axiom: [`crate::elab::Shared::axioms`] does)
        // (the kernel does not tell a hole from an axiom: [`crate::elab::Shared::axioms`] does)
        // (the kernel does not tell the two apart: [`crate::elab::Shared::axioms`] does)
        // (the loader refused any other name, so this fails only if the note is wrong)
        // (The quick answer is taken only where the whole file's must be the same: an admitted row for a report that stands, none for one that does not.
        // may be another's by now)
        // Older rows of the same name at the same place can change any other.)
        // the kernel admitted them goes by who asked for what first, where cached modules are loaded by need. It decides where the numbers tie.)
        ] {
        all
        all.dedup();
        all.dedup();
        all.extend(self.axioms(session, passed_on.iter().copied(), true));
        all.sort();
        all.sort_by_key(|d| (globals.defs().get(*d as usize).map(|x| x.unfold_rank), *d));
        all.sort_unstable();
        assert!(
        assert!(
        assert!(
        assert!(
        assert_eq!(
        assert_eq!(
        assert_eq!(c.decls[1].depends_on_holes, ["h"]);
        assert_eq!(c.decls[1].depends_on_holes, [format!("{TEXT_MODULE}.h")]);
        assert_eq!(from(h + 1).with_no_body(&c.globals), 0);
        assert_eq!(from(h).with_no_body(&c.globals), 1);
        assert_eq!(settled(0, &|_| {}), Ok(vec!["h".to_string()]));
        assert_eq!(whole.with_no_body(&c.globals), all);
        axioms
        axioms.map(|d| antt_terms::syntax::DefId(*d)).collect()
        axioms.sort();
        axioms.sort_by_cached_key(|d| axiom_named(globals, table, **d));
        beneath: &dyn Fn(&str) -> Option<&'a MayRest>,
        c.decls[1].depends_on_holes.clear();
        c.table.assumed.clear();
        clippy::disallowed_fields,
        clippy::disallowed_fields,
        clippy::disallowed_methods,
        clippy::disallowed_methods,
        clippy::disallowed_methods,
        d.depends_on_refused = d.depends_on_holes.iter().filter(refused).cloned().collect();
        DataName::Record(r) => Some(ItemRef::Record(r)),
        DataName::Sort(s) => Some(ItemRef::Data(s.data)),
        decls: &'d [DeclReport],
        decls: &'d [DeclReport],
        directory: &crate::by_need::Directory,
        else {
        false => known.with_no_body(globals),
        for (module, name) in &directory.outside {
        for (name, holes) in &self.items {
        for (what, file, doctor) in [
        for a in rep.auxiliary.iter().filter(|_| stands) {
        for it in items {
        for item in came.filter(|it| table.whose(*it) == Some(Some(k))) {
        for item in items {
        format!("{BEHIND_THE_ROWS}{said}")
        format!("{TEXT_MODULE}.")
        format!("{}.{}", self.module, self.name)
        globals: &Globals,
        h.bytes(axiom.module.as_bytes());
        h.bytes(axiom.name.as_bytes());
        half(sum)
        hash_of_axioms(&self.axioms(session, [item], true))
        head: crate::artifact::Head<'_>,
        if builtin_module_of(crate::artifact::item_name(globals, item), &[]).is_none() {
        if let Some(&found) = numbers.get(&list[..]) {
        if let Some(axioms) = known.named.1.get(&all) {
        if let Some(mentioned) = mentioned {
        if let Some(of) = of {
        if rep.depends_on_holes.is_empty() {
        if self.items.is_empty() { 0 } else { half(sum) }
        if table.with_no_body()[1] == 0 {
        is_such: fn(&DeclReport) -> bool,
        it
        item: antt_terms::globals::ItemRef,
        item: antt_terms::globals::ItemRef,
        items: impl IntoIterator<Item = antt_terms::globals::ItemRef>,
        k: usize,
        kernels.sort();
        known.named = (own_prefix.to_string(), Map::default());
        known: &mut RestsOn,
        let (_, whole) = admitted(item).filter(|(admission, _)| admission.is_trusted())?;
        let (axioms, holes): (Vec<&u32>, Vec<&u32>) =
        let (mark, items) = serde_json::from_str(said).ok()?;
        let (mut seen, table) = (Map::new(), session.1);
        let (mut whole, all) = (from(0), super::BUILT_IN_AXIOMS.len() + 1);
        let (numbers, id) = self.cell(it);
        let (rows, said) = line.split_once(BEHIND_THE_ROWS)?;
        let axioms = under.iter().filter(|d| is_an_axiom(globals, table, **d));
        let beneath: Vec<_> = directory.modules.iter().map(|m| beneath(m)).collect();
        let by_id = all.clone();
        let c = check_file_with(
        let c = check_file_with(src, opts);
        let came = table.came_since(globals, since).into_iter();
        let defs = c.globals.defs();
        let defs = globals.defs();
        let fault = |what: String| -> ! {
        let from = |looked_at: usize| RestsOn {
        let h = (defs.iter())
        let held = (recent.as_ref())
        let is_a_hole = |d: u32| !table.is_an_axiom(d);
        let known = &mut RestsOn {
        let known = &mut RestsOn::default();
        let list: std::sync::Arc<[u32]> = list.into();
        let listed: Vec<String> = (on_trust_of(globals, table).iter())
        let mut all = self.axioms(session, own.iter().copied(), false);
        let mut all = Vec::new();
        let mut axioms = axioms;
        let mut axioms: Vec<RestedOn> = (under.iter().filter(|d| is_an_axiom(globals, table, **d)))
        let mut c = check_file_with(
        let mut c = check_file_with(
        let mut it = MayRest::default();
        let mut items: Vec<ItemRef> = Vec::new();
        let mut kernels = globals.trust_report().on_trust;
        let mut numbers = numbers.unwrap_or_else(std::sync::PoisonError::into_inner);
        let mut sum = Sha256::new();
        let mut sum = Sha256::new();
        let mut under = std::collections::BTreeSet::new();
        let named = |d: &u32| match table.assumed_as(*d) {
        let nowhere = Span { start: 1, end: 2 };
        let number = 1 + self.lists.numbered(std::sync::Arc::clone(&list)) as u32;
        let numbers = self.numbers.lock();
        let of = (own.match_indices('.').map(|(dot, _)| &own[..dot]))
        let opts = CheckOptions {
        let opts = CheckOptions {
        let opts = CheckOptions {
        let opts = CheckOptions {
        let refused =
        let rejected = settled(0, &|d| {
        let said = said.downcast_ref::<String>().cloned().unwrap_or_default();
        let said = said.expect_err("a helper that the kernel does not hold");
        let said = serde_json::to_string(&(mark, &self.items)).expect("names and numbers");
        let said = settled(0, &|d| {
        let said = Some(mark);
        let said = stopped.expect_err("the check went on");
        let settled = |file: u32, doctor: &dyn Fn(&mut Vec<DeclReport>)| {
        let Some(module) = table.taken_on_trust_with(item) else {
        let Some(name) = (whole.strip_prefix(module)).and_then(|rest| rest.strip_prefix('.'))
        let Some(own) = def.name.strip_prefix(own_prefix) else {
        let src = "abbrev h : Type 1\nh = ?\n\nabbrev b : Type 1\nb = h\n";
        let stands = rep.status == Status::Admitted || rep.assumed;
        let stopped = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
        let under = rests_on(globals, &self.known, item);
        ListedAxiom::such(module, decls, |d| d.status == Status::Axiom)
        match held {
        match it {
        match it {
        match it {
        match number.checked_sub(1) {
        match self.module.is_empty() {
        module: &'d str,
        module: &'d str,
        module: a.module,
        module: module.strip_suffix('.').unwrap_or(module).to_string(),
        move |item| match item {
        name: a.name,
        name: name.clone(),
        number
        numbers.get(id)
        numbers.insert(list, number);
        own: &[antt_terms::globals::ItemRef],
        passed_on: &[antt_terms::globals::ItemRef],
        reason = "asked after a group or a module, for the report's depends_on_holes, which is settled anew in every run and never stored"
        reason = "asked after a group or a module. What a checked file keeps of it is held by reads of its own (ReadKind::RestsOn)"
        reason = "asked after a module's turn, for the reports' depends_on_holes; the record keeps the answer under a mark of all that decides it"
        rep.depends_on_axioms = axioms.into_iter().map(named).collect();
        rep.depends_on_holes = holes.into_iter().map(named).collect();
        return crate::records::NAME_FREE;
        return known.list(found);
        return;
        return;
        self.looked_at = defs.len();
        self.with_no_body
        self.with_no_body += (defs.from(self.looked_at).flatten())
        session: (&Globals, &Table),
        session: (&Globals, &Table),
        session: (&Globals, &Table),
        settle_depends_on_holes(
        since: usize,
        Some((MayRest { items, said }, rows))
        Some(match item {
        Some(OnTrust {
        sum.str(head.seal());
        table.assumed_as(d).is_some() || !def.is_some_and(|it| it.body.is_assumed()),
        table.with_no_body()[0]
        table.with_no_body()[0] <= with_no_body,
        table: &Table,
        themselves: bool,
        true => usize::MAX,
        use antt_terms::globals::ItemRef;
        use antt_terms::globals::ItemRef;
        use antt_terms::globals::ItemRef;
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        } else if known.number_of(it).is_none() {
        })
        })
        })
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
    #[expect(
    #[expect(
    #[expect(
    #[expect(clippy::disallowed_methods, reason = "as `RestsOn::axioms`")]
    #[test]
    #[test]
    #[test]
    #[test]
    (globals, table): (&Globals, &Table),
    (globals, table): (&Globals, &Table),
    (modules.iter())
    (modules.iter())
    (trust.assumed).extend(rested_on.iter().map(|axiom| axiom.whole_name().into()));
    (trust.assumed).retain(|name| (globals.lookup(name)).is_none_or(|d| !table.is_an_axiom(d.0)));
    ) -> antt_text::hash::Digest {
    ) -> impl FnMut(antt_terms::globals::ItemRef) -> antt_text::hash::Digest {
    ) -> impl Iterator<Item = ListedAxiom> + 'd {
    ) -> impl Iterator<Item = ListedAxiom> + 'd {
    ) -> MayRest {
    ) -> u128 {
    ) -> Vec<antt_terms::syntax::DefId> {
    ) -> Vec<RestedOn> {
    ) -> Vec<RestedOn> {
    );
    );
    )]
    )]
    )]
    // (a count that ran low, down to none, would leave every list empty, which says "no hole")
    // (a stack and not recursion: a chain of mentions can be as long as a library)
    // (Beside other walks there is no such count: what they hold open would be passed over for good.)
    // (how an item came in, and the name by which the kernel's list has it)
    // (no reports, no walk of the table: a module loaded from the cache that neither has nor reaches a hole has reports only for its axioms)
    // (the table only gives the definitions with no body their names: [`crate::elab::Shared::assumed`])
    // (with what it mentioned when it was entered: another thread can give it its body meanwhile)
    /// ([`crate::elab::Shared::assumed`]). No text is known to make anything rest on such a one, so the table is
    /// [`entry::Entry::submit`] asks after every group, and a walk over all of them each time would make a session cost the
    /// [`ModuleReport::rests_on`] of a module with the items `own`, which passes on the items `passed_on` of other modules.
    /// [`RestsOn::as_read`] for many items at one time: those that rest on the same share the work.
    /// A sum of `items`; 0 if there is none.
    /// A sum of all that decides what the items of a checked file rest on: the file itself, and the holes under each item of another module that it needs (`beneath`, by that module's name).
    /// doctored.
    /// does not hold, the list is not silently short: antt stops. No text makes such reports, so
    /// empty, and an empty list says that no hole stands under a declaration: antt stops. No text is
    /// For the module's line, under `mark`.
    /// How many of the kernel's definitions have no body. Each is looked at once, when it is first there:
    /// If the count of the definitions with no body ran low, down to none, every list would come out
    /// its name as declared
    /// Its name in the kernel, after the module's name and a dot; a data declaration's is that of its first sort. It need not be a name
    /// its turn began. Here the answer is the kernel's own ([`rests_on`]), and holds no more than rests on a hole.
    /// Its whole name, which is its name in the kernel and in [`antt_terms::globals::TrustReport::on_trust`]: its module's name, a dot, and its own.
    /// Its whole name, which is its name in the kernel: its module's name, a dot, and its own.
    /// known to make the count run low, so it is doctored: every definition looked at, none counted.
    /// Of the module `k`, which is in the kernel: made from source, or loaded whole. `since`: how many items had come as
    /// only: what a group has brought the kernel can be withdrawn until the group is closed, and not after.
    /// square of its size. The count leans on a definition's body never changing, and on being asked for between groups
    /// that the module declares, and may hold dots: antt makes items of its own for a declaration.
    /// The axioms that `item` rests on, as the kernel holds them.
    /// The axioms that `items` rest on, sorted, each once; with `themselves`, those of `items` that are axioms too.
    /// The kernel's definitions with no body are counted as they come in, each looked at once: what has been looked at is not
    /// the name of the module that declares it; empty for a text that is no module
    /// the name of the module that it is an item of: whose checked file, record or part brought it
    /// The number of `list`, which is sorted and not empty.
    /// the place of its declaring name: a place in its module's report ([`ModuleReport::placed`])
    /// The prefix of the kernel names of a text that [`check_file_with`] checks.
    /// these are doctored. (The third fault, a cycle, needs a kernel that breaks its own rule.)
    /// Those of `decls`, the declarations of the module `module`, of which `is_such` is true.
    /// walked again, and the count goes on exactly where it stopped.
    /// What `line` says of a module, with the rows, and the mark under which it was said.
    /// What a [`crate::records::ReadKind::RestsOn`] read of `item` sees now.
    /// What rests on a definition with no body says so even where the table lacks that definition
    /// Where a report that stands has no admitted row at its place, or lists a helper that the kernel
    /// which item of the session's kernel it is
    all
    all.into_iter().collect()
    all.sort_by_cached_key(OnTrust::whole_name);
    asks_what_rests_on()(globals, it)
    assert!(
    assert!(
    came_from: usize,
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
    declared.chain(rests_on.iter().cloned())
    declared: &crate::hash::Set<&str>,
    decls: &'m [DeclReport],
    decls: &mut [DeclReport],
    decls: &mut [DeclReport],
    file: FileId,
    fn a_count_of_the_definitions_with_no_body_that_ran_low_stops_the_check() {
    fn a_report_that_cannot_be_tied_to_the_kernel_stops_the_check() {
    fn cell(&self, it: antt_terms::globals::ItemRef) -> (&crate::sparse::Numbers, u32) {
    fn home() -> String {
    fn list(&self, number: u32) -> &[u32] {
    fn number(&self, list: Vec<u32>) -> u32 {
    fn number_of(&self, it: antt_terms::globals::ItemRef) -> Option<u32> {
    fn such<'d>(
    fn the_definitions_with_no_body_are_counted_as_they_come_in() {
    fn what_rests_on_a_hole_that_the_table_lacks_still_says_so() {
    fn with_no_body(&mut self, globals: &Globals) -> usize {
    for axiom in axioms {
    for d in decls.iter_mut().filter(|_| !known.is_empty()) {
    for d in std::iter::once(first).chain(bodyless) {
    for def in crate::elab::parts::definitions(&came).filter_map(|d| globals.def(d)) {
    for item in globals.item_refs() {
    for rep in decls {
    from: usize,
    globals.lookup(name).map(ItemRef::Def).or_else(a_type)
    globals: &Globals,
    globals: &Globals,
    globals: &Globals,
    globals: &Globals,
    h.bytes(b"antt axioms rested on");
    h.finish()
    helpers
    if axioms.is_empty() {
    if cfg!(debug_assertions) {
    if known.named.0 != own_prefix {
    if let Some(found) = known.number_of(root) {
    if with_no_body == 0 || decls.is_empty() {
    items
    items.retain(|&item| table.taken_on_trust_with(item).is_none_or(own));
    known.extend(own.map(|d| format!("{prefix}{}", d.name)));
    known.list(known.number_of(root).expect("worked out above"))
    known: &'k Known,
    known: &mut crate::hash::TextSet<String>,
    known: &mut RestsOn,
    let (_, name) = (table.assumed_as(d)).expect("an axiom's name is noted where it comes in");
    let a_type = || match globals.lookup_data(name)? {
    let admitted = |item: ItemRef| {
    let all: std::collections::BTreeSet<RestedOn> = (modules.into_iter())
    let assumed = |d| globals.def(d).is_some_and(|x| x.body.is_assumed());
    let came = table.came_since(globals, came_from);
    let declared = ListedAxiom::among(module, decls).map(|a| RestedOn {
    let def = globals.def(antt_terms::syntax::DefId(d));
    let known = Known::default();
    let known = Known::default();
    let listed = |item: ItemRef| {
    let mentions = |it: ItemRef| -> &[ItemRef] {
    let module = (whole.strip_suffix(&**name)).expect("a kernel name ends with the declared name");
    let mut all = Vec::from_iter(globals.item_refs().filter_map(listed));
    let mut bodyless = (globals.defs().from(from).flatten())
    let mut entered: Set<ItemRef> = Set::default();
    let mut h = antt_text::hash::Sha256::new();
    let mut helpers: Map<String, Vec<AuxReport>> = Map::default();
    let mut items = table.came_since(globals, mark);
    let mut stack: Vec<(ItemRef, Option<&[ItemRef]>)> = vec![(root, None)];
    let mut trust = globals.trust_report();
    let mut trust = globals.trust_report();
    let mut used = std::collections::BTreeSet::new();
    let own = decls.iter().filter(|d| d.stands_in_refused());
    let reads = |it: ItemRef| -> &[antt_terms::trace::Read] {
    let recent = since.map(|mark| table.kernel_by_place_since(file, mark));
    let Some(first) = bodyless.next() else {
    let told: Set<String> = rows
    let whole = (globals.def(antt_terms::syntax::DefId(d)))
    let whole = std::cell::OnceCell::new();
    let with_no_body = match table.is_in_parts() {
    mark: usize,
    module: &'m str,
    move |globals, it| rests_on(globals, &known, it).to_vec()
    own: &dyn Fn(&str) -> bool,
    own_prefix: &str,
    own_prefix: &str,
    prefix: &str,
    pub at: Span,
    pub fn whole_name(&self) -> String {
    pub fn whole_name(&self) -> String {
    pub item: antt_terms::globals::ItemRef,
    pub module: String,
    pub module: String,
    pub name: String,
    pub name: String,
    pub(super) fn all_as_read(
    pub(super) fn among<'d>(
    pub(super) fn as_read(
    pub(super) fn as_said(line: &str) -> Option<(MayRest, &str)> {
    pub(super) fn axioms(
    pub(super) fn axioms_under(
    pub(super) fn mark<'a>(
    pub(super) fn of_a_module(
    pub(super) fn of_the_kernel(
    pub(super) fn saying(&self, mark: u128) -> String {
    pub(super) fn sum(&self) -> u128 {
    reason = "a test reads what it likes"
    reason = "an axiom's name, for a list of axioms: as RestsOn::axioms"
    reason = "as RestsOn::axioms"
    reason = "asked after a group or a module, for the report's depends_on_holes, which is settled anew in every run and never stored"
    reason = "asked after a group or a module, for the report's depends_on_holes, which is settled anew in every run and never stored"
    reason = "asked after a module is loaded, for the report's depends_on_holes, which is settled anew in every run and never stored"
    reason = "asked between groups or when a run is over, for an answer that is shown: nothing that is saved goes by it"
    reason = "asked once, when a run is over, to hold its reports to what the kernel holds; nothing that is saved goes by it"
    reason = "asked when a run is over, for an answer that is handed out: nothing that is saved goes by it"
    reason = "asked when a run is over, for an answer that is shown: nothing that is saved goes by it"
    reason = "asked when a run is over, to hold one list of what came in on trust to the other; nothing that is saved goes by it"
    reason = "for the list of a report that no file keeps: the checked file's, an entry's, a part's"
    reason = "the cache's own code: it puts a recorded question again"
    rested_on: &[RestedOn],
    RestedOn {
    rests_on: &'m [RestedOn],
    root: antt_terms::globals::ItemRef,
    rows: impl Iterator<Item = (String, &'d [DeclReport])>,
    since: Option<crate::elab::RowMark>,
    sort_by_name(&mut trust);
    sort_by_name(&mut trust);
    table.is_an_axiom(d)
    table: &Table,
    table: &Table,
    trust
    trust
    trust.assumed.retain(|name| {
    trust.assumed.sort();
    trust.native_answers.sort_by(|a, b| a.item.cmp(&b.item));
    trust.on_trust.sort();
    trust.withheld.sort();
    u128::from_le_bytes(*sum.finish().0.first_chunk().expect("it has 32 bytes"))
    use antt_terms::globals::ItemRef;
    use antt_terms::globals::ItemRef;
    use antt_terms::globals::ItemRef;
    use antt_terms::globals::{DataName, ItemRef};
    use super::*;
    while let Some((it, mentioned)) = stack.pop() {
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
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
    });
    };
    };
    };
    };
    };
    };
    };
#[allow(
#[cfg(test)]
#[cfg(test)]
#[cfg(test)]
#[derive(Clone, Debug, PartialEq, Eq)]
#[derive(Clone, Debug, PartialEq, Eq)]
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
) -> &'k [u32] {
) -> antt_terms::globals::TrustReport {
) -> impl Iterator<Item = RestedOn> + 'm {
) -> Map<String, Vec<AuxReport>> {
) -> Vec<antt_terms::globals::ItemRef> {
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
-> impl Fn(&Globals, antt_terms::globals::ItemRef) -> Vec<u32> + Clone + Send + Sync {
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! What rests on holes, on axioms and on trust.
///
///
///
/// # Panics
/// ([`entry::Finished`] hands out no table, so this cannot be asked of it.) The module was noted as the item came in, from a checked file, a
/// [`antt_terms::globals::TrustReport::on_trust`] with each item's module: every item that the session holds and that its kernel did not
/// [`Elaborating::settle_depends_on_holes`] for the reports `decls` of the module in `file`, whose
/// [`LibraryChecked::opened_for_nothing`] too. (A checked file's own declarations stand in no module's report: [`Checked::decls`].)
/// [`rests_on`] as a closure whose clones share one table of answers.
/// [`settle_depends_on_holes`] goes by.
/// `--allow-holes` the declarations that stand in by their signatures, for their holes or with their bodies refused. It is [`antt_terms::globals::TrustReport::assumed`] with each
/// A host's session asks after every group ([`entry::Entry::submit`]) and a check after every module, so with `since` a report is matched to its kernel item among the rows filled since then.
/// all that these modules prove holds relative to. An axiom of a module that they import and make no use of is not among them.
/// all the modules that a run reports, it has every axiom that the run's imports reach.
/// by what rests on them. In the list they come after the definitions that were admitted with holes. Those, what came on trust and the items in whose checks native
/// check, by their whole names. `globals` and `table` are those of one run: the two fields of a [`LibraryChecked`] or of a [`Checked`].
/// code answered go by name: the order in which a session admits modules varies with `-j` and the cache. `table` is the table of the same run.
/// declarations `declared`, by that declaration: `M.f.@where.g` is a helper of `f`. `own_prefix`: what the module's kernel names begin with. Only a helper's name is given: it is what
/// Every axiom that `modules` declare, in their order and in each module's own, whether or not anything rests on it. Given
/// every build, since an assumption that nobody is told of is the one fault that a list of axioms may not have.
/// Every declaration of `modules` that stands with no body ([`DeclReport::assumed`]), in the order of [`axioms_of`]: the axioms, and in a run under
/// Fills [`DeclReport::depends_on_refused`] of `decls`, the reports of the module whose names begin with `prefix`. `known`: the whole names of the refused bodies that stand in, of the
/// For a module that has just been loaded from its checked file: of the definitions that have come into the kernel since `came_from`, those that are named behind one of the module's
/// Half of a SHA-256. A checksum would not do: a text chooses its holes' names, and could make two states come out alike.
/// Holds the reports of a run to its kernel, when the run is over: each definition that the session holds with no body has a row
/// How a panic ends where the list of what rests on a hole or an axiom cannot be worked out.
/// in antt; or `table` is not the table of the run that filled `globals`; or the caller has itself put items into `globals` on trust.
/// In every build, if the session holds an item on trust of which no module was noted, or whose name does not begin with that module's. That is a fault
/// is listed is held at the end of every run of a build with debug assertions; that it is listed under the right module, by antt's unit tests alone.
/// it does not see an item that is told as an item of a module whose name begins its own module's.
/// It goes by the reports and not by the session ([`antt_terms::Globals::trust_report`] knows only what was opened). A module that
/// items of it refuses one with no body that the line lacks (`crate::artifact`, AXIOMS).
/// kernel names begin `own_prefix`.
/// kernel; those of modules that are then left out of what the run returns too, whose items the session still holds. `from`: how
/// many of the kernel's definitions an earlier call has been through. In
/// modules that were reported before; the module's own are added.
/// name's module beside it, but made of the reports. So it also has the rows of a module that was left unopened, of which the kernel holds
/// nothing. And it has all of the kernel's list but [`BUILT_IN_AXIOMS`] only if it is given every report of the run: of a [`LibraryChecked`], those of
/// Of a definition with no body that no row has told of yet it is not known.
/// One axiom of a run's list ([`axioms_of`]).
/// One kernel item that a run took on trust ([`on_trust_of`]).
/// otherwise, so without this a load that notes nothing would first be met by a host. It reads, and can only panic. It compares whole names, so
/// over the session's rows for each group costs the square of a module's size.
/// record or a part (`crate::carried`): nothing is read off the name. It may be one of [`LibraryChecked::opened_for_nothing`]. That each item
/// rows of its file's `--@ axioms` line, which the file's writer holds to the items of the body, and so does whoever loads the whole body; whoever loads single
/// that says so, an axiom's or a hole's. `rows`: every report that the run made, each with the prefix of its module's names in the
/// The axiom that the kernel holds at `d`. Its kernel name is its module's name, a dot, and its declared name.
/// The axioms among `decls`, the declarations of the module `module`, and then `rests_on`.
/// The axioms that `modules` declare and those that they rest on ([`ModuleReport::rests_on`]), sorted, each once: what
/// The call then costs what the group entered, unless a report has no answer there: that one is looked up in the whole file, as all are without `since`. A walk
/// The hash of a [`crate::records::ReadKind::RestsOn`] read that saw `axioms`, which are sorted.
/// The kernel item that [`crate::artifact::item_name`] calls `name`.
/// The kernel items that came in since `mark` and that no checked file, record or part of a module but those of `own` brought.
/// The kernel lists by ids, which go by which hand came first.
/// The kernel's trust report of `globals`, without those of [`BUILT_IN_AXIOMS`] on which nothing rests but what is built in. It walks every item.
/// The kernel's trust report, with `rested_on` in place of the axioms that the session holds: those go by which modules were opened, not
/// The number of the empty list ([`Answers`]).
/// the run elaborated has a row for each declaration. One that was taken from the cache, loaded or left unopened, has the
/// What `root` rests on, kept for each item on the way ([`Known`]).
/// What parts, in a line of the record, the rows of what rests on a hole from [`MayRest::saying`].
/// With debug assertions a run ends by asking [`on_trust_of`], and holds the answer to the kernel's own list name by name. Nobody in antt asks
const NO_LIST: &str = "The check stops here and gives no verdict. Please report this message to \
const NOTHING: u32 = 0;
fn axiom_named(globals: &Globals, table: &Table, d: u32) -> RestedOn {
fn half(sum: Sha256) -> u128 {
fn is_an_axiom(globals: &Globals, table: &Table, d: u32) -> bool {
impl Answers {
impl ListedAxiom {
impl MayRest {
impl OnTrust {
impl RestsOn {
impl RestsOn {
mod no_list_tests {
pub fn assumed_of(modules: &[ModuleReport]) -> Vec<ListedAxiom> {
pub fn axioms_of(modules: &[ModuleReport]) -> Vec<ListedAxiom> {
pub fn axioms_rested_on<'m>(modules: impl IntoIterator<Item = &'m ModuleReport>) -> Vec<RestedOn> {
pub fn on_trust_of(globals: &Globals, table: &Table) -> Vec<OnTrust> {
pub fn trust_but_for_idle_axioms(globals: &Globals) -> antt_terms::globals::TrustReport {
pub fn trust_over(
pub struct ListedAxiom {
pub struct OnTrust {
pub use antt_formats::head::RestedOn;
pub(crate) fn asks_what_rests_on()
pub(crate) fn audit_what_came_on_trust(globals: &Globals, table: &Table) {
pub(crate) fn hash_of_axioms(axioms: &[RestedOn]) -> antt_text::hash::Digest {
pub(crate) fn hold_the_rows_to_the_kernel<'d>(
pub(crate) fn name_the_refused(
pub(crate) fn what_it_rests_on(globals: &Globals, it: antt_terms::globals::ItemRef) -> Vec<u32> {
pub(super) const BEHIND_THE_ROWS: char = '\u{1e}';
pub(super) fn declared_or_rested_on<'m>(
pub(super) fn helpers_by_declaration(
pub(super) fn item_named(globals: &Globals, name: &str) -> Option<antt_terms::globals::ItemRef> {
pub(super) fn own_since(
pub(super) fn rests_on<'k>(
pub(super) fn settle_depends_on_holes(
pub(super) fn sort_by_name(trust: &mut antt_terms::globals::TrustReport) {
use antt_text::hash::Sha256;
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
