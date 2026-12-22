
































































































                    "the rows that go with {} cannot be written: {why}",
                    &make,
                    &|_, k| make(k),
                    (99, 5, &mut vec![(); helpers]),
                    .collect(),
                    .map(|row| table.rhash(g, *row))
                    // (said of a whole module, by the session: the rows' writer never returns it)
                    _ => None,
                    beneath.extend(outside(c, m, it));
                    DeclReport::new(axiom.name, axiom.kind, Default::default(), axiom.status);
                    false => slice.to_string().into_bytes(),
                    ItemRef::Data(x) => Some(*x),
                    key_of(c, nodes)
                    let name = antt_text::names::Made::Clauses.below(&g.def(*d)?.name);
                    let other = sets.of(n).expect("what a taken set mentions is taken");
                    needs.insert(key_of(c, sets.members(other)));
                    no_part(format!("{ahead}{}{behind}", key_of(c, nodes)))
                    rows[BESIDE] = json!(beside);
                    Some(Node::Item(ItemRef::Def(g.lookup(&name)?)))
                    true => Vec::new(),
                    Vec::from_iter(all.take(n))
                    W::FeltTheLimit(_) => "a limit was felt".to_string(),
                    W::ImportFromSource(s)
                    | W::ARunStopped(s) => s,
                    | W::NotReadBack(s)
                    | W::RoundTrip(s)
                    | W::Unadmitted(s)
                    |all| all.take(n).count(),
                "no order can be found for {}: some of them, each with what was derived for it, mention each other",
                "no parts were written: a module of this check names `{}` of module {1}, which no part can hold: it is a tactic. If every step serves {1}, name it among the step's own modules",
                && (datas.is_empty() && items.len() == rows.len());
                &[],
                &[],
                &datas,
                &prefix,
                &prefix,
                &rows,
                (3 + run as usize, number)
                ([ItemRef::Def(_)], []) => Some(None),
                ([ItemRef::Def(_)], [row]) => Some(Some(table.rhash(g, *row))),
                (c.name)(m)
                (set.iter().map(|e| e.member).chain(lines).map(Node::Row)).collect()
                )
                ))
                .collect(),
                .collect();
                .collect();
                .filter(|gl| !matches!(gl.kind, GlobalKind::Con { .. } | GlobalKind::Field { .. }));
                .filter(|it| c.module_of(*it) != Some(m))
                .filter_map(|it| match it {
                .flat_map(|it| (it.names.iter().map(|i| i.global)).chain(lines_of(it)));
                .map(|m| Node::Item(*m))
                0 => crate::artifact::refused_for(e, true, Refused::NothingAdmitted),
                [antt_formats::parts::ROWS_OF, &table.stable_name(g, *r)].concat()
                _ => crate::artifact::refused_for(e, true, Refused::PartWay),
                _ => None,
                _ => record.then_some(None),
                bare.depends_on_axioms = axiom.depends_on_axioms;
                by_need,
                c.scope_globals,
                Default::default(),
                encoded(c, &left_out, (nodes, &prefix)).map_err(|[ahead, behind]| {
                false,
                first = at;
                format!("the signature of the data declaration {n} was not kept")
                from,
                g,
                g,
                g.set_limits(g.limits().with_stack(stack));
                gl.name,
                globals,
                holds_as_carried(&globals, table, it, then).map_err(Refused::PartWay)?;
                if !beside.is_empty() {
                if lower(module_of(c, n)) == Some(m) && !in_it.contains(&n) {
                items: blob,
                key: key_of(c, nodes),
                keys.join(", ")
                known.ended_in().extend(home.map(|it| it.0.to_string()));
                left_out: bare,
                let (run, number) = crate::elab::parts::run_and_place(r);
                let axioms = left_out[&d].iter().map(|axiom| ItemRef::Def(*axiom));
                let home = written.and_then(|it| it.rsplit_once('.'));
                let line = crate::artifact::axioms_line(std::slice::from_ref(&bare));
                let lines = set.iter().flat_map(|e| e.passes.rows().map(GlobalId));
                let made = (from.try_recv().ok()).or_else(|| share(&mut |k| here(k)));
                let mut bare =
                let set = table.filled(r).map_or(&[][..], |gl| &gl.set[..]);
                let stated = crate::by_need::named_in(g, g.def(d).expect(HELD).ty);
                let why = match e {
                let written = crate::artifact::name_among(g, it).split(".@").next();
                made_ahead(
                made_ahead((500, 7, &mut vec![(); helpers]), &|k| k, &|_, k| k, |all| {
                modules.sort_by_cached_key(Value::to_string);
                named.axioms.insert(bare.name, line.0[0].clone());
                needs: needs.into_iter().collect(),
                no_part(format!(
                Node::Item(it) => Some(crate::artifact::item_name(g, *it)),
                Node::Item(ItemRef::Def(d)) if !left_out.contains_key(d) => {
                Node::Row(_) => None,
                None,
                outside: beneath.into_iter().collect(),
                over(g, known, &[own], &named)
                ready.extend([made.unwrap_or_else(|| from.recv().expect("a helper has it"))]);
                record: (rows.iter().filter(|_| record))
                rests: items.iter().map(|it| rests(c, *it, bare)).collect(),
                row["span"] = json!([0, 0]);
                rows: match rows.is_empty() && datas.is_empty() {
                rows[CHILDREN] = json!(children);
                rows_in.entry(set).or_default().push(r);
                seen,
                stated.into_iter().chain(axioms).map(Node::Item).collect()
                table,
                table,
                true,
                use crate::artifact::NotWritten as W;
                }
                }
                }
                } else if let Node::Item(it) = n {
                })
                })
                })?;
                },
                };
            "what {} rests on is not here what it was in the step that carried it. What this check was handed, and what it has for itself, were not made from one state of the sources",
            && let Some(gl) = table.filled(r)
            && matches!(gl.kernel, KernelRef::Tactic(_))
            &mut Default::default(),
            &part.1.module,
            (at < c.modules).then_some(at)
            (blocks.into_iter().flatten()).for_each(|it| it[2] = json!([]));
            (bytes.into(), header),
            (clusters.iter()).map(|c| (&c.key[..], c.needs.iter().map(|it| &**it).collect()));
            (k * each..n.min((k + 1) * each)).map(|i| catch_unwind(AssertUnwindSafe(|| make(i))));
            (None, _) => unreachable!("a set holds a node, and one without an item holds rows"),
            (None, shelf, false, Some(&imports)),
            (None, Some(Node::Row(r))) => {
            (rank, crate::session::numbered(rank).after),
            (self.place).resize(self.place.len().max(kind + 1), Vec::new());
            (Some(name), _) => name.to_string(),
            )
            )
            ))
            ));
            *held = holds_ahead(ahead, *it, *then);
            *part = afar.read_whole(&header.content)?.0.into();
            .chain(tables.flat_map(crate::artifact::lines_named))
            .collect();
            .collect();
            .filter(|row| row.public && modules_above.contains(&row.table.module));
            .filter(|row| row.public && row.unfold && !table.sealed.contains(&row.global));
            .filter_map(|n| match n {
            .filter_map(|n| module_of(c, n).filter(|of| *of != m))
            .flat_map(|it| mentions(Installed::of(g), *it)))
            .flatten()
            .is_some_and(|d| d.body == antt_terms::globals::DefBody::Withheld)
            .iter()
            .map(c.name)
            .map(|axiom| format!("{}.{}", header.module, axiom.name))
            .map(|it| (it["name"].to_string(), it.clone())))
            .map_err(|_| no_part("the names that it shows cannot be written".into()))?;
            .map_err(|e| {
            .min();
            // (a part is of no text: no row of it has a place)
            // (a stack budget holds only on the thread that measured it)
            // (a tactic is code of the plug-in that supplies its module)
            // (nor the names that a block keeps to itself)
            // (not in the order of the `use` lines)
            // (the equations of a function's clauses go where its body goes)
            0..3 => k,
            [String::new(), why]
            _ => None,
            _ => None,
            _ => std::panic::resume_unwind(Box::new(k)),
            _ => {}
            after,
            all.collect()
            all.count()
            all.push(it);
            alone.extend(index.cluster(k)?.rows(!header.refused.is_empty())?);
            assert_eq!(made(3), 3);
            assert_eq!(made(3), [0, 1, 2]);
            assert_eq!(made(999), Vec::from_iter(0..500));
            assert_eq!(unwound.unwrap_err().downcast_ref::<usize>(), Some(&3));
            begun.0.extend(thread.spawn_scoped(threads, help));
            by_need: c.by_need,
            came: (came.into_iter().map(|it| (it, stated(name(it)), false))).collect(),
            clusters.push(Cluster {
            continue;
            continue;
            continue;
            continue;
            continue;
            continue;
            crate::artifact::item_name(g, it)
            crate::artifact::take_on_trust_unnoted(&mut session, c.items, module);
            declarations: 0,
            Default::default(),
            enter(&rows, None)?;
            exports: exports.map_err(Refused::PartWay)?,
            false => Err("it states an axiom that it does not hold".into()),
            false => Ok(it),
            file,
            first: all.first + index.items_before(k as usize) as u128,
            for (it, then, _) in opened.items_enter((part, k), numbers, &mut globals, table)? {
            for n in nodes.iter().flat_map(|n| named_by(c, *n)) {
            for row in slice["globals"].as_array_mut().into_iter().flatten() {
            GlobalKind::Con { sort } => sets.link(Node::Row(r), Node::Row(sort)),
            GlobalKind::Field { record, .. } => sets.link(Node::Row(r), Node::Row(record)),
            globals,
            hash: header.content.clone(),
            i = self.parent[i] as usize;
            if clusters.iter().any(|c| c.key == whole) {
            if g.limits().stack.is_limited() {
            if let Some((children, beside)) = children {
            if let Some(modules) = rows["modules"].as_array_mut() {
            if let Some(set) = sets.of(Node::Row(r)) {
            if was[i as usize] == i {
            index,
            ItemRef::Data(x) => (&self.known[1], x.0),
            ItemRef::Data(x) => Some((x, session.data_sig(x)?.clone())),
            ItemRef::Def(d) => (&self.known[0], d.0),
            ItemRef::Def(d) => g.def(d).filter(|d| d.body.is_assumed()).map(|_| d),
            ItemRef::Record(r) => (&self.known[2], r.0),
            items.push(table.waiting(n).item);
            items: c.items.into(),
            items: opened.entered,
            items[m].push(it);
            joined.link(row(a), row(b));
            key: c.key.into(),
            last: all.last,
            left_out: c.left_out,
            let (globals, from) = (c.scope_globals, Default::default());
            let (items, blob) =
            let (kind, number) = Joined::kind_and_number(n);
            let (kind, number) = Joined::kind_and_number(nodes[at]);
            let (to, mut make) = (to.clone(), move |k| there(its, k));
            let a_field = |it: &KernelRef| matches!(it, KernelRef::Field(_));
            let at = (c.table.filled(r)?.site.file.0 as usize).checked_sub(1)?;
            let bare = matches!(items[..], [ItemRef::Def(d)] if left_out.contains_key(&d));
            let below = c.rested_on(&[], &passed_on).into_iter();
            let below = c.rested_on(&items, &[]).into_iter();
            let below = stated.as_ref().map_or(mentions(g, it), |it| &it.1);
            let blocks = rows.get_mut("blocks").and_then(Value::as_array_mut);
            let by_need = match (&items[..], &rows[..]) {
            let datas: Vec<DataId> = (items.iter())
            let declared = (rows.iter().filter_map(|r| table.filled(*r)))
            let help = move || while share(&mut make).is_some_and(|it| to.send(it).is_ok()) {};
            let in_it: Set<Node> = nodes.iter().copied().collect();
            let kinds = Vec::from_iter(rows.iter().filter_map(|r| Some(table.filled(*r)?.kernel)));
            let made = |n| {
            let made = |n| {
            let mut beneath: BTreeSet<_> = items.iter().flat_map(|it| outside(c, m, *it)).collect();
            let mut needs: std::collections::BTreeSet<String> = Default::default();
            let mut rows = crate::artifact::interface_of(
            let mut slice = crate::artifact::interface_of(
            let nodes = sets.members(set);
            let passed_on: Vec<ItemRef> = (rows.filter_map(|gl| stands_for(gl.kernel)))
            let places = &mut self.place[kind];
            let record = matches!(&kinds[..], [KernelRef::Record(_), fields @ ..] if fields.iter().all(a_field))
            let refused = declared.filter(|gl| matches!(gl.kernel, KernelRef::Unadmitted));
            let rows = (seen.and_its_blocks())
            let rows = crate::report::keys_sorted(rows).to_string();
            let rows = rows.filter_map(|row| table.filled(row));
            let rows = rows_in.remove(&set).unwrap_or_default();
            let seen = Some(seen);
            let stack = antt_terms::StackBudget::at_thread_entry(antt_terms::STACK_BYTES);
            let terms = ahead.terms();
            let then = (rests.iter()).find(|(of, _)| Some(*of) == name.get(module.len() + 1..));
            let thread = std::thread::Builder::new().stack_size(antt_terms::STACK_BYTES);
            let unwound = std::thread::scope(|threads| threads.spawn(|| made(4)).join());
            let whole = format!("{prefix}{}", axiom.name);
            let why = format!(" does not read back as it was written: {e}");
            make(&Carrying { g, table, told }, k)
            modules_above.extend(t.modules.iter().map(|row| row.table.module.clone()));
            named.passes.extend((c.passes)((g, table), m, seen));
            named.refused.extend(refused.map(|gl| gl.name.to_string()));
            named.rests_on.extend(below.map(|it| (it.module, it.name)));
            named.rests_on.extend(below.map(|it| (it.module, it.name)));
            named.table = Some(rows).filter(|rows| rows != NO_ROWS);
            needs: (c.needs().expect("a part").into_iter().map(Into::into)).collect(),
            no_part(format!(
            Node::Item(_) => None,
            Node::Item(it) => (mentions(Installed::of(g), it).iter())
            Node::Item(it) => Some(*it),
            Node::Item(ItemRef::Data(x)) => (1, x.0),
            Node::Item(ItemRef::Def(d)) => (0, d.0),
            Node::Item(ItemRef::Def(d)) if left_out.contains_key(&d) => {
            Node::Item(ItemRef::Record(r)) => (2, r.0),
            Node::Row(_) => None,
            Node::Row(r) => Some(*r),
            Node::Row(r) => {
            Node::Row(r) => {
            None => made_whole(g, known, own(it)?, it),
            None,
            NotEncodable::NoSignature(n) => {
            NotEncodable::Term(why) => why,
            notes: Vec::new(),
            of.as_array().into_iter().flatten()
            Ok(whole_if_held(c.g, c.table, below[k]).is_some())
            outside,
            places.resize(places.len().max(number + 1), 0);
            places[number] = self.nodes.len() as u32;
            ready.remove(&wanted).expect("just seen")
            record: Vec::from_iter(c.row_hashes().into_iter().flatten().filter(|_| c.record)),
            refused,
            rests,
            return Err(format!(
            return Err(match self.entered {
            return self.nodes.len() - 1;
            rows,
            rows.extend(gl.set.iter().flat_map(|e| e.passes.rows().map(GlobalId)));
            rows.extend(gl.set.iter().map(|e| e.member));
            rows: c.rows.into(),
            scope_globals,
            self.nodes.push(n);
            self.parent.push(first as u32);
            self.parent.push(self.nodes.len() as u32);
            self.parent[i] = self.parent[self.parent[i] as usize];
            self.parent[i] = self.parent[self.parent[i] as usize];
            self.place[kind][number] = at as u32 + 1;
            sets.link(data, Node::Item(ItemRef::Def(derived)));
            sets.link(Node::Row(r), Node::Item(it));
            shares[k].iter().for_each(|it| _ = ahead.of(&terms, *it));
            shown.push(None);
            Shows::All(children, beside) => Some((children, beside)),
            Shows::Nothing => None,
            signatures: came.iter().filter_map(signature).collect(),
            Some((own, named)) => {
            table,
            table.data_sigs.extend(self.signatures);
            table.rests().keep(it, then.whole);
            table_of,
            taken[m].push(set);
            then.iter().for_each(|then| known.keep(*it, then.whole));
            then.map(|it| it.1)
            todo.extend(below.iter().map(|m| (*m, false)));
            todo.extend(mentions(g, it));
            todo.push((it, true));
            true => crate::artifact::take_on_trust_unnoted(&mut session, &[], module).0,
            true => Ok((Opened { axioms, entered: 0 }, Tables { alone, shown })),
            wanted.extend(lines_of(t).map(Node::Row));
            wanted.extend(named_by(c, Node::Row(r)));
            wanted.extend(sets.members(set).iter().filter_map(|n| match n {
            wanted.extend(sets.members(set).iter().flat_map(|n| named_by(c, *n)));
            wanted.extend(t.names.iter().map(|i| Node::Row(i.global)));
            while !ready.contains_key(&wanted) {
            |why: String| format!("no part of module {} can be written: {why}", home.name);
            || (all.iter().flat_map(|t| t.blocks())).filter(|it| it.1 || (c.seen_whole)(m));
            || within(holder) == Some([true; 2]) && within(symbol).is_some_and(|it| !it[0])
            }
            }
            }
            }
            }
            }
            }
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
            })?;
            };
            };
            };
        !self.came.is_empty()
        #[cfg(test)]
        &dyn Fn(ItemRef) -> Option<OwnHashes>,
        &dyn Fn(ItemRef) -> Option<Statement>,
        &mut self,
        &mut self,
        &self,
        &self,
        &self.0.nodes[set..set + rest.take_while(|&&of| of as usize == set).count()]
        (*self.place.get(kind)?.get(number)? as usize).checked_sub(1)
        (below.all(|it| known.get(*it).is_some())).then_some(())?;
        (bytes, header): (shelf::Held<'_>, &Header),
        (kind, number as usize)
        (members.chain(passed_on).filter_map(Value::as_str))
        (n, hands): (usize, &mut [Hand]),
        (part, k): ((shelf::Held<'_>, &Header), u32),
        (part, k): ((shelf::Held<'_>, &Header), u32),
        (rank, after): (u64, u128),
        (refused, came): (Option<antt_text::FrontError>, Vec<ItemRef>),
        (self.came, self.refused)
        (self.ended_in.lock()).unwrap_or_else(std::sync::PoisonError::into_inner)
        (self.told.axioms_under)((self.g, self.table), it)
        (self.told.rested_on)((self.g, self.table), own, passed_on)
        )
        )),
        );
        ..Named::default()
        .chain((0..g.datas().len() as u32).map(|i| ItemRef::Data(DataId(i))))
        .chain((0..g.datas().len() as u32).map(|i| ItemRef::Data(DataId(i))))
        .chain((0..g.records().len() as u32).map(|i| ItemRef::Record(RecordId(i))));
        .chain((0..g.records().len() as u32).map(|i| ItemRef::Record(RecordId(i))));
        .chain(table.modules.iter().map(|row| &row.table.taken_at))
        .collect()
        .collect(),
        .collect();
        .collect();
        .collect();
        .copied();
        .filter(|&m| (c.own)(m))
        .filter_map(|m| (c.table_of)(m))
        .filter_map(|n| match n {
        .flat_map(|it| it.rows().map(GlobalId))
        .map(|(of, name)| (of, name.to_string(), whole(c.g, c.table, it)))
        .map(|(sets, shown)| !sets.is_empty() || shown.is_some())
        .map(|it| (crate::artifact::name_among(g, *it), known(*it)))
        .map(|i| ItemRef::Def(DefId(i)))
        .map(|i| ItemRef::Def(DefId(i)))
        .map_err(|e| format!("interface: {e}"))
        // (a cached table of a module with no child lacks the rows of the blocks that no `pub` row leads to, so those don't count)
        // (a fault for a test to plant: a refusal that leaves items)
        // (A limit of this run is no fault of the part's, at whichever cluster it was met: there is no text to check in the part's
        // (an axiom is a cluster by itself)
        // (declared before the channel, so dropped after it: a helper that waits to send is let go first)
        // (every body of a file may yet come; and one that stays brings the axioms under it)
        // (it came with all the axioms under its body among its mentions)
        // (of two rows for nothing under one name, the last)
        // (the lower ids first, so that a thread finds most of what an item mentions done)
        // (What follows asks for these hashes, so they are made side by side first. Not over interfaces: there a hash can end at a body, and what only the body mentions may never be asked for.)
        // It imports the modules of what it holds mentions, and of the rows that come through its module's table. So its head goes by what is carried alone.
        // place, so nothing hangs on whether earlier clusters came in.)
        ["the items that go with ", " mention each other in a circle"].map(String::from)
        [String::new(), why]
        _ = self.ends_in.set(modules);
        _ = self.interfaces.set(met);
        _ => &[],
        all.flatten().collect()
        assert_eq!((sets.of(row(6)), members(6)), (Some(late), &[row(6)][..]));
        assert_eq!(joined.place.iter().map(Vec::len).sum::<usize>(), 6);
        assert_eq!(members(8), [2, 4, 8].map(row));
        assert_eq!(members(9), [7, 3, 5, 9].map(row));
        assert_eq!(sets.of(row(6)), None);
        axioms: (axioms
        below.sort_unstable();
        body: (apart.then(|| with_its_body(g, table, it))).filter(|body| *body != whole),
        c.by_all((below.len(), hands), &|c, k| {
        came.sort_unstable();
        cells.at(id, || whole);
        cells.get(id)
        Cluster {
        clusters.dedup_by(|a, b| a.key == b.key);
        clusters.reverse();
        clusters.sort_by(|a, b| a.key.cmp(&b.key));
        crate::artifact::enter_tables(
        crate::artifact::note_what_came(&came, module, globals, table);
        crate::by_need::of_two_libraries(c.g, holder, symbol)
        crate::hash::fit(&mut bytes);
        drop(to);
        false => Err(format!(
        fn list(of: &Value) -> impl Iterator<Item = &Value> {
        for &r in &rows_of[m] {
        for &set in &taken[m] {
        for (a, b) in [(7, 3), (5, 9), (2, 4), (9, 3), (8, 4)] {
        for (at, &i) in order.iter().enumerate() {
        for (it, then, _) in &self.came {
        for (it, then, held) in &mut self.came {
        for axiom in (c.axioms)(m) {
        for derived in sd.definitions() {
        for helpers in [0, 1, 5] {
        for helpers in [0, 1, 5] {
        for i in 0..self.nodes.len() {
        for its in helpers.iter_mut().take(shares.saturating_sub(1)) {
        for k in (index.at_opening()).filter(|k| index.holds(*k) == shelf::Holds::RowsAlone) {
        for k in 0..Index::of(bytes, header).clusters() as u32 {
        for t in t.and_its_blocks() {
        g.def(d)
        globals: &Globals,
        globals: &Globals,
        globals: &mut Globals,
        globals: &mut Globals,
        go_through_rests(&mut reading(c.lists), own, |_, _, _| {})?;
        h.bytes(&below.0);
        h.bytes(b"interface");
        h.bytes(name.as_bytes());
        has_a_part[m] = true;
        header.interface_line = Some(Index::held(part, &header)?.table().into());
        heads_joined(&lying(&part), &heads(&headers)).expect("one");
        i
        if !mentions_done {
        if !std::mem::replace(&mut seen[set], true) {
        if (c.own)(m) {
        if found {
        if known.get(it).is_none() && met.insert(it) {
        if known.get(it).is_some() {
        if let KernelRef::Waiting(n) = gl.kernel {
        if let Node::Row(r) = n
        if let Some((seen, children)) = shown[m].as_deref() {
        if let Some(afar) = part.2.clone() {
        if let Some(e) = refused {
        if let Some(it) = stands_for(gl.kernel) {
        if let Some(m) = c.module_of(it).filter(|&m| (c.own)(m)) {
        if let Some(rows) = listed.cluster(k)?.rows(!part.1.refused.is_empty())? {
        if lower(Some(m)).is_none() || matches!(gl.kernel, KernelRef::Waiting(_)) {
        if table.keeps_loaded_signatures {
        imports.extend(rows.map(|row| row.table.home().to_string()));
        imports.retain(|it| !crate::session::is_builtin_module(it) && *it != home.name);
        interface: header.source == OF_AN_INTERFACE,
        ItemRef::Data(x) => &c.g.data(x).expect(HELD).sorts[1..],
        ItemRef::Data(x) => (hashes.data_hash(x)?, None),
        ItemRef::Data(x) => g.data(x).is_some(),
        ItemRef::Data(x) => g.data(x).map_or(&[], |x| &x.mentions[..]),
        ItemRef::Def(d) => (hashes.iface_hash(d)?, Some(hashes.body_hash(d)?)),
        ItemRef::Def(d) => g.def(d).is_some(),
        ItemRef::Def(d) => g.def(d).map_or(&[], |x| &x.mentions[..]),
        ItemRef::Record(r) => (hashes.record_hash(r)?, None),
        ItemRef::Record(r) => g.record(r).is_some(),
        ItemRef::Record(r) => g.record(r).map_or(&[], |x| &x.mentions[..]),
        joined.set_of(Node::Row(GlobalId((3 << 30) + 5)));
        kernel: header.kernel.clone(),
        KernelRef::Con(c) => Some(ItemRef::Data(c.data)),
        KernelRef::Def(d) | KernelRef::Sealed(d) | KernelRef::Field(d) => Some(ItemRef::Def(d)),
        KernelRef::Record(r) => Some(ItemRef::Record(r)),
        KernelRef::Set | KernelRef::Tactic(_) | KernelRef::Unadmitted => None,
        KernelRef::Sort(s) => Some(ItemRef::Data(s.data)),
        KernelRef::Waiting(_) => unreachable!("what is carried has entered"),
        known.keep(it, made);
        led_to.extend(carried.map(Node::Row));
        let (a, b) = (self.set_of(a), self.set_of(b));
        let (ahead, carried) = (table.hashes_ahead(g), carried.filter_map(Node::item));
        let (came, refused) = taken.note(module, globals, table);
        let (cells, id) = self.cell(it);
        let (cells, id) = self.cell(it);
        let (g, (m, natives)) = (c.g, (own[k].0, &own[k].1));
        let (g, table) = (c.g, c.table);
        let (g, table) = (c.g, c.table);
        let (g, table, (m, home)) = (c.g, c.table, (homes[k].0, &homes[k].1));
        let (index, module) = (Index::of(part.0, part.1), &part.1.module);
        let (index, mut alone) = (Index::of(bytes, header), Vec::new());
        let (kind, number) = Joined::kind_and_number(n);
        let (kind, number) = match n {
        let (mut clusters, mut named) = (Vec::new(), Named::default());
        let (mut first, was) = (0, std::mem::take(&mut self.parent));
        let (name, mut bytes) = ((c.name)(m), Vec::new());
        let (outcome, mut came) =
        let (part, numbers) = (
        let (rests, outside) = c.rests(&header.module).expect("a part");
        let (Some(gl), Some(m)) = (table.filled(r), module_of(c, Node::Row(r))) else {
        let (to, from) = std::sync::mpsc::sync_channel(64);
        let all = (c.table_of)(m);
        let all = (named.chain(axioms.map(ItemRef::Def))).chain(items[m].iter().copied());
        let all = all.filter(|it| met.insert(*it));
        let all = crate::session::numbered(rank);
        let axiom = self.axioms.iter().filter(|axiom| **axiom == c.key);
        let axiom = |it: &ItemRef| match *it {
        let axioms = header.head().without_bodies("")?;
        let axioms = items[m].iter().flat_map(|it| c.axioms_under(*it));
        let axioms: Vec<String> = (axioms.iter())
        let beneath: BTreeSet<_> = all.flat_map(|it| outside(c, m, it)).collect();
        let blocks =
        let bodyless = antt_text::binary::Bodyless::OfAPart(axiom.cloned().collect());
        let c = index.cluster(k as usize)?;
        let came = Vec::from_iter(self.came.iter().map(|it| it.0));
        let came = |_| mentioned.iter().filter_map(axiom).collect();
        let carried = taken.iter().flatten().flat_map(|set| sets.members(*set));
        let carried = through.chain(lines).filter(|r| named_above.contains(r));
        let children = match how {
        let clusters = Vec::from_iter(order.into_iter().map(|at| &clusters[at]));
        let data = Node::Item(ItemRef::Data(DataId(*d)));
        let ended = ended.map(|(own, named)| over(Installed::of(g), table.rests(), &[own], &named));
        let ended = statement(g, table, it);
        let exports = rows_enter((part, tables), (file, None), &globals, to, table_of);
        let found = here.is_some() && then.stated == here;
        let gl = table.whether_it_waits_or_not(row);
        let hash = |k: usize| {
        let held = taken[m].iter().flat_map(|set| sets.members(*set));
        let held = |it: &String| index.cluster_of(it).is_some_and(|k| index.key(k) == *it);
        let here = stated(g, table, it, &came);
        let holds = |&(it, then): &(_, _)| holds_ahead((&ahead, &terms, known), it, then);
        let imports: Vec<String> = imports.into_iter().collect();
        let in_order = (0..shares).flat_map(|wanted| {
        let k = Some(next.fetch_add(1, Ordering::Relaxed)).filter(|k| *k < shares)?;
        let late = sets.0.set_of(row(6));
        let least = (nodes.iter())
        let lines = seen().flat_map(lines_of);
        let made =
        let made = match stated {
        let make = |k: usize| match k {
        let members = rows.flat_map(|row| list(&row["set"]).map(|it| &it[0]));
        let members = |r| sets.members(sets.of(row(r)).expect("met"));
        let mut begun = crate::session::Helpers::default();
        let mut below = mentions(ahead.items(), it).iter();
        let mut below = with_no_whole(ahead.items(), table.rests(), wanted);
        let mut imports: std::collections::BTreeSet<String> = (led_to.into_iter())
        let mut joined = Joined::default();
        let mut joined = Joined::default();
        let mut led_to: Vec<Node> = held.flat_map(|n| named_by(c, *n)).collect();
        let mut met = Set::new();
        let mut order = Vec::from_iter(0..self.nodes.len() as u32);
        let mut own: Vec<_> = (items[m].iter().map(|it| rests(c, *it, false))).collect();
        let mut ready = std::collections::BTreeMap::new();
        let mut rests = Vec::new();
        let mut rows_in: Map<usize, Vec<GlobalId>> = Map::new();
        let mut session = session.taking_bodyless(bodyless).numbering(numbering);
        let mut sets = joined.listed();
        let name = |it| crate::artifact::item_name(session.globals(), it);
        let named = (items[m]
        let needs =
        let needs = Vec::from_iter(needs);
        let no_part =
        let nodes = Vec::from_iter(order.iter().map(|&i| self.nodes[i as usize]));
        let numbering = antt_text::binary::Numbering {
        let order = in_their_order(&needs).map_err(|keys| {
        let outcome = outcome.and_then(|it| match c.key.ends_with(".refused_part_way") {
        let own = ahead.of(terms, it)?;
        let own = |name, it| rests.push((name, it));
        let passed_on = list(&self.shown["uses"]).map(|row| &row["of"]);
        let prefix = format!("{}.", home.name);
        let rest = self.0.parent[set..].iter();
        let row = |r| Node::Row(GlobalId(r));
        let rows = handed_on(table, shown)
        let rows = seen().flat_map(|it| &it.modules).chain(through);
        let rows = self.alone.iter().flat_map(|rows| list(&rows["globals"]));
        let sealed = sealed_of(home, &named, &imports, &clusters).map_err(no_part)?;
        let seen = all.outside().with_hidden_blocks_shut();
        let seen = || shown[m].iter().flat_map(|it| it.0.and_its_blocks());
        let session = antt_text::Session::on_globals(&mut *globals);
        let set = sets.0.set_of(n);
        let shares = Vec::from_iter(below.chunks(256));
        let shown = (c.shown)(m);
        let shown = shown.ok_or("its interface line does not parse")?;
        let signature = |it: &ItemRef| match *it {
        let Some((how, all)) = (c.shown)(m).zip((c.table_of)(m)) else {
        let Some(m) = lower(module_of(c, n)) else {
        let Some(mut i) = self.place_of(n) else {
        let stated = ends(it);
        let stated = |name: &str| {
        let table = (c.table_of)(m).filter(|_| (c.own)(m) || shown.is_some());
        let tables = self.alone.iter().chain([&self.shown]);
        let tables = || all.iter().chain(blocks().map(|it| it.0));
        let taken = self.the_kernel_takes((part, k), numbers, globals);
        let taken = taken.map_err(Refused::PartWay)?;
        let terms = ahead.terms();
        let then = then.filter(|then| then.body.is_none())?;
        let there = |(g, table): &mut Hand, k| {
        let through = (tables().flat_map(|t| &t.modules))
        let through = tables().flat_map(|t| &t.names);
        let through = through.filter(|i| i.public && named_above.contains(&i.global));
        let through = through.flat_map(|i| i.passes.rows().map(GlobalId).chain([i.global]));
        let to = (table, scope_globals, index);
        let told = self.told;
        let wanted = owned.into_iter().chain(carried).collect();
        let why = format!(" cannot be written in the items' binary form: {why}");
        let why = match e {
        library: header.library.clone(),
        made_ahead((n, 8, hands), &|k| make(self, k), &there, |all| {
        made_ahead((shares.len(), 1, hands), &hash, &|_, k| hash(k), |all| {
        made_under: header.made_under.clone(),
        make: &(dyn Fn(&Carrying<'_>, usize) -> Result<T, String> + Sync),
        match (least, nodes.first()) {
        match axioms.iter().all(held) {
        match gl.kind {
        match it {
        match n {
        match self {
        module: &str,
        module: &str,
        name: header.module.clone(),
        natives: Vec::new(),
        Node::Item(it) => c.module_of(it),
        Node::Row(r) => {
        None => crate::scope::NotCarried::All,
        None => Vec::from_iter(0..listed.clusters()),
        not_pub: 0,
        numbers: (u64, u128),
        Ok((home.name.clone(), sealed))
        Ok((name, bytes))
        Ok(came)
        Ok(Loaded {
        Ok(Taken::of(&session, (outcome.err(), came), stated))
        order.sort_by_key(|&i| self.parent[i as usize]);
        own.sort_by(|a, b| a.0.cmp(&b.0));
        put_rests(&mut bytes, &name, &own, &Vec::from_iter(beneath));
        put_str(&mut bytes, &(c.content)(m));
        put_str(&mut bytes, natives);
        return body == here && ended == Some(then.whole) && then.whole == whole(g, table, it);
        return Err("another build of antt wrote it".into());
        return Err("no parts were written: a fault in antt, not in your text: a set was to be handed on before its members were looked up; please report this".into());
        return Err("the file has no `--@ seal` line".into());
        return found;
        return Ok((parts.swap_remove(at).0, headers.swap_remove(at)));
        return Vec::new();
        rows_of[m].push(r);
        seen.resize(sets.0.nodes.len(), false);
        self,
        self.entered += came.len();
        self.interfaces.get().is_some()
        self.note(taken, &part.1.module, globals, table)
        self.parent[a.max(b)] = a.min(b) as u32;
        self.refused.is_none()
        self.rests().interfaces.get()
        self.table.whose(it).flatten()
        self.told
        session: &antt_text::Session<&mut Globals>,
        Sets(Joined { nodes, ..self })
        shown.push(Some(Box::new((seen, children))));
        shown: Option<Value>,
        Some((k, Vec::from_iter(made)))
        Some(_) => crate::scope::NotCarried::ThePrivate,
        Some(_) => Vec::from_iter(listed.at_opening()),
        Some(made_whole(ahead.items(), known, own, it) == then.whole)
        Some(self.0.parent[self.0.place_of(n)?] as usize)
        stated,
        stated: impl Fn(&str) -> Option<Rests>,
        table.map_or(Vec::new(), |t| unfoldable_above(&t, shown.as_ref()))
        table.rests().keep(it, then.whole);
        table: &mut Table,
        table: &mut Table,
        table: &mut Table,
        Taken {
        taken: Taken,
        then.iter().for_each(|then| known.keep(*it, then.whole));
        true => Ok(()),
        use antt_text::binary::NotEncodable;
        Vec::from_iter(rows.map(|row| row.global))
        Vec::from_iter(shares[k].iter().map(holds))
        wanted.extend(it.names.iter().map(|i| Node::Row(i.global)));
        wanted.extend(lines_of(it).map(Node::Row));
        while self.parent[i] as usize != i {
        whole,
        with(&mut in_order.map(|made| made.unwrap_or_else(|it| resume_unwind(it))))
        {
        |e| {
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        } else if met.insert(row) {
        })
        })
        })
        });
        });
        });
        })?;
        })?;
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
    "it is an interface's, and this check was not told to take interfaces";
    #[test]
    #[test]
    #[test]
    #[test]
    &'a antt_terms::syntax::Terms,
    &'a antt_text::digest::Ahead<'a>,
    &'a Wholes,
    (crate::artifact::item_name(g, it).to_string(), rests)
    (file, shelf): (FileId, Option<&Arc<Shelf>>),
    (first.into_iter().chain(more))
    (globals, loaded)
    (mentions(Installed::of(g), it).iter()).for_each(|m| _ = whole(g, table, *m));
    (n, each, helpers): (usize, usize, &mut [H]),
    (nodes, prefix): (&[Node], &str),
    (own, ends): (
    (part, tables): ((shelf::Held<'_>, &Header), Tables),
    (table, scope_globals, index): (&mut Table, &mut GlobalTable, &mut crate::incr::NameIndex),
    (table.names.iter()).filter(move |row| shown.is_none() || row.public)
    (table.names.iter().map(|row| &row.passes))
    ) -> (Vec<Came>, Option<antt_text::FrontError>) {
    ) -> Result<(Opened, Tables), String> {
    ) -> Result<Taken, String> {
    ) -> Result<Vec<Came>, Refused> {
    ) -> Result<Vec<Came>, Refused> {
    ) -> Result<Vec<T>, String> {
    ) -> Taken {
    ),
    )?;
    // (a stack and not recursion: a chain of mentions can be as long as a library)
    // (and whoever reads an interface can have the modules beside its roots)
    // (Every row of an own table, `pub` or not: a load of the module's file looks each of them up. A row that denotes a lower MODULE
    // (so that a check which was not told to take interfaces refuses their parts, however it is handed them)
    // (the walk skips all but lower nodes, and most of what own items mention is own. These are items, so `named_above` loses nothing)
    // (what unwinds here is met again by the caller, who knows the file)
    // ---- closed under mention, set by set. (An item that no row stands for is a set by itself.)
    // ---- each module's part
    // ---- the rows of each lower module, in the order in which they were filled; which nodes go together; what the own modules mention
    // a set's key: [`Cluster::key`]
    // calls for a part of it, even an empty one, and is among `on_the_lines`.)
    // what a node mentions: an item, by the kernel's list, or its statement alone; a `ruleset`'s row, its members
    /// [`crate::artifact::Stated::passes`] of these rows of a module's table
    /// `make(0)`, `make(1)` and so on below `n`, in order, or the first `Err` among them. This thread and `hands` make them ahead, so some past that `Err` are made too.
    /// `None`: the session neither reads nor writes an interface.
    /// `shown`: the interface object of its table.
    /// a module's whole table, if the session holds it
    /// all its `pub` rows; and these are its `pub` children, and [`beside_an_item`]
    /// an empty one: an own file is used only if each of them can be had
    /// by kind and number: the node's place plus one; 0 if it has not been met. Each run of rows' ids is a kind of its own.
    /// by place: an earlier place of the same set, or the place itself
    /// From now on, the hash of a definition of these modules is of its type alone, if it can enter without its body (the module doc, AN INTERFACE).
    /// how many items have entered
    /// how many modules the graph has
    /// Keeps `whole`, unless one is kept already.
    /// nothing: it came as a part that shows nothing
    /// Puts the nodes of each set side by side, in the order in which they were met. Make no link after this.
    /// the axioms that a module's items rest on, and those of other modules that it passes on
    /// the axioms that an item rests on, in the order of their names
    /// the content hash of a module's checked file
    /// The first half of [`Opened::items_enter`], which any hand can do. The second is owed.
    /// the interface object of its table
    /// The items of the cluster `k`, admitted on trust, each with what the cluster states that it rests on. Its definitions get their numbers by their places in the part.
    /// the lower modules that stand on a line of an own module's checked file, or that a row of its table denotes. Each gets a part, even
    /// The module that brought an item. `None`: the build's own, or nobody's.
    /// the modules or named blocks that declare the definitions at which a hash has ended
    /// the names on its `axioms` line
    /// the reports of the axioms that a module declares
    /// the rows of the clusters that hold no item
    /// The rows, by their stable names, that are looked up when the part's own enter.
    /// The set that `n` is in, if it has been met.
    /// The set that `n` is in. A node that has not been met is a set by itself from now on.
    /// The two halves of [`hold_ahead`].
    /// what is shown of a lower module
    /// whether a module can come as a part: it lies under a plug-in's root. Any other is at hand in every step, so no part of it is
    /// whether a module is one of the run's own
    /// whether a module may have a child, which sees more of it than its `pub` rows lead to
    /// whether the module lies under a root of the interface that is written, and whether this step has checked it
    /// Whether the session reads or writes an interface.
    /// written
    [g.defs().len(), g.datas().len(), g.records().len()]
    all
    All(Vec<String>, Vec<(String, bool)>),
    all.expect("none is refused").into_iter().collect()
    all.map(|row| row.global).chain(lines).collect()
    alone: Vec<Value>,
    antt_formats::parts::joined(&lying(parts), &heads(&all_held(parts)?))
    antt_text::binary::read_back_with(&lists, &blob, source, &items, data_sig, prefix).map_err(
    antt_text::names::Made::Unfolding.above(&def.name)?;
    axioms: Vec<String>,
    axioms_under: &dyn Fn(ItemRef) -> Vec<DefId>,
    bytes: &[u8],
    c: &Carrying<'_>,
    c: &Carrying<'_>,
    c: &Carrying<'_>,
    came: Vec<Came>,
    change(&mut clusters);
    clippy::disallowed_fields,
    clippy::disallowed_methods,
    clusters.iter_mut().for_each(|c| c.by_need = None);
    drop((wanted, seen));
    dyn Fn(Session<'_>, usize, &ModuleExports) -> Vec<crate::elab::around::Row> + Sync + 'a;
    ended_in: std::sync::Mutex<BTreeSet<String>>,
    ends_in: std::sync::OnceLock<Set<usize>>,
    entered: usize,
    exports.hidden = crate::scope::LeftOut::of_a_part(match tables.shown.get(CHILDREN) {
    file: FileId,
    fn a_row_of_a_walk_takes_no_room_for_the_ids_below_it() {
    fn an_unwinding_waits_for_its_turn() {
    fn axioms_under(&self, it: ItemRef) -> Vec<DefId> {
    fn by_all<T: Send>(
    fn cell(&self, it: ItemRef) -> (&antt_text::digest::Cells, u32) {
    fn deref(&self) -> &Told<'a> {
    fn item(&self) -> Option<ItemRef> {
    fn keep(&self, it: ItemRef, whole: Digest) {
    fn kind_and_number(n: Node) -> (usize, usize) {
    fn link(&mut self, a: Node, b: Node) {
    fn listed(mut self) -> Sets {
    fn members(&self, set: usize) -> &[Node] {
    fn module_of(&self, it: ItemRef) -> Option<usize> {
    fn of(&self, n: Node) -> Option<usize> {
    fn place_of(&self, n: Node) -> Option<usize> {
    fn rested_on(&self, own: &[ItemRef], passed_on: &[ItemRef]) -> Vec<RestedOn> {
    fn set_of(&mut self, n: Node) -> usize {
    fn the_members_of_a_set_stand_in_the_order_in_which_they_were_met() {
    fn what_is_made_ahead_comes_in_order() {
    for &m in c.on_the_lines {
    for ((d, _), sd) in table.all_derived() {
    for ((part, _), header) in parts.iter_mut().zip(&headers) {
    for (it, then) in these {
    for (name, below) in named {
    for it in all.filter(|it| is_there(g, *it)) {
    for it in shown.iter().flatten().flat_map(|it| it.0.and_its_blocks()) {
    for k in clusters {
    for m in 0..c.modules {
    for r in table.all_entered() {
    for t in (0..c.modules)
    g: &Globals,
    g: &Globals,
    g: &Globals,
    g: Installed<'_>,
    globals: &Globals,
    h.bytes(b"antt-rests-2");
    h.finish()
    hands: &mut [Hand],
    hands: &mut [Hand],
    header.head_intact(bytes)?;
    header.part.ok_or("the file has no `--@ part` line")?;
    header: &Header,
    headers.iter().map(|it| &it.stated).collect()
    helpers: usize,
    here: &dyn Fn(usize) -> T,
    home: &dyn Fn(usize) -> Home,
    home: &dyn Fn(usize) -> Home,
    if !(hands.is_empty() || table.rests().over_interfaces()) {
    if header.directory > 0 {
    if header.kernel != crate::artifact::kernel_id() {
    if header.seal.is_empty() {
    if let Some(at) = one_has_all(&lying(&parts), &heads(&headers))? {
    if let Some(body) = then.body {
    if matches!(it, ItemRef::Def(d) if withheld(d)) {
    if over_interfaces {
    if table.a_row_was_missed() {
    index: &mut crate::incr::NameIndex,
    interfaces: std::sync::OnceLock<crate::interface::Met>,
    it: ItemRef,
    it: ItemRef,
    Item(ItemRef),
    items
    known.get(of)
    known: &Wholes,
    known: [antt_text::digest::Cells; 3],
    left_out: &Arc<Map<DefId, Vec<DefId>>>,
    let (ahead, known) = (table.hashes_ahead(g), table.rests());
    let (g, table) = (c.g, c.table);
    let (g, table, told) = (c.g, c.table, c.told);
    let (home, mut named, imports, shown) =
    let (mut met, mut all) = (Set::new(), Vec::new());
    let (mut met, mut items) = (Set::new(), Vec::new());
    let (next, shares) = (AtomicUsize::new(0), n.div_ceil(each));
    let (own, named) = statement(g, table, it)?;
    let (part, headers) = ([(bytes.to_vec().into(), 0)], [held(bytes).expect("a part")]);
    let (source, encode) = (Source::of(c.g), c.encode);
    let all = (0..g.defs().len() as u32)
    let all = c.by_all((shut.len(), hands), &axioms);
    let all = tables_handed_on(handed, shown).flat_map(|it| handed_on(it, shown));
    let all = || crate::hash::TextSet::from_iter(part.1.imports.iter().map(|it| &*it.module));
    let all_items = (0..g.defs().len() as u32)
    let apart = stated.is_some() && !left_out && table.rests().over_interfaces();
    let axioms = axioms_under(it).into_iter().map(ItemRef::Def);
    let axioms = header.axioms.iter().filter_map(|line| line.0.as_array());
    let axioms = |c: &Carrying<'_>, k: usize| Ok((shut[k], c.axioms_under(ItemRef::Def(shut[k]))));
    let blob = (encode.0)(&lists, source, &items, data_sig).map_err(|e| {
    let blocks = table.blocks().filter(move |it| shown.is_none() || it.1);
    let bytes = joined(&parts)?;
    let bytes = part.bytes();
    let clusters = lying_in(&header, bytes).expect("a part");
    let clusters = match shelf {
    let data_sig = &|x| c.table.data_sig(x).cloned();
    let def = g.def(d)?;
    let ends = |it| of_one(it)?.then(|| statement(g, table, it))?;
    let exports = enter(&tables.shown, shelf.filter(|it| it.shows() > 0))?;
    let first = (of != m).then(|| ((c.name)(of), crate::artifact::item_name(c.g, it)));
    let g = c.g;
    let hashes = table.hashes(g);
    let header = Header::parse(bytes).expect("a part");
    let header = held(&bytes)?;
    let helpers = &mut vec![(); helpers];
    let here = with_its_body(g, table, it);
    let hold = |k: usize| {
    let holds = std::panic::catch_unwind(std::panic::AssertUnwindSafe(holds));
    let holds = || {
    let home = Home {
    let homes = Vec::from_iter(with_a_part.map(|m| (m, home(m))));
    let imports = |of: &str| lines.get_or_init(all).contains(of);
    let ItemRef::Def(d) = it else { return None };
    let items = crate::artifact::in_order(Installed::of(c.g), items).map_err(|_| {
    let items = nodes.iter().filter_map(Node::item).collect();
    let key_of = |c: &Carrying<'_>, nodes: &[Node]| -> String {
    let known = |it| known.get(it).expect("made before");
    let left_out = Arc::new(left_out(c, hands));
    let lines = std::cell::OnceCell::new();
    let lines = tables_handed_on(handed, shown).flat_map(lines_of);
    let listed = Index::of(part.0, part.1);
    let lists = antt_text::binary::NodeLists::leaving_out(Arc::clone(left_out));
    let loaded = opened.and_then(|(mut opened, tables)| {
    let lower = |m: Option<usize>| m.filter(|&m| !(told.own)(m) && (told.can_be_a_part)(m));
    let mentioned = mentions(Installed::of(g), it);
    let mentioned = owned.iter().flat_map(|it| named_by(c, Node::Item(*it)));
    let module_of = |c: &Carrying<'_>, n: Node| match n {
    let more = sorts.iter().map(|sort| (String::new(), &*sort.name));
    let mut clusters = lying_in(&headers[0], bytes).expect("a part");
    let mut clusters = Vec::from_iter(clusters.into_iter().map(owned));
    let mut enter = |rows: &Value, shelf| {
    let mut exports = exports.with_hidden_blocks_shut();
    let mut h = antt_text::hash::Sha256::new();
    let mut has_a_part: Vec<bool> = (taken.iter().zip(&shown))
    let mut header = Header::but_the_interface(bytes)?;
    let mut headers = all_held(&parts)?;
    let mut items: Vec<Vec<ItemRef>> = vec![Vec::new(); c.modules];
    let mut modules_above = std::collections::BTreeSet::new();
    let mut named: Vec<(&str, Digest)> = (below.iter())
    let mut out = (c.by_all((own.len(), hands), &of_one)).expect("none is refused");
    let mut out = c.by_all((homes.len(), hands), &part_of)?;
    let mut rows_of: Vec<Vec<GlobalId>> = vec![Vec::new(); c.modules];
    let mut seen: Vec<bool> = Vec::new();
    let mut sets = Joined::default();
    let mut sets = sets.listed();
    let mut shown = Vec::new();
    let mut taken: Vec<Vec<usize>> = vec![Vec::new(); c.modules];
    let mut todo = vec![(of, false)];
    let mut wanted: Vec<Node> = Vec::new();
    let named = Named {
    let named = Vec::from_iter(BTreeSet::from_iter(named.into_iter().chain(axioms)));
    let named = Vec::from_iter(crate::by_need::named_in(g, def.ty));
    let named_above: Set<GlobalId> = (wanted.iter())
    let named_by = |c: &Carrying<'_>, n: Node| -> Vec<Node> {
    let of_one = |c: &Carrying<'_>, k: usize| {
    let of_one = |it| Some(table.rests().ends_in.get()?.contains(&table.whose(it)??));
    let of_one = |table: &'_ ModuleExports| {
    let opened = (header.intact(bytes)).and_then(|()| Opened::of((bytes.into(), header), shown));
    let opened = opened.map_err(Refused::NothingAdmitted);
    let over_interfaces = known.over_interfaces();
    let own = (0..c.modules).filter(|&m| (c.own)(m));
    let own = own_hashes(g, table, it).expect(HELD);
    let own = Vec::from_iter([own.0].into_iter().chain(own.1));
    let own = Vec::from_iter(own.map(|m| (m, home(m).natives.join(" "))));
    let own = |it| own_hashes(g, table, it);
    let owned = Vec::from_iter(all_items.filter(|it| c.module_of(*it).is_some_and(c.own)));
    let owned = |c: Lying<'_>| {
    let part = part.into();
    let part_of = |c: &Carrying<'_>, k: usize| {
    let rests = Rests {
    let rows = (0..c.modules).flat_map(|m| {
    let sealed = rows.filter_map(|r| c.table.filled(r)?.opens_by());
    let share = |make: &mut dyn FnMut(usize) -> T| {
    let shares = Vec::from_iter(these.chunks(64));
    let shown = serde_json::from_slice(header.interface_in(bytes)).ok();
    let shut = crate::by_need::shut_under(c.g, &sealed.collect::<Vec<_>>(), &spared);
    let Some(of) = c.module_of(it) else {
    let sorts = match it {
    let spared = |holder, symbol| {
    let stated = stated(g, table, it, &|it| c.axioms_under(it));
    let whole = whole(g, table, it);
    let with_a_part = (0..c.modules).filter(|&m| has_a_part[m]);
    let withheld = |d| {
    let within = |d| c.module_of(ItemRef::Def(d)).map(c.under_a_root_here);
    made_ahead((shares.len(), 1, helpers), &hold, &|_, k| hold(k), |all| {
    made_whole(Installed::of(g), table.rests(), own, it)
    match it {
    match it {
    match kernel {
    match then.is_some_and(|then| holds(g, table, it, &then)) {
    matches!(holds, Ok(Some(true)))
    mut globals: Globals,
    named.iter().for_each(|it| _ = whole(g, table, *it));
    named.sort();
    named.table = shown.map(|_| String::from_utf8_lossy(headers[0].interface_in(bytes)).into());
    nodes: Vec<Node>,
    Nothing,
    of: ItemRef,
    Ok((bytes.into(), header))
    Ok((items, blob))
    Ok(exports)
    Ok(header)
    Ok(out)
    out
    out.sort();
    out.sort();
    over(g, known, &own, mentions(g, it))
    own.iter().for_each(|own| h.bytes(&own.0));
    parent: Vec<u32>,
    parts.iter().map(|(bytes, _)| held(bytes)).collect()
    parts.iter().map(|it| ((&it.0).into(), it.1)).collect()
    place: Vec<Vec<u32>>,
    pub axioms: &'a (dyn Fn(usize) -> Vec<DeclReport> + Sync),
    pub axioms_under: &'a (dyn Fn(Session<'_>, ItemRef) -> Vec<DefId> + Sync),
    pub can_be_a_part: &'a (dyn Fn(usize) -> bool + Sync),
    pub content: &'a (dyn Fn(usize) -> String + Sync),
    pub encode: ItemEncoder,
    pub fn interfaces(&self) -> Option<&crate::interface::Met> {
    pub g: &'a Globals,
    pub modules: usize,
    pub name: &'a (dyn Fn(usize) -> String + Sync),
    pub on_the_lines: &'a [usize],
    pub own: &'a (dyn Fn(usize) -> bool + Sync),
    pub passes: &'a PassesOf<'a>,
    pub rested_on: &'a AxiomsOf<'a>,
    pub scope_globals: &'a GlobalTable,
    pub seen_whole: &'a (dyn Fn(usize) -> bool + Sync),
    pub shown: &'a (dyn Fn(usize) -> Option<Shows> + Sync),
    pub table: &'a Table,
    pub table_of: &'a (dyn Fn(usize) -> Option<Arc<ModuleExports>> + Sync),
    pub told: &'a Told<'a>,
    pub under_a_root_here: &'a (dyn Fn(usize) -> [bool; 2] + Sync),
    pub(crate) fn ended_in(&self) -> std::sync::MutexGuard<'_, BTreeSet<String>> {
    pub(crate) fn get(&self, it: ItemRef) -> Option<Digest> {
    pub(crate) fn has_items(&self) -> bool {
    pub(crate) fn hold(&mut self, ahead: Ahead<'_>) {
    pub(crate) fn is_whole(&self) -> bool {
    pub(crate) fn items_enter(
    pub(crate) fn keep(&self, known: &Wholes) {
    pub(crate) fn note(
    pub(crate) fn note(
    pub(crate) fn of(
    pub(crate) fn of(
    pub(crate) fn over_interfaces(&self) -> bool {
    pub(crate) fn rows_named(&self) -> impl Iterator<Item = &str> {
    pub(crate) fn the_kernel_takes(
    pub(crate) fn will_be_over(&self, met: crate::interface::Met) {
    pub(crate) fn will_end_in(&self, modules: Set<usize>) {
    rank: u64,
    reason = "the cache's own code: it writes and loads a module's saved file"
    refused: Option<antt_text::FrontError>,
    Row(GlobalId),
    scope_globals: &mut GlobalTable,
    sealed_of(&home, &named, &[], &Vec::from_iter(&clusters)).expect("it has an index")
    sealed_part(&home, &named, &imports, &clusters).expect("it has an index")
    shown: Option<&'t Shows>,
    shown: Option<&'t Shows>,
    shown: Value,
    signatures: Vec<(antt_terms::syntax::DataId, antt_terms::data::DataSig)>,
    Some((table.hashes(g).iface_hash(d).expect(HELD), named))
    Some(match it {
    Some(over(Installed::of(g), table.rests(), &[own], &named))
    std::iter::once(table).chain(blocks.map(|it| &**it.0))
    std::thread::scope(|threads| {
    table.rests().keep(it, here);
    table: &'t ModuleExports,
    table: &'t ModuleExports,
    table: &mut Table,
    table: &Table,
    table: &Table,
    table: &Table,
    table_of: &dyn Fn(&str) -> Option<Arc<ModuleExports>>,
    table_of: &dyn Fn(&str) -> Option<Arc<ModuleExports>>,
    tables_handed_on(table, shown).flat_map(of_one).collect()
    then.whole == here
    then: Option<Rests>,
    there: &(dyn Fn(&mut H, usize) -> T + Sync),
    these: &[(ItemRef, Option<Rests>)],
    type Target = Told<'a>;
    use std::panic::{AssertUnwindSafe, catch_unwind, resume_unwind};
    use super::{GlobalId, Joined, Node, made_ahead};
    wanted.extend(mentioned.filter(|n| lower(module_of(c, *n)).is_some()));
    while let Some((it, mentions_done)) = todo.pop() {
    while let Some(it) = todo.pop() {
    while let Some(n) = wanted.pop() {
    while let Some(row) = rows.pop() {
    whole_by(Installed::of(g), table.rests(), (&own, &ends), of)
    whole_if_held(g, table, of).expect(HELD)
    with: impl FnOnce(&mut dyn Iterator<Item = T>) -> R,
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
    })
    })
    })
    });
    });
    });
    })?;
    })?;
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
#![allow(
#[allow(clippy::too_many_arguments)]
#[allow(clippy::type_complexity)]
#[cfg(test)]
#[cfg(test)]
#[cfg(test)]
#[derive(Clone)]
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
#[derive(Debug, Default)]
#[derive(Default)]
) -> (Globals, Result<Loaded, Refused>) {
) -> Encoded {
) -> impl Iterator<Item = &'t crate::scope::Import> {
) -> impl Iterator<Item = &'t ModuleExports> {
) -> Option<Digest> {
) -> Option<Digest> {
) -> R {
) -> Result<(), String> {
) -> Result<ModuleExports, String> {
) -> Result<Vec<(String, Vec<u8>)>, String> {
) -> Vec<(String, Vec<u8>)> {
) -> Vec<bool> {
);
)]
// ============================================================================ writing
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//!
//!
//!
//!
//!
//!
//!
//!
//!
//!
//!
//!
//! ([`Wholes::will_end_in`]), so that an edit of the body moves nothing above. Two states of such a body are then told apart only where the steps are linked ([`crate::interface::Taken::Linked`]).
//! (A directory below that is no archive and has no folder `carried` is no step's: its files are judged as the check's own.)
//! `<module>.rests` beside the parts. A later check makes the hash again when the load that brings the item is in, and refuses the file if it differs ([`holds`]). Of a definition that enters without its
//! A build system runs one check for each library, and reruns a check only if the bytes that it is handed have moved.
//! A CHECK THAT HOLDS NO PART AND CARRIES NOTHING, such as a program's that is handed every library whole, asks for no hash and looks at no `.rests` file: every
//! A part is a file in the checked files' format (`crate::artifact`) with a `--@ part` line. It holds some of the
//! a path that a text names it by, with a part among what it reaches.
//! AN INTERFACE ([`crate::interface`]) gives up a piece of the rule. In the modules under its roots that its step checks, and of which no output that it read has a part, `whole` ENDS AT an abstract body
//! any check, to a lower step's file that was written over a part of a module: what goes by the whole of that module (that its table lacks a name,
//! are not asked. A read ties a NAME to a
//! B's check writes, beside the checked files of its own modules, a PART of each lower module that those mention. C's check
//! bodies, and on nothing else. So each item that a carrying step hands on comes with a hash of all that ([`Rests`]): in its cluster, or, of the step's OWN modules, in a file
//! body comes. That is the tie for all that enters. A file or a part may also stay shut, under a kept verdict, and a cluster may never be asked for. So each lists what it mentions in every other module, and the axioms under its bodies, with
//! body is left out, and its axioms are named. A function's `@clauses` go with its body. So a check over parts cannot load whole, and goes by need ([`crate::by_need`]). A part enters whole, when one of its names is needed.
//! body, the hash of its statement and of the axioms under the body is made again; the hash of the whole is believed, stands for the body in all that mentions it, and is held when the
//! check holds a part, and the hash is made again of all that enters.
//! dependencies.
//! directories below the cache to find parts in. So "a check that holds a part" is one that could hold one: a module may enter the graph late, for
//! false. One value decides both, the skipping and the hashing: what the steps below state is read once in a module's turn, the judge skips
//! file stands by its recorded reads, and is left unopened where it may be. One thing is forgiven, there and in
//! For that, and only for a file that is so hashed, its recorded reads of the rows, types, bodies and members of a module that came as a part
//! for, or a `ruleset`'s row, by itself. One cluster names another's items by their stable names, so they stand in an
//! hash, and a part has not all the names: four rules for which reads to ask, and of what, each let a mix of honest files prove something
//! is handed B's files and B's parts, and nothing of A: its host says so of A's root ([`crate::plugin::Plugin::at_hand`]), and only under such a
//! is that step's verdict, and not this run's. So is the list of axioms under the names that it only passes on: each module that uses one has its own list.
//! items go: that is what the rule is for. Besides, where two parts hold one cluster and differ in it, neither is used ([`joined`]).
//! its bytes across states that differ in nothing that it carries. And whether a lower step's text would still elaborate as it did
//! its fields; a definition with its row; an item that no row stands
//! Its table is empty, so that nothing can be named through it, unless the module is SHOWN: an own module that the roots reach by written imports passes it on by `pub use`, the host names it ([`crate::session::Own::shows`], [`crate::session::Own::shows_if_filed`]), or it is a `pub` child
//! load: a data declaration with the rows of its sorts and constructors and with its derived definitions; a record with
//! members are asked, and of each name that the part showed. So a read on which an item's typing hangs is skipped only where its owner is a part in this very run; and then the
//! mention. It has no number in the unfolding order (a check works that out from what is carried), no source hash, no reads and no place in the module's text.
//! module's kernel items and of the elaborator's rows for them: those that the writer's own modules mention, closed under
//! of a module that is shown, or passed on by one. Then the part has the `pub` rows, and all that they denote is carried; and it lists the children that are named like an item ([`beside_an_item`]). Its import lines are whole names that nobody wrote, held to no library's declared
//! old world). Two lower outputs of two states that share nothing in
//! only what was carried.
//! order in which each comes after what it mentions; among those that could come next, the one with the least key.
//! PARTS: what one step of a build carries of the modules below it, for the steps above.
//! root is a part looked for. This serves modules under a plug-in's root. A module of a library of
//! Take libraries A, B over A, and C over B. If C's check is handed A's checked files, it reruns at every edit in A. So
//! text files cannot come as a part, so every step is handed those.
//! that owns their module. That the files which a run is handed were made from ONE SNAPSHOT of the sources is not believed, as far as the kernel's
//! that sees the whole answer that differently, both honestly, and no item's typing hangs on it: a check that goes on from a name which a part may lack is stopped ([`crate::scope::AskedOfView::in_vain`]). Its reads of rows, types, bodies and
//! THE BODY is a list of CLUSTERS, each installed as whole as `Session::load_items` says. A cluster is what must go in together for its rows to
//! the hashes ([`Beneath`]), and is held at its turn to what those modules state, or hold, and to the other lists. (The list of one that stands as judged is spared, if one earlier run has compared all the lists over the same files.)
//! the order of its definitions, who shares a constructor's name, what counts as a module's name). A step that saw a part and one
//! the other another operator with the second's). No test can tell: an output that held a mark of the state below it could not keep
//! THE RULE: WHAT ITEMS REST ON. Whether a kernel item is well typed hangs on the items that it reaches by mention, their types and their
//! true of no one state of the sources, and a text may be read as in neither (one output has an operator with the first state's fixity,
//! TRUST. A part is believed as a checked file is (`crate::artifact`, TRUST): antt wrote it, and the kernel checked its items in the step
//! What does rest on one snapshot is that all this is OF ONE STATE of the sources, the present one (a stale output alone gives a consistent
//! WHAT IS CARRIED is what a step above can see: all that the own modules' items and tables mention, but not through the body of an abstract definition that it cannot unfold. Such a
//! WHICH CHECK THAT IS is settled before any module is checked, by the host's word: some library is not at hand (`crate::plugin::Plugin::at_hand`) or the check carries and allows no holes, and there are
//! which no hash is stated has every read of a row, a type, a body or a member asked as ever, of a session that holds of a part's module
//! which they differ pass every test. What a run over them proves is true of the items that it was handed, which are consistent; it may be
//! WHOLE is said of its data declarations and of its clusters of rows alone. The cluster of a definition or of a record enters when it is asked for, and its rows are read when they are looked at ([`shelf`]).
//! with it in hand, and the loader compares with it (`crate::session::below::Stated`; of a file that stands as judged the loader reads it). A lower step's file for
/// [`antt_formats::parts::joined`], of parts of this build.
/// [`crate::artifact::load`] of a part.
/// [`holds`] on several threads: `true` where it holds, `false` where the caller is to ask. What is stated is kept first, so all that was kept is so only if all hold; else the check must be given up.
/// [`holds`], of an item that a part brought.
/// [`joined`], with its header. Where that would give one of the parts as it is, that one is taken, and no more is read of the others than tells so.
/// [`made_whole`] of an item that is here with its body.
/// [`Rests::whole`] of the items that were asked about, for all threads.
/// [`Rests::whole`], made of what the kernel holds of `it`, its body too. (As [`over`].)
/// [`Rests::whole`]: made once in a session ([`Table::rests`]), or as its step states it: of a definition that came without its body ([`holds`]), and while a large load is held ([`hold_ahead`]).
/// [`whole`]. `ends`: what stands for an item at whose body the hash ends. `None`: `own` has no hashes of something that `of` rests on.
/// `None`: an id that it rests on is empty.
/// `own`, and [`Rests::whole`] of each of `below` by its name, which [`whole`] has made.
/// A part, and the last place in the list of directories at which these very bytes lie.
/// A set's items in their order, and [`Cluster::items`]. `Err`: why not, in the words before and behind the set's key.
/// An item or a row: what clusters are made of.
/// An item's own hashes: of a definition's type and body, or a declaration's one.
/// An item, what its cluster states of it, and whether it has been held to that.
/// ANOTHER MODULE IS LEFT OUT, whoever owns it and however it comes above: each exception let a mix of two states by.
/// files, its name and its part's bytes, in the order of the names. `Err`: why none can be written.
/// for each of `helpers` through `there`, which must give the same. A panic is raised again when its value is asked for, and dropped if it never is.
/// For each of the run's own modules, its name and its `.rests` file, in the order of the names: the content hash of its checked file with the axioms on its head, the native extensions of all that it reaches, then [`put_rests`].
/// Hands `with` the values `here(0)`, `here(1)` and so on below `n`, in order. They are made ahead, `each` at a time: by this thread, and by at most one more
/// How many items of each kind the kernel holds: a place from which [`rests_since`] counts.
/// Of a definition that can enter without its body.
/// Of one item, on any thread, once what is stated of it and of all that it mentions is kept.
/// Of those, the rows that a step above can name and unfold.
/// One thread's view of the session that has just checked the run's own modules.
/// Sets of nodes, joined as links are found. A node has a place, in the order in which the nodes were met, and a set goes by the place of its first node.
/// The bodies that no step above can look through, each with the axioms under it: those of abstract definitions that nothing opens which it can unfold.
/// The clusters' rows enter, but for those on `shelf`, and then the module's table, which is empty unless the module is shown.
/// The entries for `it` in the list of the module `m`: one for each name by which a term can mean it, but the name of an item of `m`, which `m` states itself. NO ITEM OF
/// The hash of a type, and the items that it names.
/// The header of a part of this build, if its head and its index are as they were written. Its interface line lacks the rows that stay on the shelf.
/// The item that a row stands for.
/// The items for which `rows` wait, or the members of the sets among them, or the lines through which these pass terms.
/// The items whose hashes [`whole`] needs for everything in `todo`.
/// The part with an index by which all of it enters at the opening.
/// The part with its clusters changed, and of its head the name and the axioms.
/// The parts that the run's own modules call for: for each lower module that they mention, or that stands on a line of their
/// The rows of a module's table that a step hands on: all of an own module's (`shown` is `None`), and of a lower one's those that it shows.
/// The rows of the lines through which the names of `table` pass terms.
/// The rows that are handed on of the table and of its blocks, and the rows of their lines.
/// The session's tables for a thread that helps.
/// The table, and those of the named blocks that go with it.
/// The tables of a part that are read before its rows enter.
/// What [`Joined::listed`] gives: a set's nodes stand together, and the parent of each place is the first place of its set.
/// What a load of a part goes by, beside its bytes.
/// What a step shows of a lower module.
/// What all threads may ask. Modules go by their numbers in the session's graph.
/// What an item mentions, by the kernel's own list.
/// What the kernel has taken of a cluster, or of a file's share in a load.
/// Whether `it`, which has just come in or got its body, rests here on what `then` says. Of a definition with no body yet, the statement is held, and the rest believed.
/// Whether there is an item at that id. (An id that was spent on something refused or withdrawn stays empty.)
const HELD: &str = "there is a hash of every item that the kernel holds";
enum Node {
fn all_held(parts: &[Met]) -> Result<Vec<Header>, String> {
fn encoded(
fn handed_on<'t>(
fn heads(headers: &[Header]) -> Vec<&crate::artifact::Stated> {
fn held<'b>(part: impl Into<shelf::Held<'b>>) -> Result<Header, String> {
fn holds_ahead((ahead, terms, known): Ahead<'_>, it: ItemRef, then: Option<Rests>) -> bool {
fn is_there(g: &Globals, it: ItemRef) -> bool {
fn left_out(c: &Carrying<'_>, hands: &mut [Hand]) -> Map<DefId, Vec<DefId>> {
fn lines_of(table: &ModuleExports) -> impl Iterator<Item = GlobalId> {
fn lying(parts: &[Met]) -> Vec<(shelf::Held<'_>, u32)> {
fn made_ahead<T: Send, H: Send, R>(
fn made_whole(g: Installed<'_>, known: &Wholes, own: OwnHashes, it: ItemRef) -> Digest {
fn mentions(g: Installed<'_>, it: ItemRef) -> &[ItemRef] {
fn outside(c: &Carrying<'_>, m: usize, it: ItemRef) -> Vec<Beneath> {
fn over(g: Installed<'_>, known: &Wholes, own: &[Digest], below: &[ItemRef]) -> Digest {
fn own_hashes(g: &Globals, table: &Table, it: ItemRef) -> Option<OwnHashes> {
fn rests(c: &Carrying<'_>, it: ItemRef, left_out: bool) -> (String, Rests) {
fn stands_for(kernel: KernelRef) -> Option<ItemRef> {
fn stated(
fn statement(g: &Globals, table: &Table, it: ItemRef) -> Option<Statement> {
fn tables_handed_on<'t>(
fn whole_by(
fn whole_if_held(g: &Globals, table: &Table, of: ItemRef) -> Option<Digest> {
fn with_its_body(g: &Globals, table: &Table, it: ItemRef) -> Digest {
fn with_no_whole(g: Installed<'_>, known: &Wholes, mut todo: Vec<ItemRef>) -> Vec<ItemRef> {
impl Carrying<'_> {
impl Joined {
impl Node {
impl Opened {
impl Sets {
impl Table {
impl Tables {
impl Taken {
impl Wholes {
impl<'a> std::ops::Deref for Carrying<'a> {
mod tests {
pub use antt_formats::parts::{listed, sums};
pub(crate) const PLAIN: &str = "it is no interface's, and this check takes interfaces";
pub(crate) const UNTOLD: &str =
pub(crate) enum Shows {
pub(crate) fn as_one(mut parts: Vec<Met>) -> Result<(Lent, Header), String> {
pub(crate) fn hold_ahead(
pub(crate) fn holds(g: &Globals, table: &Table, it: ItemRef, then: &Rests) -> bool {
pub(crate) fn holds_as_carried(
pub(crate) fn joined(parts: &[Met]) -> Result<Vec<u8>, String> {
pub(crate) fn load(
pub(crate) fn mark(g: &Globals) -> [usize; 3] {
pub(crate) fn own_rests(
pub(crate) fn parts(
pub(crate) fn resealed(bytes: &[u8], change: impl FnOnce(&mut Vec<Cluster>)) -> Vec<u8> {
pub(crate) fn rows_enter(
pub(crate) fn rows_handed_on(handed: &ModuleExports, shown: Option<&Shows>) -> Vec<GlobalId> {
pub(crate) fn unfoldable_above(table: &ModuleExports, shown: Option<&Shows>) -> Vec<GlobalId> {
pub(crate) fn waited_for_by(table: &Table, mut rows: Vec<GlobalId>) -> Vec<(usize, u32)> {
pub(crate) fn whole(g: &Globals, table: &Table, of: ItemRef) -> Digest {
pub(crate) fn with_nothing_shelved(bytes: &[u8]) -> Vec<u8> {
pub(crate) mod shelf;
pub(crate) struct Carrying<'a> {
pub(crate) struct Opened {
pub(crate) struct Tables {
pub(crate) struct Taken {
pub(crate) struct Told<'a> {
pub(crate) struct Wholes {
pub(crate) type Came = (ItemRef, Option<Rests>, bool);
pub(crate) type Hand = (Globals, Table);
pub(crate) type Met = (Lent, u32);
pub(crate) use antt_formats::parts::*;
struct Joined {
struct Sets(Joined);
type Ahead<'a> = (
type AxiomsOf<'a> = dyn Fn(Session<'_>, &[ItemRef], &[ItemRef]) -> Vec<RestedOn> + Sync + 'a;
type Encoded = Result<(Vec<ItemRef>, Vec<u8>), [String; 2]>;
type OwnHashes = (Digest, Option<Digest>);
type PassesOf<'a> =
type Session<'s> = (&'s Globals, &'s Table);
type Statement = (Digest, Vec<ItemRef>);
use antt_terms::globals::ItemRef;
use antt_terms::Globals;
use antt_terms::syntax::{DataId, DefId, RecordId};
use antt_text::binary::Source;
use antt_text::digest::Installed;
use antt_text::hash::Digest;
use crate::artifact::{Header, ItemEncoder, Loaded, Refused};
use crate::ast::GlobalId;
use crate::elab::{KernelRef, Table};
use crate::hash::{Map, Set};
use crate::records::put_str;
use crate::scope::{FileId, GlobalKind, GlobalTable, ModuleExports};
use crate::session::{DeclReport, Lent, RestedOn};
use serde_json::{Value, json};
use shelf::{Index, Shelf};
use std::collections::BTreeSet;
use std::sync::Arc;
use std::sync::atomic::{AtomicUsize, Ordering};
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
