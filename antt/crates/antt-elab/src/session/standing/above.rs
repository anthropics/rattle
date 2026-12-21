

















                                != line.face.graph
                                *self.above.as_stated.entry(to).or_insert(seen)
                                let face = record.face(to)?;
                                let seen = crate::judged::seen(record.name(to), &shapes, &face);
                                let shapes = found.shapes(record.name(to), record, now, resolve)?;
                            graph_mark((name, line.items > 0, line.face.shown), stated)
                            imports.contains(j) && seen[*j].as_ref().is_some_and(|it| !it.lost)
                            None => {
                            Some(known) => *known,
                            stack.push((to, 0));
                            || !fetched().all(|it| still(it.0)))
                            }
                        && (stated().collect::<Option<Vec<_>>>().is_none_or(|stated| {
                        (graph.index.get(record.name(to))).is_some_and(|j| {
                        .is_none_or(|(at, _)| at.is_a_steps(&self.now.plain, name))
                        false => below::Stated::is_there(below, name),
                        if edge != Edge::Child && above.waits.contains(&to) && met.insert(to) {
                        let seen = match self.above.as_stated.get(&to) {
                        Ok(seen)
                        place.insert(k, place.len());
                        stack.last_mut().expect("not empty").1 += 1;
                        stack.pop();
                        true => !line.by_its_head,
                        }
                        })
                        }) || (line.items > 0 && !m.brought_items)
                        };
                    .all(|it| it != record.name(*to))
                    .filter(|&k| own.is_root[k as usize]),
                    .filter(|&to| self.above.waits.insert(to)),
                    .filter(|r| r.owner.is_some_and(|it| moved.contains(it)));
                    .iter()
                    .map(|it| it.0)
                    .map(|it| it.0)
                    .then_some(())?;
                    _ => {
                    at_a_limit: end.amiss[k][1],
                    content,
                    continue;
                    continue;
                    continue;
                    continue;
                    Edge::Child => Err(found.child(k, to, record, resolve)?),
                    enter.push(k);
                    face.graph != line.face.graph
                    face: self.now.ids.as_stated(name, line.face),
                    false => at.lies_below() && !at.is_a_steps(&now.plain, name),
                    false => todo.push(to),
                    for_a_root.extend((!ready).then_some(k));
                    graph.libraries_reached_by(j)?.into(),
                    graph.mods[j].brought_items,
                    graph: graph_mark((name, m.brought_items, shown), imports),
                    holes: end.may_rest.get(&k).map_or(0, MayRest::sum),
                    in_part: end.amiss[k][0],
                    left.push((k, may_hold, open));
                    left.push((k, None, Vec::new()));
                    let fetched = || record.edges(r).filter(|it| it.1.fetches());
                    let imports: Set<usize> = graph.imports(k).collect();
                    let line = record.rest(to).filter(|line| line.below.is_some());
                    let mark = |(to, edge)| Some((record.face(to)?.graph, edge != Edge::Idle));
                    let stated = || fetched().map(mark);
                    let still = |to: u32| {
                    line.is_some_and(|line| match deep[to as usize] == record.deep(to) {
                    lost: false,
                    None => open.push((to, edge)),
                    None => {
                    open.retain(|it| ready && it.1.fetches());
                    over_in_part: false,
                    reaches: None,
                    seen.face = Some(face.with(self.now.ids.fix(record.name(k), face.content)?));
                    shown,
                    Some((to, edge)) => {
                    Some(seen) => settled.push((to, edge, seen)),
                    stands: end.ranks.rank[k] >> HEIGHT_AT,
                    true => above.lower.push(to),
                    true => at.is_a_steps(&now.plain, name) && at.is_marked(line.below?),
                    || (open.iter()).any(|it| it.1.fetches() && lost.contains(&it.0)))
                    }
                    }
                    }
                    }) && (self.now.met_first(name, true))
                    };
                && (settled.iter().any(has_lost)
                (!now.lost).then_some(())?;
                (_, may_hold) => {
                (asked.any(|r| !end.so_far.holds_by_its_owners_file(r))).then(String::new)
                (by_reads && lets_stand_below(name, resolve)).then_some(())?;
                (deep == record.deep(k)).then_some(())?;
                (edges.map(|it| it.0)).filter(|&to| !self.is_as_stated(to) && beneath.insert(to)),
                (own.record.edges(k)).filter(|it| may_hold.is_some() && it.1 != Edge::Child);
                (Some(None), _) => {
                (Some(None), _) if is_root[k as usize] => {
                (Some(Some(seen)), Some(it)) if all => (seen, it),
                ),
                .as_ref()
                .collect()
                .filter(|_| m.unread.as_deref().is_some_and(stands))
                .filter_map(|it| Some((it.2.face?, it.1 != Edge::Idle)))
                .map(|&k| own.record.name(k).to_string())
                .then_some(())?;
                all.extend((!may_hold && !self.is_root[k as usize]).then_some(k));
                also.extend(own.leads_to(vec![k], index));
                ancestors(name)
                at_a_limit: end.amiss[k][1],
                continue;
                continue;
                continue;
                edge.fetches() && now.lost && now.face.map(|it| it.graph) != was
                edges.push(match edge {
                end?.so_far.graph.index.get(record.name(*to))?;
                Face {
                face,
                graph.and_then(|it| Some(&it.mods[*it.index.get(record.name(*to))?]));
                grown.push((*to, now));
                if all {
                if std::mem::replace(&mut met[to as usize], true) {
                in_part: end.amiss[k][0],
                is_root[it.0 as usize] && !lost.contains(&it.0) || for_a_root.contains(&it.0)
                left.iter()
                left.push((k, None, Vec::new()));
                let by_reads = match line.by_its_head {
                let deep = found.deep_of((k, true), &own.key, record, now, resolve);
                let hashed = || {
                let mut asked = reads
                let name = record.name(to);
                let shown = (graph.nodes.of(name)).map_or(NO_MARK, |node| node.hash(m.is_part()));
                let was = record.face(*to).map(|it| it.graph);
                line.is_none_or(|(r, line)| {
                lost,
                lost.insert(k);
                match !is_root[to as usize] && (is_absent(name, resolve) || hashed()) {
                match record.edge(k, next) {
                match self.seen_now(to, index) {
                met.insert(root).then_some((root, 0)).into_iter().collect();
                moved
                moved.insert(record.name(*to));
                None => (now.reaches.clone()?, record.rest(to)?.items > 0),
                over_in_part: false,
                own.standing.push(k);
                reaches: None,
                record, is_root, ..
                seen[k] = Some(Seen {
                self.above.waits.remove(&k);
                Some(&j) => (
                Some(seen)
                wanted.extend(open.iter().map(|it| it.0));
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
                };
                };
            (!in_the_graph.is_some_and(DepModule::is_part) || self.sources[0].unmoved(*to))
            (!line.visited && !line.keeps_refusals()).then_some(())?;
            ((was.holes, was.shown) == (is.holes, is.shown)).then_some(())?;
            (edges.iter().filter(|it| it.1.fetches()))
            (header.valid_for(bytes, source, |_| true, true, asked, table_of, stale)).ok()?;
            (line.under.is_none_or(|it| it == own.with_tables)).then_some(())?;
            (reaches.iter().all(|it| known(it)) && (known(own) || !has_items)).then_some(())?;
            (record.near(k) == Some(near)).then_some(())?;
            );
            );
            );
            ..line.face
            .collect();
            .collect();
            .filter(|it| waits.contains(&it.0))
            .filter_map(|it| Some((it.0, it.2.face?.stands)))
            // (a lower one is told if a root leads to it: [`Front::stands_below`])
            // (A part can pass on rows of a text beneath it, and keeps its bytes when they change. So its deep mark must have come out as its line has it.)
            // (a run with other roots may have made a part's line anew since this one was made)
            // (one that stands is seen as its line has it)
            // (refusals that a line keeps go by its deep mark, and not by faces)
            // (Where a path leads can go by rows that no read holds: those of a leaf that a host states and no term uses. A module below sees the rows that are not `pub` too.)
            // (Where the graph has moved, nothing is lost if the line's mark is that of the record's lines, and the module has all of the line's imports still, none of which has lost anything.)
            all.iter()
            at_a_limit: edges.iter().any(|it| it.2.at_a_limit),
            at_a_limit: false,
            enter.extend(
            face: line.and_then(|line| self.now.ids.as_stated(name, line.face)),
            face: None,
            false => own.record.rest(to).filter(|_| own.is_as_stated(to)),
            for (to, _) in record.edges(k).filter(|it| it.1.fetches()) {
            for (to, edge) in record.edges(k) {
            for (to, edge) in record.edges(k).filter(|it| it.1 != Edge::Child) {
            found.holds(k, record, now, resolve).then_some(())?;
            graph: graph_mark((name, line.items > 0, line.face.shown), marks),
            if !is_root {
            if !is_root[k as usize] && may_hold.is_none() {
            if index.contains_key(record.name(k)) {
            if let Some((_, line)) = line
            if own.is_root[k as usize] {
            if parts.any(|it| is_absent(record.name(it.0), resolve)) {
            if ready
            if self.is_root[k as usize] || wanted.contains(&k) {
            if was.content != is.content.id() {
            if was.graph != is.graph {
            in_part: edges.iter().any(|it| it.2.in_part),
            in_part: line.as_ref().is_some_and(in_part),
            let (mut settled, mut open) = (Vec::new(), Vec::new());
            let (reaches, has_items) = match graph.index.get(of) {
            let (seen, (at, said)) = match (seen, may_hold) {
            let (source, asked) = (head.source(), |dep: &str| moved.contains(dep));
            let (was, is) = (record.face(*to)?, now.face?);
            let all = open.is_empty();
            let at = source::lies_at(&line, name, (None, is_root, !is_root), (now, None))?;
            let content = (end.so_far.content[k].as_ref()).and(self.now.ids.of(name));
            let counts: Set<usize> = graph.imports_used(k).collect();
            let edges =
            let edges = self.record.edges(k).filter(|it| it.1.fetches());
            let face = content.zip(imports).map(|(content, imports)| {
            let fix = |(face, mut seen): (Face, Seen)| {
            let graph = end.map(|end| end.so_far.graph);
            let has_lost = |(to, edge, now): &(u32, Edge, Seen)| {
            let holds = |it| self.holds_over((k, it), (&settled, all), end);
            let imports = (graph.imports(k)).map(|j| Some((mark(j)?, counts.contains(&j))));
            let imports: Option<Vec<_>> = imports.collect();
            let in_the_graph =
            let is_root = own.is_root[k as usize];
            let known = |library: &str| libraries.contains(library);
            let line = record.number(name).and_then(|r| Some((r, record.rest(r)?)));
            let line = record.rest(k)?;
            let lost = face.is_none_or(|face| {
            let m = &graph.mods[k];
            let mark = |j: usize| (seen[j].as_ref()).and_then(|it| Some(it.face?.graph));
            let may = may_hold.as_ref().filter(|_| !over_a_loss);
            let may_hold = self.may_hold(k, resolve);
            let moved = edges.filter(|it| !own.is_root[it.0 as usize] && !own.is_as_stated(it.0));
            let mut edges = Vec::new();
            let mut parts = record.edges(k).filter(|it| it.1 != Edge::Child);
            let mut stack: Vec<(u32, u32)> =
            let name = &*m.text.name;
            let near = crate::judged::near(of, &shapes, edges.into_iter());
            let of = (&own.key, name, &record.mark(k)?);
            let of = record.name(to);
            let over_a_loss = open.iter().any(|it| lost.contains(&it.0));
            let over_a_root = |it: &(u32, Edge)| {
            let own = &mut self.sources[0];
            let own = &self.sources[0];
            let own = antt_text::show::first_name(of);
            let ready = !open.iter().any(over_a_root);
            let seen = (ready || early).then(|| may.and_then(holds));
            let seen = seen.map(|it| it.and_then(fix));
            let shapes = found.shapes(name, record, now, resolve)?;
            let Source {
            let stale = |reads: &crate::artifact::ReadsIn<'_>| {
            let stands = |it: &Unread| (it.line.0, it.held) == (0, false);
            let table_of = |dep: &str, whole| end.so_far.table_of(dep, whole);
            line.over_in_part || (line.says).is_some_and(|says| !matches!(says[6], "" | "[]"))
            lost: false,
            lost: false,
            over_in_part: edges.iter().any(|it| it.2.in_part),
            over_in_part: false,
            own.at.insert(k, Some(at));
            own.says.extend(said.map(|said| (k, said)));
            reaches: None,
            reaches: None,
            return None;
            return self.above.in_the_graph[j].clone();
            return Some((line.face, seen));
            return Some((line.face, seen));
            return Some((line.face, seen));
            return Some(held.clone());
            return Some(known.clone());
            seen[k] = Some(Seen {
            self.above.held.insert(k, seen);
            self.above.hold.push(k);
            self.above.waiting = left;
            self.above.waiting.push((k, may_hold));
            self.above.waits.clear();
            self.above.waits.remove(&k);
            Some((at, Found::said((k, is_root), record, now, resolve)?))
            stands: end.ranks.over(line.library, used),
            todo.extend(
            todo.extend(
            true => self.line_it_stands_by(name),
            while let Some(&(k, next)) = stack.last() {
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
            } = &self.sources[0];
            });
            });
            });
            };
            };
            };
            };
            };
            };
        &mut self,
        &mut self,
        &self,
        &self,
        (!skips || !seen.at_a_limit).then_some(())?;
        (content_as_kept(head.content()) == line.face.content).then_some(())?;
        (edges, all): (&[(u32, Edge, Seen)], bool),
        (enter.iter().chain(&fetched)).for_each(|k| _ = self.above.waits.remove(k));
        (face.stands & HIGHEST < HIGHEST).then_some(())?;
        (grown.is_empty() || plain && !line.writes_names).then_some(())?;
        (k, (at, said)): (u32, &MayHold),
        (line.sum == Some(&*below::mark_of(file.bytes())?)).then_some(())?;
        (self.above.by_their_lines.borrow_mut()).insert(to, seen.clone());
        (self.found.deep[k as usize]).is_some_and(|it| self.record.deep(k) == Some(it))
        (self.sources.iter()).find_map(|s| s.record.rest(stands(s)?))
        (skips || over_by_imports || !at.is_a_second_place() || !all).then_some(())?;
        // (of a root, the line by which it stands; of another module its own, if its deep mark has come out)
        // (one with skipped declarations over a limit is visited in every run: [`Line::visited`])
        // (so that it is visited: [`DepGraph::no_two_tie`])
        // (The rows of what rests on a hole go by the numbers of modules further down, and how a name is written by all that is reached.)
        // (those over an import that has lost one of its own: a visit finds them [`Seen::lost`] too, so nothing above them need wait for that)
        // (those that are left, each with the lower modules that it alone waits for; and those of them that wait for a root, through whatever modules)
        // (where none enters and none is fetched, what is left cannot be settled by the lines)
        [enter, also, fetched]
        above.waiting.sort_by_key(|it| place[&it.0]);
        all
        all.retain(|k| !beneath.contains(k));
        also.retain(|name| !self.stands_below(name, resolve) && !index.contains_key(name));
        early: bool,
        end.into_iter().for_each(|end| self.look_at_the_graph(end));
        end: Option<&AtTheEnd<'_>>,
        end: Option<&AtTheEnd<'_>>,
        file.intact()?.ok()?;
        for &k in &graph.order[self.above.upto..] {
        for &root in &above.roots {
        for (k, may_hold) in std::mem::take(&mut self.above.waiting) {
        for (k, may_hold, open) in left.rev() {
        for (to, _, now) in edges {
        for (to, now) in grown {
        head.order_holds(&stands).then_some(())?;
        if !all && self.above.asked.borrow_mut().insert(k, moved.len()) == Some(moved.len()) {
        if enter.is_empty() && fetched.is_empty() {
        if grown.is_empty() || !all {
        if let Some(&j) = index.get(name) {
        if let Some((bytes, header)) = file.whole() {
        if let Some(held) = self.above.held.get(&to) {
        if let Some(known) = self.above.by_their_lines.borrow().get(&to) {
        if moved.is_empty() && grown.is_empty() {
        if self.above.waits.contains(&to) {
        left: impl DoubleEndedIterator<Item = (u32, bool, &'l [(u32, Edge)])>,
        let (below, deep) = (&self.now.places.1, &self.sources[0].found.deep);
        let (end, graph) = (end?, end?.so_far.graph);
        let (enter, fetched) = (named(&enter), named(&fetched));
        let (graph, record) = (end.so_far.graph, &self.sources[0].record);
        let (mut beneath, mut todo): (Set<u32>, _) = (Set::default(), all.clone());
        let (mut enter, mut also) = (Vec::new(), Vec::new());
        let (mut left, mut for_a_root) = (Vec::new(), Set::<u32>::default());
        let (mut met, mut todo) = (vec![false; record.names()], above.roots.clone());
        let (mut wanted, mut all): (Set<u32>, _) = (Set::default(), Vec::new());
        let (name, line) = (record.name(k), record.rest(k)?);
        let (own, now) = (&mut self.sources[0], &mut self.now);
        let (record, above) = (&self.sources[0].record, &mut self.above);
        let (record, found) = (&own.record, &mut own.found);
        let face = Face {
        let fetched = own.to_fetch(left.iter().map(|it| (it.0, it.1.is_some(), &it.2[..])));
        let file = CachedFile::read(at, moved.is_empty(), graph.allow_holes).ok()?;
        let head = file.head();
        let imports = || {
        let in_part = |line: &crate::judged::Rest<'_>| {
        let index = end.map_or(&none, |end| &end.so_far.graph.index);
        let is_root = &self.sources[0].is_root;
        let left: Vec<_> = (left.into_iter().map(|it| (it.0, it.1)))
        let libraries: crate::hash::TextSet<&str> = head.reaches().iter().map(|it| &**it).collect();
        let line = match own.is_root[to as usize] {
        let marks = imports().map(|(face, used)| (face.graph, used)).collect();
        let mut grown = Vec::new();
        let mut lost: Set<u32> = Set::default();
        let mut met: Set<u32> = Set::default();
        let mut moved: crate::hash::TextSet<&str> = Default::default();
        let mut place: crate::hash::Map<u32, usize> = Default::default();
        let mut seen = Seen {
        let mut shapes = now.way_down_to(name, resolve)?;
        let mut todo = roots.clone();
        let name = own.record.name(to);
        let name = record.name(k);
        let named = |all: &[u32]| {
        let none = ByName::new();
        let over_by_imports = edges.iter().any(|it| it.1.fetches() && it.2.in_part);
        let own = &self.sources[0];
        let own = &self.sources[0];
        let plain = (line.says).is_none_or(|says| says[8].is_empty());
        let record = &self.sources[0].record;
        let seen = &mut self.above.in_the_graph;
        let seen = Seen {
        let skips = said.as_ref().is_some_and(|said| !said.skipped.is_empty());
        let stands = |of: &str| Some(UnfoldRanks::number(of, *stands.get(&record.number(of)?)?));
        let stands = |s: &'_ Source| s.record.number(name).filter(|k| s.at.contains_key(k));
        let stands: crate::hash::Map<u32, u64> = (edges.iter())
        let used = imports().filter(|it| it.1).map(|it| it.0.stands);
        let waits = &self.above.waits;
        name: &str,
        now: &mut Now,
        record: &Record,
        resolve: &mut Resolve<'_>,
        resolve: &mut Resolve<'_>,
        seen.in_part |= skips;
        seen.reaches = Some(head.reaches().into());
        seen.resize(graph.mods.len(), None);
        self.above.roots = roots;
        self.above.upto = graph.order.len();
        self.above.waits = roots.iter().copied().collect();
        self.above.waits.len()
        self.found.fixed[k as usize] == Some(true) && self.unmoved(k)
        shapes.push(self.shape(name, record, now, resolve)?);
        Some((face, seen))
        Some(seen)
        Some(shapes)
        while let Some(k) = todo.pop() {
        while let Some(k) = todo.pop() {
        while let Some(k) = todo.pop() {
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
        } else {
        };
        };
        };
        };
        };
        };
        };
    ) -> [Vec<String>; 3] {
    ) -> Option<(Face, Seen)> {
    ) -> Option<Vec<Digest>> {
    ) -> Vec<u32> {
    /// [`Above::in_the_graph`], brought up to the end of the order.
    /// [`Source::unmoved`], and the line is bound ([`Source::bind`]).
    /// `None`: it has no checked file
    /// Before the loop, and at the end of the order (`end`): settles the roots whose lines name nothing that waits. It gives the modules that are to enter the graph now: the roots that do not hold (`early`: also
    /// by module: [`Seen::in_part`] and [`Seen::at_a_limit`]
    /// by place in the graph, of the modules that have had their turns
    /// how far into the order `in_the_graph` goes
    /// it has a refusal at the step limit, or is known to reach one
    /// its file is in part, or rests on one that is
    /// its judge held. A lower module is to be one that may stand below, and that goes by its reads: the hashes of a part or a hashed file cover more than what is on its line.
    /// of a module that still waits: over how many moved modules its file has held
    /// of a root that holds: it rests on a file in part
    /// Of the module `k` of the own record, which does not stand. `None`: it cannot hold, whatever becomes of the modules on its line. Its near mark is to come out over the faces that the record's lines state: so those are what
    /// once asked: [`crate::judged::seen`] of a module, by the face that its line states
    /// once asked: what is seen of a module that neither waits nor holds, while it is outside the graph
    /// Something that it reached may be reached no more.
    /// The face of the waiting module `k`, and what else is seen of it, if it holds over `edges`: the modules on its line, each with what is seen of it now. Unless they are `all`, `Some` says only that it may yet hold.
    /// the libraries that it reaches, if its file's head was read
    /// The lower modules that are to be fetched now. `left`: those that wait, each with whether it may hold, and the modules that its visit would load as far as what is settled shows. A path can lead to one
    /// the nearest modules beneath them, by their lines, that are parts or hashed files of the lower steps. (A guess: if one is missed, the check starts over.)
    /// The roots `roots` wait.
    /// the roots, but for those that entered before the loop
    /// The way down to `name` as it is now, and its own shape.
    /// those that are known not to, though they still wait); the modules that are no roots, to which those that hold lead; and the lower modules that are fetched.
    /// those that hold, in the order in which they were found to
    /// those that wait, and the lower modules that do, each after those on its line ([`Front::may_hold`])
    /// through a row of another, which then imports it. So one that lies beneath another, by the lines, waits for that one's turn.
    /// What is seen now of the module `to` of the own record. `None`: it still waits.
    /// Whether the deep mark of `k` has come out as its line has it.
    as_stated: crate::hash::Map<u32, Digest>,
    asked: std::cell::RefCell<crate::hash::Map<u32, usize>>,
    by_their_lines: std::cell::RefCell<crate::hash::Map<u32, Seen>>,
    fn holds_over(
    fn look_at_the_graph(&mut self, end: &AtTheEnd<'_>) {
    fn may_hold(&mut self, k: u32, resolve: &mut Resolve<'_>) -> Option<MayHold> {
    fn shapes(
    fn to_fetch<'l>(
    pub amiss: &'a [[bool; 2]],
    pub at_a_limit: bool,
    pub face: Option<Face<Fixed>>,
    pub held: crate::hash::Map<u32, Seen>,
    pub hold: Vec<u32>,
    pub in_part: bool,
    pub in_the_graph: Vec<Option<Seen>>,
    pub lost: bool,
    pub lower: Vec<u32>,
    pub may_rest: &'a std::collections::BTreeMap<usize, MayRest>,
    pub over_in_part: bool,
    pub ranks: &'a UnfoldRanks,
    pub reaches: Option<std::rc::Rc<[String]>>,
    pub roots: Vec<u32>,
    pub so_far: SoFar<'a>,
    pub waits: Set<u32>,
    pub(in crate::session) fn how_many_wait(&self) -> usize {
    pub(in crate::session) fn settle(
    pub(super) fn is_as_stated(&self, k: u32) -> bool {
    pub(super) fn line_it_stands_by(&self, name: &str) -> Option<crate::judged::Rest<'_>> {
    pub(super) fn seen_now(&self, to: u32, index: &ByName) -> Option<Seen> {
    pub(super) fn unmoved(&self, k: u32) -> bool {
    pub(super) fn wait(&mut self, roots: Vec<u32>, resolve: &mut Resolve<'_>) {
    upto: usize,
    waiting: Vec<(u32, Option<MayHold>)>,
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
#[derive(Clone)]
#[derive(Default)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//!
//! A lower module on such a line whose deep mark fails waits too. One that cannot hold is FETCHED, if a visit of a module that waits for it would load it.
//! it unopened, and is told as a root that stands. Else it enters the graph, over what holds.
//! The roots that have a line and do not stand. Each WAITS outside the graph until all on its line is settled. Then it HOLDS, if a visit would take its file and leave
/// Those modules, by the numbers of the run's own record.
/// What the check of a module above can see of a module in this run.
/// What the checking loop knows when it has come to the end of the order.
/// Where a waiting module's file lies, and what its line says.
impl Found {
impl Front {
impl Source {
pub(in crate::session) struct AtTheEnd<'a> {
pub(super) struct Above {
pub(super) struct Seen {
type MayHold = (ReadFrom, Option<Said>);
use crate::judged::graph_mark;
use super::*;
}
}
}
}
}
}
