











































                            (it != STANDS).then_some(who + 1)
                            (it, Declared::Con(of, k)) if of == sort && it == string(b)? => k,
                            .map_err(ends)
                            .ok()?;
                            _ => return None,
                            it.ready.push(woken - 1);
                            news.notify_all();
                            next.store(it, Relaxed);
                            woken = self.waiting[woken as usize - 1][1].load(Relaxed);
                        (1, _) => g.prepare_assumed_definition(name, &levels, ty),
                        (2, _) => g.prepare_sealed_definition(name, &levels, ty),
                        (_, Some(body)) => g.prepare_definition(name, &levels, ty, body),
                        (cons && other != who && both[0].0 == both[1].0).then_some(())?;
                        (self.waiting[on as usize][0].try_update(Release, Acquire, first)).is_ok()
                        ..
                        .flat_map(|it| &it.sorts)
                        .iter()
                        .map(|it| &*it.name);
                        .skip(1)
                        _ => g.prepare_symbol(name, ty),
                        all.zip(names).for_each(|(it, name)| *it = name.0.into());
                        ask(who, part::DEF, Sends::Type(rank, 5))?
                        ask(who, part::FITS, Sends::Body)?.map_err(ends).ok()?;
                        body,
                        continue;
                        false => ask(who, part::DEF + table(it), sends)?,
                        false => Sends::Whole(rank),
                        if it.idle > 0 {
                        it = news.wait(it).unwrap_or_else(|it| it.into_inner());
                        it.idle += 1;
                        it.idle -= 1;
                        kept = Some(sig.clone());
                        kind,
                        let all = sorts.chain(sig.cons.iter_mut().map(|it| &mut it.name));
                        let at = *self.cons.get(&(self.seed.hash_one(string(b)?), who))?;
                        let both = [file.names[at], self.item(other).0.file.names[its as usize]];
                        let cons = both.iter().all(|it| matches!(it.1, Declared::Con(..)));
                        let first = |it| {
                        let its = here.items.get(&m.whom[at as usize]);
                        let mut it = lock();
                        let native = b.small().and(Some(kind & 3 == 2))?;
                        let sorts = sig.sorts.iter_mut().map(|it| &mut it.name);
                        levels,
                        lock().met.insert((m.input, said));
                        locked(&how.busy.0).1.insert(said.clone());
                        match self.item(who).0.file.names[at] {
                        news.notify_all();
                        open[of as usize].store(true, Relaxed);
                        PreparedItem::Data(g.prepare_data(sig))
                        return (it.left == 0).then_some(());
                        return None;
                        return Some(Err(said));
                        run = from..to;
                        run = who..who + 1;
                        said = ask(who, part::GIVE | part::ON_TRUST, Sends::Body)?;
                        self.cons.insert((hashes[at], who), at);
                        self.native[who as usize].fetch_or(native, Relaxed);
                        targets[at as usize].1 = its.map_or(NONE, |it| number(it.0).1);
                        true => Err(String::new()),
                        true => Sends::Type(rank, 5 - u8::from(how.whole)),
                        ty,
                        while woken != 0 {
                        }
                        }
                        }
                        };
                    (0..4).try_for_each(|_| b.number::<u128>().map(drop))?;
                    (door, told) = (how.kernel.connect(), Told::default());
                    (m.file).write(at, sends, &m.targets, (&mut told, true), &mut out)?;
                    (rtag::EXT_CON, Declared::Sort(sort)) => {
                    (rtag::EXT_SORT, Declared::Sort(k)) => k,
                    (said == b"the kernel has no room left").then_some(())?;
                    // (what other threads are checking may have filled the kernel's tables)
                    // `antt check` has the main kernel take the type of a seal's body apart, with no symbol supposed, then judge the body and keep it.
                    // a name is declared once, but that constructors of two declarations may share one
                    // Where that makes no difference, one frame is cheaper.
                    _ => 0,
                    _ => Fell::Said((3, said + LIMITS)),
                    _ => g.prepare_assumed_definition(name, &m.file.level_names(k)?, ty),
                    _ => {}
                    Came::Data(_, mut sig) => {
                    Came::Def {
                    Came::Judge(..) => return None,
                    Came::Record(_, sig) => PreparedItem::Record(g.prepare_record(&sig)),
                    continue;
                    continue;
                    if (self.named(who)).any(|it| it != who && waits(it)) {
                    if in_two && said.is_err() {
                    if it.fell.is_some() {
                    if let Declared::Con(..) = file.names[at].1 {
                    if let Err(said) = ask(who, tag, Sends::Body)? {
                    if let Some([other, its, _]) = before.map(|it| self.names[it as usize]) {
                    if m.whom[at as usize] != NONE {
                    if of != NONE && of != who {
                    if woken != 0 {
                    it.left -= std::mem::take(&mut done);
                    itag::SYMBOL => g.prepare_symbol(name, top),
                    its.eq(names.iter().map(|it| it.0)).then_some(())?;
                    let (it, sig) = &here.items[&who];
                    let _alone = turn.write();
                    let before = self.by_hash.insert(hashes[at], self.names.len() as u32);
                    let cons = sig.iter().flat_map(|it| &it.cons).map(|it| &*it.name);
                    let holds = it.kind == itag::DEF && self.items[who as usize].1 != NONE;
                    let in_two = holds && !owes && !how.whole;
                    let its = [g.name(*it)].into_iter().chain(sorts).chain(cons);
                    let mut it = lock();
                    let mut said = match in_two && it.supposes {
                    let mut woken = waiting.swap(STANDS, AcqRel);
                    let of = self.items[named as usize].1;
                    let rank = m.rank + k as u128;
                    let sends = match owes {
                    let sorts = sig
                    let tag = if how.whole { part::GIVE } else { part::FITS };
                    let waits = |on: u32| {
                    lock().last.insert(who);
                    lock().owed.push(who);
                    out.truncate(head);
                    Resource::Body => Fell::Opened,
                    Resource::Ids if !how.whole => Fell::Full((3, said + FULL)),
                    Resource::Memory => Fell::Crowded((3, said)),
                    Resource::Stack => met.limit = stack.bytes() as u64,
                    Resource::Steps => more = of_rent(met.bytes).filter(|_| !how.whole),
                    Resource::Steps | Resource::StoreBytes | Resource::Stack | Resource::Rows => {
                    return None;
                    return Some(Ok(()));
                    said = vec![3, 7, 0, 0, 0, 0, 0, 0, 0];
                    said.clear();
                    said.map_err(ends).ok()?;
                    self.names.push([who, at as u32, before.unwrap_or(NONE)]);
                    while let Some(kind) = b.byte() {
                    whole = door.exchange(&out, stack.floor(), &mut said);
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    } => PreparedItem::Def(match (kind, body) {
                    } else if it.left == 0 || it.idle + 1 >= it.threads {
                    } else if let Some((from, to)) = it.runs.pop() {
                    } else if let Some(who) = it.ready.pop() {
                    } else {
                    }),
                    };
                    };
                    };
                &m.targets,
                &mut Vec::new(),
                (BTreeSet::from_iter(&all).len() == all.len()).then_some(())
                (door, told) = (how.kernel.connect(), Told::default());
                (here.items.entry(who)).or_insert((ItemRef::Data(own), None));
                (id != NONE && !(own.contains(&named) && later)).then_some(())?;
                (its.filter(|_| it.kind == itag::SYMBOL)).inspect(|it| it.store(true, Relaxed));
                (m.file).write((at, k), sends, targets, (told, false), &mut out)?;
                (m.file).write(at, sends, &m.targets, (&mut told, true), &mut out)?;
                (tag - rtag::LOCAL_DEF, m.first + a, b)
                (tag, who, place)
                (told, false),
                ..Work::default()
                .filter(|d| g.is_prelude(*d))
                .flatten()
                .is_none()
                .lookup(name)
                .map(ItemRef::Def),
                .map(move |it| (it, end.min(it + 128)))
                .ok()
                .resize(first as usize + whole.2, (module as u32, NONE));
                .rev()
                .step_by(128)
                _ => only.as_deref(),
                all.push((who, None));
                at,
                continue;
                done += 1;
                drop(beside);
                drop(shown);
                ext.len() as u8,
                file,
                file.items.get(a as usize)?;
                first,
                for &at in &m.file.named[it.named.clone()] {
                for at in it.names.clone() {
                for named in self.named(who) {
                if !whole {
                if b.byte()? == 0 {
                if held {
                if new {
                if owes && new && last && m.file.as_a_tree(k, &mut sized)? > MOST_NODES_AS_A_TREE {
                if said.starts_with(&[3, 6]) {
                input,
                itag::DEF => name.strip_suffix(".@unfolding"),
                left,
                let ((m, it), at) = (self.item(who), self.items[who as usize].0);
                let ((m, it), owes) = (self.item(who), shut(who));
                let (at, head) = ((at as usize, (who - m.first) as usize), out.len());
                let (from, told) = (out.len(), &mut Told::default());
                let (id, named) = (targets[at as usize].1, whom[at as usize]);
                let (met, words, more) = (met.resource, in_words(&met), more.unwrap_or_default());
                let (name, mut shown) = (m.file.names[it.names.start].0, locked(&at_work));
                let (top, ty) = (Tm::CofTop, Tm::Type(ts.level(Level::constant(0))));
                let (top, ty) = (ts.add(top), ts.add(ty));
                let (who, what) = self.find(string(a)?).filter(|it| !own.contains(&it.0))?;
                let [waiting, next] = &self.waiting[who as usize];
                let all = file.level_names(k)?;
                let b = &mut Bytes(&said);
                let begun = thread.spawn_scoped(s, || whole(StackBudget::at_thread_entry(bytes)));
                let beside = turn.read();
                let its = has_a_symbol.get(self.items[who as usize].1 as usize);
                let k = (who - m.first) as usize;
                let later = named > who || named == who && it.kind != itag::DATA;
                let mut more = None;
                let mut out = vec![part::DEF + table(it)];
                let mut whole = door.exchange(&out, stack.floor(), &mut said);
                let new = waiting.load(Relaxed) != STANDS;
                let own = g.next_data_id();
                let place = match (tag, what) {
                let said = format!("in the check of `{name}`: {words}{more}");
                let Said::Limit(mut met) = answer(Bytes(&said))?.said else {
                let sends = sends.unwrap_or(Sends::Whole(0));
                let Some(who) = run.next() else {
                let targets = here.targets.entry(at).or_insert_with(|| m.targets.clone());
                let thread = std::thread::Builder::new().stack_size(bytes);
                let ts = g.terms();
                lock().fell.get_or_insert(match met {
                lock().fell.get_or_insert_with(Fell::unread);
                lock().threads -= usize::from(begun.is_err());
                locked(&at_work).0.clear();
                match met.resource {
                news.notify_all();
                None
                op.map_or(part::LITERALS, |_| part::OPERATION),
                out.clear();
                out.extend([part::BUILT_IN, id, name.len() as u8]);
                out.extend(name.as_bytes());
                out.push(tag);
                prepared.push(match parts::read(g, &out, name, None, &mut Vec::new())? {
                prepared.push(PreparedItem::Def(match it.kind {
                put(&mut out, how.limits.max_bytes);
                put(&mut out, how.limits.max_steps);
                put(&mut out, own.0);
                put(&mut out, who + BUILT_IN);
                rank,
                ready,
                resume_unwind(Box::new(*met));
                return (tag == rtag::EXT_DEF).then_some(((tag, k as u32, 0), NONE));
                runs,
                said.clear();
                Sends::Statement,
                sent.push((who, out[from..].to_vec()));
                shown.0.push_str(name);
                shown.1 = Instant::now();
                targets,
                threads,
                used.extend(self.built_in.filter(|it| named < *it).map(|_| named));
                whom,
                work.extend(self.named(who).map(|it| (it, false)));
                work.push((who, true));
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                } else if owes && new && how.whole {
                } else if owes {
                }));
                });
                });
                };
                };
                };
            (0..*count).try_for_each(apart)?;
            (as_held(g.showing(), *it, sig.as_ref())? == bytes).then_some(())
            (its == name).then_some((who, what))
            (m.file).write(
            (m.first..end)
            (m.targets, m.whom, its, owners, used) = it?;
            (self.items[m.first as usize..].iter_mut().zip(owners)).for_each(|(it, of)| it.1 = of);
            (self.modules).push(Module {
            )?;
            ..
            .chain(shown.copied());
            .filter_map(|it| self.who(it))
            .into_iter()
            .iter()
            .iter()
            .map(|&it| self.id(it))
            .map(|it| it.saturating_add(BUILT_IN));
            .ok_or_else(Fell::unread)
            .then_some(())
            .used
            // (`Err`: it met a limit of its own task)
            ]);
            _ => g
            _ => None,
            below.push(Vec::from_iter(here));
            file.refs.iter().map(each).collect::<Option<_>>()?;
            fits.then_some(((tag, who + BUILT_IN, place), who))
            for &at in &file.named[it.named.clone()] {
            for (it, who) in file.items.iter().zip(first..) {
            for (it, who) in m.file.items.iter().zip(m.first..) {
            for (name, id) in NAMES.iter().zip(0..) {
            for _ in 1..threads {
            height.insert(who, below + usize::from(waits));
            here.items.insert(who, (prepared.last()?.item(), kept));
            if below_it_done || table(self.item(who).1) == 0 {
            if catch_unwind(AssertUnwindSafe(|| hand(stack)))
            if held && (sends.is_none() || self.built_in.is_some()) {
            if let Part::Limit(met) = it {
            if sends.is_none() && table(it) == 0 {
            is_held && how.later && self.built_in.is_some()
            last,
            layers.resize_with(layers.len().max(below + 1), Vec::new);
            layers[below].extend(waits.then_some(who));
            let ((file, hashes), first) = (it?, self.items.len() as u32);
            let ((m, it), at) = (self.item(who), self.items[who as usize].0 as usize);
            let ((m, it), told) = (self.item(who), &mut Told::default());
            let (below, waits) = (below.max().copied().unwrap_or(0), last.contains(&who));
            let (it, sig) = &here.items[&who];
            let (its, owners, used);
            let (its, what) = self.item(who).0.file.names[at as usize];
            let (k, names) = ((who - m.first) as usize, &m.file.names[it.names.clone()]);
            let (mut door, mut told) = (how.kernel.connect(), Told::default());
            let (mut out, mut said, mut sized) = (Vec::new(), Vec::new(), Told::default());
            let (mut run, mut done) = (0..0, 0);
            let (name, held, mut kept) = (names[0].0, here.items.contains_key(&who), None);
            let (rank, targets, whom) = Default::default();
            let (tag, who, place) = if tag >= rtag::LOCAL_DEF {
            let alone = has_a_symbol.get(of).is_some_and(|it| it.load(Relaxed));
            let apart = |k| {
            let at = (0, (who - m.first) as usize);
            let at_work = Arc::new(Mutex::new((String::new(), Instant::now())));
            let below = self.named(who).filter_map(|it| height.get(&it));
            let end = m.first + m.file.items.len() as u32;
            let ends = |said| _ = lock().fell.get_or_insert(Fell::Said((3, said + LIMITS)));
            let file = &self.modules[module].file;
            let file = File::read(items).filter(|file| file.items.len() == *count)?;
            let fits = table(self.item(who).1) == TABLES[tag as usize];
            let fits = |name: &str| name.starts_with(under) && is_under_prim(name) == is_built_in;
            let hash = |it: &(&str, _)| fits(it.0).then(|| self.seed.hash_one(it.0));
            let hashes = file.names.iter().map(hash).collect::<Option<Vec<_>>>()?;
            let here = BTreeSet::from_iter(here.chain(whole.3.iter().copied()));
            let here = its.iter().filter_map(|it| it.checked_sub(from));
            let is_held = self.item(who).1.kind == itag::DEF && alone && !open[of].load(Relaxed);
            let left = ready.len();
            let m = &mut self.modules[m];
            let module = self.modules.len();
            let mut ask = |who: u32, tag: u8, sends: Sends| {
            let name = file.names[it.names.start].0;
            let named = told.named.iter().map(|&at| m.whom[at as usize]);
            let of = match it.kind {
            let of = self.items[who as usize].1 as usize;
            let only = only.map(|(home, own)| [home, own[0]].concat());
            let only = parts.flatten().filter(|it| it.1.len() == 1);
            let parts = (it.kind == itag::SYMBOL).then(|| symbol_parts(name));
            let threads = how.threads.min(left);
            let work = Work {
            locked(&how.busy.0).0.push(at_work.clone());
            loop {
            met.append(&mut run(ready, Vec::new(), left, false)?.met);
            mut met,
            mut owed,
            named.push(its);
            op.inspect(|&k| put(out, k as u64));
            out.extend([
            out.extend(ext.as_bytes());
            owners.push((of.and_then(|it| self.find(it))).map_or(NONE, |it| it.0));
            put(out, who + BUILT_IN);
            Read::Data(x) => (ItemRef::Data(x), s.data_sig(x).cloned()),
            Read::Def(d) => (ItemRef::Def(d), None),
            Read::Record(r) => (ItemRef::Record(r), None),
            roots.extend((it.kind == itag::SYMBOL).then(|| self.id(who)));
            roots.extend(named.filter(|&it| it != NONE).map(|it| self.id(it)));
            self.items
            self.modules[from + k].rank = (at as u128) << 64;
            self.run(how, work, last, &shut)
            self.used.extend(used);
            Some((file, hashes))
            Some(it @ ItemRef::Def(_)) => Some(it),
            stated.push((who, Some(Sends::Statement)));
            Tok::Ident(it) | Tok::Marked(it, _) | Tok::Proj(it) => Some(&**it),
            whole(how.limits.stack);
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
            } else if !here.items.contains_key(&who) && met.insert(who) {
            } else if let Some(k) = NAMES.iter().position(|it| Some(*it) == string(a)) {
            } else {
            } else {
            });
            };
            };
            };
            };
            };
        &mut self,
        &self,
        &self,
        &self,
        &self,
        (0..2).for_each(|_| put(&mut out, u64::MAX));
        (g.finish_checking(checking) == count).then_some(())?;
        (hands, met)
        (here.items).extend((self.items.len() as u32..).zip(items));
        (m, &m.file.items[(who - m.first) as usize])
        (self.built_in.unwrap_or(0)..self.items.len() as u32).map(|it| self.id(it))
        (self.by_hash).reserve(read.iter().flatten().map(|it| it.1.len()).sum());
        (self.declare(name).next()).filter(|it| !matches!(it.1, Declared::Con(..)))
        (self.who(it)).is_some_and(|it| self.item(it).1.kind == itag::ASSUMED)
        (self.who(it)).is_some_and(|it| self.native[it as usize].load(Relaxed))
        (self.who(it)).map_or(Some(it), |it| Some(here.items.get(&it)?.0))
        (whole && said.first() == Some(&0))
        *locked(&self.0) = Default::default();
        // (a constructor is printed with its sort if another has its name)
        // Each comes before those that it rests on. So the kernel got each only when all that could open it had been checked.
        // The body of a seal is shut if it has a symbol of its own, and nothing else names the two. A wrong guess costs a second run, and no more.
        all
        all
        all.extend(self.declared());
        all.filter_map(move |&[who, at, _]| {
        all.map(|&it| m.whom[it as usize]).filter(|&it| it != NONE)
        all.retain(|it| self.has_no_proof(*it));
        all.sort_by_key(|it| self.name(*it));
        All::tells(how, |out| {
        All::tells(how, |out| {
        assert!(work.left == 0 || work.fell.is_some());
        drop(worker);
        ext: &'static str,
        Fell::Said((1, why.into()))
        for &(who, sends) in all {
        for ((_, k), at) in in_order(&below).into_iter().zip(from..) {
        for ((it, m), whole) in found.into_iter().zip(from..).zip(all) {
        for (it, who) in file.items.iter().zip(m.first..) {
        for (it, whole) in read.into_iter().zip(all) {
        for it in refused.iter().flat_map(|it| it.parts()) {
        for ready in [owed].into_iter().chain(layers.into_iter().rev()) {
        for who in shown.iter().filter_map(|&it| self.who(it)) {
        for who in with_all_below(self, &ids)
        g: &mut Globals,
        g: &mut Globals,
        hands.retain(|it| !it.1.is_empty());
        hands.sort_by(|a, b| b.cmp(a));
        here.items.retain(|who, _| Some(*who) < self.built_in);
        here: &mut Here,
        here: &mut Here,
        how: &How,
        how: &How,
        last: bool,
        let (count, checking) = (prepared.len(), g.begin_checking(&Vec::from_iter(&prepared)));
        let (file, own) = (&m.file, m.first..m.first + m.file.items.len() as u32);
        let (from, is_built_in) = (self.modules.len(), self.built_in.is_none());
        let (hands, met) = locked(&self.0).clone();
        let (m, it) = self.item(self.who(it).expect("not the kernel's own"));
        let (m, it) = self.item(who);
        let (mut height, mut layers) = (HashMap::new(), Vec::<Vec<_>>::new());
        let (mut met, mut all) = (HashSet::new(), Vec::new());
        let (mut named, mut below) = (Vec::new(), Vec::new());
        let (mut out, mut said) = (Vec::new(), Vec::new());
        let (mut owners, mut used) = (Vec::new(), BTreeSet::new());
        let (mut prepared, mut sent) = (Vec::new(), Vec::new());
        let (mut roots, mut stated) = (listed.to_vec(), Vec::new());
        let (mut targets, mut whom): (Vec<_>, Vec<_>) =
        let (open, has_a_symbol) = (flags(), flags());
        let (runs, left) = (runs.collect(), self.items.len() - self.native.len());
        let (threads, work, news) = (work.threads, Mutex::new(work), Condvar::new());
        let alike = self.for_names(here, names.map(|it| it.0).collect());
        let all = (0..self.items.len() as u32).map(|it| (it, Some(Sends::Whole(0))));
        let all = m.file.named[it.named.clone()].iter();
        let all = std::iter::successors(last.and_then(|&it| at(it)), move |it| at(it[2]));
        let all = whole.iter().map(|&it| (it, Some(Sends::Whole(0))));
        let at = |k: u32| self.names.get(k as usize);
        let below = BTreeSet::from_iter(below.map(|&it| self.items[it as usize].0 as usize));
        let below = whom.iter().filter(|it| **it != NONE && !own.contains(it));
        let bytes = antt_text::binary::encode(s.globals(), &ids, &|x| s.data_sig(x).cloned());
        let bytes = how.limits.stack.bytes();
        let each = |&(tag, a, b): &(u8, u32, u32)| {
        let earlier = |(its, k): (&Vec<_>, _)| its.iter().all(|&it| rank(it) < rank(k));
        let flags = || Vec::from_iter(self.items.iter().map(|_| AtomicBool::new(false)));
        let found = on_threads(threads, &self.modules[from..], |m| self.resolve(m));
        let from = std::mem::replace(&mut self.checked, self.modules.len());
        let hand = |stack: StackBudget| {
        let hands = hands.iter().map(|it| locked(it).clone());
        let ids = Vec::from_iter(items.iter().map(|it| it.0));
        let ids = Vec::from_iter(last.iter().map(|&it| self.id(it)));
        let items = Vec::from_iter(s.items().iter().map(|it| match *it {
        let last = self.by_hash.get(&self.seed.hash_one(name));
        let last = Vec::from_iter(last.iter().map(|&it| (self.item(it).0.input, self.id(it))));
        let lock = || locked(&work);
        let m = &self.modules[self.items[who as usize].0 as usize];
        let mut all = with_all_below(self, &Vec::from_iter(used));
        let mut hands = Vec::from_iter(hands.map(|it| (it.1.elapsed().as_secs(), it.0)));
        let mut order = Vec::from_iter(from..self.modules.len());
        let mut s = Session::on_globals(g);
        let mut work = Vec::from_iter(named.map(|it| (it.0, false)));
        let mut work = work.into_inner().unwrap_or_else(|it| it.into_inner());
        let mut worker = checking.worker(g.limits().stack);
        let named = names.into_iter().flat_map(|it| self.declare(it));
        let named = self.for_names(here, words.collect());
        let named = self.who(it).into_iter().flat_map(|it| self.named(it));
        let names = names.flat_map(|(m, it)| &m.file.names[it.names.clone()]);
        let names = whole.iter().map(|&it| self.item(it));
        let rank = |k: usize| self.modules[k].rank;
        let read = on_threads(threads, all, |(under, items, count, _)| {
        let refused = (prepared.into_iter()).find_map(|it| worker.check(it).verdict.err());
        let run = |ready, runs, left, last| {
        let runs = order.iter().map(|&k| &self.modules[k]).flat_map(|m| {
        let shown = shown.iter().filter(|&&it| self.who(it) < self.built_in);
        let shut = |who: u32| {
        let sorts = whom[targets.len()..]
        let string = |k: u32| file.strings.get(k as usize).copied();
        let turn = RwLock::new(());
        let used = self
        let who = self.find(to).ok_or_else(Fell::unread)?.0;
        let whole = (how.kernel.connect()).exchange(&out, how.limits.stack.floor(), &mut said);
        let whole = Vec::from_iter(whole.into_iter().filter_map(|it| self.who(it)));
        let whole = with_all_below(self, &roots);
        let whole = |stack| {
        let why = "these inputs can't be checked as they are written, though a second check in order found no fault. If antt wrote them, please report a bug";
        let words = lex(text, 0, text.len()).ok()?;
        let words = words.iter().filter_map(|it| match &it.0 {
        let Work {
        listed: &[ItemRef],
        m.file.names[it.names.start].0
        m: &Module<'a>,
        match self.find(name).map(|it| self.id(it.0)) {
        named.iter().zip(from..).all(earlier).then_some(())
        number(it).1.checked_sub(BUILT_IN)
        numbered(table(self.item(who).1), who + BUILT_IN)
        Ok((met, last))
        on_threads(how.threads, &self.modules[from..], |m| {
        op: Option<usize>,
        order.sort_by_key(|&k| std::cmp::Reverse(self.modules[k].rank));
        owed.sort_by_key(|&it| (self.item(it).0.rank, it));
        s.load(text).ok()?;
        self.bring(g, here, &named)?;
        self.bring(g, here, &Vec::from_iter(all))?;
        self.bring(g, here, &Vec::from_iter(all.chain(stated).chain(alike)))
        self.built_in = Some(self.items.len() as u32);
        self.check(how)?;
        self.literals.extend(op.is_none().then_some((ext, who)));
        self.native.resize_with(self.items.len(), Default::default);
        self.waiting.resize_with(self.items.len(), Default::default);
        sent.into_iter().try_for_each(|(who, bytes)| {
        shown: &[ItemRef],
        shut: &(dyn Fn(u32) -> bool + Sync),
        Some(())
        Some((bytes.ok()?, ids.len()))
        Some((targets, whom, below.into_iter().collect(), owners, used))
        std::thread::scope(|s| {
        targets.extend(sorts.map(|it| (rtag::EXT_SORT, it, 0)));
        text: &str,
        to: &str,
        Vec::from_iter(named.map(|it| self.id(it)).filter(|other| *other != it))
        while let Some((who, below_it_done)) = work.pop() {
        whom.extend((file.strings.iter()).map(|it| *self.literals.get(it).unwrap_or(&NONE)));
        work.fell.take().map_or(Ok(work), Err)
        work: Work,
        write(&mut out);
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
        } = run(Vec::new(), runs, left, how.last)?;
        })
        })
        })
        })
        }));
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
    #[expect(clippy::type_complexity, reason = "the parts of a module")]
    ) -> Option<()> {
    ) -> Option<(Vec<Target>, Vec<u32>, Vec<usize>, Vec<u32>, BTreeSet<u32>)> {
    ) -> Option<(Vec<u8>, usize)> {
    ) -> Result<(), Fell> {
    ) -> Result<Work, Fell> {
    /// A check asked for a body that was held back.
    /// A frame that is not checked.
    /// Binds the extension's literals, or its operation of that number, to the item of this name.
    /// Bodies for the proved kernel. It keeps them, and counts what they name among the reads of later checks; so they go after all else, the newest first.
    /// By name. A built-in one counts only if an input, or what is shown, rests on it.
    /// Checks the items of `work` on threads. One that the kernel holds already is there for its body.
    /// Ends the built-in items. `None` if what the kernel got of them differs from what the session holds.
    /// For each declared name: its item, its place in [`File::names`], and the earlier entry with the same hash. `by_hash` has the latest.
    /// Has the kernel check what it has not checked yet. With the bodies that waited to the end, each with its input.
    /// how many are built in, once all of those have come, and which of them the others name
    /// how many items are not done
    /// how many modules the kernel has checked
    /// it is the proved one, which takes nothing on trust
    /// Its id in the session.
    /// Lists of waiting items, as numbers plus one. For each item: the head of the list that waits for it, and its own link in the list that it is in.
    /// Of all that [`File::named`] may hold: what goes on the wire, and the number of the item, unless it is the kernel's own.
    /// of each item: its module, and the seal whose body or only symbol it is
    /// Puts into the session, which has withdrawn the texts, what a listing of `listed` and the statements of `shown` print.
    /// Puts these into the session, which checks nothing, in this order. With nothing to send, a definition comes by its name and levels alone.
    /// the bodies of seals that nothing seems to open come after their types, and those that are too large to print at the end
    /// the bodies that wait to the end
    /// the constructors' places in [`File::names`], by the name's hash and the item
    /// The ids of the kernel's own definitions.
    /// The item of this name, if it is no constructor's.
    /// The items of a text, as a file has them, and their number. The session keeps them.
    /// The items of the inputs.
    /// The items that it names, but for the kernel's own.
    /// The items with their seconds, the longest first; and what was said.
    /// The kernel's tables are full, as a session's would be; and what to say.
    /// The modules of one input, by its number.
    /// the number of its first item
    /// The process had no more memory, which fewer threads may leave; and what to say.
    /// Those that declare this name.
    /// What the session has read, or holds as built in, is written again and must be what is sent.
    /// What the session lacks to read or write these names: the items that declare them, each declaration after what it names.
    /// What to say if no better words are found.
    built_in: Option<u32>,
    by_hash: HashMap<u64, u32, FixedState>,
    checked: usize,
    cons: HashMap<(u64, u32), usize, FixedState>,
    Crowded(Failed),
    fell: Option<Fell>,
    file: File<'a>,
    first: u32,
    fn bring(&self, g: &mut Globals, here: &mut Here, all: &[(u32, Option<Sends>)]) -> Option<()> {
    fn declare(&self, name: &str) -> impl Iterator<Item = (u32, Declared)> {
    fn find(&self, name: &str) -> Option<(u32, Declared)> {
    fn for_names(&self, here: &Here, names: BTreeSet<&str>) -> Vec<(u32, Option<Sends>)> {
    fn id(&self, who: u32) -> ItemRef {
    fn item(&self, who: u32) -> (&Module<'a>, &Item) {
    fn mentions(&self, it: ItemRef) -> Vec<ItemRef> {
    fn name(&self, it: ItemRef) -> &str {
    fn named(&self, who: u32) -> impl Iterator<Item = u32> {
    fn resolve(
    fn run(
    fn tells(how: &How, write: impl FnOnce(&mut Vec<u8>)) -> Result<(), Fell> {
    fn who(&self, it: ItemRef) -> Option<u32> {
    Full(Failed),
    idle: usize,
    input: usize,
    it.lock().unwrap_or_else(|it| it.into_inner())
    items: HashMap<u32, (ItemRef, Option<DataSig>)>,
    items: Vec<(u32, u32)>,
    last: HashSet<u32>,
    left: usize,
    literals: HashMap<&'static str, u32>,
    met: Met,
    modules: Vec<Module<'a>>,
    names: Vec<[u32; 3]>,
    native: Vec<AtomicBool>,
    Opened,
    owed: Vec<u32>,
    pub busy: &'k Busy,
    pub fn add(&mut self, threads: usize, input: usize, all: &[Whole<'a>]) -> Option<()> {
    pub fn axioms(&self, shown: &[ItemRef]) -> Vec<ItemRef> {
    pub fn begin(how: &How) -> Result<(), Fell> {
    pub fn bind(
    pub fn check(&mut self, how: &How) -> Result<(Met, Vec<(usize, ItemRef)>), Fell> {
    pub fn clear(&self) {
    pub fn declared(&self) -> impl ExactSizeIterator<Item = ItemRef> {
    pub fn definition(&self, g: &Globals, name: &str) -> Option<ItemRef> {
    pub fn encoded(
    pub fn for_print(
    pub fn has_no_proof(&self, it: ItemRef) -> bool {
    pub fn here(&self, here: &Here, it: ItemRef) -> Option<ItemRef> {
    pub fn inputs_begin(&mut self, g: &mut Globals, here: &mut Here) -> Option<()> {
    pub fn now(&self) -> (Vec<(u64, String)>, BTreeSet<String>) {
    pub fn took_a_native_answer(&self, it: ItemRef) -> bool {
    pub fn unread() -> Fell {
    pub kernel: &'k dyn Kernel,
    pub last: bool,
    pub later: bool,
    pub limits: Limits,
    pub threads: usize,
    pub whole: bool,
    rank: u128,
    ready: Vec<u32>,
    runs: Vec<(u32, u32)>,
    Said(Failed),
    seed: RandomState,
    targets: HashMap<usize, Vec<Target>>,
    targets: Vec<Target>,
    threads: usize,
    u8::from(it.kind == itag::DATA) + 2 * u8::from(it.kind == itag::RECORD)
    used: BTreeSet<u32>,
    waiting: Vec<[AtomicU32; 2]>,
    whom: Vec<u32>,
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
#[derive(Default)]
#[derive(Default)]
#[derive(Default)]
#[derive(Default)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! Items go to the kernel as a checked file has them, each after those that it names. The session reads texts, and gets what is to be printed.
/// An item's id on the wire is its number plus [`BUILT_IN`].
/// In the place of an item's number.
/// In the place of those that wait for an item.
/// Of a module or a text: what the names of its items begin with, their bytes and number, and the modules that it imports among those that come with it.
/// The bodies that met a limit of their own task: the input, and what was said.
/// The items that the session holds, by number, and for some modules the targets with the session's ids.
/// The name of the item that a thread is checking (empty if none), and since when.
/// The table on the wire, by the tag of a reference.
/// What can be told if the process is stopped: what its threads are checking, and what was said of the bodies that met a limit.
/// Why the kernel has not taken all.
const FULL: &str = ", or use --kernel proved, which can hold more";
const NONE: u32 = u32::MAX;
const STANDS: u32 = u32::MAX;
const TABLES: [u8; 4] = [0, 1, 1, 2];
fn locked<T>(it: &Mutex<T>) -> MutexGuard<'_, T> {
fn table(it: &Item) -> u8 {
impl Busy {
impl Fell {
impl Held for All<'_> {
impl<'a> All<'a> {
pub enum Fell {
pub struct All<'a> {
pub struct Busy(Mutex<(Vec<Hand>, BTreeSet<String>)>);
pub struct Here {
pub struct How<'k> {
pub type Whole<'a> = (String, &'a [u8], usize, Vec<usize>);
struct Module<'a> {
struct Work {
type Hand = Arc<Mutex<(String, Instant)>>;
type Met = BTreeSet<(usize, String)>;
use antt_terms::behind::Said;
use antt_terms::data::DataSig;
use antt_terms::error::Part;
use antt_terms::globals::{ItemRef, PreparedItem};
use antt_terms::level::Level;
use antt_terms::prelude::{BUILT_IN, NAMES};
use antt_terms::store::{FixedState, Limits, Resource};
use antt_terms::syntax::Tm;
use antt_terms::{Globals, StackBudget};
use antt_text::door::parts::{self, Part as Came};
use antt_text::door::{Bytes, Kernel, as_held, client::answer, number, numbered, part, put};
use antt_text::items::{itag, rtag};
use antt_text::lexer::{Tok, lex};
use antt_text::names::symbol_parts;
use antt_text::session::MOST_NODES_AS_A_TREE;
use antt_text::straight::{Declared, File, Item, Sends, Target, Told};
use antt_text::words::{in_words, of_rent};
use antt_text::{Item as Read, Session};
use crate::files::{in_order, on_threads};
use crate::shown::{Held, with_all_below};
use crate::{Failed, LIMITS, is_under_prim};
use std::collections::{BTreeSet, HashMap, HashSet};
use std::hash::{BuildHasher, RandomState};
use std::panic::{AssertUnwindSafe, catch_unwind, resume_unwind};
use std::sync::atomic::{AtomicBool, AtomicU32, Ordering::*};
use std::sync::{Arc, Condvar, Mutex, MutexGuard, RwLock};
use std::time::Instant;
}
}
}
}
}
}
}
}
}
}
}
}
